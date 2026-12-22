//! The solver: up to four saturating cells in a saturating loop, as one continuous-time system.

use crate::circuit::{Circuit, Controls, Pole, feedback_sign};
use crate::excitation::Excitation;
use crate::ladder::{Frozen, Ladder, Slopes};
#[cfg(any(test, not(target_arch = "aarch64")))]
use crate::simd::portable::Portable;
use crate::simd::{Nodes, Simd, tanh, tanh_shifted};
use crate::stage::Stage;
use crate::tableau::{A, B, C, CONTINUE, END, TO_MOMENTS};
use crate::verify_targets::{halve, step_count};

/// Legendre moments per tick.
pub const MOMENTS: usize = 16;
/// `μ_d = ∫₀¹ y(t) P_d(2t − 1) dt` over one tick. The format is that of `cb-spmp`.
pub type Moments = [f64; MOMENTS];

/// Most steps one piece of a tick is cut into.
pub const MAX_STEPS: u32 = 64;

/// Work done, for tuning and tests.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Effort {
    pub steps: u64,
    pub passes: u64,
    /// Steps that did not converge and were halved.
    pub halved: u64,
    /// Steps of the smallest size that still did not converge. Their result is held to the
    /// bound that every exact solution obeys.
    pub guarded: u64,
}

/// Running averages from which a cell's large-signal gain is read.
#[derive(Debug, Clone, Copy)]
struct Hold {
    /// `⟨e²⟩` and `⟨e φ(e)⟩` of each cell's input voltage `e`.
    square: [f64; 4],
    work: [f64; 4],
    /// Bias factor at the start and end of the current tick.
    from: [f64; 4],
    to: [f64; 4],
}

/// How the poles are wired, worked out once.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Wiring {
    poles: [Pole; 4],
    /// Which poles pass on the rest of their input. A disconnected pole is one of them: with no
    /// current its capacitor stays at 0, and the rest of its input is all of it.
    high: [bool; 4],
    /// 0 for a disconnected pole, otherwise 1.
    connected: [f64; 4],
    /// Sign of the loop.
    sign: f64,
    /// Whether the input reaches the end of the loop without passing a low-pass.
    direct: bool,
    /// Points of the ladder, counted from its input, that the input reaches directly.
    exposed: usize,
    /// The low-pass and the number of high-passes, if there is exactly one low-pass among them.
    /// See [`Self::fastest`].
    lone_low: Option<(usize, f64)>,
}

impl Wiring {
    fn new(poles: [Pole; 4]) -> Self {
        let count = |kind| poles.iter().filter(|p| **p == kind).count();
        let (low, high) = (count(Pole::Low), count(Pole::High));
        Self {
            poles,
            high: poles.map(|p| p != Pole::Low),
            connected: poles.map(|p| f64::from(u8::from(p != Pole::Through))),
            sign: feedback_sign(poles),
            direct: low == 0,
            exposed: 1 + poles.iter().take_while(|p| **p != Pole::Low).count(),
            lone_low: poles
                .iter()
                .position(|p| *p == Pole::Low)
                .filter(|_| low == 1 && high > 0)
                .map(|p| (p, high as f64)),
        }
    }

    /// The fastest that anything in the filter moves, for poles at these frequencies.
    ///
    /// That is usually the fastest pole. The natural frequencies of a loop of equal poles solve
    /// `(s + 1)ⁿ = k sʰ` for `n` connected poles, `h` of them high-pass, in units of the cutoff.
    /// With a single low-pass one of them is a runaway no faster than `s = k − n`, which only the
    /// resonance amplifier's ceiling stops (`runaway_rate_le` in the proofs). The other mixtures
    /// stay near the cutoff.
    ///
    /// With poles spread apart the runaway can reach `k − 1` times the low-pass. If that is slow,
    /// so is the runaway. If not, following it as closely as a pole would cost more than it gains,
    /// and `k − n + 1` times the fastest pole is a compromise (`MATH_SPEC.md`, section 5).
    #[inline(always)]
    fn fastest(&self, pole: [f64; 4], resonance: f64) -> f64 {
        let fastest = pole.into_iter().fold(0.0, f64::max);
        match self.lone_low {
            Some((low, high)) => {
                fastest.max(((resonance - high) * fastest).min((resonance - 1.0) * pole[low]))
            }
            None => fastest,
        }
    }
}

/// The filter's solver: one voice's four capacitors and the equations that move them.
///
/// It turns an [`Excitation`] into the Legendre moments of the output, a tick at a time. Most
/// synthesizers want a [`Voice`](crate::Voice), which adds the way back to samples.
#[derive(Debug, Clone)]
pub struct Filter {
    /// The fixed parts, as given.
    given: Circuit,
    /// The same with every level finite.
    circuit: Circuit,
    wiring: Wiring,
    tanh_offset: [f64; 4],
    /// The circuit's smallest level, against which errors are judged.
    scale: f64,
    /// Capacitor voltages.
    v: [f64; 4],
    /// The last step's start and node values, and its length; `None` after a jump.
    last: Option<Trail>,
    /// The solver's matrix from the last step, which often still serves.
    frozen: Frozen,
    /// The resonance amplifier's input at the last step's nodes, where the direct-loop equation
    /// starts.
    loop_in: Nodes,
    hold: Hold,
    /// Steps are cut so that no pole turns further than this (radians) in one.
    max_angle: f64,
    effort: Effort,
    #[cfg(target_arch = "x86_64")]
    avx2: bool,
}

#[derive(Debug, Clone, Copy)]
struct Trail {
    start: [f64; 4],
    nodes: [Nodes; 4],
    length: f64,
}

impl Filter {
    /// Passes after which a step is halved. Typical steps take one to three.
    const MAX_PASSES: u32 = 12;
    /// The iteration ends when the estimated remaining error is below this part of the circuit's
    /// smallest level.
    const TOLERANCE: f64 = 1.43e-8;
    /// Default for [`Self::set_max_angle`].
    pub const MAX_ANGLE: f64 = 0.8;

    /// A filter with empty capacitors.
    #[must_use]
    pub fn new(circuit: Circuit, poles: [Pole; 4]) -> Self {
        let finite = circuit.with_finite_levels();
        Self {
            given: circuit,
            circuit: finite,
            wiring: Wiring::new(poles),
            tanh_offset: finite.offset.map(f64::tanh),
            scale: circuit.smallest_level(),
            v: [0.0; 4],
            last: None,
            frozen: Frozen::default(),
            loop_in: [0.0; 4],
            hold: Hold::default(),
            max_angle: Self::MAX_ANGLE,
            effort: Effort::default(),
            #[cfg(target_arch = "x86_64")]
            avx2: std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma"),
        }
    }

    /// Discharges the capacitors.
    pub fn reset(&mut self) {
        self.v = [0.0; 4];
        self.last = None;
        self.hold = Hold::default();
    }

    /// Flips the pole switches. The capacitors keep their voltages, as in hardware, except for
    /// those of disconnected poles, which are emptied.
    #[inline]
    pub fn set_poles(&mut self, poles: [Pole; 4]) {
        if self.wiring.poles != poles {
            self.wiring = Wiring::new(poles);
            for p in 0..4 {
                self.v[p] *= self.wiring.connected[p];
            }
            self.last = None;
            self.frozen = Frozen::default();
        }
    }

    /// Changes the fixed parts, for example as the circuit warms up.
    pub fn set_circuit(&mut self, circuit: Circuit) {
        if self.given != circuit {
            self.given = circuit;
            self.circuit = circuit.with_finite_levels();
            self.tanh_offset = self.circuit.offset.map(f64::tanh);
            self.scale = circuit.smallest_level();
        }
    }

    /// Accuracy against cost: a step never turns a pole further than `radians`. Halving it lowers
    /// the error at high cutoffs by about 48 dB.
    pub fn set_max_angle(&mut self, radians: f64) {
        self.max_angle = radians.clamp(0.05, 1.0);
    }

    /// The fixed parts, as given.
    #[must_use]
    #[allow(clippy::misnamed_getters)] // the other one has its infinities replaced
    pub fn circuit(&self) -> &Circuit {
        &self.given
    }

    /// The pole switches.
    #[must_use]
    pub fn poles(&self) -> [Pole; 4] {
        self.wiring.poles
    }

    /// Work done since the filter was made.
    #[must_use]
    pub fn effort(&self) -> Effort {
        self.effort
    }

    /// Capacitor voltages.
    #[must_use]
    pub fn capacitors(&self) -> [f64; 4] {
        self.v
    }

    /// Runs the circuit for one tick and adds the output's Legendre moments to `out`.
    ///
    /// `stage` follows the filter in the continuous domain; pass `&()` for none.
    ///
    /// Returns whether moments from the fifth on are in use. If not, they are left as they were.
    #[inline]
    pub fn tick(
        &mut self,
        x: &Excitation,
        from: &Controls,
        to: &Controls,
        stage: &impl Stage,
        out: &mut Moments,
    ) -> bool {
        #[cfg(target_arch = "x86_64")]
        if self.avx2 {
            // SAFETY: `avx2` is set only when the CPU has both features.
            unsafe { self.tick_avx2(x, from, to, stage, out) }
        } else {
            self.run::<Portable>(x, from, to, stage, out)
        }
        #[cfg(target_arch = "aarch64")]
        return self.run::<crate::simd::neon::Neon>(x, from, to, stage, out);
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        self.run::<Portable>(x, from, to, stage, out)
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2,fma")]
    fn tick_avx2(
        &mut self,
        x: &Excitation,
        from: &Controls,
        to: &Controls,
        stage: &impl Stage,
        out: &mut Moments,
    ) -> bool {
        self.run::<crate::simd::avx::Avx>(x, from, to, stage, out)
    }

    #[inline(always)]
    fn run<S: Simd>(
        &mut self,
        x: &Excitation,
        from: &Controls,
        to: &Controls,
        stage: &impl Stage,
        out: &mut Moments,
    ) -> bool {
        let mut wave = x.smooth();
        let pole = std::array::from_fn(|p| {
            self.wiring.connected[p] * from.pole[p].max(to.pole[p]) * self.hold.from[p].max(self.hold.to[p])
        });
        let allowances = self.wiring.fastest(pole, from.resonance.max(to.resonance)) / self.max_angle;
        let mut begin = 0.0;
        let mut wide = false;
        let mut edges = x.edges().iter();
        loop {
            let edge = edges.next();
            let end = edge.map_or(1.0, |e| e.t);
            let span = end - begin;
            if span > 1e-12 {
                #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
                let mut n = step_count((allowances * span) as u32);
                let mut i = 0;
                while i < n {
                    let length = span / f64::from(n);
                    let at = f64::from(i) * length + begin;
                    let finer = halve(i, n);
                    if self.step::<S>(at, length, &wave, from, to, finer.1 == n, stage, out) {
                        i += 1;
                    } else {
                        (i, n) = finer;
                        self.effort.halved += 1;
                    }
                }
                wide |= n > 1 || span < 1.0;
            }
            let Some(edge) = edge else { break };
            wave[0] += edge.jump - edge.bend * edge.t;
            wave[1] += edge.bend;
            // the trajectory has a corner here, so it does not continue the last step's
            self.last = None;
            begin = end;
        }
        self.hold.advance(self.circuit.pitch_hold, self.circuit.headroom);
        wide
    }

    /// One Gauss step of `length` ticks from time `at`. Returns `false`, with nothing changed, if
    /// the iteration did not converge, unless `last_resort` asks for a result anyway.
    #[inline(always)]
    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    fn step<S: Simd>(
        &mut self,
        at: f64,
        length: f64,
        wave: &[f64; 4],
        from: &Controls,
        to: &Controls,
        last_resort: bool,
        stage: &impl Stage,
        out: &mut Moments,
    ) -> bool {
        let circuit = self.circuit;
        let Wiring { high, connected, sign, direct, exposed, .. } = self.wiring;
        let per_headroom = S::splat(1.0 / circuit.headroom);
        let per_ceiling = S::splat(1.0 / circuit.feedback_ceiling);
        let offset = splat_each::<S>(circuit.offset);
        let tanh_offset = splat_each::<S>(self.tanh_offset);
        let tolerance = Self::TOLERANCE * self.scale;
        let start = self.v;

        // Everything known in advance, at the four nodes.
        let time = S::new(C).mul_add(S::splat(length), S::splat(at));
        let raw = S::splat(wave[3])
            .mul_add(time, S::splat(wave[2]))
            .mul_add(time, S::splat(wave[1]))
            .mul_add(time, S::splat(wave[0]));
        let input = tanh(raw * S::splat(1.0 / circuit.input_ceiling))
            * ramp(time, from.gain * circuit.input_ceiling, to.gain * circuit.input_ceiling);
        // The resonance amplifier reads the last pole's output less this much of the input.
        let reference = input * S::splat(circuit.compensation);
        // The loop's gain on `tanh(y / ceiling)`, and per volt.
        let loop_gain = ramp(time, sign * from.resonance, sign * to.resonance);
        let loop_swing = loop_gain * S::splat(circuit.feedback_ceiling);
        let zero = S::splat(0.0);
        let mut rate = [zero; 4];
        for p in 0..4 {
            let length = length * connected[p];
            rate[p] = ramp(time, from.pole[p] * length, to.pole[p] * length);
            if circuit.pitch_hold > 0.0 {
                rate[p] = rate[p] * ramp(time, self.hold.from[p], self.hold.to[p]);
            }
        }

        // First guess: the last step's trajectory, continued.
        let mut v = match &self.last {
            Some(trail) if (trail.length - length).abs() < 1e-9 => trail.next::<S>(),
            _ => splat_each(start),
        };

        // Cell voltages `e`, their angles `e / headroom + offset`, and the angles' tanh.
        let (mut e, mut angle, mut t) = ([zero; 4], [zero; 4], [zero; 4]);
        let (mut loop_angle, mut loop_t) = (zero, zero);
        let mut loop_in = S::new(self.loop_in);
        let mut ladder = Ladder::<S>::load(&self.frozen);
        let (mut passes, mut last_moved) = (0, 0.0);
        let converged = loop {
            // The loop: the last pole's output through the resonance amplifier.
            let mut y = around_loop(high, zero, &v) - reference;
            if direct {
                loop_in = close_direct_loop(input + y, loop_gain, circuit.feedback_ceiling, loop_in);
                y = loop_in;
            }
            loop_t = retanh(y * per_ceiling, &mut loop_angle, loop_t, passes == 0);
            let mut signal = loop_swing.mul_add(loop_t, input);

            // The cells, and how far each is from its own equation V = v₀ + A·(rate φ(e)).
            let mut miss = [zero; 4];
            for p in 0..4 {
                e[p] = signal - v[p];
                t[p] = retanh(e[p].mul_add(per_headroom, offset[p]), &mut angle[p], t[p], passes == 0);
                let flow = rate[p] * S::splat(circuit.headroom) * (t[p] - tanh_offset[p]);
                miss[p] = flow.columns(&A) + (S::splat(start[p]) - v[p]);
                signal = if high[p] { e[p] } else { v[p] };
            }

            if passes == 0 {
                let slopes = Slopes::read(direct, &rate, &t, loop_gain, loop_t);
                if !slopes.near(&self.frozen.slopes) {
                    self.frozen = Frozen::new::<S>(high, slopes);
                    ladder = Ladder::load(&self.frozen);
                }
            }
            let update = ladder.solve(high, &miss);
            let mut moved = zero;
            for p in 0..4 {
                v[p] = v[p] + update[p];
                moved = moved.max(update[p].abs());
            }
            passes += 1;
            // Each pass shrinks the error by about the same factor, seen from the second pass on.
            // A NaN counts as not converged.
            let moved = moved.max_lane();
            let shrink = if passes == 1 { 0.05 } else { moved / last_moved };
            last_moved = moved;
            if moved * shrink < tolerance && shrink < 1.0 {
                break true;
            }
            if passes == Self::MAX_PASSES {
                break false;
            }
        };
        self.effort.passes += u64::from(passes);
        if !converged && !last_resort {
            self.last = None;
            return false;
        }
        self.effort.steps += 1;

        for p in 0..4 {
            self.v[p] = start[p] + v[p].dot(&END);
        }
        if !converged {
            self.effort.guarded += 1;
            self.guard(start, length, from, to);
            v = splat_each(self.v);
        }
        let mut start = start;
        let mut nodes = [[0.0; 4]; 4];
        for p in 0..4 {
            // A dying voltage is let go long before it gets so small that arithmetic slows down.
            const NOTHING: f64 = 1e-60;
            if self.v[p].abs() < NOTHING && v[p].peak() < NOTHING {
                (self.v[p], start[p]) = (0.0, 0.0);
            } else {
                nodes[p] = v[p].to_array();
            }
        }
        self.last = Some(Trail { start, nodes, length });

        // The output at the nodes: the points of the ladder, mixed. The loop's input is worked out
        // only if some of it is heard directly.
        let (weigh, weigh_to) = (&from.mix.0, &to.mix.0);
        let mut point = zero;
        if (0..exposed).any(|i| weigh[i] != 0.0 || weigh_to[i] != 0.0) {
            let mut back = around_loop(high, zero, &v) - reference;
            if direct {
                back = close_direct_loop(input + back, loop_gain, circuit.feedback_ceiling, loop_in);
                self.loop_in = back.to_array();
            }
            point = loop_swing.mul_add(tanh(back * per_ceiling), input);
        }
        let mut y = point * ramp(time, weigh[0], weigh_to[0]);
        for p in 0..4 {
            point = if high[p] { point - v[p] } else { v[p] };
            y = point.mul_add(ramp(time, weigh[p + 1], weigh_to[p + 1]), y);
        }
        let y = tanh(y * S::splat(1.0 / circuit.output_ceiling)) * S::splat(circuit.output_ceiling);
        project(at, length, time, stage.apply(time, y), out);

        if circuit.pitch_hold > 0.0 {
            for p in 0..4 {
                let current = S::splat(circuit.headroom) * (t[p] - tanh_offset[p]);
                self.hold.observe(p, rate[p].dot(&B), (e[p] * e[p]).dot(&B), (e[p] * current).dot(&B));
            }
        }
        true
    }

    /// Holds the voltages to the bound every exact solution obeys (`cell_step_bounded` in
    /// `proofs/ExcoProofs.lean`): after a step, `|v|` is at most the larger of `|v₀|` and
    /// `|input| + c₄ · angle · current`. An exact solution is therefore never altered.
    #[cold]
    #[inline(never)]
    fn guard(&mut self, start: [f64; 4], length: f64, from: &Controls, to: &Controls) {
        let circuit = &self.circuit;
        let mut input = from.gain.abs().max(to.gain.abs()) * circuit.input_ceiling
            + from.resonance.max(to.resonance) * circuit.feedback_ceiling;
        for p in 0..4 {
            let angle = length * from.pole[p].max(to.pole[p]) * self.hold.from[p].max(self.hold.to[p]);
            let reach = C[3] * angle * circuit.headroom * (1.0 + self.tanh_offset[p].abs());
            let bound = (input + reach).max(start[p].abs());
            // `clamp` would keep a NaN
            self.v[p] = if self.v[p].abs() <= bound { self.v[p] } else { bound.copysign(self.v[p]) };
            let inside = start[p].abs().max(bound) + reach;
            input = if self.wiring.high[p] { input + inside } else { inside };
        }
    }
}

impl Trail {
    /// The trajectory at the nodes of the next step.
    #[inline(always)]
    fn next<S: Simd>(&self) -> [S; 4] {
        let [head, rest @ ..] = &CONTINUE;
        let mut v = [S::splat(0.0); 4];
        for p in 0..4 {
            v[p] = S::new(self.nodes[p]).columns(rest) + S::new(*head) * S::splat(self.start[p]);
        }
        v
    }
}

impl Default for Hold {
    fn default() -> Self {
        Self { square: [0.0; 4], work: [0.0; 4], from: [1.0; 4], to: [1.0; 4] }
    }
}

impl Hold {
    /// Takes in one step's means of `e²` and `e φ(e)`, averaged over about two turns of the pole.
    #[inline(always)]
    fn observe(&mut self, p: usize, turn: f64, square: f64, work: f64) {
        let blend = turn / (turn + 2.0 * std::f64::consts::TAU);
        self.square[p] += blend * (square - self.square[p]);
        self.work[p] += blend * (work - self.work[p]);
        if self.square[p] < 1e-60 {
            (self.square[p], self.work[p]) = (0.0, 0.0);
        }
    }

    /// Sets the bias for the next tick. `⟨e φ⟩ / ⟨e²⟩` is a cell's large-signal gain, for a sine
    /// exactly its describing function; dividing the bias by it cancels the sag.
    #[inline(always)]
    fn advance(&mut self, amount: f64, headroom: f64) {
        self.from = self.to;
        if amount > 0.0 {
            // far below any signal; without one the gain is 1
            let quiet = 2.5e-10 * headroom * headroom;
            for p in 0..4 {
                let gain = (self.work[p] + quiet) / (self.square[p] + quiet);
                self.to[p] = (1.0 / gain.clamp(0.25, 1.0) - 1.0).mul_add(amount, 1.0);
            }
        } else {
            self.to = [1.0; 4];
        }
    }
}

// The hot path uses plain loops, not `array.map`: a closure that is not inlined would lose the
// caller's target features, and every intrinsic in it would become a function call.

#[inline(always)]
fn splat_each<S: Simd>(x: [f64; 4]) -> [S; 4] {
    [S::splat(x[0]), S::splat(x[1]), S::splat(x[2]), S::splat(x[3])]
}

/// The straight line from `a` at the tick's start to `b` at its end.
#[inline(always)]
fn ramp<S: Simd>(time: S, a: f64, b: f64) -> S {
    time.mul_add(S::splat(b - a), S::splat(a))
}

/// `tanh(angle)`. When the angle has hardly moved since the last pass, a short series replaces
/// the exponential.
#[inline(always)]
fn retanh<S: Simd>(angle: S, last: &mut S, t: S, first: bool) -> S {
    let moved = angle - *last;
    *last = angle;
    if !first && moved.peak() < 0.01 { tanh_shifted(t, moved) } else { tanh(angle) }
}

/// What comes out of the last pole when the loop's input is `u`.
#[inline(always)]
fn around_loop<S: Simd>(high: [bool; 4], u: S, v: &[S; 4]) -> S {
    let mut y = u;
    for p in 0..4 {
        y = if high[p] { y - v[p] } else { v[p] };
    }
    y
}

/// Four high-pass poles pass the input straight round the loop. Solves
/// `y = target + k · ceiling · tanh(y / ceiling)` for `y`, with `k ≤ 0`, starting from `guess`.
///
/// For `y ≥ 0` the equation's left side minus its right is increasing and concave, so Newton's
/// method gets below the root in one step from anywhere and then climbs to it without
/// overshooting (`loop_newton_climbs` in `proofs/ExcoProofs.lean`).
#[inline(always)]
fn close_direct_loop<S: Simd>(target: S, k: S, ceiling: f64, guess: S) -> S {
    let one = S::splat(1.0);
    let size = target.abs();
    let k = (S::splat(0.0) - k).max(S::splat(0.0));
    let swing = k * S::splat(ceiling);
    let per_ceiling = S::splat(1.0 / ceiling);
    // the root lies above both the unsaturated and the saturated solution
    let least = (size / (one + k)).max(size - swing);
    let mut y = guess.abs().max(least);
    for _ in 0..12 {
        let t = tanh(y * per_ceiling);
        let next = (y + (size - y - swing * t) / k.mul_add(one - t * t, one)).max(least);
        let step = next - y;
        y = next;
        // convergence is quadratic: the next step would be a millionth of a millionth
        if step.peak() < 3e-6 * ceiling {
            break;
        }
    }
    let (y, target) = (y.to_array(), target.to_array());
    S::new([
        y[0].copysign(target[0]),
        y[1].copysign(target[1]),
        y[2].copysign(target[2]),
        y[3].copysign(target[3]),
    ])
}

/// Adds the moments of one step's output. A step that fills the tick gives the four moments of
/// the cubic through its nodes; a shorter one is integrated against all sixteen polynomials by
/// Gauss quadrature.
#[inline(always)]
fn project<S: Simd>(at: f64, length: f64, time: S, y: S, out: &mut Moments) {
    /// `P_{d+1} = grow · x P_d − keep · P_{d−1}`, with `[grow, keep]` for each `d`.
    const RECURRENCE: [[f64; 2]; MOMENTS] = {
        let mut r = [[0.0; 2]; MOMENTS];
        let mut d = 0;
        while d < MOMENTS {
            r[d] = [(2 * d + 1) as f64 / (d + 1) as f64, d as f64 / (d + 1) as f64];
            d += 1;
        }
        r
    };
    #[allow(clippy::float_cmp)] // a step that fills the tick has exactly these
    if at == 0.0 && length == 1.0 {
        for (o, m) in out.iter_mut().zip(y.columns(&TO_MOMENTS).to_array()) {
            *o += m;
        }
        return;
    }
    let x = time * S::splat(2.0) - S::splat(1.0);
    let weighted = (y * S::new(B) * S::splat(length)).to_array();
    let (mut below, mut here) = (S::splat(0.0), S::splat(1.0));
    for (o, [grow, keep]) in out.iter_mut().zip(RECURRENCE) {
        *o += here.dot(&weighted);
        (below, here) = (here, (x * S::splat(grow)).mul_add(here, S::splat(-keep) * below));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Mix;
    use crate::excitation::Edge;

    /// `xorshift64*` in `0..1`.
    struct Random(u64);
    impl Random {
        fn next(&mut self) -> f64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 11) as f64 / (1u64 << 53) as f64
        }
    }

    /// Every way to wire four poles: 81 filters.
    fn wirings() -> impl Iterator<Item = [Pole; 4]> {
        (0..81).map(|n| [1, 3, 9, 27].map(|d| [Pole::Low, Pole::High, Pole::Through][n / d % 3]))
    }

    /// Everything modulated at audio rate, with inputs far beyond the rails. The voltages obey
    /// the proved bound without the guard ever being needed.
    #[test]
    fn wild_modulation_stays_inside_the_proved_bound() {
        let mut random = Random(0x9E37_79B9_7F4A_7C15);
        for poles in wirings() {
            for (angle, resonance, level) in [(1.3f64, 7.5, 2.0), (3.0, 20.0, 20.0)] {
                let circuit = Circuit { offset: [0.04, -0.03, 0.02, -0.04], ..Circuit::default() };
                let mut f = Filter::new(circuit, poles);
                let mut x = Excitation::default();
                let mut to = Controls { pole: [0.1; 4], resonance: 1.0, ..Controls::default() };
                let mut out = [0.0; MOMENTS];
                // the bound's fixed parts: loop input, and the most one step can overshoot
                let input = 3.5 * circuit.input_ceiling + resonance * circuit.feedback_ceiling;
                let reach = C[3] * angle.min(f.max_angle) * circuit.headroom * 1.05;
                for _ in 0..4_000 {
                    let from = to;
                    to = Controls {
                        pole: [0; 4].map(|_| angle * (-8.0 * random.next() * random.next()).exp()),
                        resonance: resonance * random.next(),
                        gain: 0.5 + 3.0 * random.next(),
                        mix: Mix(std::array::from_fn(|_| random.next())),
                    };
                    x.clear();
                    x.add_line(level * (random.next() - 0.5), level * (random.next() - 0.5));
                    for _ in 0..3 {
                        x.add_edge(Edge {
                            t: random.next(),
                            jump: level * (random.next() - 0.5),
                            bend: level * (random.next() - 0.5),
                        });
                    }
                    f.tick(&x, &from, &to, &(), &mut out);
                    let mut signal = input;
                    for p in 0..4 {
                        assert!(f.v[p].abs() <= signal + reach, "{poles:?} pole {p}: {}", f.v[p]);
                        let inside = signal + 2.0 * reach;
                        signal = if poles[p] == Pole::Low { inside } else { signal + inside };
                    }
                }
                assert_eq!(f.effort().guarded, 0, "{poles:?}");
                assert!(out.iter().all(|m| m.is_finite()));
            }
        }
    }

    #[test]
    fn the_guard_repairs_a_ruined_state() {
        let mut f = Filter::new(Circuit::default(), [Pole::Low; 4]);
        let c = Controls { pole: [0.3; 4], resonance: 5.0, ..Controls::default() };
        f.v = [f64::NAN, f64::INFINITY, -1e300, 0.5];
        f.guard([0.0, 0.1, 0.2, 0.5], 1.0, &c, &c);
        assert!(f.v.iter().all(|v| v.abs() < 8.0), "{:?}", f.v);
        assert!((f.v[3] - 0.5).abs() < 1e-15, "a value inside the bound is left alone");
    }

    /// `|v₁|² − |v₀|² = 2 Σ bᵢ Vᵢ Fᵢ`: the step stores exactly the energy its currents deliver.
    #[test]
    fn a_step_balances_the_energy() {
        let mut f = Filter::new(Circuit::default(), [Pole::Low; 4]);
        let c = Controls { pole: [0.7; 4], ..Controls::default() };
        let mut x = Excitation::default();
        x.add_line(3.0, -4.0);
        for _ in 0..50 {
            let before = f.v;
            f.tick(&x, &c, &c, &(), &mut [0.0; MOMENTS]);
            let trail = f.last.unwrap();
            for p in 0..4 {
                let delivered: f64 = (0..4)
                    .map(|i| {
                        let input = if p == 0 {
                            2.4 * ((3.0 - 7.0 * C[i]) / 2.4).tanh()
                        } else {
                            trail.nodes[p - 1][i]
                        };
                        let v = trail.nodes[p][i];
                        2.0 * B[i] * v * 0.7 * 2.0 * ((input - v) / 2.0).tanh()
                    })
                    .sum();
                let stored = f.v[p] * f.v[p] - before[p] * before[p];
                assert!((stored - delivered).abs() < 2e-6, "pole {p}: {stored} vs {delivered}");
            }
        }
    }

    /// The solver's frozen slopes only steer it: with and without hardware SIMD, and from any
    /// starting guess, it ends at the same place.
    #[test]
    fn backends_and_starting_guesses_agree() {
        let mut random = Random(7);
        for poles in wirings() {
            let mut native = Filter::new(Circuit { pitch_hold: 0.5, ..Circuit::default() }, poles);
            let mut portable = native.clone();
            let mut x = Excitation::default();
            for n in 0..2_000 {
                // short of oscillation, whose phase would keep every difference
                let resonance = if poles.contains(&Pole::Through) { 1.9 } else { 2.5 };
                let c = Controls { pole: [0.05, 0.2, 0.1, 0.3], resonance, ..Controls::default() };
                x.clear();
                x.add_line(random.next(), random.next());
                let (mut a, mut b) = ([0.0; MOMENTS], [0.0; MOMENTS]);
                native.tick(&x, &c, &c, &(), &mut a);
                if n % 3 == 0 {
                    portable.last = None;
                }
                portable.run::<Portable>(&x, &c, &c, &(), &mut b);
                for (a, b) in a.iter().zip(b) {
                    assert!((a - b).abs() < 1e-6, "{poles:?}, tick {n}: {a} vs {b}");
                }
            }
        }
    }

    /// A filter left alone ends at exactly zero, and does not linger among the denormal numbers,
    /// where every operation takes many times as long.
    #[test]
    fn a_dying_filter_reaches_zero() {
        for poles in wirings() {
            let mut f = Filter::new(Circuit { pitch_hold: 1.0, ..Circuit::default() }, poles);
            // poles far apart: the fast ones are done long before the slow ones
            let c = Controls { pole: [0.7, 0.02, 0.3, 0.1], resonance: 0.5, ..Controls::default() };
            let mut x = Excitation::default();
            x.add_line(1.0, -0.5);
            f.tick(&x, &c, &c, &(), &mut [0.0; MOMENTS]);
            x.clear();
            for _ in 0..12_000 {
                f.tick(&x, &c, &c, &(), &mut [0.0; MOMENTS]);
                assert!(f.v.iter().all(|v| *v == 0.0 || v.is_normal()), "{poles:?}: {:?}", f.v);
            }
            assert!(f.v.iter().all(|v| v.to_bits() << 1 == 0), "{poles:?}: {:?}", f.v);
        }
    }

    #[test]
    fn silence_in_silence_out() {
        for poles in wirings() {
            let circuit =
                Circuit { offset: [0.04, -0.04, 0.03, 0.02], pitch_hold: 1.0, ..Circuit::default() };
            let mut f = Filter::new(circuit, poles);
            // Below 2, where the first of these loops, one low and one high pole, starts to oscillate.
            // A rounding error would set that off.
            let c = Controls { pole: [0.3; 4], resonance: 1.9, ..Controls::default() };
            let mut out = [0.0; MOMENTS];
            for _ in 0..1_000 {
                assert!(!f.tick(&Excitation::default(), &c, &c, &(), &mut out));
            }
            assert!(out.iter().all(|m| m.abs() < 1e-12), "{poles:?}: {out:?}");
        }
    }
}

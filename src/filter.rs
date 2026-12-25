//! The solver: four saturating cells in a saturating loop, as one continuous-time system.

use crate::check::Step;
use crate::circuit::{Circuit, Controls, Mix, Pole, feedback_sign};
use crate::excitation::{Edge, Excitation};
use crate::field::{Abreast, Each, Field, Mask, bits};
use crate::ladder::{Complex, Frozen, Kind, Miss, Slopes, Ways};
use crate::series::Line;
use crate::simd::{Job, Lanes, Nodes, Simd, run};
use crate::stage::{Stage, Stages};
use crate::tableau::{A, B, C, CONTINUE, END, FINE_B, FINE_C, REFINE, TO_MOMENTS};
use crate::tanh::of_offset;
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
    /// Passes of the solver. Voices that are solved together all take as many as the slowest.
    pub passes: u64,
    /// Steps that were not good enough and were tried again in two halves.
    pub halved: u64,
    /// Steps of the smallest size that did not pass the check of their accuracy, and had to do.
    pub unproven: u64,
    /// Those of them that did not even converge. Their result is held to the bound that every
    /// exact solution obeys.
    pub guarded: u64,
}

/// How one voice's poles are wired, worked out once.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Wiring {
    poles: [Pole; 4],
    /// Whether the input reaches the end of the loop without passing a low-pass.
    direct: bool,
    /// Points of the ladder, counted from its input, that the input reaches directly.
    exposed: usize,
    /// Points that it reaches through one low-pass at most, a bit for each.
    shallow: u32,
    /// The low-pass and the number of high-passes, if there is exactly one low-pass among them.
    /// See [`Solver::paces`].
    lone_low: Option<(usize, f64)>,
}

impl Wiring {
    fn new(poles: [Pole; 4]) -> Self {
        let count = |kind| poles.iter().filter(|p| **p == kind).count();
        let (low, high) = (count(Pole::Low), count(Pole::High));
        Self {
            poles,
            direct: low == 0,
            exposed: 1 + poles.iter().take_while(|p| **p != Pole::Low).count(),
            shallow: (0..5).fold(0, |points, i| {
                let low = poles[..i].iter().filter(|p| **p == Pole::Low).count();
                points | u32::from(low < 2) << i
            }),
            lone_low: poles
                .iter()
                .position(|p| *p == Pole::Low)
                .filter(|_| low == 1 && high > 0)
                .map(|p| (p, high as f64)),
        }
    }
}

/// The circuits and wirings of `L` voices, a number for each voice at a time.
#[derive(Debug, Clone)]
struct Parts<const L: usize> {
    headroom: [f64; L],
    per_headroom: [f64; L],
    offset: [[f64; L]; 4],
    tanh_offset: [[f64; L]; 4],
    input_ceiling: [f64; L],
    per_input: [f64; L],
    feedback_ceiling: [f64; L],
    per_feedback: [f64; L],
    output_ceiling: [f64; L],
    per_output: [f64; L],
    compensation: [f64; L],
    pitch_hold: [f64; L],
    /// Square of the error at which the iteration ends.
    tolerance: [f64; L],
    /// The circuit's smallest level.
    smallest: [f64; L],
    kinds: [Kind; 4],
    ways: [Ways; L],
    /// 0 for a disconnected pole, otherwise 1.
    connected: [[f64; L]; 4],
    /// 1 for a low-pass that is the only one beside high-passes, otherwise 0; and the number of those
    /// high-passes, or, if there is no such low-pass, more than any resonance.
    lone_low: [[f64; L]; 4],
    lone_high: [f64; L],
    /// Sign of the loop.
    sign: [f64; L],
    /// How much of the loop's input its amplifier gets at once, per volt of its ceiling.
    per_loop: [f64; L],
    /// 1 for the points of the ladder that the loop's input reaches directly, otherwise 0.
    reaches: [[f64; L]; 5],
    /// Voices with a direct loop, a bit for each.
    direct: u32,
    /// Whether any voice has a direct loop, compensation, pitch hold.
    any_direct: bool,
    compensated: bool,
    held: bool,
    /// The most points that the input reaches directly in any voice, and those that it reaches through
    /// one low-pass at most, a bit for each.
    exposed: usize,
    shallow: u32,
    /// The latter for each voice: 1 or 0.
    shallow_points: [[f64; L]; 5],
}

impl<const L: usize> Parts<L> {
    /// The iteration ends when the estimated remaining error is below this part of the circuit's
    /// smallest level.
    const TOLERANCE: f64 = 1e-10;

    fn new(circuits: &[Circuit; L], wirings: &[Wiring; L]) -> Self {
        let finite = circuits.map(Circuit::with_finite_levels);
        let kind = |p: usize| Kind::new(wirings.map(|w| w.poles[p]));
        Self {
            headroom: finite.map(|c| c.headroom),
            per_headroom: finite.map(|c| 1.0 / c.headroom),
            offset: [0, 1, 2, 3].map(|p| finite.map(|c| c.offset[p])),
            tanh_offset: [0, 1, 2, 3].map(|p| finite.map(|c| of_offset(c.offset[p]))),
            input_ceiling: finite.map(|c| c.input_ceiling),
            per_input: finite.map(|c| 1.0 / c.input_ceiling),
            feedback_ceiling: finite.map(|c| c.feedback_ceiling),
            per_feedback: finite.map(|c| 1.0 / c.feedback_ceiling),
            output_ceiling: finite.map(|c| c.output_ceiling),
            per_output: finite.map(|c| 1.0 / c.output_ceiling),
            compensation: finite.map(|c| c.compensation),
            pitch_hold: finite.map(|c| c.pitch_hold),
            tolerance: circuits.map(|c| (Self::TOLERANCE * c.smallest_level()).powi(2)),
            smallest: circuits.map(|c| c.smallest_level()),
            kinds: [kind(0), kind(1), kind(2), kind(3)],
            ways: wirings.map(|w| Ways::new(w.poles)),
            connected: [0, 1, 2, 3]
                .map(|p| wirings.map(|w| f64::from(u8::from(w.poles[p] != Pole::Through)))),
            lone_low: [0, 1, 2, 3]
                .map(|p| wirings.map(|w| f64::from(u8::from(w.lone_low.is_some_and(|(low, _)| low == p))))),
            lone_high: wirings.map(|w| w.lone_low.map_or(1e300, |(_, high)| high)),
            sign: wirings.map(|w| feedback_sign(w.poles)),
            per_loop: std::array::from_fn(|l| {
                let direct = f64::from(u8::from(wirings[l].direct));
                (direct - finite[l].compensation).abs() / finite[l].feedback_ceiling
            }),
            reaches: [0, 1, 2, 3, 4].map(|i| wirings.map(|w| f64::from(u8::from(i < w.exposed)))),
            direct: bits(wirings.map(|w| w.direct)),
            any_direct: wirings.iter().any(|w| w.direct),
            compensated: circuits.iter().any(|c| c.compensation != 0.0),
            held: circuits.iter().any(|c| c.pitch_hold > 0.0),
            exposed: wirings.iter().map(|w| w.exposed).max().unwrap_or(0),
            shallow: wirings.iter().fold(0, |points, w| points | w.shallow),
            shallow_points: [0, 1, 2, 3, 4].map(|i| wirings.map(|w| f64::from(w.shallow >> i & 1))),
        }
    }

    /// The loop's gain without its sign. A direct loop has none below 0: its equation at one instant
    /// could then have several solutions.
    #[cfg_attr(optimised, inline(always))]
    fn loop_gain<F: Field<L>>(&self, controls: &Settings<L>) -> F::Each {
        let gain = F::Each::load(&controls.resonance);
        if self.any_direct {
            return F::Each::pick(F::Each::mask(self.direct), gain.max(F::Each::splat(0.0)), gain);
        }
        gain
    }
}

/// Running averages from which a cell's large-signal gain is read, for each pole and voice.
#[derive(Debug, Clone, Copy)]
struct Hold<const L: usize> {
    /// `⟨e²⟩` and `⟨e φ(e)⟩` of each cell's input voltage `e`.
    square: [[f64; L]; 4],
    work: [[f64; L]; 4],
    /// Bias factor at the start and end of the current tick.
    from: [[f64; L]; 4],
    to: [[f64; L]; 4],
}

impl<const L: usize> Default for Hold<L> {
    fn default() -> Self {
        Self { square: [[0.0; L]; 4], work: [[0.0; L]; 4], from: [[1.0; L]; 4], to: [[1.0; L]; 4] }
    }
}

impl<const L: usize> Hold<L> {
    /// Takes in one step's means of `e²` and `e φ(e)`, averaged over about two turns of the pole.
    #[cfg_attr(optimised, inline(always))]
    fn observe<E: Each<L>>(&mut self, p: usize, mask: E::Mask, turn: E, square: E, work: E) {
        let c = E::splat;
        // `1 − exp(−x)`: with that, two steps count as much as one that is as long as both
        let x = turn * c(0.5 / std::f64::consts::TAU);
        let blend = x * (c(1.0) - x * (c(0.5) - x * (c(1.0 / 6.0) - x * c(1.0 / 24.0))));
        let (old_square, old_work) = (E::load(&self.square[p]), E::load(&self.work[p]));
        let (square, work) =
            (old_square + blend * (square - old_square), old_work + blend * (work - old_work));
        // nothing is left of a signal this small, and smaller numbers would be slow
        let (zero, gone) = (E::splat(0.0), square.below(E::splat(1e-60)));
        self.square[p] = E::pick(mask, E::pick(gone, zero, square), old_square).store();
        self.work[p] = E::pick(mask, E::pick(gone, zero, work), old_work).store();
    }

    /// Sets one voice's bias for the next tick. `⟨e φ⟩ / ⟨e²⟩` is a cell's large-signal gain, for a
    /// sine exactly its describing function; dividing the bias by it cancels the sag.
    #[cfg_attr(optimised, inline(always))]
    fn advance(&mut self, voice: usize, amount: f64, headroom: f64) {
        // far below any signal; without one the gain is 1
        let quiet = 2.5e-10 * headroom * headroom;
        for p in 0..4 {
            self.from[p][voice] = self.to[p][voice];
            let gain = (self.work[p][voice] + quiet) / (self.square[p][voice] + quiet);
            self.to[p][voice] = 1.0 + (1.0 / gain.clamp(0.25, 1.0) - 1.0) * amount;
        }
    }
}

/// The last step of each voice: its start, its values at the four instants, and its length, which is
/// NaN if the next step does not continue it.
#[derive(Debug, Clone, Copy)]
struct Trail<const L: usize> {
    start: [[f64; L]; 4],
    nodes: [[[f64; L]; 4]; 4],
    length: [f64; L],
}

/// The controls of all voices at one instant.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Settings<const L: usize> {
    pole: [[f64; L]; 4],
    resonance: [f64; L],
    gain: [f64; L],
    mix: [[f64; L]; 5],
    /// Points of the ladder of which some voice's output has a share, a bit for each.
    heard: u32,
}

impl<const L: usize> Default for Settings<L> {
    #[cfg_attr(optimised, inline(always))]
    fn default() -> Self {
        Self { pole: [[0.0; L]; 4], resonance: [0.0; L], gain: [0.0; L], mix: [[0.0; L]; 5], heard: 0 }
    }
}

impl<const L: usize> Settings<L> {
    /// [`Self::heard`] if the output is that of the last pole.
    const ONLY_THE_LAST: u32 = 1 << 4;

    #[cfg_attr(optimised, inline(always))]
    pub fn new<F: Field<L>>(controls: &[Controls; L]) -> Self {
        // Whole vectors on their way from one voice at a time to one quantity at a time: numbers that
        // are written one by one and then read together keep the CPU waiting.
        let mut rows = [[[0.0; 4]; L]; 3];
        for (l, c) in controls.iter().enumerate() {
            let Mix([mix @ .., last]) = c.mix;
            rows[0][l] = c.pole;
            rows[1][l] = mix;
            rows[2][l] = [c.resonance, c.gain, last, 0.0];
        }
        let [pole, [a, b, c, d], [resonance, gain, e, _]] =
            rows.each_ref().map(|rows| F::four_each(rows).map(F::Each::store));
        let mut settings = Self { pole, resonance, gain, mix: [a, b, c, d, e], heard: 0 };
        settings.listen::<F>();
        settings
    }

    /// Notes which points of the ladder are heard.
    #[cfg_attr(optimised, inline(always))]
    pub fn listen<F: Field<L>>(&mut self) {
        self.heard = 0;
        for i in 0..5 {
            let silent = F::Each::load(&self.mix[i]).abs().below(F::Each::splat(f64::MIN_POSITIVE));
            self.heard |= u32::from(F::Each::bits(silent) != all::<L>()) << i;
        }
    }

    /// Takes over the controls of one of `other`'s voices.
    pub fn take<const M: usize>(&mut self, voice: usize, other: &Settings<M>, from: usize) {
        for p in 0..4 {
            self.pole[p][voice] = other.pole[p][from];
        }
        self.resonance[voice] = other.resonance[from];
        self.gain[voice] = other.gain[from];
        for i in 0..5 {
            self.mix[i][voice] = other.mix[i][from];
        }
        // a point too many only costs a look at its shares
        self.heard |= other.heard;
    }

    /// Changes one voice's controls. Call [`Self::listen`] afterwards.
    #[cfg_attr(optimised, inline(always))]
    pub fn set(&mut self, voice: usize, c: &Controls) {
        for p in 0..4 {
            self.pole[p][voice] = c.pole[p];
        }
        self.resonance[voice] = c.resonance;
        self.gain[voice] = c.gain;
        for i in 0..5 {
            self.mix[i][voice] = c.mix.0[i];
        }
    }
}

/// The controls over a tick: they move in straight lines across a block, of which the tick is a part.
#[derive(Clone, Copy)]
pub(crate) struct Moves<'a, const L: usize> {
    pub from: &'a Settings<L>,
    pub to: &'a Settings<L>,
    /// When the tick begins and how long it is, in blocks.
    pub begin: f64,
    pub length: f64,
}

/// One tick's output: the Legendre moments of `L` voices.
pub(crate) struct Spectrum<const L: usize> {
    /// The moments of each voice, four together. Only the first `fours` of the fours mean anything.
    pub moments: [[[f64; 4]; MOMENTS / 4]; L],
    /// How many are in use: 1 for a tick that took one step, 2 for one that took several, and 4 for
    /// one with edges in it.
    pub fours: usize,
}

/// Most equal steps of a tick for which [`QUADRATURE`] has a table.
const TABLED: u32 = 8;

/// Moments of the cubic through one step's node values, `∫ P_d(2t − 1) ℓ_j(t) dt` for `d < 8`, for all
/// steps of a tick that is cut into `n` equal ones: first the only step, then those of two, and so on.
const QUADRATURE: [[[Nodes; 4]; 2]; (TABLED * (TABLED + 1) / 2) as usize] = {
    let mut table = [[[[0.0; 4]; 4]; 2]; (TABLED * (TABLED + 1) / 2) as usize];
    let mut row = 0;
    let mut n = 1;
    while n <= TABLED {
        let mut i = 0;
        while i < n {
            let mut j = 0;
            while j < 4 {
                // over the nodes of the fine rule, whose weights take in the cubic `ℓ_j`
                let mut k = 0;
                while k < 8 {
                    let x = 2.0 * (i as f64 + FINE_C[k / 4][k % 4]) / n as f64 - 1.0;
                    let weight = FINE_B[k / 4][k % 4] * REFINE[k / 4][j][k % 4] / n as f64;
                    let (mut below, mut here) = (0.0, 1.0);
                    let mut d = 0;
                    while d < 8 {
                        table[row][d / 4][j][d % 4] += weight * here;
                        let next = ((2 * d + 1) as f64 * x * here - d as f64 * below) / (d + 1) as f64;
                        (below, here) = (here, next);
                        d += 1;
                    }
                    k += 1;
                }
                j += 1;
            }
            row += 1;
            i += 1;
        }
        n += 1;
    }
    table
};

impl<const L: usize> Spectrum<L> {
    #[cfg_attr(optimised, inline(always))]
    pub fn new() -> Self {
        Self { moments: [[[0.0; 4]; MOMENTS / 4]; L], fours: 1 }
    }

    /// Empties it for the next tick.
    #[cfg_attr(optimised, inline(always))]
    pub fn clear(&mut self) {
        for voice in &mut self.moments {
            voice[0] = [0.0; 4];
        }
        self.fours = 1;
    }

    /// Makes room for more moments.
    #[cfg_attr(optimised, inline(always))]
    fn widen(&mut self, fours: usize) {
        for more in self.fours..fours {
            for voice in &mut self.moments {
                voice[more] = [0.0; 4];
            }
        }
        self.fours = self.fours.max(fours);
    }

    /// Adds the moments of one step's output: those of the cubic through its values at the nodes.
    ///
    /// There are four if the step fills the tick. If the tick is cut into equal steps, as it is unless
    /// there are edges, the output is smooth across all of them, and eight moments say everything about
    /// it. Any other step gives all sixteen.
    #[cfg_attr(optimised, inline(always))]
    fn add<S: Simd>(&mut self, voice: usize, at: f64, length: f64, part: Option<usize>, y: S) {
        /// `P_{d+1} = grow · x P_d − keep · P_{d−1}`, with `[grow, keep]` for each `d`.
        const RECURRENCE: [[[f64; 2]; 4]; MOMENTS / 4] = {
            let mut r = [[[0.0; 2]; 4]; MOMENTS / 4];
            let mut d = 0;
            while d < MOMENTS {
                r[d / 4][d % 4] = [(2 * d + 1) as f64 / (d + 1) as f64, d as f64 / (d + 1) as f64];
                d += 1;
            }
            r
        };
        match part {
            Some(0) => {
                let sums = &mut self.moments[voice][0];
                *sums = (S::new(*sums) + y.lanes_columns(&TO_MOMENTS)).to_array();
                return;
            }
            Some(part) => {
                self.widen(2);
                for (sums, table) in self.moments[voice].iter_mut().zip(&QUADRATURE[part]) {
                    *sums = (S::new(*sums) + y.lanes_columns(table)).to_array();
                }
                return;
            }
            None => self.widen(MOMENTS / 4),
        }
        // The polynomials turn too often in a long step to be integrated at its four nodes. The curve
        // through those is refined to eight.
        let (scale, shift) = (S::splat(2.0 * length), S::splat(2.0 * at - 1.0));
        let x =
            [Simd::mul_add(S::new(FINE_C[0]), scale, shift), Simd::mul_add(S::new(FINE_C[1]), scale, shift)];
        let y = [
            y.lanes_columns(&REFINE[0]) * S::new(FINE_B[0]) * S::splat(length),
            y.lanes_columns(&REFINE[1]) * S::new(FINE_B[1]) * S::splat(length),
        ];
        let (mut below, mut here) = ([S::splat(0.0); 2], [S::splat(1.0); 2]);
        for (sums, four) in self.moments[voice].iter_mut().zip(&RECURRENCE) {
            for (sum, [grow, keep]) in sums.iter_mut().zip(four) {
                *sum += Simd::mul_add(here[0], y[0], here[1] * y[1]).total();
                let (grow, keep) = (S::splat(*grow), S::splat(-*keep));
                let next = [
                    Simd::mul_add(x[0] * grow, here[0], keep * below[0]),
                    Simd::mul_add(x[1] * grow, here[1], keep * below[1]),
                ];
                (below, here) = (here, next);
            }
        }
    }
}

/// One voice's way through a tick: from edge to edge, in steps short enough for its poles.
struct Walk<'a> {
    edges: std::slice::Iter<'a, Edge>,
    /// The input from here to the next edge, as a cubic.
    wave: [f64; 4],
    next: Option<&'a Edge>,
    begin: f64,
    end: f64,
    /// Step `i` of the `n` that this piece is cut into.
    i: u32,
    n: u32,
    /// How many of the largest steps the poles need for a whole tick.
    pace: f64,
    /// The same for each unit of the input's slope ([`Solver::hurry`]).
    pace_per_slope: f64,
}

/// One step for each voice that has one to do.
pub(crate) struct Legs<const L: usize> {
    /// The voices that have, a bit for each, and those whose step cannot be made any shorter.
    going: u32,
    last_resort: u32,
    /// Start and length. A voice with nothing to do takes a step of no length, which moves nothing.
    at: [f64; L],
    length: [f64; L],
    /// The row of [`QUADRATURE`] for the step, if it is one of a few equal ones that fill the tick.
    part: [Option<usize>; L],
    wave: [[f64; 4]; L],
}

impl<'a> Walk<'a> {
    #[cfg_attr(optimised, inline(always))]
    fn new(x: &'a Excitation, pace: f64, pace_per_slope: f64) -> Self {
        let mut edges = x.edges().iter();
        let next = edges.next();
        let mut walk =
            Self { edges, wave: x.smooth(), next, begin: 0.0, end: 0.0, i: 0, n: 0, pace, pace_per_slope };
        walk.cut();
        walk
    }

    /// Cuts the piece up to the next edge into steps.
    #[cfg_attr(optimised, inline(always))]
    fn cut(&mut self) {
        self.end = self.next.map_or(1.0, |e| e.t);
        let span = self.end - self.begin;
        self.i = 0;
        let [_, b, c, d] = self.wave;
        let slope = b.abs() + 2.0 * c.abs() + 3.0 * d.abs();
        #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
        let whole = (self.pace.max(self.pace_per_slope * slope) * span) as u32;
        // A piece of no length has no steps. Many steps get a number that comes close to the most when it
        // is doubled, so that it is not stuck halfway.
        self.n = match step_count(whole) {
            _ if span <= 1e-12 => 0,
            n if n > MAX_STEPS / 2 => MAX_STEPS,
            n if n > MAX_STEPS / 4 => n.max(MAX_STEPS / 8 * 3),
            n => n,
        };
    }

    /// Notes the next step, if there is one before the tick's end, as that of `voice`. At an edge on
    /// the way the voice's last step, whose length is `trail`, cannot be continued.
    #[cfg_attr(optimised, inline(always))]
    fn leg<const L: usize>(&mut self, voice: usize, legs: &mut Legs<L>, trail: &mut f64) {
        while self.i >= self.n {
            let Some(edge) = self.next else { return };
            self.wave[0] += edge.jump - edge.bend * edge.t;
            self.wave[1] += edge.bend;
            *trail = f64::NAN;
            self.begin = self.end;
            self.next = self.edges.next();
            self.cut();
        }
        let length = (self.end - self.begin) / f64::from(self.n);
        legs.going |= 1 << voice;
        legs.last_resort |= u32::from(halve(self.i, self.n).1 == self.n) << voice;
        legs.at[voice] = f64::from(self.i) * length + self.begin;
        legs.length[voice] = length;
        #[allow(clippy::float_cmp)] // exactly these if the tick has no edges
        if self.begin == 0.0 && self.end == 1.0 && self.n <= TABLED {
            legs.part[voice] = Some((self.n * (self.n - 1) / 2 + self.i) as usize);
        }
        legs.wave[voice] = self.wave;
    }

    /// Goes on after a step, or, if it did not converge, back to try it in two halves.
    #[cfg_attr(optimised, inline(always))]
    fn go_on(&mut self, converged: bool) {
        if converged {
            self.i += 1;
        } else {
            (self.i, self.n) = halve(self.i, self.n);
        }
    }
}

/// The solver for `L` voices at once: their capacitors and the equations that move them.
#[derive(Debug, Clone)]
pub(crate) struct Solver<const L: usize> {
    circuits: [Circuit; L],
    wirings: [Wiring; L],
    parts: Parts<L>,
    /// Capacitor voltages.
    v: [[f64; L]; 4],
    trail: Trail<L>,
    /// The solver's matrix from the last step, which often still serves.
    frozen: Frozen<L>,
    /// The resonance amplifier's input at the last step's nodes, where the direct-loop equation
    /// starts.
    loop_in: [[f64; L]; 4],
    hold: Hold<L>,
    /// Steps are cut so that no pole turns further than this (radians) in one.
    max_angle: f64,
    /// The error that a step may have, as a part of the circuit's smallest level.
    max_error: f64,
    /// How fast the saturators moved in the last step that are heard as they are.
    speed: [f64; L],
    /// The fifth power of the number of steps that the last tick needed to be accurate enough.
    strain: [f64; L],
    effort: [Effort; L],
}

impl<const L: usize> Solver<L> {
    pub fn new(circuits: [Circuit; L], poles: [[Pole; 4]; L]) -> Self {
        let wirings = poles.map(Wiring::new);
        Self {
            parts: Parts::new(&circuits, &wirings),
            circuits,
            wirings,
            v: [[0.0; L]; 4],
            trail: Trail { start: [[0.0; L]; 4], nodes: [[[0.0; L]; 4]; 4], length: [f64::NAN; L] },
            frozen: Frozen::default(),
            loop_in: [[0.0; L]; 4],
            hold: Hold::default(),
            max_angle: Filter::MAX_ANGLE,
            max_error: Filter::MAX_ERROR,
            speed: [0.0; L],
            strain: [0.0; L],
            effort: [Effort::default(); L],
        }
    }

    pub fn reset(&mut self, voice: usize) {
        self.trail.length[voice] = f64::NAN;
        self.strain[voice] = 0.0;
        for p in 0..4 {
            self.v[p][voice] = 0.0;
            (self.hold.square[p][voice], self.hold.work[p][voice]) = (0.0, 0.0);
            (self.hold.from[p][voice], self.hold.to[p][voice]) = (1.0, 1.0);
        }
    }

    #[inline]
    pub fn set_poles(&mut self, voice: usize, poles: [Pole; 4]) {
        if self.wirings[voice].poles != poles {
            self.wirings[voice] = Wiring::new(poles);
            self.parts = Parts::new(&self.circuits, &self.wirings);
            for p in 0..4 {
                self.v[p][voice] *= self.parts.connected[p][voice];
            }
            self.trail.length[voice] = f64::NAN;
            self.frozen = Frozen::default();
        }
    }

    pub fn set_circuit(&mut self, voice: usize, circuit: Circuit) {
        if self.circuits[voice] != circuit {
            self.circuits[voice] = circuit;
            self.parts = Parts::new(&self.circuits, &self.wirings);
            if circuit.pitch_hold <= 0.0 {
                for p in 0..4 {
                    (self.hold.from[p][voice], self.hold.to[p][voice]) = (1.0, 1.0);
                }
            }
        }
    }

    /// Takes over one of `other`'s voices as it is, in the middle of its sound.
    pub fn take<const M: usize>(&mut self, voice: usize, other: &Solver<M>, from: usize) {
        self.set_circuit(voice, other.circuits[from]);
        self.set_poles(voice, other.wirings[from].poles);
        for p in 0..4 {
            self.v[p][voice] = other.v[p][from];
            self.trail.start[p][voice] = other.trail.start[p][from];
            self.hold.square[p][voice] = other.hold.square[p][from];
            self.hold.work[p][voice] = other.hold.work[p][from];
            self.hold.from[p][voice] = other.hold.from[p][from];
            self.hold.to[p][voice] = other.hold.to[p][from];
            for node in 0..4 {
                self.trail.nodes[p][node][voice] = other.trail.nodes[p][node][from];
            }
        }
        for node in 0..4 {
            self.loop_in[node][voice] = other.loop_in[node][from];
        }
        self.trail.length[voice] = other.trail.length[from];
        self.speed[voice] = other.speed[from];
        self.strain[voice] = other.strain[from];
        self.effort[voice] = other.effort[from];
        // only a guess for the next step, and one of another state
        self.frozen = Frozen::default();
    }

    pub fn set_max_angle(&mut self, radians: f64) {
        self.max_angle = radians.clamp(0.05, 1.0);
    }

    pub fn set_max_error(&mut self, part: f64) {
        // less than that would be about rounding
        self.max_error = part.max(1e-10);
        self.strain = [0.0; L];
    }

    pub fn circuit(&self, voice: usize) -> &Circuit {
        &self.circuits[voice]
    }

    pub fn poles(&self, voice: usize) -> [Pole; 4] {
        self.wirings[voice].poles
    }

    pub fn effort(&self, voice: usize) -> Effort {
        self.effort[voice]
    }

    pub fn capacitors(&self, voice: usize) -> [f64; 4] {
        [0, 1, 2, 3].map(|p| self.v[p][voice])
    }

    /// How many of the largest steps the poles need for a tick, for each voice.
    ///
    /// That depends on the fastest that anything in the filter moves, which is usually the fastest
    /// pole. The natural frequencies of a loop of equal poles solve `(s + 1)ⁿ = k sʰ` for `n` connected
    /// poles, `h` of them high-pass, in units of the cutoff. With a single low-pass one of them is a
    /// runaway no faster than `s = k − n`, which only the resonance amplifier's ceiling stops
    /// (`runaway_rate_le` in the proofs). The other mixtures stay near the cutoff.
    ///
    /// With poles spread apart the runaway can reach `k − 1` times the low-pass. If that is slow, so is
    /// the runaway. If not, following it as closely as a pole would cost more than it gains, and
    /// `k − n + 1` times the fastest pole is a compromise (`MATH_SPEC.md`, section 5).
    #[cfg_attr(optimised, inline(always))]
    fn paces<F: Field<L>>(&self, moves: Moves<'_, L>) -> [f64; L] {
        let Moves { from, to, begin, length } = moves;
        let zero = F::Each::splat(0.0);
        let (begin, end) = (F::Each::splat(begin), F::Each::splat(begin + length));
        let (mut fastest, mut low) = (zero, zero);
        for p in 0..4 {
            let pole =
                highest(&from.pole[p], &to.pole[p], begin, end) * F::Each::load(&self.parts.connected[p]);
            fastest = fastest.max(pole);
            low = low + pole * F::Each::load(&self.parts.lone_low[p]);
        }
        let k = highest(&from.resonance, &to.resonance, begin, end);
        let runaway =
            ((k - F::Each::load(&self.parts.lone_high)) * fastest).min((k - F::Each::splat(1.0)) * low);
        let mut pace = fastest.max(runaway) * F::Each::splat(1.0 / self.max_angle);
        if (from.heard | to.heard) & self.parts.shallow != 0 {
            // With so little behind them, the poles are heard at their full speed, and more if they
            // add up. If a saturator is heard as well, it will be about as fast as it was.
            let bare = share::<F, L>(&self.parts.shallow_points, from, to);
            let speed = F::Each::load(&self.speed) * F::Each::splat(1.0 / self.most_moved());
            pace = F::Each::pick(F::Each::splat(0.0).below(bare), (pace + pace).max(speed), pace);
        }
        pace.store()
    }

    /// The most that a saturator may move in a step if it is heard as it is.
    #[cfg_attr(optimised, inline(always))]
    fn most_moved(&self) -> f64 {
        2.0 * self.max_angle
    }

    /// The same for a unit of the input's slope.
    ///
    /// The input goes through its own stage and into the first cell. If the loop has no low-pass, or its
    /// amplifier compensates for the input, it gets there too, and parts of it may be heard directly.
    /// Each of these saturates at a level of its own, and the steps have to be small enough for the
    /// lowest.
    #[cfg_attr(optimised, inline(always))]
    fn hurry<F: Field<L>>(&self, moves: Moves<'_, L>) -> [f64; L] {
        let Moves { from, to, .. } = moves;
        let gain = F::Each::load(&from.gain).max(F::Each::load(&to.gain));
        let mut inside = F::Each::load(&self.parts.per_headroom).max(F::Each::load(&self.parts.per_loop));
        if (from.heard | to.heard) & ((1 << self.parts.exposed) - 1) != 0 {
            let heard = share::<F, L>(&self.parts.reaches, from, to);
            inside = inside.max(heard * F::Each::load(&self.parts.per_output));
        }
        let fastest = F::Each::load(&self.parts.per_input).max(inside * gain);
        (fastest * F::Each::splat(1.0 / (1.6 * self.max_angle))).store()
    }

    /// Runs the circuits of all voices that are `awake` (a bit for each) for one tick and adds their
    /// outputs' moments to `out`.
    #[cfg_attr(optimised, inline(always))]
    pub fn tick<F: Field<L>>(
        &mut self,
        awake: u32,
        x: [&Excitation; L],
        moves: Moves<'_, L>,
        stages: Option<&dyn Stages<L>>,
        out: &mut Spectrum<L>,
    ) {
        let mut paces = self.paces::<F>(moves);
        if self.parts.held {
            // a cell whose bias is raised is that much faster
            for l in 0..L {
                let bias = |p: usize| self.hold.from[p][l].max(self.hold.to[p][l]);
                paces[l] *= bias(0).max(bias(1)).max(bias(2).max(bias(3)));
            }
        }
        for l in 0..L {
            // If the last tick needed more steps than that to be accurate, so will this one. A little
            // more than it needed costs less than a step in vain.
            const ROOM: f64 = 1.05;
            let pace = paces[l] * (1.0 / ROOM);
            if self.strain[l] > pace * pace * pace * pace * pace {
                paces[l] = fifth_root(self.strain[l]) * ROOM;
            }
        }
        // what the input reaches directly may move by a little more in a step than a pole may turn
        let hurry = self.hurry::<F>(moves);
        let mut walks: [Walk<'_>; L] = std::array::from_fn(|l| Walk::new(x[l], paces[l], hurry[l]));
        loop {
            let mut legs = Legs {
                going: 0,
                last_resort: 0,
                at: [0.0; L],
                length: [0.0; L],
                part: [None; L],
                wave: [[0.0; 4]; L],
            };
            for l in 0..L {
                if awake >> l & 1 != 0 {
                    // the trajectory has a corner at an edge, so it does not go on from there
                    walks[l].leg(l, &mut legs, &mut self.trail.length[l]);
                }
            }
            if legs.going == 0 {
                break;
            }
            let kept = if F::Voice::SPECIAL && self.parts.kinds == [Kind::Low; 4] {
                self.step::<F, true>(&legs, moves, stages, out)
            } else {
                self.step::<F, false>(&legs, moves, stages, out)
            };
            for l in 0..L {
                if legs.going >> l & 1 != 0 {
                    walks[l].go_on(kept >> l & 1 != 0);
                }
            }
        }
        if self.parts.held {
            for l in 0..L {
                if awake >> l & 1 != 0 {
                    self.hold.advance(l, self.parts.pitch_hold[l], self.parts.headroom[l]);
                }
            }
        }
    }

    /// One Gauss step for each voice that has one to do. Returns those that are done with it, a bit
    /// for each; for the others nothing has changed.
    #[cfg_attr(optimised, inline(always))]
    fn step<F: Field<L>, const PLAIN: bool>(
        &mut self,
        legs: &Legs<L>,
        moves: Moves<'_, L>,
        stages: Option<&dyn Stages<L>>,
        out: &mut Spectrum<L>,
    ) -> u32 {
        let (at, length) = (F::Each::load(&legs.at), F::Each::load(&legs.length));
        let time = F::nodes(&C).mul_add(F::each(length), F::each(at));
        let mut start = [F::Each::splat(0.0); 4];
        for p in 0..4 {
            start[p] = F::Each::load(&self.v[p]);
        }
        let wave = F::four_each(&legs.wave);
        let cells = Cells::<F, L, PLAIN>::new(&self.parts, &self.hold, moves, time, length, wave, start);

        // First guess: the last step's trajectory, continued.
        let same_length = (F::Each::load(&self.trail.length) - length).abs().below(F::Each::splat(1e-9));
        let mut v = [F::splat(0.0); 4];
        if F::Each::bits(same_length) != 0 {
            for p in 0..4 {
                v[p] = F::pick(same_length, self.trail.next(p), F::each(start[p]));
            }
        } else {
            v = start.map(F::each);
        }
        let mut now = Angles::new(F::load(&self.loop_in));
        let (converged, passes) = cells.solve(&mut self.frozen, legs.going, &mut v, &mut now);

        let (mut y, way) = cells.output(moves, &v, &mut now);

        // What is heard as it comes has to be followed closely, and every step has to be accurate. One
        // that cannot be any shorter has to do as it is.
        let followed = F::Each::bits(way.below(F::Each::splat(self.most_moved())));
        let mut good = legs.going & converged & followed;
        if good != 0 && self.max_error < f64::INFINITY {
            let mut voltages = Voltages { start: [[0.0; L]; 4], nodes: [[[0.0; L]; 4]; 4] };
            for p in 0..4 {
                (voltages.start[p], voltages.nodes[p]) = (start[p].store(), v[p].store());
            }
            let (accurate, bound) = F::judge(Judge { solver: self, legs, moves, voltages: &voltages });
            let bound = F::Each::load(&bound);
            good &= accurate;
            // The bound grows with the fifth power of a step's length. Over that, it says how short the
            // steps have to be while nothing changes much.
            let square = length * length;
            let limit = F::Each::load(&self.parts.smallest) * F::Each::splat(self.max_error);
            let strain = bound / (limit * square * square * length);
            let old = F::Each::load(&self.strain);
            self.strain = F::Each::pick(F::Each::mask(good), strain, old).store();
        }
        let kept = legs.going & (good | legs.last_resort);
        let mut ends = [F::Each::splat(0.0); 4];
        for p in 0..4 {
            ends[p] = start[p] + v[p].dot(&END);
        }
        for l in 0..L {
            self.effort[l].passes += u64::from(legs.going >> l & 1) * u64::from(passes);
            self.effort[l].steps += u64::from(kept >> l & 1);
            self.effort[l].unproven += u64::from((kept & !good) >> l & 1);
        }
        if kept & !converged != 0 {
            for l in 0..L {
                if (kept & !converged) >> l & 1 != 0 {
                    self.effort[l].guarded += 1;
                    self.guard::<F>(l, legs.length[l], moves, &start, &mut ends, &mut v);
                }
            }
            (y, _) = cells.output(moves, &v, &mut now);
        }
        if kept != legs.going {
            for l in 0..L {
                if (legs.going & !kept) >> l & 1 != 0 {
                    self.effort[l].halved += 1;
                    self.trail.length[l] = f64::NAN;
                }
            }
        }
        self.trail.keep(&mut self.v, kept, start, ends, &v, length);
        let keep = F::Each::mask(kept);
        self.speed = F::Each::pick(keep, way / length, F::Each::load(&self.speed)).store();
        if self.parts.any_direct {
            self.loop_in = F::pick(keep, now.loop_in, F::load(&self.loop_in)).store();
        }
        if self.parts.held {
            for p in 0..4 {
                let turn = cells.flow_scale[p].dot(&B) * cells.per_headroom;
                let current = (now.t[p] - each(&self.parts.tanh_offset[p])) * each(&self.parts.headroom);
                let (square, work) = (now.e[p] * now.e[p], now.e[p] * current);
                self.hold.observe(p, keep, turn, square.dot(&B), work.dot(&B));
            }
        }
        let mut y = y.apart().map(Simd::to_array);
        if let Some(stages) = stages {
            let mut time = [C; L];
            for l in 0..L {
                let from = <F::Voice as Simd>::splat(legs.at[l].mul_add(moves.length, moves.begin));
                let across = <F::Voice as Simd>::splat(legs.length[l] * moves.length);
                time[l] = Simd::mul_add(F::Voice::new(C), across, from).to_array();
            }
            stages.shape(kept, &time, &mut y);
        }
        for l in 0..L {
            if kept >> l & 1 != 0 {
                out.add(l, legs.at[l], legs.length[l], legs.part[l], F::Voice::new(y[l]));
            }
        }
        kept
    }

    /// Holds one voice's voltages to the bound every exact solution obeys (`cell_step_bounded` in
    /// `proofs/ExcoProofs.lean`): after a step, `|v|` is at most the larger of `|v₀|` and
    /// `|input| + c₄ · angle · current`. An exact solution is therefore never altered.
    #[cold]
    #[inline(never)]
    fn guard<F: Field<L>>(
        &self,
        voice: usize,
        length: f64,
        moves: Moves<'_, L>,
        start: &[F::Each; 4],
        ends: &mut [F::Each; 4],
        v: &mut [F; 4],
    ) {
        let (parts, hold, l) = (&self.parts, &self.hold, voice);
        let largest = |from: &[f64; L], to: &[f64; L]| from[l].abs().max(to[l].abs());
        let Moves { from, to, .. } = moves;
        let mut input = largest(&from.gain, &to.gain) * parts.input_ceiling[l]
            + largest(&from.resonance, &to.resonance) * parts.feedback_ceiling[l];
        for p in 0..4 {
            let angle = length * largest(&from.pole[p], &to.pole[p]) * hold.from[p][l].max(hold.to[p][l]);
            let reach = C[3] * angle * parts.headroom[l] * (1.0 + parts.tanh_offset[p][l].abs());
            let (mut end, mut nodes) = (ends[p].store(), v[p].store());
            let bound = (input + reach).max(start[p].store()[l].abs());
            // `clamp` would keep a NaN
            end[l] = if end[l].abs() <= bound { end[l] } else { bound.copysign(end[l]) };
            for node in &mut nodes {
                node[l] = end[l];
            }
            (ends[p], v[p]) = (F::Each::load(&end), F::load(&nodes));
            let inside = bound + reach;
            input = if self.wirings[l].poles[p] == Pole::Low { inside } else { input + inside };
        }
    }
}

/// What a step has made of each capacitor's voltage, voice by voice.
pub(crate) struct Voltages<const L: usize> {
    start: [[f64; L]; 4],
    nodes: [[[f64; L]; 4]; 4],
}

/// The check of a step ([`Step::accurate`]), as a job of its own: it is long, and like this there is
/// only one of it for each kind of vector.
pub(crate) struct Judge<'a, const L: usize> {
    solver: &'a Solver<L>,
    legs: &'a Legs<L>,
    moves: Moves<'a, L>,
    voltages: &'a Voltages<L>,
}

impl Job for Judge<'_, 1> {
    type Output = (u32, [f64; 1]);
    #[cfg_attr(optimised, inline(always))]
    fn run<S: Simd>(self) -> Self::Output {
        self.answer::<S>()
    }
}

impl Job for Judge<'_, 4> {
    type Output = (u32, [f64; 4]);
    #[cfg_attr(optimised, inline(always))]
    fn run<S: Simd>(self) -> Self::Output {
        self.answer::<Abreast<S>>()
    }
}

impl<const L: usize> Judge<'_, L> {
    /// The voices, a bit for each, whose step is certainly accurate, and the bounds of their errors
    /// ([`Step::accurate`]).
    #[cfg_attr(optimised, inline(always))]
    fn answer<F: Field<L>>(self) -> (u32, [f64; L]) {
        let Self { solver, legs, moves, voltages } = self;
        let (parts, Moves { from, to, .. }) = (&solver.parts, moves);
        let length = F::Each::load(&legs.length);
        let half = length * F::Each::splat(0.5);
        let middle = F::Each::load(&legs.at) + half;
        // the same in blocks
        let across = F::Each::splat(moves.length);
        let (now, change) = (F::Each::splat(moves.begin) + middle * across, half * across);
        let [a, b, c, d] = F::four_each(&legs.wave);
        let per_input = F::Each::load(&parts.per_input);
        let (two, three) = (F::Each::splat(2.0), F::Each::splat(3.0) * middle * d);
        let wave = [
            F::once((a + middle * (b + middle * (c + middle * d))) * per_input),
            F::once(half * (b + middle * (two * c + three)) * per_input),
            F::once(half * half * (c + three) * per_input),
            F::once(half * half * half * d * per_input),
        ];
        let (gain, gain_to) = (F::Each::load(&from.gain), F::Each::load(&to.gain));
        let (loop_, loop_to) = (parts.loop_gain::<F>(from), parts.loop_gain::<F>(to));
        let (pole, pole_to) = (F::load(&from.pole), F::load(&to.pole));
        let turned = F::load(&parts.connected) * F::each(length);
        let mut hold = None;
        if parts.held {
            let (hold_from, hold_to) = (F::load(&solver.hold.from), F::load(&solver.hold.to));
            hold = Some(line(hold_from, hold_to, F::each(middle), F::each(half), F::splat(1.0)));
        }
        let mut poles = [F::splat(0.0); 4];
        for p in 0..4 {
            poles[p] = F::load(&voltages.nodes[p]);
        }
        let step = Step::<F, L> {
            kinds: parts.kinds,
            ways: &parts.ways,
            direct: if parts.any_direct { Some(F::Each::mask(parts.direct)) } else { None },
            start: F::load(&voltages.start),
            nodes: F::by_instant(poles),
            wave,
            gain: line_once::<F, L>(gain, gain_to, now, change, F::Each::load(&parts.input_ceiling)),
            loop_: line_once::<F, L>(loop_, loop_to, now, change, F::Each::load(&parts.sign)),
            feedback: F::once(F::Each::load(&parts.feedback_ceiling)),
            per_feedback: F::once(F::Each::load(&parts.per_feedback)),
            compensation: if parts.compensated {
                Some(F::once(F::Each::load(&parts.compensation)))
            } else {
                None
            },
            turn: line(pole, pole_to, F::each(now), F::each(change), turned),
            hold,
            headroom: each(&parts.headroom),
            per_headroom: each(&parts.per_headroom),
            offset: F::load(&parts.offset),
            rest: F::load(&parts.tanh_offset),
        };
        let limit = F::Each::load(&parts.smallest) * F::Each::splat(solver.max_error);
        let (accurate, bound) = step.accurate(limit);
        (accurate, bound.store())
    }
}

impl<const L: usize> Trail<L> {
    /// Notes where the voices that are `kept`, a bit for each, have got to.
    #[cfg_attr(optimised, inline(always))]
    fn keep<F: Field<L>>(
        &mut self,
        voltages: &mut [[f64; L]; 4],
        kept: u32,
        mut start: [F::Each; 4],
        mut ends: [F::Each; 4],
        v: &[F; 4],
        mut length: F::Each,
    ) {
        // A dying voltage is let go long before it gets so small that arithmetic slows down.
        const NOTHING: f64 = 1e-60;
        let mut nodes = *v;
        for p in 0..4 {
            let faint = ends[p].abs().below(F::Each::splat(NOTHING));
            if F::Each::bits(faint) != 0 {
                let gone = F::Each::both(faint, v[p].power().below(F::Each::splat(NOTHING * NOTHING)));
                let zero = F::Each::splat(0.0);
                ends[p] = F::Each::pick(gone, zero, ends[p]);
                start[p] = F::Each::pick(gone, zero, start[p]);
                nodes[p] = F::pick(gone, F::splat(0.0), nodes[p]);
            }
        }
        if kept != all::<L>() {
            let mask = F::Each::mask(kept);
            for p in 0..4 {
                ends[p] = F::Each::pick(mask, ends[p], F::Each::load(&voltages[p]));
                start[p] = F::Each::pick(mask, start[p], F::Each::load(&self.start[p]));
                nodes[p] = F::pick(mask, nodes[p], F::load(&self.nodes[p]));
            }
            length = F::Each::pick(mask, length, F::Each::load(&self.length));
        }
        for p in 0..4 {
            voltages[p] = ends[p].store();
            self.start[p] = start[p].store();
            self.nodes[p] = nodes[p].store();
        }
        self.length = length.store();
    }

    /// Pole `p`'s trajectory at the nodes of the next step: the quartic through this one's start
    /// and nodes, continued.
    #[cfg_attr(optimised, inline(always))]
    fn next<F: Field<L>>(&self, p: usize) -> F {
        let [head, rest @ ..] = &CONTINUE;
        F::nodes(head).mul_add(each(&self.start[p]), F::load(&self.nodes[p]).columns(rest))
    }
}

/// A bit for every voice.
#[cfg_attr(optimised, inline(always))]
pub(crate) const fn all<const L: usize>() -> u32 {
    (1 << L) - 1
}

/// The equations of one step.
///
/// `PLAIN` is for four low-pass poles in every voice, by far the most common filter: knowing them in
/// advance saves looking up each pole's switch all the time.
struct Cells<'a, F: Field<L>, const L: usize, const PLAIN: bool> {
    parts: &'a Parts<L>,
    direct: Option<Mask<F, L>>,
    /// The nodes' times, in blocks.
    time: F,
    start: [F::Each; 4],
    /// What the loop gets from the input stage.
    input: F,
    /// The loop's gain on `tanh(y / ceiling)`, per volt and as it is.
    loop_gain: F,
    loop_swing: F,
    /// Each cell's charge per unit of `tanh`.
    flow_scale: [F; 4],
    per_headroom: F::Each,
    per_feedback: F::Each,
}

/// The saturators' states.
struct Angles<F> {
    /// The cells' input voltages, and the `tanh` of their angles `e / headroom + offset`.
    e: [F; 4],
    t: [F; 4],
    /// The resonance amplifier's input, if the loop is direct, and the `tanh` of its angle.
    loop_in: F,
    loop_t: F,
}

impl<F: Copy> Angles<F> {
    #[cfg_attr(optimised, inline(always))]
    fn new<const L: usize>(loop_in: F) -> Self
    where
        F: Field<L>,
    {
        let zero = F::splat(0.0);
        Self { e: [zero; 4], t: [zero; 4], loop_in, loop_t: zero }
    }
}

impl<'a, F: Field<L>, const L: usize, const PLAIN: bool> Cells<'a, F, L, PLAIN> {
    #[cfg_attr(optimised, inline(always))]
    fn new(
        parts: &'a Parts<L>,
        hold: &Hold<L>,
        moves: Moves<'_, L>,
        time: F,
        length: F::Each,
        wave: [F::Each; 4],
        start: [F::Each; 4],
    ) -> Self {
        let one = F::Each::splat(1.0);
        let Moves { from, to, .. } = moves;
        let block = time.mul_add(F::splat(moves.length), F::splat(moves.begin));
        let raw = F::each(wave[3])
            .mul_add(time, F::each(wave[2]))
            .mul_add(time, F::each(wave[1]))
            .mul_add(time, F::each(wave[0]));
        let input = (raw * each(&parts.per_input)).tanh()
            * ramp(block, &from.gain, &to.gain, F::Each::load(&parts.input_ceiling));
        let sign = F::Each::load(&parts.sign);
        let loop_gain = straight(block, parts.loop_gain::<F>(from), parts.loop_gain::<F>(to), sign);
        let mut flow_scale = [F::splat(0.0); 4];
        for p in 0..4 {
            let scale = length * F::Each::load(&parts.connected[p]) * F::Each::load(&parts.headroom);
            flow_scale[p] = ramp(block, &from.pole[p], &to.pole[p], scale);
            if parts.held {
                flow_scale[p] = flow_scale[p] * ramp(time, &hold.from[p], &hold.to[p], one);
            }
        }
        Self {
            parts,
            direct: if !PLAIN && parts.any_direct { Some(F::Each::mask(parts.direct)) } else { None },
            time: block,
            start,
            input,
            loop_gain,
            loop_swing: loop_gain * each(&parts.feedback_ceiling),
            flow_scale,
            per_headroom: F::Each::load(&parts.per_headroom),
            per_feedback: F::Each::load(&parts.per_feedback),
        }
    }

    #[cfg_attr(optimised, inline(always))]
    fn kinds(&self) -> [Kind; 4] {
        if PLAIN { [Kind::Low; 4] } else { self.parts.kinds }
    }

    /// Improves `v` until every voice that is `going` has converged, or no more is allowed. Returns
    /// which have, a bit for each, and the number of passes. `now` is left as of the start of the
    /// last pass.
    #[cfg_attr(optimised, inline(always))]
    fn solve(&self, frozen: &mut Frozen<L>, going: u32, v: &mut [F; 4], now: &mut Angles<F>) -> (u32, u32) {
        let kinds = self.kinds();
        let tolerance = F::Each::load(&self.parts.tolerance);
        let mut slopes = frozen.slopes::<F>();
        let mut update = [F::splat(0.0); 4];
        let mut going_on = going;
        let mut little = false;
        let mut last = F::Each::splat(0.0);
        let mut passes = 0;
        loop {
            let miss = if little { self.remainder(&slopes, &update, now) } else { self.evaluate(v, now) };
            if passes == 0 {
                let current = Slopes::read(
                    &self.flow_scale,
                    self.per_headroom,
                    &now.t,
                    self.loop_gain,
                    now.loop_t,
                    self.direct,
                );
                if going & !F::Each::bits(current.near(&slopes)) != 0 {
                    frozen.renew::<F>(kinds, self.direct, current);
                    slopes = frozen.slopes::<F>();
                }
            }
            update = frozen.solve::<F>(kinds, &miss);
            let mut moved = F::Each::splat(0.0);
            for p in 0..4 {
                v[p] = v[p] + update[p];
                moved = moved + update[p].power();
            }
            passes += 1;
            // Each pass shrinks the error by about the same factor, seen from the second pass on.
            // Before that it is taken to be 1/40, more than was ever measured. All of it squared.
            // A NaN counts as not converged.
            let calm = if passes == 1 {
                (moved * F::Each::splat(1.0 / 1600.0)).below(tolerance)
            } else {
                F::Each::both((moved * moved).below(tolerance * last), moved.below(last))
            };
            going_on &= !F::Each::bits(calm);
            if going_on == 0 || passes == Self::MAX_PASSES {
                return (going & !going_on, passes);
            }
            last = moved;
            // No angle moves by more than this many times the largest voltage.
            let steep = (slopes.loop_.abs() + F::Each::splat(5.0)) * self.per_headroom.max(self.per_feedback);
            let turned = moved * steep * steep;
            little =
                self.direct.is_none() && going_on & !F::Each::bits(turned.below(F::Each::splat(9e-6))) == 0;
        }
    }

    /// Passes after which a step is halved. Typical steps take one to three.
    const MAX_PASSES: u32 = 12;

    /// How far each voltage is from its own equation `V = v₀ + A · flow`.
    #[cfg_attr(optimised, inline(always))]
    fn evaluate(&self, v: &[F; 4], now: &mut Angles<F>) -> Miss<F::Pair> {
        let parts = self.parts;
        // The loop: the last pole's output through the resonance amplifier.
        let mut y = self.fed_back(v);
        if let Some(direct) = self.direct {
            now.loop_in = self.close_direct_loop(direct, y, now.loop_in);
            y = F::pick(direct, now.loop_in, y);
        }
        now.loop_t = (y * F::each(self.per_feedback)).tanh();
        let mut signal = self.loop_swing.mul_add(now.loop_t, self.input);
        for p in 0..4 {
            now.e[p] = signal - v[p];
            signal = self.kinds()[p].output(signal, v[p]);
        }
        let mut miss = [Complex::splat(0.0); 4];
        for p in 0..4 {
            now.t[p] = now.e[p].mul_add(F::each(self.per_headroom), each(&parts.offset[p])).tanh();
            let error = self.flow(p, now.t[p]).columns(&A) + (F::each(self.start[p]) - v[p]);
            miss[p] = error.into_eigen();
        }
        Miss::Voltage(miss)
    }

    /// The same after a small `update` of the voltages, from the change alone: the last pass has
    /// solved its linear equations exactly, so all that is left is what the saturators did beyond
    /// their slopes. It takes half the work, and loses no digits to large numbers that cancel.
    #[cfg_attr(optimised, inline(always))]
    fn remainder(&self, slopes: &Slopes<F::Each>, update: &[F; 4], now: &mut Angles<F>) -> Miss<F::Pair> {
        let kinds = self.kinds();
        let y = around_loop(kinds, update);
        let bent = now.loop_t.tanh_change(y * F::each(self.per_feedback));
        now.loop_t = now.loop_t + bent;
        // the change of each cell's input, and what the linear equations took it for
        let mut signal = self.loop_swing * bent;
        let mut linear = y * F::each(slopes.loop_);
        let mut miss = [Complex::splat(0.0); 4];
        for p in 0..4 {
            let e = signal - update[p];
            let bent = now.t[p].tanh_change(e * F::each(self.per_headroom));
            now.t[p] = now.t[p] + bent;
            now.e[p] = now.e[p] + e;
            let excess = self.flow_scale[p] * bent - (linear - update[p]) * F::each(slopes.cell[p]);
            miss[p] = excess.into_eigen();
            linear = kinds[p].output(linear, update[p]);
            signal = kinds[p].output(signal, update[p]);
        }
        Miss::Current(miss)
    }

    /// A cell's charge at each node, from the `tanh` of its angle.
    #[cfg_attr(optimised, inline(always))]
    fn flow(&self, p: usize, t: F) -> F {
        self.flow_scale[p] * (t - each(&self.parts.tanh_offset[p]))
    }

    /// What the resonance amplifier gets from the voltages: the last pole's output for a loop
    /// input of 0, less its share of the input.
    #[cfg_attr(optimised, inline(always))]
    fn fed_back(&self, v: &[F; 4]) -> F {
        let y = around_loop(self.kinds(), v);
        if self.parts.compensated { y - self.input * each(&self.parts.compensation) } else { y }
    }

    /// Four high-pass poles pass the input straight round the loop. Solves
    /// `y = target + k · ceiling · tanh(y / ceiling)` for `y`, with `k ≤ 0`, starting from `guess`.
    ///
    /// For `y ≥ 0` the equation's left side minus its right is increasing and concave, so Newton's
    /// method gets below the root in one step from anywhere and then climbs to it without
    /// overshooting (`loop_newton_climbs` in `proofs/ExcoProofs.lean`).
    #[cfg_attr(optimised, inline(always))]
    fn close_direct_loop(&self, direct: Mask<F, L>, fed_back: F, guess: F) -> F {
        let (zero, one) = (F::splat(0.0), F::splat(1.0));
        let target = F::pick(direct, self.input + fed_back, zero);
        let size = target.abs();
        let k = F::pick(direct, zero - self.loop_gain, zero).max(zero);
        let swing = k * each(&self.parts.feedback_ceiling);
        // the root lies above both the unsaturated and the saturated solution
        let least = (size / (one + k)).max(size - swing);
        let mut y = guess.abs().max(least);
        for _ in 0..12 {
            let t = (y * F::each(self.per_feedback)).tanh();
            let next = (y + (size - y - swing * t) / k.mul_add(one - t * t, one)).max(least);
            let step = (next - y) * F::each(self.per_feedback);
            y = next;
            // convergence is quadratic: the next step would be a millionth of a millionth
            if step.peak() < 3e-6 {
                break;
            }
        }
        y.signed_like(target)
    }

    /// The output at the nodes: the points of the ladder, mixed.
    ///
    /// Also tells how far the saturators moved that are heard as they are, with no pole behind them to
    /// smooth what they do: the length of the way of their angles, the longer one of two.
    #[cfg_attr(optimised, inline(always))]
    fn output(&self, moves: Moves<'_, L>, v: &[F; 4], now: &mut Angles<F>) -> (F, F::Each) {
        let Moves { from, to, .. } = moves;
        let (parts, one, heard) = (self.parts, F::Each::splat(1.0), from.heard | to.heard);
        let mut y = F::splat(0.0);
        let mut point = y;
        let mut way = F::Each::splat(0.0);
        // The loop's input is worked out only if some of it is heard directly.
        if heard & ((1 << parts.exposed) - 1) != 0 {
            let mut back = self.fed_back(v);
            if let Some(direct) = self.direct {
                now.loop_in = self.close_direct_loop(direct, back, now.loop_in);
                back = F::pick(direct, now.loop_in, back);
            }
            let angle = back * F::each(self.per_feedback);
            let heard = share::<F, L>(&parts.reaches, from, to);
            way = F::Each::pick(F::Each::splat(0.0).below(heard), angle.way(), way);
            point = self.loop_swing.mul_add(angle.tanh(), self.input);
            y = point * ramp(self.time, &from.mix[0], &to.mix[0], one);
        }
        for p in 0..4 {
            point = self.kinds()[p].output(point, v[p]);
            if heard >> (p + 1) & 1 != 0 {
                y = point.mul_add(ramp(self.time, &from.mix[p + 1], &to.mix[p + 1], one), y);
            }
        }
        let angle = y * each(&parts.per_output);
        if heard != Settings::<L>::ONLY_THE_LAST {
            // a voice whose output is that of its last pole has nothing to add up
            let sum = share::<F, L>(&[[1.0; L], [1.0; L], [1.0; L], [1.0; L], [0.0; L]], from, to);
            way = way.max(F::Each::pick(F::Each::splat(0.0).below(sum), angle.way(), way));
        }
        (angle.tanh() * each(&parts.output_ceiling), way)
    }
}

/// The fifth root of a positive number, to within a hundredth.
fn fifth_root(x: f64) -> f64 {
    // a fifth of the exponent, and of the mantissa as if that were its logarithm
    let y = f64::from_bits(x.to_bits() / 5 + (1023 << 52) / 5 * 4);
    let square = y * y;
    // one of Newton's steps
    0.8 * y + 0.2 * x / (square * square)
}

/// A number for each voice, at all four nodes.
#[cfg_attr(optimised, inline(always))]
fn each<F: Field<L>, const L: usize>(x: &[f64; L]) -> F {
    F::each(F::Each::load(x))
}

/// The straight line with the values `from` at time 0 and `to` at time 1, times `scale`.
#[cfg_attr(optimised, inline(always))]
fn ramp<F: Field<L>, const L: usize>(time: F, from: &[f64; L], to: &[f64; L], scale: F::Each) -> F {
    straight(time, F::Each::load(from), F::Each::load(to), scale)
}

/// The same with numbers that are loaded already.
#[cfg_attr(optimised, inline(always))]
fn straight<F: Field<L>, const L: usize>(time: F, from: F::Each, to: F::Each, scale: F::Each) -> F {
    time.mul_add(F::each((to - from) * scale), F::each(from * scale))
}

/// The way from `from` to `to`, times `scale`, over a step whose middle is at `now` and whose end is
/// `change` later.
#[cfg_attr(optimised, inline(always))]
fn line<F: Field<L>, const L: usize>(from: F, to: F, now: F, change: F, scale: F) -> Line<F> {
    let rise = to - from;
    Line { mid: rise.mul_add(now, from) * scale, half: rise * change * scale }
}

/// The same for what there is once for each voice.
#[cfg_attr(optimised, inline(always))]
fn line_once<F: Field<L>, const L: usize>(
    from: F::Each,
    to: F::Each,
    now: F::Each,
    change: F::Each,
    scale: F::Each,
) -> Line<F::Voice> {
    let rise = to - from;
    Line { mid: F::once((from + rise * now) * scale), half: F::once(rise * change * scale) }
}

/// How much of the output comes from some points of the ladder at most: `points` is 1 for those,
/// otherwise 0.
#[cfg_attr(optimised, inline(always))]
fn share<F: Field<L>, const L: usize>(
    points: &[[f64; L]; 5],
    from: &Settings<L>,
    to: &Settings<L>,
) -> F::Each {
    let mut sum = F::Each::splat(0.0);
    for i in 0..5 {
        let weight = F::Each::load(&from.mix[i]).abs().max(F::Each::load(&to.mix[i]).abs());
        sum = sum + weight * F::Each::load(&points[i]);
    }
    sum
}

/// The higher end of the part between `begin` and `end` of the line from `from` to `to`.
#[cfg_attr(optimised, inline(always))]
fn highest<E: Each<L>, const L: usize>(from: &[f64; L], to: &[f64; L], begin: E, end: E) -> E {
    let (from, to) = (E::load(from), E::load(to));
    let rise = to - from;
    (from + rise * begin).max(from + rise * end)
}

/// What comes out of the last pole when the loop's input is 0.
#[cfg_attr(optimised, inline(always))]
fn around_loop<F: Field<L>, const L: usize>(kinds: [Kind; 4], v: &[F; 4]) -> F {
    let mut y = F::splat(0.0);
    for p in 0..4 {
        y = kinds[p].output(y, v[p]);
    }
    y
}

/// The filter's solver: one voice's four capacitors and the equations that move them.
///
/// It turns an [`Excitation`] into the Legendre moments of the output, a tick at a time. Most
/// synthesizers want a [`Voice`](crate::Voice), which adds the way back to samples.
#[derive(Debug, Clone)]
pub struct Filter {
    pub(crate) solver: Solver<1>,
}

impl Filter {
    /// Default for [`Self::set_max_angle`].
    pub const MAX_ANGLE: f64 = 0.25;
    /// Default for [`Self::set_max_error`]: −140 dB.
    pub const MAX_ERROR: f64 = 1e-7;

    /// A filter with empty capacitors.
    #[must_use]
    pub fn new(circuit: Circuit, poles: [Pole; 4]) -> Self {
        Self { solver: Solver::new([circuit], [poles]) }
    }

    /// Discharges the capacitors.
    pub fn reset(&mut self) {
        self.solver.reset(0);
    }

    /// Flips the pole switches. The capacitors keep their voltages, as in hardware, except for
    /// those of disconnected poles, which are emptied.
    #[inline]
    pub fn set_poles(&mut self, poles: [Pole; 4]) {
        self.solver.set_poles(0, poles);
    }

    /// Changes the fixed parts, for example as the circuit warms up.
    pub fn set_circuit(&mut self, circuit: Circuit) {
        self.solver.set_circuit(0, circuit);
    }

    /// Accuracy against cost: a step never turns a pole further than `radians`. Halving it lowers
    /// the error at high cutoffs by about 48 dB. Above the default, [`Self::set_max_error`] takes over
    /// and keeps most steps short.
    pub fn set_max_angle(&mut self, radians: f64) {
        self.solver.set_max_angle(radians);
    }

    /// How far the capacitors' voltages may be from the circuit's exact solution, at any instant of a
    /// step that starts from it, as a part of the smallest finite level in [`Circuit`].
    ///
    /// Every step has to show that it is within that, or is cut in two. `proofs/StepBound.lean` proves
    /// that what passes is right. [`f64::INFINITY`] does without the check, which saves a third to a half
    /// of the time.
    pub fn set_max_error(&mut self, part: f64) {
        self.solver.set_max_error(part);
    }

    /// The fixed parts, as given.
    #[must_use]
    pub fn circuit(&self) -> &Circuit {
        self.solver.circuit(0)
    }

    /// The pole switches.
    #[must_use]
    pub fn poles(&self) -> [Pole; 4] {
        self.solver.poles(0)
    }

    /// Work done since the filter was made.
    #[must_use]
    pub fn effort(&self) -> Effort {
        self.solver.effort(0)
    }

    /// Capacitor voltages.
    #[must_use]
    pub fn capacitors(&self) -> [f64; 4] {
        self.solver.capacitors(0)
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
        self.tick_with(x, from, to, std::array::from_ref(stage), out)
    }

    /// The same without knowing the stage, so that it is compiled here.
    fn tick_with(
        &mut self,
        x: &Excitation,
        from: &Controls,
        to: &Controls,
        stages: &dyn Stages<1>,
        out: &mut Moments,
    ) -> bool {
        run(Tick { filter: self, x, from, to, stages, out })
    }
}

/// [`Filter::tick`].
struct Tick<'a> {
    filter: &'a mut Filter,
    x: &'a Excitation,
    from: &'a Controls,
    to: &'a Controls,
    stages: &'a dyn Stages<1>,
    out: &'a mut Moments,
}

impl Job for Tick<'_> {
    type Output = bool;
    #[cfg_attr(optimised, inline(always))]
    fn run<S: Simd>(self) -> bool {
        let solver = &mut self.filter.solver;
        let (from, to) = (Settings::new::<S>(&[*self.from]), Settings::new::<S>(&[*self.to]));
        let moves = Moves { from: &from, to: &to, begin: 0.0, length: 1.0 };
        let mut spectrum = Spectrum::new();
        let stages = Some(self.stages).filter(|s| !s.are_nothing());
        solver.tick::<S>(1, [self.x], moves, stages, &mut spectrum);
        for (o, m) in self.out.iter_mut().zip(spectrum.moments[0][..spectrum.fours].as_flattened()) {
            *o += m;
        }
        spectrum.fours > 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Mix;
    use crate::simd::portable::Portable;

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
                let reach = C[3] * angle.min(f.solver.max_angle) * circuit.headroom * 1.05;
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
                    let (mut signal, v) = (input, f.capacitors());
                    for p in 0..4 {
                        assert!(v[p].abs() <= signal + reach, "{poles:?} pole {p}: {}", v[p]);
                        let inside = signal + 2.0 * reach;
                        signal = if poles[p] == Pole::Low { inside } else { signal + inside };
                    }
                }
                let effort = f.effort();
                assert_eq!(effort.guarded, 0, "{poles:?}");
                // not even this wild can keep many steps from being shown to be accurate
                assert!(effort.unproven * 50 < effort.steps, "{poles:?}: {effort:?}");
                assert!(out.iter().all(|m| m.is_finite()));
            }
        }
    }

    #[test]
    fn the_guard_repairs_a_ruined_state() {
        let f = Filter::new(Circuit::default(), [Pole::Low; 4]);
        let c = Controls { pole: [0.3; 4], resonance: 5.0, ..Controls::default() };
        let mut ends = [f64::NAN, f64::INFINITY, -1e300, 0.5];
        let mut nodes = ends.map(<Portable as Simd>::splat);
        let settings = Settings::new::<Portable>(&[c]);
        let moves = Moves { from: &settings, to: &settings, begin: 0.0, length: 1.0 };
        f.solver.guard::<Portable>(0, 1.0, moves, &[0.0, 0.1, 0.2, 0.5], &mut ends, &mut nodes);
        assert!(ends.iter().all(|v| v.abs() < 8.0), "{ends:?}");
        assert!((ends[3] - 0.5).abs() < 1e-15, "a value inside the bound is left alone");
        assert_eq!(nodes.map(Simd::to_array), ends.map(|v| [v; 4]));
    }

    /// `|v₁|² − |v₀|² = 2 Σ bᵢ Vᵢ Fᵢ`: the step stores exactly the energy its currents deliver.
    #[test]
    fn a_step_balances_the_energy() {
        let mut f = Filter::new(Circuit::default(), [Pole::Low; 4]);
        let c = Controls { pole: [0.1; 4], ..Controls::default() };
        let mut x = Excitation::default();
        x.add_line(1.0, 0.8);
        for _ in 0..50 {
            let before = f.capacitors();
            f.tick(&x, &c, &c, &(), &mut [0.0; MOMENTS]);
            let (trail, after) = (&f.solver.trail, f.capacitors());
            for p in 0..4 {
                let delivered: f64 = (0..4)
                    .map(|i| {
                        let input = if p == 0 {
                            2.4 * ((1.0 - 0.2 * C[i]) / 2.4).tanh()
                        } else {
                            trail.nodes[p - 1][i][0]
                        };
                        let v = trail.nodes[p][i][0];
                        2.0 * B[i] * v * 0.1 * 2.0 * ((input - v) / 2.0).tanh()
                    })
                    .sum();
                let stored = after[p] * after[p] - before[p] * before[p];
                assert!((stored - delivered).abs() < 2e-6, "pole {p}: {stored} vs {delivered}");
            }
        }
        assert_eq!(f.effort().steps, 50, "one step a tick");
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
                    portable.solver.trail.length = [f64::NAN];
                }
                Tick { filter: &mut portable, x: &x, from: &c, to: &c, stages: &[()], out: &mut b }
                    .run::<Portable>();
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
                let v = f.capacitors();
                assert!(v.iter().all(|v| *v == 0.0 || v.is_normal()), "{poles:?}: {v:?}");
            }
            let v = f.capacitors();
            assert!(v.iter().all(|v| v.to_bits() << 1 == 0), "{poles:?}: {v:?}");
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
            f.set_max_angle(0.8); // one step a tick
            let mut out = [0.0; MOMENTS];
            for _ in 0..1_000 {
                assert!(!f.tick(&Excitation::default(), &c, &c, &(), &mut out));
            }
            assert!(out.iter().all(|m| m.abs() < 1e-12), "{poles:?}: {out:?}");
        }
    }
}

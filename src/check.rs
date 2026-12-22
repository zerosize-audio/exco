//! The check that every step has to pass: its curves are close to the circuit's exact solution.
//!
//! A step's result is a curve for each capacitor, the quartic through its start and its four nodes. Put
//! into the circuit's equations, the curves give the currents along the whole step as power series
//! ([`crate::series`]). How far a curve's slope is from its current is then a polynomial too, and what
//! that adds up to bounds the error, once the ways are counted in which the poles pass errors on to each
//! other. Nothing here depends on how the curves were found.
//!
//! `step_is_accurate` in `proofs/StepBound.lean` proves the bound for every circuit, every setting of
//! the switches and every input. The names of its parts are those of the proof.

use crate::field::{Each, Field, Mask};
use crate::ladder::{Kind, Ways};
use crate::series::{Line, Series, TANH_ERROR, TERMS, looped, saturated};
use crate::tableau::C;

/// What the check needs to know about a step. A [`Line`] or a [`Series`] is about the time within the
/// step, from −1 to 1. An `F` has a number for each pole.
pub(crate) struct Step<'a, F: Field<L>, const L: usize> {
    pub kinds: [Kind; 4],
    pub ways: &'a [Ways; L],
    /// The voices whose input goes straight round the loop, if there are any.
    pub direct: Option<Mask<F, L>>,
    /// The voltages at the start, and at the nodes.
    pub start: F,
    pub nodes: [F; 4],
    /// The input as a cubic, in units of its stage's ceiling.
    pub wave: [F::Voice; 4],
    /// Gain of the input stage, times its ceiling.
    pub gain: Line<F::Voice>,
    /// Gain of the loop, with its sign.
    pub loop_: Line<F::Voice>,
    pub feedback: F::Voice,
    pub per_feedback: F::Voice,
    /// If any voice has some.
    pub compensation: Option<F::Voice>,
    /// How far each pole turns in the step, and what pitch hold makes of that.
    pub turn: Line<F>,
    pub hold: Option<Line<F>>,
    pub headroom: F,
    pub per_headroom: F,
    pub offset: F,
    /// The crate's `tanh` of the offset.
    pub rest: F,
}

/// The powers of the time in the step, from its start and nodes: the quartic through five values, as
/// that through their differences from the first. First the coefficient, then the node.
const CURVE: [[f64; 4]; 5] = {
    let mut curve = [[0.0; 4]; 5];
    let mut j = 0;
    while j < 4 {
        // the product of `z − zₘ` over the start and the other nodes
        let at = 2.0 * C[j] - 1.0;
        let (mut p, mut size) = ([1.0, 1.0, 0.0, 0.0, 0.0], at + 1.0);
        let mut m = 0;
        while m < 4 {
            if m != j {
                let z = 2.0 * C[m] - 1.0;
                let mut i = 5;
                while i > 0 {
                    i -= 1;
                    p[i] = if i > 0 { p[i - 1] } else { 0.0 } - z * p[i];
                }
                size *= at - z;
            }
            m += 1;
        }
        let mut i = 0;
        while i < 5 {
            curve[i][j] = p[i] / size;
            i += 1;
        }
        j += 1;
    }
    curve
};

/// Bounds of the integrals from the step's start of `M zᵏ`, where `M` is the quartic with its roots at
/// the nodes, and of `zᵏ`: `drift` in the proofs.
const UNSEEN: [f64; 3] = [0.019, 0.0135, 0.013];
const SEEN: [f64; 4] = [2.0, 0.5, 2.0 / 3.0, 0.25];

/// `a` times a control. The highest power is dropped and counted as an error.
#[cfg_attr(optimised, inline(always))]
fn ramped<F: Field<L>, const L: usize>(a: &Series<F>, line: Line<F>) -> Series<F> {
    let mut c = a.c;
    c[0] = a.c[0] * line.mid;
    for i in 1..TERMS {
        c[i] = line.half.mul_add(a.c[i - 1], a.c[i] * line.mid);
    }
    let most = line.mid.abs() + line.half.abs();
    Series { c, r: most.mul_add(a.r, (line.half * a.c[TERMS - 1]).abs()) }
}

impl<F: Field<L>, const L: usize> Step<'_, F, L> {
    /// The voices, a bit for each, whose voltages are within `tolerance` of the exact solution that
    /// starts where the step does, at every instant of the step. For the others that is not certain.
    /// Also the bound of each voice's error, which means something only for those that pass.
    #[cfg_attr(optimised, inline(always))]
    pub fn accurate(&self, tolerance: F::Each) -> (u32, F::Each) {
        let curves = self.curves();
        let (input, amplifier) = self.saturators(&curves);

        // the loop's input, and what there is of it in front of each pole
        let swing = Line { mid: self.loop_.mid * self.feedback, half: self.loop_.half * self.feedback };
        let mut into = ramped::<F::Voice, 1>(&amplifier, swing);
        into.r = into.r + input.r;
        let zero = F::splat(0.0);
        let mut angle = Series { c: [zero; TERMS], r: zero };
        for i in 0..TERMS {
            let v = if i < curves.len() { curves[i] } else { zero };
            let front = F::in_front(into.c[i] + input.c[i], v, self.kinds, self.ways);
            angle.c[i] = (front - v) * self.per_headroom;
        }
        angle.c[0] = angle.c[0] + self.offset;
        angle.r = F::in_front(into.r, zero, self.kinds, self.ways) * self.per_headroom;

        // the currents along the curves
        let mut flow = F::saturated(&angle);
        flow.c[0] = flow.c[0] - self.rest;
        flow.r = self.rest.abs().mul_add(F::splat(TANH_ERROR), flow.r);
        let mut flow =
            ramped(&flow, Line { mid: self.turn.mid * self.headroom, half: self.turn.half * self.headroom });
        let mut turn = self.turn.mid.abs() + self.turn.half.abs();
        if let Some(hold) = self.hold {
            flow = ramped(&flow, hold);
            turn = turn * (hold.mid.abs() + hold.half.abs());
        }
        let own = flow.r + drift(&mismatch(&curves, &flow));
        self.spread(own, turn, tolerance)
    }

    /// The capacitors' voltages, as polynomials of the time.
    #[cfg_attr(optimised, inline(always))]
    fn curves(&self) -> [F; 5] {
        let mut curves = [F::splat(0.0); 5];
        let mut moved = curves;
        for j in 0..4 {
            moved[j] = self.nodes[j] - self.start;
        }
        for i in 0..5 {
            let c = &CURVE[i];
            curves[i] = moved[0].mul_add(F::splat(c[0]), moved[1] * F::splat(c[1]))
                + moved[2].mul_add(F::splat(c[2]), moved[3] * F::splat(c[3]));
        }
        curves[0] = curves[0] + self.start;
        curves
    }

    /// What the loop gets from the input stage, and the `tanh` of the resonance amplifier's angle.
    #[cfg_attr(optimised, inline(always))]
    fn saturators(&self, curves: &[F; 5]) -> (Series<F::Voice>, Series<F::Voice>) {
        let (zero, one) = (F::once(F::Each::splat(0.0)), F::once(F::Each::splat(1.0)));
        let wave = Series::of(&self.wave);
        let mut back = [zero; 5];
        for i in 0..5 {
            back[i] = F::behind(curves[i], self.kinds, self.ways);
        }
        // The amplifier hears the last pole, less its share of the input. Part of that may be the input
        // itself. Usually it is none of either.
        let mut share = zero - self.compensation.unwrap_or(zero);
        let Some(direct) = self.direct else {
            if self.compensation.is_none() {
                let angle = Series::of(&back).scaled(self.per_feedback);
                let (t, amplifier) = F::saturated_twice(&wave, &angle);
                return (ramped::<F::Voice, 1>(&t, self.gain), amplifier);
            }
            let input = ramped::<F::Voice, 1>(&saturated(&wave), self.gain);
            return (input, saturated(&input.mixed(share, &back, self.per_feedback)));
        };
        share = F::pick_once(direct, share + one, share);
        let input = ramped::<F::Voice, 1>(&saturated(&wave), self.gain);
        let angle = input.mixed(share, &back, self.per_feedback);
        let mut t = saturated(&angle);
        let gain = Line {
            mid: F::pick_once(direct, zero - self.loop_.mid, zero),
            half: F::pick_once(direct, zero - self.loop_.half, zero),
        };
        let looped = looped(&angle, gain);
        for i in 0..TERMS {
            t.c[i] = F::pick_once(direct, looped.c[i], t.c[i]);
        }
        t.r = F::pick_once(direct, looped.r, t.r);
        (input, t)
    }

    /// Lets the poles' `own` errors spread through the ladder and round the loop, and compares the
    /// results with the tolerance. `turn` is how far each pole turns at most.
    ///
    /// With `a` the error in front of a pole, `w = own + b/2` its mean error over the step and
    /// `b = turn · (a + w)` what it adds on the way, the pole ends up `own + b` off. All of that is
    /// linear in the error of the loop's input, which the last pole's error determines.
    #[cfg_attr(optimised, inline(always))]
    fn spread(&self, own: F, turn: F, tolerance: F::Each) -> (u32, F::Each) {
        let (none, one) = (F::Each::splat(0.0), F::Each::splat(1.0));
        let half = turn * F::splat(0.5);
        let gain = F::splat(1.0) / (F::splat(1.0) - half);
        let (base, slope) = ((own * gain).store(), (half * gain).store());
        let (own, turn) = (own.store(), turn.store());
        // each error is `x[0] + x[1] · loop`
        let (mut front, mut back) = ([none, one], [none, none]);
        let mut mean = [[none; 2]; 4];
        for p in 0..4 {
            let slope = F::Each::load(&slope[p]);
            mean[p] = [F::Each::load(&base[p]) + slope * front[0], slope * front[1]];
            for part in 0..2 {
                front[part] = self.kinds[p].spread::<F::Each, L>(front[part], mean[p][part]);
                back[part] = self.kinds[p].spread::<F::Each, L>(back[part], mean[p][part]);
            }
        }
        let mut around = F::each_of(self.loop_.mid).abs() + F::each_of(self.loop_.half).abs();
        if let Some(direct) = self.direct {
            // the loop answers itself, and by less than it is asked
            around = F::Each::pick(direct, one, around);
        }
        let left = one - around * back[1];
        let loop_ = around * back[0] / left;
        let mut fine = none.below(left);
        let mut worst = none;
        for p in 0..4 {
            let mean = mean[p][0] + mean[p][1] * loop_;
            let error = mean + mean - F::Each::load(&own[p]);
            let calm = F::Each::load(&turn[p]).below(F::Each::splat(1.9));
            fine = F::Each::both(fine, F::Each::both(calm, error.below(tolerance)));
            worst = worst.max(error);
        }
        (F::Each::bits(fine), worst)
    }
}

/// How far each curve's slope is from its current, in powers of the time.
#[cfg_attr(optimised, inline(always))]
fn mismatch<F: Field<L>, const L: usize>(curves: &[F; 5], flow: &Series<F>) -> [F; TERMS] {
    let mut m = [F::splat(0.0); TERMS];
    for i in 0..TERMS {
        m[i] = flow.c[i] * F::splat(-0.5);
        if i + 1 < curves.len() {
            m[i] = curves[i + 1].mul_add(F::splat((i + 1) as f64), m[i]);
        }
    }
    m
}

/// The most that a mismatch adds up to on the way through a step.
///
/// The method makes it zero at the nodes. Divided by the quartic `M` that has its roots there, it leaves
/// a remainder that shows how far the iteration was from its end. The rest adds up to little, since `M`
/// and its first moments vanish over a whole step.
#[cfg_attr(optimised, inline(always))]
fn drift<F: Field<L>, const L: usize>(m: &[F; TERMS]) -> F {
    // M = z⁴ − 6/7 z² + 3/35
    let (a, b) = (F::splat(6.0 / 7.0), F::splat(-3.0 / 35.0));
    let quotient = [m[6].mul_add(a, m[4]), m[5], m[6]];
    let remainder = [
        quotient[0].mul_add(b, m[0]),
        quotient[1].mul_add(b, m[1]),
        quotient[2].mul_add(b, quotient[0].mul_add(a, m[2])),
        quotient[1].mul_add(a, m[3]),
    ];
    let mut sum = remainder[0].abs() * F::splat(SEEN[0]);
    for i in 1..4 {
        sum = remainder[i].abs().mul_add(F::splat(SEEN[i]), sum);
        sum = quotient[i - 1].abs().mul_add(F::splat(UNSEEN[i - 1]), sum);
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{Pole, feedback_sign};
    use crate::simd::{Simd, portable::Portable};

    /// The numbers of a step, in time from −1 to 1, and its equations as the proof states them.
    struct Plain {
        poles: [Pole; 4],
        wave: [f64; 4],
        gain: [f64; 2],
        resonance: [f64; 2],
        compensation: f64,
        turn: [[f64; 4]; 2],
        hold: [[f64; 4]; 2],
        offset: [f64; 4],
    }

    const HEADROOM: f64 = 2.0;
    const FEEDBACK: f64 = 0.35;

    impl Plain {
        fn input(&self, z: f64) -> f64 {
            let [a, b, c, d] = self.wave;
            (a + z * (b + z * (c + z * d))).tanh() * (self.gain[0] + self.gain[1] * z)
        }

        fn slope(&self, z: f64, v: [f64; 4]) -> [f64; 4] {
            let sign = feedback_sign(self.poles);
            let k = sign * (self.resonance[0] + self.resonance[1] * z);
            let mut y = 0.0;
            for p in 0..4 {
                y = if self.poles[p] == Pole::Low { v[p] } else { y - v[p] };
            }
            y -= self.compensation * self.input(z);
            if !self.poles.contains(&Pole::Low) {
                // y = target + k · tanh(y), where all of the input comes round
                let target = y + self.input(z);
                let (mut low, mut high) = (-target.abs(), target.abs());
                for _ in 0..60 {
                    y = f64::midpoint(low, high);
                    if y - k * FEEDBACK * (y / FEEDBACK).tanh() < target { low = y } else { high = y }
                }
            }
            let mut signal = self.input(z) + k * FEEDBACK * (y / FEEDBACK).tanh();
            std::array::from_fn(|p| {
                let e = signal - v[p];
                signal = if self.poles[p] == Pole::Low { v[p] } else { e };
                if self.poles[p] == Pole::Through {
                    return 0.0;
                }
                let turn = (self.turn[0][p] + self.turn[1][p] * z) * (self.hold[0][p] + self.hold[1][p] * z);
                0.5 * turn * HEADROOM * ((e / HEADROOM + self.offset[p]).tanh() - self.offset[p].tanh())
            })
        }

        /// The exact solution at 1601 instants, by small steps of the classical Runge–Kutta method.
        fn solve(&self, start: [f64; 4]) -> Vec<[f64; 4]> {
            const N: usize = 1600;
            let h = 2.0 / N as f64;
            let ahead = |v: [f64; 4], s: [f64; 4], h: f64| std::array::from_fn(|p| v[p] + h * s[p]);
            let mut all = vec![start];
            for i in 0..N {
                let (z, v) = (i as f64 * h - 1.0, all[i]);
                let a = self.slope(z, v);
                let b = self.slope(z + h / 2.0, ahead(v, a, h / 2.0));
                let c = self.slope(z + h / 2.0, ahead(v, b, h / 2.0));
                let d = self.slope(z + h, ahead(v, c, h));
                all.push(std::array::from_fn(|p| v[p] + h / 6.0 * (a[p] + 2.0 * (b[p] + c[p]) + d[p])));
            }
            all
        }

        fn check(&self, start: [f64; 4], nodes: [[f64; 4]; 4]) -> f64 {
            let (all, new) = (<Portable as Simd>::splat, <Portable as Simd>::new);
            let line = |x: [f64; 2]| Line { mid: all(x[0]), half: all(x[1]) };
            let sign = feedback_sign(self.poles);
            let on = self.poles.map(|p| if p == Pole::Through { 0.0 } else { 1.0 });
            let turn = self.turn.map(|t| new(std::array::from_fn(|p| t[p] * on[p])));
            let step = Step::<Portable, 1> {
                kinds: self.poles.map(|p| Kind::new([p])),
                ways: &[Ways::new(self.poles)],
                direct: Some(!self.poles.contains(&Pole::Low)).filter(|direct| *direct),
                start: new(start),
                nodes: nodes.map(new),
                wave: self.wave.map(all),
                gain: line(self.gain),
                loop_: line(self.resonance.map(|k| k * sign)),
                feedback: all(FEEDBACK),
                per_feedback: all(1.0 / FEEDBACK),
                compensation: (self.compensation > 0.0).then(|| all(self.compensation)),
                turn: Line { mid: turn[0], half: turn[1] },
                hold: (self.hold != [[1.0; 4], [0.0; 4]])
                    .then(|| Line { mid: new(self.hold[0]), half: new(self.hold[1]) }),
                headroom: all(HEADROOM),
                per_headroom: all(1.0 / HEADROOM),
                offset: new(self.offset),
                rest: new(self.offset.map(crate::tanh::of_offset)),
            };
            // without a tolerance in the way, only steps that have no bound at all fail
            let (accurate, bound) = step.accurate(f64::MAX);
            if accurate == 1 { bound } else { f64::INFINITY }
        }
    }

    /// For every wiring: the curve through the exact solution at the nodes is no further from that
    /// solution than the check says, at any of 1601 instants, and neither is a curve that is a little
    /// wrong. Nor does the check say much more than it has to.
    #[test]
    fn no_curve_is_further_off_than_the_check_says() {
        let moves = [
            // calm, with everything moving
            ([0.4, 0.05, -0.01, 0.002], [2.0, 0.02], [2.5, 0.1], 0.0, 0.12, 1.0),
            // hard into the saturators, with compensation
            ([1.3, -0.2, 0.0, 0.0], [5.0, 0.0], [3.9, 0.0], 0.4, 0.2, 1.0),
            // whistling, with pitch hold
            ([0.0, 0.01, 0.0, 0.0], [1.0, 0.0], [3.5, -0.2], 0.0, 0.25, 1.3),
        ];
        let mut slack = Vec::new();
        for wiring in 0..81 {
            let poles = [1, 3, 9, 27].map(|d| [Pole::Low, Pole::High, Pole::Through][wiring / d % 3]);
            for (wave, gain, resonance, compensation, turn, hold) in moves {
                let step = Plain {
                    poles,
                    wave,
                    gain,
                    resonance,
                    compensation,
                    turn: [[turn, 0.9 * turn, turn, 0.8 * turn], [0.01 * turn; 4]],
                    hold: [[hold; 4], [(hold - 1.0) * 0.1; 4]],
                    offset: [0.03, -0.02, 0.025, -0.03],
                };
                let start = std::array::from_fn(|p| {
                    if poles[p] == Pole::Through { 0.0 } else { [0.5, -0.3, 0.2, 0.4][p] }
                });
                let exact = step.solve(start);
                let at = |z: f64| -> [f64; 4] {
                    // between two of the instants a straight line would be off by 1e-7
                    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
                    let i = ((z + 1.0) * 800.0) as usize;
                    let (from, h) = (exact[i], z + 1.0 - i as f64 / 800.0);
                    let slope = step.slope(z - 0.5 * h, from);
                    std::array::from_fn(|p| from[p] + h * slope[p])
                };
                for wrong in [0.0, 1e-6] {
                    let nodes = C.map(|c| at(2.0 * c - 1.0));
                    let nodes: [[f64; 4]; 4] = std::array::from_fn(|i| {
                        std::array::from_fn(|p| nodes[i][p] + wrong * [1.0, -0.5, 0.0, 0.7][i])
                    });
                    let bound = step.check(start, nodes);
                    let mut worst = 0.0f64;
                    for (i, v) in exact.iter().enumerate() {
                        let z = i as f64 / 800.0 - 1.0;
                        for p in (0..4).filter(|p| poles[*p] != Pole::Through) {
                            let curve = (0..5).rev().fold(0.0, |sum, k| {
                                let part = |j: usize| CURVE[k][j] * (nodes[j][p] - start[p]);
                                sum * z + (0..4).map(part).sum::<f64>() + if k == 0 { start[p] } else { 0.0 }
                            });
                            worst = worst.max((curve - v[p]).abs());
                        }
                    }
                    assert!(worst <= bound + 1e-13, "{poles:?}: {worst:e} {bound:e}");
                    slack.push(bound / worst.max(1e-10));
                }
            }
        }
        // Some of these steps are longer than any that would pass, and have a loose bound or none.
        slack.sort_by(f64::total_cmp);
        let typical = slack[slack.len() / 2];
        assert!(typical < 50.0, "{typical}");
    }

    /// The curve that is checked is the one that the solver goes on from.
    #[test]
    fn a_curve_goes_through_its_nodes_to_the_end_of_the_step() {
        let (start, nodes) = (0.3, [0.35, 0.1, -0.4, 0.8]);
        let at = |z: f64| {
            let power = |sum: f64, row: &[f64; 4]| {
                sum * z + row.iter().zip(nodes).map(|(c, v)| c * (v - start)).sum::<f64>()
            };
            start + CURVE.iter().rev().fold(0.0, power)
        };
        assert!((at(-1.0) - start).abs() < 1e-14);
        for (c, v) in C.iter().zip(nodes) {
            assert!((at(2.0 * c - 1.0) - v).abs() < 1e-14);
        }
        let end = start + crate::tableau::END.iter().zip(nodes).map(|(e, v)| e * v).sum::<f64>();
        assert!((at(1.0) - end).abs() < 1e-14);
    }

    /// A step that is too long, or a number that is none, does not pass.
    #[test]
    fn nonsense_does_not_pass() {
        let step = |turn: f64, wave: f64| Plain {
            poles: [Pole::Low; 4],
            wave: [wave, 0.1, 0.0, 0.0],
            gain: [1.0, 0.0],
            resonance: [3.0, 0.0],
            compensation: 0.0,
            turn: [[turn; 4], [0.0; 4]],
            hold: [[1.0; 4], [0.0; 4]],
            offset: [0.0; 4],
        };
        assert!(!(step(0.1, f64::NAN).check([0.0; 4], [[0.0; 4]; 4]) < 1e-5));
        assert!(!(step(f64::NAN, 0.1).check([0.0; 4], [[0.0; 4]; 4]) < 1e-5));
        assert!(!(step(0.1, 0.1).check([f64::NAN, 0.0, 0.0, 0.0], [[0.0; 4]; 4]) < 1e-5));
        assert!(!(step(3.0, 0.1).check([0.0; 4], [[0.0; 4]; 4]) < 1e-5));
        assert!(!(step(0.1, 0.1).check([0.0; 4], [[0.1; 4]; 4]) < 1e-5));
    }
}

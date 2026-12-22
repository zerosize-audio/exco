//! The circuit: the parts that are soldered in, and the ones that move.

/// Angular frequency in radians per tick of `hz` at `tick_rate` ticks a second.
///
/// There is no frequency warping to undo, so nothing is pre-warped.
#[inline]
#[must_use]
pub fn per_tick(hz: f64, tick_rate: f64) -> f64 {
    std::f64::consts::TAU * hz / tick_rate
}

/// What a pole passes on to the next one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Pole {
    /// Its capacitor's voltage: a low-pass.
    #[default]
    Low,
    /// The rest of its input: a high-pass.
    High,
    /// Its input: the capacitor is disconnected, which leaves a filter with fewer poles.
    Through,
}

/// Sign of the loop: negative feedback if all connected poles are alike, positive for every
/// mixture. Those are the signs with which such a filter can oscillate.
pub(crate) fn feedback_sign(poles: [Pole; 4]) -> f64 {
    let mut connected = poles.into_iter().filter(|p| *p != Pole::Through);
    let first = connected.next();
    if connected.all(|p| Some(p) == first) { -1.0 } else { 1.0 }
}

/// The circuit's fixed parts. Voltages are in the units of the input, whatever those are.
///
/// Any ceiling, and the headroom, may be [`f64::INFINITY`] for a part that never saturates.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Circuit {
    /// Input range of a cell: its current is `headroom · tanh(voltage / headroom)`. For a bare
    /// bipolar pair this is twice the thermal voltage.
    pub headroom: f64,
    /// Mismatch of each cell's transistor pair, in units of the headroom. It adds even harmonics.
    pub offset: [f64; 4],
    /// The input stage saturates at this level.
    pub input_ceiling: f64,
    /// The resonance amplifier saturates at this level, which sets how loud the filter oscillates.
    pub feedback_ceiling: f64,
    /// The output buffer saturates at this level.
    pub output_ceiling: f64,
    /// How much of the loop's input the resonance amplifier subtracts from what it feeds back.
    ///
    /// At 0 a low-pass loses level as the resonance rises, like a transistor ladder. At 1 its
    /// pass-band stays where it is, like that of a CEM3396.
    pub compensation: f64,
    /// At 0 the oscillation goes flat as the cells saturate, as in the circuit. At 1 each cell's
    /// bias follows its own large-signal gain, and the filter stays in tune at any level.
    pub pitch_hold: f64,
}

impl Default for Circuit {
    fn default() -> Self {
        Self {
            headroom: 2.0,
            offset: [0.0; 4],
            input_ceiling: 2.4,
            feedback_ceiling: 0.35,
            output_ceiling: 2.1,
            compensation: 0.0,
            pitch_hold: 0.0,
        }
    }
}

impl Circuit {
    /// Nothing saturates: the textbook filter. Its oscillation grows without limit.
    pub const LINEAR: Self = Self {
        headroom: f64::INFINITY,
        offset: [0.0; 4],
        input_ceiling: f64::INFINITY,
        feedback_ceiling: f64::INFINITY,
        output_ceiling: f64::INFINITY,
        compensation: 0.0,
        pitch_hold: 0.0,
    };

    /// The smallest finite level: the scale of the voltages. 1 if nothing saturates.
    pub(crate) fn smallest_level(&self) -> f64 {
        let levels = [self.headroom, self.input_ceiling, self.feedback_ceiling, self.output_ceiling];
        let smallest = levels.into_iter().fold(f64::INFINITY, f64::min);
        if smallest.is_finite() { smallest } else { 1.0 }
    }

    /// With every infinite level brought down to one that no signal gets near. At a millionth of
    /// it `tanh` bends by less than 1e-12.
    pub(crate) fn with_finite_levels(mut self) -> Self {
        const FAR: f64 = 1e6;
        for level in [
            &mut self.headroom,
            &mut self.input_ceiling,
            &mut self.feedback_ceiling,
            &mut self.output_ceiling,
        ] {
            *level = level.min(FAR);
        }
        self
    }
}

/// How much of each point of the ladder reaches the output: the loop's input, then the output of
/// each pole.
///
/// With four low-pass poles, one ladder gives every response below at the same time, so a morph is
/// a matter of moving five numbers. They may move at audio rate.
///
/// ```
/// use exco::Mix;
/// let halfway = Mix::LOW_PASS_24.toward(Mix::BAND_PASS_24, 0.5);
/// assert_eq!(halfway, Mix([0.0, 0.0, 2.0, -4.0, 2.5]));
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Mix(pub [f64; 5]);

impl Mix {
    /// Four low-pass poles: 24 dB per octave. For any other poles: the end of the ladder.
    pub const LOW_PASS_24: Self = Self::behind(4);
    /// Four low-pass poles: 12 dB per octave, tapped behind the second pole.
    pub const LOW_PASS_12: Self = Self::behind(2);
    /// Four low-pass poles: a band-pass with 6 dB per octave on each side.
    pub const BAND_PASS_12: Self = Self([0.0, 2.0, -2.0, 0.0, 0.0]);
    /// Four low-pass poles: a band-pass with 12 dB per octave on each side.
    pub const BAND_PASS_24: Self = Self([0.0, 0.0, 4.0, -8.0, 4.0]);
    /// Four low-pass poles: a high-pass with 12 dB per octave.
    pub const HIGH_PASS_12: Self = Self([1.0, -2.0, 1.0, 0.0, 0.0]);
    /// Four low-pass poles: a high-pass with 24 dB per octave.
    pub const HIGH_PASS_24: Self = Self([1.0, -4.0, 6.0, -4.0, 1.0]);
    /// Four low-pass poles: a notch.
    pub const NOTCH: Self = Self([1.0, -2.0, 2.0, 0.0, 0.0]);
    /// Four low-pass poles: a four-stage all-pass.
    pub const ALL_PASS: Self = Self([1.0, -8.0, 24.0, -32.0, 16.0]);
    /// Four low-pass poles: a phaser with two notches, half [`Self::ALL_PASS`] and half dry.
    pub const PHASER: Self = Self([1.0, -4.0, 12.0, -16.0, 8.0]);

    /// The output of pole `pole` (1 to 4) alone, or of the loop's input for 0.
    ///
    /// # Panics
    ///
    /// If `pole` is above 4.
    #[must_use]
    pub const fn behind(pole: usize) -> Self {
        let mut mix = [0.0; 5];
        mix[pole] = 1.0;
        Self(mix)
    }

    /// The mix `amount` (0 to 1) of the way to `other`.
    #[must_use]
    pub fn toward(self, other: Self, amount: f64) -> Self {
        Self(std::array::from_fn(|i| (other.0[i] - self.0[i]).mul_add(amount, self.0[i])))
    }
}

impl Default for Mix {
    fn default() -> Self {
        Self::LOW_PASS_24
    }
}

/// The controls at one instant. Between two instants the filter moves them in straight lines.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Controls {
    /// Each pole's frequency in radians per tick ([`per_tick`]).
    pub pole: [f64; 4],
    /// Loop gain. Four equal poles oscillate from 4 up, two low and two high ones too.
    pub resonance: f64,
    /// Gain between the input stage and the loop.
    pub gain: f64,
    /// What the output is made of.
    pub mix: Mix,
}

impl Default for Controls {
    fn default() -> Self {
        Self { pole: [0.0; 4], resonance: 0.0, gain: 1.0, mix: Mix::default() }
    }
}

impl Controls {
    /// The controls `amount` (0 to 1) of the way to `other`, on straight lines.
    #[inline]
    #[must_use]
    pub fn toward(&self, other: &Self, amount: f64) -> Self {
        let line = |a: f64, b: f64| a + (b - a) * amount;
        Self {
            pole: std::array::from_fn(|p| line(self.pole[p], other.pole[p])),
            resonance: line(self.resonance, other.resonance),
            gain: line(self.gain, other.gain),
            mix: Mix(std::array::from_fn(|i| line(self.mix.0[i], other.mix.0[i]))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_loop_has_the_sign_that_lets_it_oscillate() {
        use Pole::{High, Low, Through};
        for (poles, sign) in [
            ([Low; 4], -1.0),
            ([High; 4], -1.0),
            ([Low, High, Low, Low], 1.0),
            ([Through, Through, Low, Low], -1.0),
            ([Through, High, Through, Low], 1.0),
            ([Through; 4], -1.0),
        ] {
            assert!((feedback_sign(poles) - sign).abs() < 1e-15, "{poles:?}");
        }
    }

    /// Every response has a gain of 1 where it is meant to pass: `Σ mᵢ / (1 + s)ⁱ`.
    #[test]
    fn mixes_pass_their_band_at_unity() {
        // 1/(1 + s) for s = 0, j and ∞
        for (mix, z, want) in [
            (Mix::LOW_PASS_24, (1.0, 0.0), 1.0),
            (Mix::BAND_PASS_12, (0.5, -0.5), 1.0),
            (Mix::BAND_PASS_24, (0.5, -0.5), 1.0),
            (Mix::BAND_PASS_24, (1.0, 0.0), 0.0),
            (Mix::HIGH_PASS_12, (0.0, 0.0), 1.0),
            (Mix::HIGH_PASS_24, (0.0, 0.0), 1.0),
            (Mix::HIGH_PASS_24, (1.0, 0.0), 0.0),
            (Mix::NOTCH, (1.0, 0.0), 1.0),
            (Mix::NOTCH, (0.5, -0.5), 0.0),
            (Mix::ALL_PASS, (1.0, 0.0), 1.0),
            (Mix::ALL_PASS, (0.5, -0.5), 1.0),
        ] {
            let (mut power, mut sum) = ((1.0, 0.0), (0.0f64, 0.0f64));
            for m in mix.0 {
                sum = (sum.0 + m * power.0, sum.1 + m * power.1);
                power = (power.0 * z.0 - power.1 * z.1, power.0 * z.1 + power.1 * z.0);
            }
            assert!((sum.0.hypot(sum.1) - want).abs() < 1e-12, "{mix:?} at {z:?}");
        }
    }
}

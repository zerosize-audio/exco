//! What a synthesizer's voices need: the solver, its control ramps and the way back to samples.

use crate::circuit::{Circuit, Controls, Pole};
use crate::excitation::Excitation;
use crate::field::{Abreast, Field};
use crate::filter::{Effort, Filter, Moves, Settings, Solver, Spectrum, all};
use crate::projector::{Projector, Ring};
use crate::simd::{Job, Simd, run};
use crate::stage::{Stage, Stages};

/// What `L` voices need besides their solver.
#[derive(Debug, Clone)]
struct Frame<const L: usize> {
    ring: Ring<L>,
    /// The controls at the end of the last block.
    last: Settings<L>,
    /// Voices whose next block is to start afresh, and those that are computed: a bit for each.
    fresh: u32,
    awake: u32,
}

impl<const L: usize> Frame<L> {
    fn new() -> Self {
        Self { ring: Ring::new(), last: Settings::default(), fresh: all::<L>(), awake: all::<L>() }
    }

    fn wake(&mut self, voice: usize) {
        self.ring.reset(voice);
        self.fresh |= 1 << voice;
        self.awake |= 1 << voice;
    }

    /// Runs a block of as many ticks as the inputs and outputs are long.
    #[cfg_attr(optimised, inline(always))]
    fn process<F: Field<L>>(
        &mut self,
        solver: &mut Solver<L>,
        input: [&[Excitation]; L],
        controls: &[Controls; L],
        stages: &dyn Stages<L>,
        out: &mut [&mut [f64]; L],
    ) {
        let to = Settings::new::<F>(controls);
        if self.fresh != 0 {
            for l in 0..L {
                if self.fresh >> l & 1 != 0 {
                    self.last.set(l, &controls[l]);
                }
            }
            self.last.listen::<F>();
            self.fresh = 0;
        }
        let ticks = input[0].len();
        let length = 1.0 / ticks as f64;
        let stages = Some(stages).filter(|s| !s.are_nothing());
        let mut spectrum = Spectrum::new();
        for i in 0..ticks {
            let moves = Moves { from: &self.last, to: &to, begin: i as f64 * length, length };
            spectrum.clear();
            solver.tick::<F>(self.awake, input.map(|x| &x[i]), moves, stages, &mut spectrum);
            self.ring.feed::<F>(&spectrum);
            let samples = self.ring.sample::<F>();
            for l in 0..L {
                out[l][i] = samples[l];
            }
        }
        self.last = to;
    }
}

/// One voice's filter, from continuous waveforms to band-limited samples.
///
/// It works in blocks of as many ticks as you like. The controls move in straight lines across a
/// block, so a block should be no longer than one sample of the modulators: two ticks if they run
/// at the host's rate and the filter at twice that, one tick if they run at the filter's.
///
/// If you have several voices, a [`Quartet`] runs four of them in much less time than four of these.
#[derive(Debug, Clone)]
pub struct Voice {
    filter: Filter,
    frame: Frame<1>,
}

impl Voice {
    /// Ticks from the filter's input to the samples.
    pub const DELAY: usize = Projector::DELAY;

    /// A silent voice.
    ///
    /// The first one builds a table that all share, so make voices outside the audio thread.
    #[must_use]
    pub fn new(circuit: Circuit, poles: [Pole; 4]) -> Self {
        Self { filter: Filter::new(circuit, poles), frame: Frame::new() }
    }

    /// Runs one block of `N` ticks through the filter and the `stage` behind it.
    ///
    /// The controls arrive at `to` at the block's end. Returns one sample per tick,
    /// [`Self::DELAY`] ticks late and band-limited for a rate of one sample per tick. With two
    /// ticks per host sample, [`Halfband`](crate::Halfband) makes one of them.
    ///
    /// Pass `&()` for no stage.
    #[inline]
    pub fn process<const N: usize>(
        &mut self,
        input: &[Excitation; N],
        to: &Controls,
        stage: &impl Stage,
    ) -> [f64; N] {
        let mut out = [0.0; N];
        self.process_with(input, to, std::array::from_ref(stage), &mut out);
        out
    }

    /// The same without knowing the stage or the block's length, so that it is compiled here.
    fn process_with(&mut self, input: &[Excitation], to: &Controls, stages: &dyn Stages<1>, out: &mut [f64]) {
        run(Solo { voice: self, input, to, stages, out });
    }

    /// Readies an idle voice for a new note: forgets what is still on its way to the output, and
    /// makes the next block start at its own controls instead of gliding there.
    ///
    /// The capacitors keep their charge, as in hardware. To empty them as well, call
    /// [`Filter::reset`] on [`Self::filter_mut`].
    pub fn wake(&mut self) {
        self.frame.wake(0);
    }

    /// The solver, for its state and its [effort](Filter::effort).
    #[must_use]
    pub fn filter(&self) -> &Filter {
        &self.filter
    }

    /// The solver, to flip its pole switches or change its circuit.
    pub fn filter_mut(&mut self) -> &mut Filter {
        &mut self.filter
    }
}

/// [`Voice::process`].
struct Solo<'a> {
    voice: &'a mut Voice,
    input: &'a [Excitation],
    to: &'a Controls,
    stages: &'a dyn Stages<1>,
    out: &'a mut [f64],
}

impl Job for Solo<'_> {
    type Output = ();
    #[cfg_attr(optimised, inline(always))]
    fn run<S: Simd>(self) {
        let Voice { filter, frame } = self.voice;
        let to = std::array::from_ref(self.to);
        frame.process::<S>(&mut filter.solver, [self.input], to, self.stages, &mut [self.out]);
    }
}

/// Four voices' filters, computed together: every vector holds the same quantity of all four.
///
/// Each voice has its own circuit, switches, controls, input and stage, and sounds as it would in a
/// [`Voice`] of its own, to within the solver's tolerance. Only the work is shared. That saves most with
/// wide vectors: about 40 % with AVX2, but only about 15 % on Apple silicon. All four take as long as the
/// slowest of them, so put voices with similar notes and cutoffs together, and fill one quartet before
/// starting another. While only one or two are awake, each is computed by itself, which is faster still.
///
/// ```
/// use exco::{Circuit, Controls, Edge, Excitation, Pole, Quartet, Vca, per_tick};
///
/// let mut quartet = Quartet::new([Circuit::default(); 4], [[Pole::Low; 4]; 4]);
/// let vcas = [Vca::new(1.5, 1.5, 0.0); 4];
/// let input: [[Excitation; 2]; 4] = Default::default();
/// let controls = Controls { pole: [per_tick(1_000.0, 96_000.0); 4], ..Controls::default() };
/// let samples = quartet.process(input.each_ref(), &[controls; 4], &vcas);
/// assert_eq!(samples, [[0.0; 2]; 4]);
/// ```
#[derive(Debug, Clone)]
pub struct Quartet {
    solver: Solver<4>,
    /// Which voices are awake, and what they need while they are computed together.
    frame: Frame<4>,
    /// The voices while each is computed by itself.
    alone: [Voice; 4],
    /// Whether that is now: whichever half is not in use is out of date.
    apart: bool,
}

impl Quartet {
    /// Ticks from the filters' inputs to the samples.
    pub const DELAY: usize = Projector::DELAY;

    /// So many voices take less time one by one than four do together, on every CPU measured.
    const FEW: u32 = 2;

    /// Four silent voices, all awake.
    ///
    /// The first one builds a table that all share, so make quartets outside the audio thread.
    #[must_use]
    pub fn new(circuits: [Circuit; 4], poles: [[Pole; 4]; 4]) -> Self {
        Self {
            solver: Solver::new(circuits, poles),
            frame: Frame::new(),
            alone: std::array::from_fn(|l| Voice::new(circuits[l], poles[l])),
            apart: false,
        }
    }

    /// Runs one block of `N` ticks for each voice, as [`Voice::process`] does for one.
    ///
    /// A voice that is asleep gives silence, and its input, controls and stage are ignored.
    #[inline]
    pub fn process<const N: usize>(
        &mut self,
        input: [&[Excitation; N]; 4],
        to: &[Controls; 4],
        stages: &[impl Stage; 4],
    ) -> [[f64; N]; 4] {
        let mut out = [[0.0; N]; 4];
        if self.frame.awake == 0 {
            return out;
        }
        let apart = self.frame.awake.count_ones() <= Self::FEW;
        if apart != self.apart {
            self.change_over(apart);
        }
        if apart {
            for l in 0..4 {
                if self.is_awake(l) {
                    let stage = std::array::from_ref(&stages[l]);
                    self.alone[l].process_with(input[l], &to[l], stage, &mut out[l]);
                }
            }
        } else {
            self.process_with(
                input.map(<[_; N]>::as_slice),
                to,
                stages,
                &mut out.each_mut().map(<[_; N]>::as_mut_slice),
            );
        }
        out
    }

    /// The same without knowing the stages or the block's length, so that it is compiled here.
    fn process_with(
        &mut self,
        input: [&[Excitation]; 4],
        to: &[Controls; 4],
        stages: &dyn Stages<4>,
        out: &mut [&mut [f64]; 4],
    ) {
        run(Four { quartet: self, input, to, stages, out });
    }

    /// Hands every voice over from one half to the other, as it is.
    #[cold]
    #[inline(never)]
    fn change_over(&mut self, apart: bool) {
        let Self { solver, frame, alone, .. } = self;
        if !apart {
            // whatever is there is out of date
            (frame.ring, frame.last) = (Ring::new(), Settings::default());
            frame.fresh = 0;
        }
        for (l, Voice { filter, frame: own }) in alone.iter_mut().enumerate() {
            if apart {
                filter.solver.take(0, solver, l);
                (own.ring, own.last) = (Ring::new(), Settings::default());
                own.ring.take(0, &frame.ring, l);
                own.last.take(0, &frame.last, l);
                own.fresh = frame.fresh >> l & 1;
            } else {
                solver.take(l, &filter.solver, 0);
                frame.ring.take(l, &own.ring, 0);
                frame.last.take(l, &own.last, 0);
                frame.fresh |= own.fresh << l;
            }
        }
        self.apart = apart;
    }

    /// Readies a voice for a new note, as [`Voice::wake`] does.
    ///
    /// # Panics
    ///
    /// Like every method that takes a voice, if `voice` is above 3.
    pub fn wake(&mut self, voice: usize) {
        self.frame.wake(voice);
        self.alone[voice].wake();
    }

    /// Stops computing a voice whose note has ended. Its capacitors keep their charge.
    pub fn sleep(&mut self, voice: usize) {
        self.frame.ring.reset(voice);
        self.alone[voice].frame.ring.reset(0);
        self.frame.awake &= !(1 << voice);
    }

    /// Whether a voice is computed.
    #[must_use]
    pub fn is_awake(&self, voice: usize) -> bool {
        self.frame.awake & 1 << voice != 0
    }

    /// Discharges a voice's capacitors.
    pub fn reset(&mut self, voice: usize) {
        if self.apart {
            self.alone[voice].filter.reset();
        } else {
            self.solver.reset(voice);
        }
    }

    /// Flips a voice's pole switches ([`Filter::set_poles`]).
    ///
    /// It is fastest if the four voices agree on their switches.
    #[inline]
    pub fn set_poles(&mut self, voice: usize, poles: [Pole; 4]) {
        if self.apart {
            self.alone[voice].filter.set_poles(poles);
        } else {
            self.solver.set_poles(voice, poles);
        }
    }

    /// Changes the fixed parts of a voice's circuit.
    pub fn set_circuit(&mut self, voice: usize, circuit: Circuit) {
        if self.apart {
            self.alone[voice].filter.set_circuit(circuit);
        } else {
            self.solver.set_circuit(voice, circuit);
        }
    }

    /// Accuracy against cost, for all four ([`Filter::set_max_angle`]).
    pub fn set_max_angle(&mut self, radians: f64) {
        self.solver.set_max_angle(radians);
        for voice in &mut self.alone {
            voice.filter.set_max_angle(radians);
        }
    }

    /// How far a voltage may be from the exact solution, for all four ([`Filter::set_max_error`]).
    pub fn set_max_error(&mut self, part: f64) {
        self.solver.set_max_error(part);
        for voice in &mut self.alone {
            voice.filter.set_max_error(part);
        }
    }

    /// The fixed parts of a voice's circuit, as given.
    #[must_use]
    pub fn circuit(&self, voice: usize) -> &Circuit {
        if self.apart { self.alone[voice].filter.circuit() } else { self.solver.circuit(voice) }
    }

    /// A voice's pole switches.
    #[must_use]
    pub fn poles(&self, voice: usize) -> [Pole; 4] {
        if self.apart { self.alone[voice].filter.poles() } else { self.solver.poles(voice) }
    }

    /// A voice's capacitor voltages.
    #[must_use]
    pub fn capacitors(&self, voice: usize) -> [f64; 4] {
        if self.apart { self.alone[voice].filter.capacitors() } else { self.solver.capacitors(voice) }
    }

    /// Work done for a voice since the quartet was made.
    #[must_use]
    pub fn effort(&self, voice: usize) -> Effort {
        if self.apart { self.alone[voice].filter.effort() } else { self.solver.effort(voice) }
    }
}

/// [`Quartet::process`].
struct Four<'a, 'y> {
    quartet: &'a mut Quartet,
    input: [&'a [Excitation]; 4],
    to: &'a [Controls; 4],
    stages: &'a dyn Stages<4>,
    out: &'a mut [&'y mut [f64]; 4],
}

impl Job for Four<'_, '_> {
    type Output = ();
    #[cfg_attr(optimised, inline(always))]
    fn run<S: Simd>(self) {
        let Quartet { solver, frame, .. } = self.quartet;
        frame.process::<Abreast<S>>(solver, self.input, self.to, self.stages, self.out);
    }
}

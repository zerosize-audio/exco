//! What a synthesizer voice needs: the solver, its control ramps and the way back to samples.

use crate::circuit::{Circuit, Controls, Pole};
use crate::excitation::Excitation;
use crate::filter::{Filter, MOMENTS};
use crate::projector::Projector;
use crate::stage::{Part, Stage};

/// One voice's filter, from continuous waveforms to band-limited samples.
///
/// It works in blocks of as many ticks as you like. The controls move in straight lines across a
/// block, so a block should be no longer than one sample of the modulators: two ticks if they run
/// at the host's rate and the filter at twice that, one tick if they run at the filter's.
#[derive(Debug, Clone)]
pub struct Voice {
    filter: Filter,
    projector: Projector,
    /// The controls at the end of the last block; `None` if the next one is to start afresh.
    last: Option<Controls>,
}

impl Voice {
    /// Ticks from the filter's input to the samples.
    pub const DELAY: usize = Projector::DELAY;

    /// A silent voice.
    ///
    /// The first one builds a table that all share, so make voices outside the audio thread.
    #[must_use]
    pub fn new(circuit: Circuit, poles: [Pole; 4]) -> Self {
        Self { filter: Filter::new(circuit, poles), projector: Projector::new(), last: None }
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
        let start = self.last.replace(*to).unwrap_or(*to);
        let length = 1.0 / N as f64;
        let mut out = [0.0; N];
        let mut from = start;
        for (i, (x, sample)) in input.iter().zip(&mut out).enumerate() {
            let begin = i as f64 * length;
            let until = if i + 1 == N { *to } else { start.toward(to, begin + length) };
            let mut moments = [0.0; MOMENTS];
            let wide = self.filter.tick(x, &from, &until, &Part { stage, begin, length }, &mut moments);
            *sample = self.projector.push(&moments, wide);
            from = until;
        }
        out
    }

    /// Readies an idle voice for a new note: forgets what is still on its way to the output, and
    /// makes the next block start at its own controls instead of gliding there.
    ///
    /// The capacitors keep their charge, as in hardware. To empty them as well, call
    /// [`Filter::reset`] on [`Self::filter_mut`].
    pub fn wake(&mut self) {
        self.projector.reset();
        self.last = None;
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

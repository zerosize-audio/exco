//! Integer helpers of the audio path, verified by Google Anneal on the compiler's own
//! intermediate code (`proofs/anneal`). Each is total: it is specified for every input, not only
//! for the ones the filter passes, and none can panic, overflow or lead out of bounds.
//!
//! Anneal takes this file on its own, so the limits (64 steps, 32 ring slots) are literals here.

/// Steps for a piece that turns the fastest pole through `whole` full allowances and a fraction.
///
/// Proved for all inputs: the result is `min(whole + 1, 64)`, so at least 1 and at most
/// 64.
#[inline]
#[must_use]
pub const fn step_count(whole: u32) -> u32 {
    if whole < 64 { whole + 1 } else { 64 }
}

/// Step `i` of `n`, which starts at time `i / n`, renamed for steps half as long. Unchanged if
/// that would take more than 64; the step then has to do as it is.
///
/// Proved for all inputs, with `(j, m)` the result: `j · n = i · m`, so the time stays the same;
/// for `i < n ≤ 32`, `m = 2n ≤ 64` and `j < m`; otherwise `(j, m) = (i, n)`.
#[inline]
#[must_use]
#[allow(clippy::if_same_then_else)] // the proof follows these branches
pub const fn halve(i: u32, n: u32) -> (u32, u32) {
    if n > 32 {
        (i, n)
    } else if i >= n {
        (i, n)
    } else {
        (2 * i, 2 * n)
    }
}

/// Slot that holds the tick `lag` steps back when the next tick will go to slot `pos`. Read the
/// other way round, it is the lag of the tick in slot `lag`, because the relation is symmetric.
///
/// Proved for all inputs: the result `r` is below 32 and `r + lag + 1 ≡ pos (mod 32)`.
#[inline]
#[must_use]
pub const fn ring_slot(pos: usize, lag: usize) -> usize {
    ((pos & 31) + 63 - (lag & 31)) & 31
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::filter::MAX_STEPS;
    use crate::projector::RING_TICKS;

    #[test]
    fn the_literals_are_the_limits() {
        assert_eq!(step_count(u32::MAX), MAX_STEPS);
        assert_eq!(halve(MAX_STEPS / 2 - 1, MAX_STEPS / 2), (MAX_STEPS - 2, MAX_STEPS));
        assert_eq!(halve(0, MAX_STEPS), (0, MAX_STEPS));
        for pos in 0..RING_TICKS {
            let slots: Vec<usize> = (0..RING_TICKS).map(|lag| ring_slot(pos, lag)).collect();
            assert!((0..RING_TICKS).all(|lag| ring_slot(pos, slots[lag]) == lag));
        }
    }
}

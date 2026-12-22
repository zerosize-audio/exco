//! What the filter hears during one tick: a cubic plus the oscillators' edges at their exact times.

/// Edges one tick can hold. Two oscillators below 22 kHz with hard sync stay under ten.
pub const MAX_EDGES: usize = 16;

/// A corner of the input waveform at time `t` of the tick.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub struct Edge {
    /// Time in ticks, `0 ≤ t < 1`.
    pub t: f64,
    /// Change of value.
    pub jump: f64,
    /// Change of slope, per tick.
    pub bend: f64,
}

/// The input over one tick, `x(t) = c₀ + c₁t + c₂t² + c₃t³` for `0 ≤ t ≤ 1`, plus its edges.
///
/// Sources mix by addition: every oscillator adds its smooth part with [`Self::add_smooth`]
/// and its steps with [`Self::add_edge`].
#[derive(Debug, Clone, Default)]
pub struct Excitation {
    smooth: [f64; 4],
    edges: [Edge; MAX_EDGES],
    len: usize,
}

impl Excitation {
    /// Starts an empty tick.
    #[inline]
    pub fn clear(&mut self) {
        self.smooth = [0.0; 4];
        self.len = 0;
    }

    /// Adds the polynomial `c₀ + c₁t + c₂t² + c₃t³`.
    #[inline]
    pub fn add_smooth(&mut self, c: [f64; 4]) {
        for (s, c) in self.smooth.iter_mut().zip(c) {
            *s += c;
        }
    }

    /// Adds a straight line from `from` at the tick's start to `to` at its end.
    #[inline]
    pub fn add_line(&mut self, from: f64, to: f64) {
        self.smooth[0] += from;
        self.smooth[1] += to - from;
    }

    /// Adds an edge, in any order. An edge at or before the tick's start joins the smooth part;
    /// one at or after its end belongs to the next tick and is ignored.
    #[inline]
    pub fn add_edge(&mut self, edge: Edge) {
        // written so that a NaN time is ignored too
        if !(edge.t < 1.0) {
            return;
        }
        if edge.t <= 0.0 {
            self.smooth[0] += edge.jump - edge.bend * edge.t;
            self.smooth[1] += edge.bend;
            return;
        }
        if self.len == MAX_EDGES {
            // Nothing is lost when a tick overflows: the edge moves to the last one's time.
            let last = &mut self.edges[MAX_EDGES - 1];
            last.jump += edge.jump;
            last.bend += edge.bend;
            return;
        }
        let mut i = self.len;
        while i > 0 && self.edges[i - 1].t > edge.t {
            self.edges[i] = self.edges[i - 1];
            i -= 1;
        }
        self.edges[i] = edge;
        self.len += 1;
    }

    /// The edges in time order.
    #[inline]
    #[must_use]
    pub fn edges(&self) -> &[Edge] {
        &self.edges[..self.len]
    }

    /// The smooth part's coefficients.
    #[inline]
    #[must_use]
    pub fn smooth(&self) -> [f64; 4] {
        self.smooth
    }

    /// The input at `t`; at an edge, the value after it.
    #[must_use]
    pub fn value(&self, t: f64) -> f64 {
        let [a, b, c, d] = self.smooth;
        let smooth = a + t * (b + t * (c + t * d));
        self.edges().iter().take_while(|e| e.t <= t).fold(smooth, |x, e| x + e.jump + e.bend * (t - e.t))
    }
}

/// Draws a stream of samples as a smooth curve: a sampled oscillator, an external input, or
/// another plugin's audio.
///
/// Between two samples it is the cubic with the slopes that their neighbours suggest
/// (Catmull–Rom), so it needs to see one sample ahead. One sample per tick is expected: bring
/// audio at the host's rate up to the tick rate first, or let [`Self::draw_block`] cut the curve
/// between two of its samples into ticks.
///
/// Use it only for what is sampled anyway. A synthesized waveform belongs in the filter as it is,
/// with its edges.
#[derive(Debug, Clone, Copy, Default)]
pub struct Sampled {
    /// The last three samples, oldest first.
    past: [f64; 3],
}

impl Sampled {
    /// Samples by which the curve is late: `sample` is reached at the end of the next one.
    pub const DELAY: usize = 1;

    /// Adds the next piece of the curve, one sample long, to one tick.
    #[inline]
    pub fn draw(&mut self, sample: f64, tick: &mut Excitation) {
        tick.add_smooth(self.piece(sample));
    }

    /// Adds the next piece of the curve, one sample long, to a block of ticks.
    #[inline]
    pub fn draw_block<const N: usize>(&mut self, sample: f64, ticks: &mut [Excitation; N]) {
        let [a, b, c, d] = self.piece(sample);
        let h = 1.0 / N as f64;
        for (i, tick) in ticks.iter_mut().enumerate() {
            // the cubic in the tick's own time, `t = h (i + u)`
            let t = i as f64 * h;
            tick.add_smooth([
                a + t * (b + t * (c + t * d)),
                h * (b + t * (2.0 * c + t * 3.0 * d)),
                h * h * (c + t * 3.0 * d),
                h * h * h * d,
            ]);
        }
    }

    #[inline]
    fn piece(&mut self, sample: f64) -> [f64; 4] {
        let [p, q, r] = self.past;
        self.past = [q, r, sample];
        let (at_q, at_r) = (0.5 * (r - p), 0.5 * (sample - q));
        [q, at_q, 3.0 * (r - q) - 2.0 * at_q - at_r, 2.0 * (q - r) + at_q + at_r]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edges_sort_and_sum() {
        let mut x = Excitation::default();
        x.add_line(1.0, 2.0);
        for t in [0.7, 0.2, 0.5, 0.2] {
            x.add_edge(Edge { t, jump: 1.0, bend: 0.0 });
        }
        x.add_edge(Edge { t: 0.5, jump: 0.0, bend: -2.0 });
        assert!(x.edges().is_sorted_by(|a, b| a.t <= b.t));
        assert!((x.value(0.1) - 1.1).abs() < 1e-15);
        assert!((x.value(0.3) - 3.3).abs() < 1e-15);
        assert!((x.value(0.9) - (1.9 + 4.0 - 0.8)).abs() < 1e-15);
    }

    #[test]
    fn overflow_and_out_of_range_edges_keep_the_total() {
        let mut x = Excitation::default();
        for i in 0..40 {
            x.add_edge(Edge { t: f64::from(i) / 40.0, jump: 1.0, bend: 0.0 });
        }
        x.add_edge(Edge { t: 1.0, jump: 100.0, bend: 0.0 });
        x.add_edge(Edge { t: f64::NAN, jump: 100.0, bend: 0.0 });
        assert_eq!(x.edges().len(), MAX_EDGES);
        assert!((x.value(0.999) - 40.0).abs() < 1e-12);
    }

    /// A parabola through its samples comes out exactly, whole or cut into ticks.
    #[test]
    fn sampled_curves_pass_through_their_samples() {
        let f = |t: f64| 0.3 * t * t - 0.7 * t + 0.1;
        let (mut whole, mut cut) = (Sampled::default(), Sampled::default());
        for n in 0..8 {
            let mut one = Excitation::default();
            let mut three = [Excitation::default(), Excitation::default(), Excitation::default()];
            whole.draw(f(f64::from(n)), &mut one);
            cut.draw_block(f(f64::from(n)), &mut three);
            if n < 3 {
                continue;
            }
            for (k, third) in three.iter().enumerate() {
                for u in [0.0, 0.4, 1.0] {
                    let t = (k as f64 + u) / 3.0;
                    let want = f(f64::from(n) - 2.0 + t);
                    assert!((one.value(t) - want).abs() < 1e-12);
                    assert!((third.value(u) - want).abs() < 1e-12);
                }
            }
        }
    }
}

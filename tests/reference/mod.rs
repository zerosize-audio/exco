//! The circuit, written out plainly and integrated by brute force. It shares nothing with the
//! filter but the input.
#![allow(clippy::pedantic)]

use exco::{Circuit, Controls, Edge, Excitation, Moments, Pole};

/// A rising saw of period `period` ticks with its edge off the tick grid.
#[derive(Clone, Copy)]
pub struct Saw {
    pub period: f64,
    pub level: f64,
}

impl Saw {
    pub const OFFSET: f64 = 0.37;

    fn phase(self, t: f64) -> f64 {
        ((t - Self::OFFSET) / self.period).rem_euclid(1.0)
    }

    pub fn tick(self, n: usize, x: &mut Excitation) {
        x.clear();
        let step = 1.0 / self.period;
        let mut phase = self.phase(n as f64);
        x.add_line(self.level * (2.0 * phase - 1.0), self.level * (2.0 * (phase + step) - 1.0));
        let mut t = 0.0;
        while phase + step * (1.0 - t) >= 1.0 {
            t += (1.0 - phase) / step;
            phase = 0.0;
            x.add_edge(Edge { t, jump: -2.0 * self.level, bend: 0.0 });
        }
    }
}

/// The circuit's right-hand side.
pub struct Reference {
    pub circuit: Circuit,
    pub poles: [Pole; 4],
    pub controls: Controls,
    /// Steps per tick. The error falls with the fourth power: 64 are enough for −160 dB or so.
    pub steps: f64,
}

impl Reference {
    fn sign(&self) -> f64 {
        let has = |kind| self.poles.contains(&kind);
        if has(Pole::Low) && has(Pole::High) { 1.0 } else { -1.0 }
    }

    /// The ladder's points for the loop input `u`.
    fn points(&self, u: f64, v: &[f64; 4]) -> [f64; 5] {
        let mut y = [u; 5];
        for p in 0..4 {
            y[p + 1] = match self.poles[p] {
                Pole::Low => v[p],
                Pole::High => y[p] - v[p],
                Pole::Through => y[p],
            };
        }
        y
    }

    fn loop_input(&self, x: f64, v: &[f64; 4]) -> f64 {
        let k = self.sign() * self.controls.resonance;
        let Circuit { feedback_ceiling: c, input_ceiling, compensation, .. } = self.circuit;
        let x = self.controls.gain * input_ceiling * (x / input_ceiling).tanh();
        let excess = |u: f64| u - x - k * c * ((self.points(u, v)[4] - compensation * x) / c).tanh();
        if self.poles.contains(&Pole::Low) {
            return -excess(0.0);
        }
        // bisection on the monotone direct loop
        let (mut low, mut high) = (x - 20.0, x + 20.0);
        for _ in 0..58 {
            let u = 0.5 * (low + high);
            if excess(u) < 0.0 { low = u } else { high = u }
        }
        0.5 * (low + high)
    }

    fn flow(&self, x: f64, v: &[f64; 4]) -> [f64; 4] {
        let y = self.points(self.loop_input(x, v), v);
        let h = self.circuit.headroom;
        [0, 1, 2, 3].map(|p| match self.poles[p] {
            Pole::Through => 0.0,
            _ => {
                let offset = self.circuit.offset[p];
                self.controls.pole[p] * h * (((y[p] - v[p]) / h + offset).tanh() - offset.tanh())
            }
        })
    }

    fn output(&self, x: f64, v: &[f64; 4]) -> f64 {
        let y = self.points(self.loop_input(x, v), v);
        let mixed: f64 = y.iter().zip(self.controls.mix.0).map(|(y, m)| y * m).sum();
        self.circuit.output_ceiling * (mixed / self.circuit.output_ceiling).tanh()
    }

    /// Classical Runge–Kutta between the edges, moments by Simpson's rule.
    pub fn tick(&self, x: &Excitation, v: &mut [f64; 4], out: &mut Moments) {
        let mut begin = 0.0;
        for end in x.edges().iter().map(|e| e.t).chain([1.0]) {
            let steps = ((end - begin) * self.steps).ceil().max(1.0);
            let h = (end - begin) / steps;
            // just inside the piece, so that both ends see its own side of an edge
            let inside = |t: f64| x.value(t.min(end - 1e-13).max(begin + 1e-13));
            let shift =
                |v: &[f64; 4], k: &[f64; 4], h: f64| -> [f64; 4] { [0, 1, 2, 3].map(|p| v[p] + h * k[p]) };
            for i in 0..steps as usize {
                let t = begin + h * i as f64;
                let (x0, x1, x2) = (inside(t), inside(t + h / 2.0), inside(t + h));
                let k1 = self.flow(x0, v);
                let k2 = self.flow(x1, &shift(v, &k1, h / 2.0));
                let k3 = self.flow(x1, &shift(v, &k2, h / 2.0));
                let k4 = self.flow(x2, &shift(v, &k3, h));
                let next = [0, 1, 2, 3].map(|p| v[p] + h / 6.0 * (k1[p] + 2.0 * k2[p] + 2.0 * k3[p] + k4[p]));
                let k5 = self.flow(x2, &next);
                let middle = [0, 1, 2, 3].map(|p| 0.5 * (v[p] + next[p]) + h / 8.0 * (k1[p] - k5[p]));
                for (at, weight, x, v) in
                    [(t, 1.0, x0, &*v), (t + h / 2.0, 4.0, x1, &middle), (t + h, 1.0, x2, &next)]
                {
                    add_moments(out, at, self.output(x, v) * weight * h / 6.0);
                }
                *v = next;
            }
            begin = end;
        }
    }
}

/// Adds the moments of an impulse of `weight` at `t`.
pub fn add_moments(out: &mut Moments, t: f64, weight: f64) {
    let (mut below, mut here) = (0.0, weight);
    for (d, o) in out.iter_mut().enumerate() {
        *o += here;
        let n = d as f64;
        (below, here) = (here, ((2.0 * n + 1.0) * (2.0 * t - 1.0) * here - n * below) / (n + 1.0));
    }
}

/// Complex arithmetic for transfer functions.
pub type C = (f64, f64);
pub fn mul(a: C, b: C) -> C {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}
pub fn inv(a: C) -> C {
    let r = a.0 * a.0 + a.1 * a.1;
    (a.0 / r, -a.1 / r)
}

/// The linear circuit's response at `w` radians per tick.
pub fn transfer(r: &Reference, w: f64) -> C {
    let mut points: [C; 5] = [(1.0, 0.0); 5];
    for p in 0..4 {
        let low = inv((1.0, w / r.controls.pole[p]));
        points[p + 1] = match r.poles[p] {
            Pole::Low => mul(points[p], low),
            Pole::High => mul(points[p], (1.0 - low.0, -low.1)),
            Pole::Through => points[p],
        };
    }
    let k = r.sign() * r.controls.resonance;
    let ahead =
        r.controls.mix.0.iter().zip(points).fold((0.0, 0.0), |s, (m, y)| (s.0 + m * y.0, s.1 + m * y.1));
    let closed = mul(ahead, inv((1.0 - k * points[4].0, -k * points[4].1)));
    let drive = r.controls.gain * (1.0 - k * r.circuit.compensation);
    (closed.0 * drive, closed.1 * drive)
}

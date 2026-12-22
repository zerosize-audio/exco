# The maths of EXCO

Names in *italics* are theorems in [`proofs/ExcoProofs.lean`](proofs/ExcoProofs.lean). A *tick* is one
sample at the filter's rate, and time runs from 0 to 1 across it.

## 1. The circuit

Four cells in series. Cell $p$ has the input voltage $u_p$, the capacitor voltage $v_p$ and the
frequency $\omega_p$ in radians per tick:

$$\dot v_p = \omega_p\,\varphi_p(u_p - v_p), \qquad
\varphi_p(e) = H\left(\tanh\left(\tfrac{e}{H} + \varepsilon_p\right) - \tanh\varepsilon_p\right).$$

$H$ is the headroom and $\varepsilon_p$ the mismatch of the transistor pair, which adds even harmonics.
What a cell passes on depends on its switch:

| `Pole` | passes on |
|---|---|
| `Low` | $y_p = v_p$ |
| `High` | $y_p = u_p - v_p$ |
| `Through` | $y_p = u_p$ |

The next cell gets $u_{p+1} = y_p$. `Through` needs no equations of its own: it is a high-pass with
$\omega_p = 0$ and $v_p = 0$.

The loop closes through the resonance amplifier, which saturates at $F$:

$$x_1(t) = g\,X\tanh\frac{x(t)}{X}, \qquad
u_1 = x_1 \pm k\,F\tanh\frac{y_4 - c\,x_1}{F}.$$

The sign is − if all connected poles are alike and + for every mixture, the signs with which such a
loop can oscillate. $c$ is the compensation: with $c = 1$ and negative feedback, the pass-band keeps its
level as the resonance rises.

The output mixes the five points of the ladder and saturates at $Y$:

$$y = Y\tanh\frac{m_0 u_1 + m_1 y_1 + m_2 y_2 + m_3 y_3 + m_4 y_4}{Y}.$$

All controls ($\omega_p$, $k$, $g$ and $m_i$) move in straight lines across a tick. Any of $H$, $X$, $F$
and $Y$ may be infinite.

There is no frequency warping to undo: $\omega$ is the analog frequency.

## 2. The input

Within a tick, $x(t)$ is a cubic plus edges, each with a time, a jump and a change of slope. The tick is
cut at every edge, so each step sees a smooth input. This is why the method keeps its order on a saw.

## 3. One step

A step of length $\ell$ from $v^0$ uses the four Gauss-Legendre nodes $c_i$ with weights $b_i$ and the
matrix $a_{ij}$:

$$V_{p,i} = v^0_p + \sum_j a_{ij}\,\ell\,\omega_p(c_j)\,\varphi_p(U_{p,j} - V_{p,j}), \qquad
v^1_p = v^0_p + \sum_j b_j\,\ell\,\omega_p(c_j)\,\varphi_p(U_{p,j} - V_{p,j}).$$

The wiring of section 1 holds at every node, with no delay in the loop. The method has order 8, and
$b_i a_{ij} + b_j a_{ji} = b_i b_j$, which gives three properties:

- **Energy.** The change of $\tfrac12 v^2$ is exactly the work that the cell's current does at the nodes
  (*energy_balance*).
- **One solution per cell** at any cutoff, however high (*cell_unique*). For four low-pass poles, the
  closed loop has one solution at most if $k\,(a\zeta)^4 < 1$, where $\zeta$ is the largest angle
  $\ell\omega_p$ and $a = 2/\pi$ (*loop_unique*). At the largest step of section 5, that is $k < 14.8$.
- **Bounded for ever.** Each capacitor stays below a bound set by its input range and largest angle, for
  every setting of the switches and under any modulation (*ladder_bounded*).

## 4. Solving it

The step is a system of 16 equations. Linearised with one slope $s_p$ per cell (the mean of
$\ell\omega_p\varphi_p'$) and one, $\kappa$, for the loop, its matrix is built from the $4\times4$ matrix $A$ and
scalars. In the eigenvectors of $A$ it falls apart into four systems of 4 equations, which are two
conjugate pairs, so two are enough. With an eigenvalue $\lambda$ and the miss $r_p$ of each equation:

$$(1 + \lambda s_p)\,\delta_p = r_p + \lambda s_p\,\delta u_p .$$

This is a ladder of one-pole filters with complex coefficients. Running through it once with an unknown
loop input leaves one scalar equation, which closes it. The cost is that of two complex four-pole
ladders per pass.

- **Start:** the quartic through the last step's start and nodes, continued.
- **Reuse:** the coefficients are kept while no slope has moved by more than 0.01.
- **Stop:** when the last update times the observed rate of convergence is below $1.4\cdot10^{-8}$ of the
  circuit's smallest level.
- **No low-pass in the loop:** the input then goes straight round it. That leaves
  $y = r - kF\tanh(y/F)$ at each node, which Newton's method climbs from below without overshooting
  (*loop_newton_climbs*).

The signals of `examples/accuracy.rs` take 1.0 to 4.5 passes per tick.

$\tanh$ is a ten-level continued fraction up to 2.5 and an exponential above that, within $10^{-12}$. After
the first pass a short series from the last value replaces it if the angle moved by less than 0.01.

## 5. Step size

No pole turns by more than 0.8 radians in a step, so at 96 000 ticks a second steps are cut from 12.2 kHz
up. The error falls with the eighth power, about 48 dB per halving.

A loop with a single low-pass among $n$ connected poles needs more care. It can have a real, growing
solution $e^{\sigma t}$, which runs until the amplifier saturates and can be faster than any pole. With all
poles at the same frequency, in units of which $(\sigma + 1)^n = k\sigma^{n-1}$, it is no faster than
$\sigma \le k - n$ (*runaway_rate_le*). Poles that are spread apart allow more. With the low-pass at
$\omega_1$ and the high-passes at $\omega_2 \dots \omega_n$,

$$k\,\omega_1\sigma^{n-1} = (\sigma + \omega_1)\prod_{p=2}^{n}(\sigma + \omega_p) \ge (\sigma + \omega_1)\,\sigma^{n-1},$$

so $\sigma \le (k - 1)\,\omega_1$, and it comes close to that when the high-passes are far below the low-pass.

In such a loop the runaway counts as a pole with the frequency
$\min\big((k - n + 1)\,\omega_{\max},\ (k - 1)\,\omega_1\big)$, where $\omega_{\max}$ is the fastest pole. Both
cover equal poles. The second is a bound for spread ones too, and saves steps when the low-pass is slow. When
it is not, the first is a compromise between accuracy and cost: the fastest runaways turn further than 0.8 in
a step.

A step that has not converged in 12 passes is done again in two halves, down to 1/64 of the piece. If
even that fails, the voltages are held to the bound of *cell_step_bounded*, which no exact solution
exceeds.

## 6. Back to samples

The output is known at each step's four nodes. Its Legendre moments over the tick,

$$\mu_d = \int_0^1 P_d(2t - 1)\,y(t)\,dt, \qquad d = 0 \dots 15,$$

come from there in one of two ways:

- **A step that fills the tick:** the moments of the cubic through the nodes, in closed form. There are four.
- **A shorter step:** Gauss quadrature of $P_d\,y$ at the nodes, for all sixteen. These are added up over the
  steps.

A sample is the convolution of $y$ with a 32-tick Kaiser-windowed sinc
($\beta = 21$), which in these coordinates is a dot product
([CB-SPMP's specification](https://github.com/zerosize-audio/cb-spmp/blob/main/MATH_SPEC.md), section 1).
A tick that took one step has four moments and skips the other twelve.

A memoryless stage behind the filter is applied at the nodes before the projection. Its harmonics are
integrated with the filter's own.

`Halfband` then halves the rate with 111 coefficients, flat to 5/12 of the host's rate and 138 dB down
from 7/12 on.

## 7. Pitch hold

For a cell driven by $e(t)$, the resistor that would do the same work has the conductance

$$G = \frac{\langle e\,\varphi(e)\rangle}{\langle e^2\rangle},$$

which for a sine is the describing function. $G$ falls as the cell saturates, and the pole falls with it
to $G\omega$. Pitch hold measures $G$ at the solver's nodes, averages it over about two turns of the
pole, and runs the cell at $\omega / G$ (*hold_restores_the_pole*). The cell saturates as before, but its
pole stays put. `Circuit::pitch_hold` blends between the two, and $1/G$ never exceeds 4.

What remains of the sag comes mostly from the harmonics of the resonance amplifier, which shift the
pitch even when the cells are linear.

# The maths of EXCO

Names in *italics* are theorems in [`proofs/`](proofs/README.md). A *tick* is one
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
  $\ell\omega_p$ and $a = 2/\pi$ (*loop_unique*). At the largest step of section 5, that is $k < 1558$.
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
- **Later passes** work on the remainder alone. A pass solves its linear equations exactly, so what is left
  over is what each saturator did beyond its slope:
  $\tanh(\theta + \Delta) - \tanh\theta$ less the slope times $\Delta$. That costs half as much as evaluating the
  equations again, and no digits are lost to large numbers that cancel. It is used once no angle moves by
  more than 0.003, where the series for the difference is good to $0.2\,\Delta^4$.
- **Stop:** when the last update times the rate of convergence is below $10^{-10}$ of the circuit's smallest
  level. The rate is the ratio of the last two updates. After the first pass there is no such ratio, and
  1/40 is assumed, which is more than was ever measured.
- **No low-pass in the loop:** the input then goes straight round it. That leaves
  $y = r - kF\tanh(y/F)$ at each node, which Newton's method climbs from below without overshooting
  (*loop_newton_climbs*).

The signals of `examples/accuracy.rs` take 1.5 to 2.2 passes per step.

$\tanh$ is a quotient of two cubics in $\theta^2$ up to 2.5, within $4\cdot10^{-11}$ of its value, and an
exponential above that. The offsets $\varepsilon_p$ go through the same function, so that silence stays silent.

**Four voices at once.** Nothing in this section depends on which voice an equation belongs to. `Quartet`
solves the equations of four voices with one voice in each lane of a vector, and `Voice` those of one with
one node in each lane. Both are the same code. The voices of a quartet iterate until the last of them has
converged, but each has its own edges, its own steps and its own test for stopping. If no more than two are
awake, `Quartet` solves them as `Voice` does, one after the other. What a voice carries from one step to the next
is the same in both, so it moves over as it is.

## 5. Step size

No pole turns by more than 0.25 radians in a step, so at 96 000 ticks a second steps are cut from 3.8 kHz
up. The error at the end of a step falls with the eighth power of its length, about 48 dB per halving.
`set_max_angle` moves this limit and the ones below. Every step then has to pass the check of section 6,
which may ask for a shorter one.

The poles are not all that moves. A saturator that hears the input directly follows the input's slope, not
the pole's, and its $\tanh$ has poles of its own in the complex plane, at $\pm i\pi/2$. A step that crosses too
much of it at once cannot follow the bend. So two more limits apply:

- **The input** moves the angle of no saturator that it reaches directly by more than 0.4 in a step. Those
  are the input stage and the first cell, the amplifier if the loop has no low-pass or a compensation, and
  the output stage if the mix has a share of a point before the first low-pass.
- **What is heard as it comes.** Behind two low-passes, what a saturator does at high frequencies is all but
  gone. If the mix has a share of a point with fewer than two before it, steps are half as long. In
  addition the angles of the saturators heard there are watched, and a step in which one moves by more
  than 0.5 is done again in two halves. The next step takes the last one's speed into account from the
  start.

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
it is not, the first is a compromise between accuracy and cost: the fastest runaways turn further than 0.25 in
a step.

A step that has not converged in 12 passes, or does not pass the check, is done again in two halves, down to
1/64 of the piece. One that still has not converged is held to the bound of *cell_step_bounded*, which no
exact solution exceeds. `Effort` counts both kinds of steps that could not be made any shorter.

## 6. The check of every step

A step gives a curve $P_p$ for each capacitor, the quartic through its start and its four nodes. The solution
$v_p$ that starts at the same point is not known. But the curves can be put into the circuit's equations, and
how badly they fit bounds how far they are from it:

$$|v_p(t) - P_p(t)| \le \text{bound}_p \quad\text{at every instant } t \text{ of the step}.$$

A step passes if all its bounds are below $10^{-7}$ of the circuit's smallest level (`set_max_error`), 35 nV in
the default circuit. *step_is_accurate* proves the inequality for any curves, however they were found, and for
every circuit, input, movement of the controls and setting of the switches. In this section time $z$ runs from
−1 to 1 over the step.

**1. Series.** The curves, the input and the controls are polynomials. Only the saturators are not. For
$T = \tanh u$, $T' = (1 - T^2)\,u'$, so with the coefficients $t_i$, $u_i$ and $q_i$ of $T$, $u$ and $1 - T^2$

$$t_i = \frac1i\sum_{j=1}^{i} j\,u_j\,q_{i-j}, \qquad q_i = -\sum_{j=0}^{i} t_j t_{i-j} \quad (i > 0).$$

Seven terms are kept. What the finite series $T$ misses of its own equation are the products of terms that
come to the power 6 or more. With $\rho$ the sum of their sizes, $\lambda = \sum_i i\,|u_i|$ and
$\tau = \sum_i |t_i|$, all errors that this makes on the way, and that of $t_0$, come to no more than

$$|T - \tanh u| \le \left(|t_0|\,10^{-10} + \tfrac{\rho}{7}\right)(1 + x + x^2)^8,
\qquad x = \tfrac18(1 + \tau)\lambda \le 1$$

(*IsTanh.close*). The input stage, the resonance amplifier and the four cells are done one after the other. Each
bound takes in those of what it is fed with: $\tanh$ never makes an error larger. In a loop without a low-pass the
amplifier's equation $y + k\tanh y = x$ is solved term by term in the same way.

**2. Drift.** This gives the current along each curve as a polynomial, and its distance from the curve's
slope as another, the mismatch $m$. The method makes $m$ zero at the nodes, up to what the iteration has left. So
$m = M q + r$, where $M = z^4 - \tfrac67 z^2 + \tfrac3{35}$ has its roots there, and $r$ is a tiny cubic.
$M$ is orthogonal to all cubics, so its integrals stay small on the way and end at zero:

$$\left|\int_{-1}^{z} m\right| \le 0.019\,|q_0| + 0.0135\,|q_1| + 0.013\,|q_2|
+ 2|r_0| + \tfrac12|r_1| + \tfrac23|r_2| + \tfrac14|r_3|$$

(*abs_swept_le*). With the error of the series this is the pole's own error $D_p$.

**3. Spread.** Every error moves the currents of its own pole and of those behind it, and round the loop of all.
A pole that turns by $\zeta_p$ passes an error on to its own current at no more than that rate. With $a_p$ the
error in front of the pole and $w_p$ its own mean error over the step,

$$B_p = \zeta_p (a_p + w_p), \qquad w_p = D_p + \tfrac12 B_p, \qquad \text{bound}_p = D_p + B_p$$

where $a_{p+1} = w_p$ behind a low-pass and $a_p + w_p$ behind a high-pass, and $a_1$ is the loop gain times what
the last pole returns. That is linear in $a_1$, so one division closes the loop (*spread_closes*). Errors that
feed on each other like this never exceed that solution (*errors_below_lines*).

The bound grows with the fifth power of a step's length. From the last bound, the next tick knows how many steps
it needs, and few steps are done in vain. In the unit tests, which take longer steps than most, the bound is
typically within 50 times the largest error on the way through the step. At the end of the step, where the next
one starts, the error is much smaller still.

The check needs one evaluation of the circuit, on series instead of numbers, and no iteration. It adds about
half to the time of a step.

## 7. Back to samples

The output is known at each step's four nodes. Its Legendre moments over the tick,

$$\mu_d = \int_0^1 P_d(2t - 1)\,y(t)\,dt, \qquad d = 0 \dots 15,$$

are those of the cubic through these four values. How many are needed depends on the tick:

- **One step fills it:** four, in closed form. The cubic has no others.
- **Several equal steps:** eight, from a table. Without edges the output is smooth across the whole tick, and
  the higher moments are too small to matter.
- **Steps between edges:** all sixteen. $P_{15}$ turns too often in a long step to be integrated at its four
  nodes, so the cubic is evaluated at the nodes of the 8-point Gauss rule, which is exact for
  $P_{12}$ and nearly so for the last three.

A sample is the convolution of $y$ with a 32-tick Kaiser-windowed sinc
($\beta = 21$), which in these coordinates is a dot product
([CB-SPMP's specification](https://github.com/zerosize-audio/cb-spmp/blob/main/MATH_SPEC.md), section 1).
Moments that a tick does not have are skipped there too.

A memoryless stage behind the filter is applied at the nodes before the projection. Its harmonics are
integrated with the filter's own.

`Halfband` then halves the rate with 159 coefficients, flat to 5/12 of the host's rate and 190 dB down
from 7/12 on. The two filters set the floor: whatever the solver does, nothing here is cleaner than about
−190 dB.

## 8. Pitch hold

For a cell driven by $e(t)$, the resistor that would do the same work has the conductance

$$G = \frac{\langle e\,\varphi(e)\rangle}{\langle e^2\rangle},$$

which for a sine is the describing function. $G$ falls as the cell saturates, and the pole falls with it
to $G\omega$. Pitch hold measures $G$ at the solver's nodes, averages it over about two turns of the
pole, and runs the cell at $\omega / G$ (*hold_restores_the_pole*). The cell saturates as before, but its
pole stays put. `Circuit::pitch_hold` blends between the two, and $1/G$ never exceeds 4.

What remains of the sag comes mostly from the harmonics of the resonance amplifier, which shift the
pitch even when the cells are linear.

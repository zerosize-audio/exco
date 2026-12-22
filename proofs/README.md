# Proofs

| | what it is about | tool |
|---|---|---|
| `ExcoProofs.lean` | the discretised filter, over the real numbers | Lean 4.37.1, Mathlib 4.37.1 |
| `StepBound.lean` | the check of every step's accuracy, over the real numbers | the same |
| `anneal/` | `src/verify_targets.rs`, the shipped Rust code | [Google Anneal](https://github.com/google/anneal) 0.2.0-alpha.19 |

Neither Lean file has a `sorry`, and both use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## The filter

| theorem | says |
|---|---|
| `work_of_flow`, `energy_balance` | a step stores exactly the energy that the current delivers at the nodes |
| `cell_unique` | a cell's step equation has at most one solution, at any cutoff |
| `cell_follows`, `loop_unique` | so does the closed loop of four low-pass poles, if `K (a ζ)⁴ < 1` |
| `cell_step_bounded`, `cell_nodes_bounded`, `run_bounded`, `run_output_bounded` | bounds for one cell, over a step and for ever |
| `ladder_bounded` | the whole filter is bounded for ever, for every setting of the pole switches, any input and any movement of the controls |
| `pair_is_cell`, `tanh_firm`, `abs_tanh_lt_one` | the transistor pair is a cell of the kind that the others assume |
| `loop_newton_climbs`, `tanh_le_tangent` | Newton's method for a loop without a low-pass never overshoots |
| `runaway_rate_le` | how fast a loop with a single low-pass can run away, if all its poles have the same frequency |
| `hold_restores_the_pole` | the identity behind pitch hold |

The theorems take three facts about the Gauss tableau as hypotheses. Unit tests in `src/tableau.rs`
check them on the shipped constants, to rounding: `algebraic_stability_is_an_equality`,
`row_sums_stay_below_the_last_node` and `integration_shrinks_by_two_over_pi`.

## The accuracy of a step

Before a step counts, `src/check.rs` works out how far its curves can be from the circuit's exact solution. If
that is more than 10⁻⁷ of the circuit's smallest level, the step is cut in two. `StepBound.lean` proves that what
passes is right.

| theorem | says |
|---|---|
| `Check.step_is_accurate` | **if a step passes, every voltage is within the bound of the exact solution that starts where the step does, at every instant of the step.** For every circuit, number of poles, setting of the switches, input and movement of the controls |
| `Check.spread_closes` | the code's way to close the loop of errors meets what that theorem asks for |
| `IsTanh.close` | the series of a saturator, and what is left out of it |
| `Series.Holds.loop` | the same for the amplifier of a loop without a low-pass |
| `abs_swept_le` | what the mismatch between a curve and its current adds up to |
| `errors_below_lines` | errors that feed on each other stay below the solution of the equations that the code solves |

The structure `Check` holds the numbers that the code computes, and `Check.Passes` the equations and
comparisons with which it does. Each is a line or two of `src/series.rs` or `src/check.rs`. That they agree is for a
reader to see. Unit tests help: `no_curve_is_further_off_than_the_check_says` holds the bound of the Rust code
against an independent integration, for all 81 ways to wire four poles.

The theorem takes one thing as given: that the code's `tanh` is within 10⁻¹⁰ of the real one, relative to its
value. A unit test looks at 40,000 points and finds half of that at most.

Steps of 1/64 of a tick, or of the piece between two edges, are not cut any further. `Effort::unproven` counts
those that did not pass, and about them the theorem says nothing. In the accuracy tests there are none. In the
stress test `wild_modulation_stays_inside_the_proved_bound`, up to 1 % are left.

## To check the files

```sh
cd proofs
lake exe cache get
lake build
```

## The integer code

Anneal verifies the compiler's intermediate code (MIR) of these functions, for every input:

| function | contract |
|---|---|
| `step_count` | 1 to 64 steps, and enough to keep each within its angle |
| `halve` | half a step starts at the same time, and the count never passes 64 |
| `ring_slot` | the slot is below 32 and is the one written `lag + 1` ticks ago |

None of them can panic or overflow. The receipt covers all three bodies with no `sorry`.

```sh
cd proofs/anneal
cargo anneal verify --request helpers/request.json --artifacts /tmp/anneal \
    --overwrite-artifacts --receipt-out receipt_helpers.json
python3 check_receipt.py receipt_helpers.json
```

The proof of `halve` follows the branches of the compiled function, so rewriting it, even to something
equivalent, means redoing that proof.

## What is not proved

- **Rounding.** The Lean theorems are about real numbers. That the `f64` code stays close to them is
  tested, against an independent integration of the circuit and against closed forms. A step's limit of 10⁻⁷
  is about a hundred million times what one rounding does.
- **What the errors of many steps add up to.** Each step starts from where the last one ended, not from the
  exact solution. The circuit forgets old errors unless it oscillates, but the proof is about one step at a
  time.
- **That the iteration converges.** The code checks it at every step and falls back to smaller ones.
- **Uniqueness of the closed loop for other wirings** than four low-pass poles. The bounds hold for all.
- **The way back to samples, and with it aliasing.** The output between a step's nodes is taken to be a cubic,
  and the filters behind it have a finite stop-band. The dB figures are measurements.
- **The method's order.** Order 8 is a classical result about Gauss methods. Nothing here depends on it.
- **The SIMD code** in `src/simd.rs`. Tests compare the backends.
- **The link from MIR to the final machine code**, which Anneal leaves open for now.

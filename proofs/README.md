# Proofs

| | what it is about | tool |
|---|---|---|
| `ExcoProofs.lean` | the discretised filter, over the real numbers | Lean 4.37.1, Mathlib 4.37.1 |
| `anneal/` | `src/verify_targets.rs`, the shipped Rust code | [Google Anneal](https://github.com/google/anneal) 0.2.0-alpha.19 |

## The filter

`ExcoProofs.lean` has no `sorry`, and uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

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

To check the file:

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
  tested, against an independent integration of the circuit and against closed forms.
- **That the iteration converges.** The code checks it at every step and falls back to smaller ones.
- **Uniqueness of the closed loop for other wirings** than four low-pass poles. The bounds hold for all.
- **Accuracy and aliasing.** Order 8 is a classical result about Gauss methods. The dB figures are
  measurements.
- **The SIMD code** in `src/simd.rs`. Tests compare the backends.
- **The link from MIR to the final machine code**, which Anneal leaves open for now.

# Changelog

This project follows [semantic versioning](https://semver.org). Before 1.0, a new minor version may break
the API.

## Unreleased

- `Quartet`: four voices computed together, a voice in each lane of a vector. Each has its own circuit,
  switches, controls, input and stage, and sounds as it does alone. With AVX2, a voice in a quartet takes
  about 60 % of the time of a `Voice`. On Apple silicon it is about 85 %. CPUs with AVX-512VL also use its 32 registers.
- **Much more accurate by default, and slower.** The default step is a third as long, the equations are solved to
  1e-10, a fast or loud input takes shorter steps, and so does a filter whose output has not passed two
  low-passes. High cutoffs take up to twice as long, low ones as long as before. `set_max_angle(0.8)` gives
  back most of the old speed.
- The solver is compiled once, in this crate, and no longer again for each stage and block length of the
  crates that use it. An unoptimised program with optimised dependencies now runs it at nearly full speed. In
  a build without any optimisation it needs less than 100 KB of stack, where it needed 360 KB.
- `Halfband` has 159 coefficients instead of 111 and a stop-band of −190 dB instead of −138. Its delay grows
  from 27.5 to 39.5 host samples: use `Halfband::DELAY`.
- `Effort::passes` counts the passes of all four voices together in a quartet.
- A loop with a single low-pass takes fewer steps if that low-pass is slow, with no loss of accuracy that
  matters.
- `MATH_SPEC.md` says how fast such a loop can run away when its poles are spread apart, and how the
  moments of a short step are found.
- The comparison gives the other filters 64-bit samples where they can use them, oversamples them by up to
  16, and measures how far each filter is from its own circuit.

## 0.1.0 (2026-12-22)

First release.

- `Voice`: one to four saturating poles in a saturating loop, solved in continuous time, with one projection to
  samples.
- `Pole`: each pole is a low-pass, a high-pass or disconnected. `Mix` blends the five points of the
  ladder and may move at audio rate.
- `Circuit`: headroom, mismatch, ceilings, pass-band compensation and pitch hold.
- `Stage`, `Vca`: circuits behind the filter that share its anti-aliasing.
- `Excitation`, `Sampled`, `Halfband`: the ways in and out.
- AVX2, NEON and portable backends.
- Lean 4 proofs of the discretised filter and an Anneal receipt for its integer code.

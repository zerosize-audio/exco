# Changelog

This project follows [semantic versioning](https://semver.org). Before 1.0, a new minor version may break
the API.

## Unreleased

- A loop with a single low-pass takes fewer steps if that low-pass is slow, down to a quarter, with no
  loss of accuracy that matters.
- `MATH_SPEC.md` says how fast such a loop can run away when its poles are spread apart, and how the
  moments of a short step are found.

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

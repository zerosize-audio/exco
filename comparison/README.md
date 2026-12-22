# The comparison

Measures EXCO beside the ladder filters of other open-source projects. The results are in the
[main README](../README.md#beside-other-filters).

```sh
./fetch.sh                                                    # the other filters, about 40 MB
RUSTFLAGS="-C target-cpu=native" cargo run --release          # tables, a few minutes
RUSTFLAGS="-C target-cpu=native" cargo run --release -- csv out
```

It needs a C++20 compiler. `fetch.sh` gets each project at a fixed commit, straight from its own
repository. They keep their own licences (AGPL-3.0, GPL-3.0, MIT and others), and none of their code is
part of EXCO or of this repository.

## What is done to each filter

1. It runs at 48 kHz as shipped, with its own internal oversampling if it has any, and once more at
   192 kHz as if inside an ideal 4× oversampler. The cost of that oversampler is not counted.
2. The resonance is raised until its small-signal peak stands 12 dB above the level at DC.
3. The drive is raised until a sine at a sixth of the cutoff comes out with 10 % distortion (harmonics 2
   to 5). `THD=0.03` in the environment sets another target.
4. A saw goes in, ideally band-limited: the best input that any oscillator could deliver. EXCO gets the
   same saw as a continuous waveform, because that is how it is used.
5. Aliasing is all power from 20 Hz to 20 kHz that is not on a harmonic. The saw has a whole number of
   periods in the 65 536 samples, so no window is needed.

For the tuning, the resonance is set once, for a 24 dB peak at 1 kHz, and stays there while the cutoff
moves. The drift is counted from the value at 100 Hz, since not everyone defines the cutoff alike.

Times are for one voice, the best of five runs. VCV's and Surge's filters compute four voices at once and
take the same time for all four.

## What is left out

- Filters without saturation, which have nothing to alias.
- Surge XT's port of OB-Xd: it saturates only in the feedback path, and never reaches 10 % distortion.

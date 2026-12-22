# The comparison

Measures EXCO beside the ladder filters of other open-source projects. The results are in the
[main README](../README.md#beside-other-filters).

```sh
./fetch.sh                                                    # the other filters, about 40 MB
RUSTFLAGS="-C target-cpu=native" cargo run --release          # tables, about half an hour
RUSTFLAGS="-C target-cpu=native" cargo run --release -- csv out
```

It needs a C++20 compiler. `fetch.sh` gets each project at a fixed commit, straight from its own
repository. They keep their own licences (AGPL-3.0, GPL-3.0, MIT and others), and none of their code is
part of EXCO or of this repository.

## What is done to each filter

1. It runs at 48 kHz as shipped, with its own internal oversampling if it has any, and again at 192 and
   768 kHz, as if inside an ideal 4× and 16× oversampler. The cost of that oversampler is not counted.
2. The resonance is raised until its small-signal peak stands 12 dB above the level at DC.
3. The drive is raised until a sine at a sixth of the cutoff comes out with 10 % distortion (harmonics 2
   to 5). `THD=0.03` in the environment sets another target.
4. A saw goes in, ideally band-limited: the best input that any oscillator could deliver. EXCO gets the
   same saw as a continuous waveform, because that is how it is used.
5. Aliasing is all power from 20 Hz to 20 kHz that is not on a harmonic. The saw has a whole number of
   periods in the 65 536 samples, so no window is needed.

The distance from the own circuit takes the resonance and drive found at 16× (for EXCO at 1×), leaves all
knobs where they are, and runs the same saw at 1×, 4×, 16× and 64×. The spectra up to 20 kHz are subtracted
from that at 64×, as complex numbers. A constant delay is no error, so the best one is taken out first. The
64× run stands for the circuit itself. It is not quite there, so the errors at 16× are really a little larger.
EXCO is also compared with an independent solution of its equations, in
[`examples/accuracy.rs`](../examples/accuracy.rs).

For the tuning, the resonance is set once, for a 24 dB peak at 1 kHz, and stays there while the cutoff
moves. The drift is counted from the value at 100 Hz, since not everyone defines the cutoff alike.

Times are per voice and per sample at 48 kHz on one core, the best of 25 runs at 1× and 5 at 4×. A filter that
computes four voices at once, as VCV's, Surge's and EXCO's `Quartet` do, is given four and its time is
divided by four. The two rows of EXCO get the exact waveform at two ticks per sample. Oversampling that has
no point.

`ONLY=JUCE` in the environment measures only filters with that in their name.

## 32 bits and 64

Every signal is recorded in 64 bits. That matters below −150 dB, where the rounding of a 32-bit sample is
louder than what is left of the aliasing. So the filters that compute in 64 bits get their samples in 64 bits
here, although their projects pass them around in 32: Huovilainen's, D'Angelo and Välimäki's, and FunDSP's. As
their users get them, they end at about −165 dB, however high the rate. VCV's, Surge's, JUCE's and DaisySP's
filters compute in 32 bits and run as they are.

## What is left out

- Filters without saturation, which have nothing to alias.
- Surge XT's port of OB-Xd: it saturates only in the feedback path, and never reaches 10 % distortion.

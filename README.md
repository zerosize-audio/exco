![EXCO: Exact-Event Collocation Filter. The title beside a painting of jugs, a black pot, a white bowl and a green fruit](docs/banner.jpg)

# EXCO

[![CI](https://github.com/zerosize-audio/exco/actions/workflows/ci.yml/badge.svg)](https://github.com/zerosize-audio/exco/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

EXCO (*exact-event collocation*) is a nonlinear filter with one to four poles for synthesizers, written in
Rust. Its saturating cells sit in a saturating resonance loop, as in the classic OTA filters. Each of the
four can be a low-pass or a high-pass with its own cutoff, or be disconnected, and every control can move
at audio rate.

Most digital filters sample the input, saturate the samples, and then fight the aliasing that this
causes. EXCO samples once, at the very end:

1. **The oscillators hand over their waveform.** Each tick is a curve plus the edges of saws and pulses
   at their exact times. The saturating cells hear the same sharp edges as in a circuit.
2. **The circuit is solved between the edges** by Gauss-Legendre collocation of order 8. All poles
   and the loop are solved together, with no unit delay and no frequency warping. Every step works out how
   far it can be from the exact solution, and is made shorter if that is more than −140 dB. A
   [Lean proof](proofs/README.md#the-accuracy-of-a-step) shows that it is right about that.
3. **What follows the filter runs in continuous time too.** A saturating VCA is evaluated at the solver's
   own nodes and needs no oversampling of its own.
4. **One projection makes the samples.** It is the only place where the signal could alias.

It is the sibling of [CB-SPMP](https://github.com/zerosize-audio/cb-spmp), an oscillator built on the
same idea: CB-SPMP makes the exact waveform, and EXCO filters it.

**Listen:** [exco-demo.mp3](docs/audio/exco-demo.mp3) has a bass line (0:00), chords (0:08), a morph from
low-pass to high-pass and phaser (0:17), cutoff FM at audio rate (0:25), and a melody on the
self-oscillating filter without (0:32) and with (0:36) pitch hold. It is dry, straight from
[`examples/listen.rs`](examples/listen.rs).

## Use

```toml
[dependencies]
exco = { git = "https://github.com/zerosize-audio/exco" }
```

```rust
use exco::{Circuit, Controls, Edge, Excitation, Halfband, Mix, Pole, Vca, Voice, per_tick};

const TICK_RATE: f64 = 96_000.0; // two ticks per sample at 48 kHz

let mut voice = Voice::new(Circuit::default(), [Pole::Low; 4]);
let mut vca = Vca::new(1.5, 1.5, 0.0);
let mut halfband = Halfband::new();
let mut input = [Excitation::default(), Excitation::default()];
let (mut phase, step) = (0.0, 220.0 / TICK_RATE);

for _ in 0..480 {
    // a 220 Hz saw, edges and all
    for tick in &mut input {
        tick.clear();
        tick.add_line(2.0 * phase - 1.0, 2.0 * (phase + step) - 1.0);
        phase += step;
        if phase >= 1.0 {
            phase -= 1.0;
            tick.add_edge(Edge { t: 1.0 - phase / step, jump: -2.0, bend: 0.0 });
        }
    }
    // where the controls arrive at the end of this sample
    vca.ramp_to(0.8);
    let controls = Controls {
        pole: [per_tick(1_000.0, TICK_RATE); 4],
        resonance: 3.5,
        mix: Mix::LOW_PASS_24,
        ..Controls::default()
    };
    let [older, newer] = voice.process(&input, &controls, &vca);
    let sample = halfband.push(older, newer);
    assert!(sample.abs() < 1.6);
}
```

The audio path never allocates. It uses AVX2 and FMA where the CPU has them, with the 32 registers of
AVX-512VL if there are any, NEON on ARM, and plain Rust elsewhere. There are no dependencies.

In a debug build, optimise at least the dependencies, or the filter is about 60 times slower. It runs at nearly
full speed if your own code is not optimised:

```toml
[profile.dev.package."*"]
opt-level = 3
```

### Four voices at once

A polyphonic synthesizer should use `Quartet`. It solves the circuits of four voices together, with a voice
in each lane of every vector:

```rust
use exco::{Circuit, Controls, Excitation, Pole, Quartet, Vca, per_tick};

let mut quartet = Quartet::new([Circuit::default(); 4], [[Pole::Low; 4]; 4]);
let vcas = [Vca::new(1.5, 1.5, 0.0); 4];
let input: [[Excitation; 2]; 4] = Default::default();
let controls = Controls { pole: [per_tick(1_000.0, 96_000.0); 4], ..Controls::default() };
let samples: [[f64; 2]; 4] = quartet.process(input.each_ref(), &[controls; 4], &vcas);
```

Each voice keeps its own circuit, switches, controls, input and stage, and sounds as it would alone: the
tests hold the two within 5e-8 of each other, or 1e-6 with pitch hold. The four take as many steps as the busiest of them, so put
voices with similar cutoffs together if you can choose. While only one or two of them are awake, a quartet
computes each by itself, because that is faster, and it changes over without a trace in the sound. So let voices
`sleep` when their notes have ended.

How much that saves depends on the CPU. A `Voice` uses SIMD too, for the four instants of a step. With the
wide vectors of AVX2, a quartet makes much better use of them. ARM's are half as wide, and one voice nearly
fills them. One tick of the lead sound below takes, for each voice:

| CPU | `Voice` | `Quartet` |
|---|---|---|
| 2.3 GHz Xeon with AVX-512VL | 670 ns | 372 ns |
| GitHub's x86-64 server | 1030 ns | 725 ns |
| GitHub's ARM server | 1407 ns | 1210 ns |

### The parts

| type | what it is for |
|---|---|
| `Voice` | one voice's filter. It takes blocks of any number of ticks, so the modulators can run at the host's rate, the filter's, or anything between |
| `Quartet` | four voices' filters, computed together |
| `Pole` | a low-pass, a high-pass or disconnected, set for each of the four separately. That gives filters with one to four poles, in 80 combinations |
| `Mix` | how much of each point of the ladder is heard: low-pass, band-pass, high-pass, notch and phaser from the same four poles, and every blend of them |
| `Circuit` | the soldered parts: headroom, transistor mismatch, ceilings, pass-band compensation, pitch hold. Any level may be infinite, for a clean filter |
| `Excitation` | what the filter hears: polynomials and edges |
| `Sampled` | draws a stream of samples on an `Excitation`, for wavetables and external audio |
| `Stage`, `Vca` | circuits behind the filter. Write your own in a few lines |
| `Halfband` | brings the output from two samples per host sample to one |

### Which circuit

| | `Circuit` | poles and mix |
|---|---|---|
| A switchable OTA filter, like the JoMoX SunSyn's in [Sunbox](https://github.com/zerosize-audio/sunbox) | the defaults, with a few hundredths of `offset` | four `Low` or `High` switches, `Mix::behind(4)` or `Mix::behind(2)` |
| A CEM3396, like the Evolver's in [Bluebox](https://github.com/zerosize-audio/bluebox) | `headroom` $2V_T$, `compensation` 1, infinite input and output ceilings | four `Low` and any `Mix`, or `Through` twice for its 2-pole mode |
| A clean filter | `Circuit::LINEAR`, with a finite `feedback_ceiling` if it is to oscillate | any |

Set up like the second row, EXCO follows Bluebox's own component-level model of that chip to between −42
and −55 dB below self-oscillation. The rest is mostly the chip's Early effect, which EXCO does not
model.

## Beside other filters

These are the ladder filters that other open-source projects ship, each at a fixed commit. They model
different circuits, so their sounds are not compared. What is compared is how well each one does its own
job, and for that they are all put to the same work: a resonance that peaks 12 dB above DC, and enough
drive for 10 % distortion.

**Of the eight, EXCO is by far the closest to its own circuit.** An analog circuit has no sample rate. A
digital model of one does, and the higher it is, the closer the model gets. So each filter is compared with
itself at 64 times the rate, with all its knobs in the same place. The difference holds everything that the
sample rate does to the sound: aliasing, wrong tuning, a bent response and wrong distortion.

![Left: distance from the own circuit against time per voice and sample. EXCO is at −206 dB, all others are between 0 and −63 dB, even oversampled 16 times. Right: how far the resonant peak drifts from the cutoff between 100 Hz and 16 kHz](docs/tradeoff.png)

Distance from its own circuit from 20 Hz to 20 kHz, in dB relative to the signal, for three saws:

| filter | 220 Hz at 1.5 kHz | 1.76 kHz at 6 kHz | 3.52 kHz at 12 kHz | 4× oversampled | 16× oversampled |
|---|---|---|---|---|---|
| **EXCO** | **−211** | **−206** | **−214** | | |
| [DaisySP](https://github.com/electro-smith/DaisySP) `LadderFilter` | −51 | −32 | −22 | −68 / −50 / −44 | −81 / −63 / −58 |
| [Surge XT](https://github.com/surge-synthesizer/sst-filters) Vintage Ladder | −39 | −22 | −15 | −53 / −36 / −30 | −67 / −50 / −45 |
| [JUCE](https://github.com/juce-framework/JUCE) `LadderFilter` | −43 | −18 | −7 | −54 / −41 / −31 | −67 / −53 / −48 |
| [VCV Fundamental](https://github.com/VCVRack/Fundamental) VCF | −29 | −18 | −11 | −42 / −30 / −24 | −56 / −44 / −37 |
| Huovilainen, as in Csound ([MoogLadders](https://github.com/ddiakopoulos/MoogLadders)) | −29 | −20 | −16 | −41 / −31 / −26 | −55 / −44 / −38 |
| D'Angelo and Välimäki ([MoogLadders](https://github.com/ddiakopoulos/MoogLadders)) | −16 | −4 | 0 | −31 / −17 / −9 | −46 / −33 / −26 |
| [FunDSP](https://github.com/SamiPerttu/fundsp) `moog` | −2 | 0 | −1 | −5 / −3 / −4 | −11 / −10 / −10 |

**Aliasing** alone is everything between the harmonics:

| filter | 220 Hz at 1.5 kHz | 1.76 kHz at 6 kHz | 3.52 kHz at 12 kHz | 4× oversampled | 16× oversampled |
|---|---|---|---|---|---|
| **EXCO** | **−225** | **−224** | **−219** | | |
| VCV Fundamental | −75 | −71 | −67 | −121 / −126 / −130 | −115 / −121 / −124 |
| Surge XT | −44 | −30 | −22 | −94 / −79 / −78 | −123 / −116 / −111 |
| JUCE | −49 | −35 | −29 | −103 / −83 / −74 | −113 / −97 / −91 |
| DaisySP | −53 | −36 | −28 | −104 / −86 / −77 | −128 / −133 / −136 |
| Huovilainen | −42 | −28 | −23 | −95 / −81 / −80 | −287 / −290 / −304 |
| D'Angelo and Välimäki | −45 | −41 | oscillates | −98 / −98 / −119 | −291 / −304 / −310 |
| FunDSP | −166 | −46 | −25 | −309 / −249 / −137 | −305 / −310 / −312 |

![Spectra of a 1.76 kHz saw through a 6 kHz low-pass at 48 kHz. EXCO shows only harmonics down to −234 dB up to 20 kHz; VCV Fundamental has aliases up to −78 dB, JUCE to −40 dB and Surge XT to −34 dB](docs/spectra.png)

*A 1.76 kHz saw into a 6 kHz low-pass, each filter at 48 kHz as shipped. The two orange lines above
20 kHz in EXCO's spectrum are where the half-band filter has not closed yet.*

As shipped, EXCO has the least. Inside an ideal 16× oversampler, three of the others have even less, and
FunDSP's in two of the tests at 4×. Nobody can hear or record that difference: a 24-bit converter ends at
−144 dB. What the oversampler does not mend is the first table.

EXCO is also the only one of the eight whose resonance stays where the knob puts it. From 100 Hz to 15 kHz
its peak moves by 0.1 cents and its height by 0.3 dB.

**What it costs.** At 48 kHz a sample takes 1280 ns for a voice alone and 730 ns for one in a quartet, 6.1 and
3.5 % of a core of a 2.3 GHz Xeon. As shipped, the others take 15 to 254 ns. If their accuracy is enough for
your sound, that is the better deal: a filter can be far from its circuit and still sound good, and nothing
here says which one sounds best.

Between a third and a half of that is the check of every step. If EXCO is too slow, call
`set_max_error(f64::INFINITY)` to do without it. The figures in these tables hardly change, but nothing vouches for
other settings any more. With `set_max_angle(0.8)` as well, high cutoffs take fewer steps and alias more.

[`comparison/`](comparison) has the harness, the exact commits and the settings. No commercial plugin was
measured.

## Close to its circuit

The table above compares EXCO with itself. This one compares it with a reference that shares nothing with
its method: classical Runge-Kutta at 256 steps per tick, restarted at each edge.

| signal | error | aliasing | a tick, alone | in a quartet |
|---|---|---|---|---|
| bass, 221 Hz into a 1 kHz low-pass | −201 dB | −223 dB | 267 ns | 145 ns |
| driven, 221 Hz into a 2 kHz low-pass | −202 dB | −226 dB | 296 ns | 159 ns |
| lead, 1.76 kHz into a 6 kHz low-pass | −203 dB | −217 dB | 670 ns | 372 ns |
| top, 3.52 kHz into a 15 kHz low-pass | −202 dB | −206 dB | 1372 ns | 767 ns |
| two low and two high poles, 441 Hz at 4 kHz | −199 dB | −216 dB | 533 ns | 318 ns |
| four high poles, 441 Hz at 2 kHz | −200 dB | −198 dB | 1037 ns | 440 ns |
| high-pass mix of a low-pass, 441 Hz at 2 kHz | −193 dB | −193 dB | 566 ns | 317 ns |

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release --example accuracy
```

These are measurements of seven settings. What is certain about all others is in
[What is proved](#what-is-proved): no step is off by more than −140 dB. The measured errors are far smaller,
because a step's error is largest on the way and almost gone at its end.

"Error" means distance from the equations in [MATH_SPEC.md](MATH_SPEC.md). How close those are to a
given piece of hardware depends on the constants in `Circuit`, which have to be measured.

Controls ramp in straight lines between blocks. If they arrive once per host sample, a modulator near
1 kHz is followed to about −56 dB. Give them at every tick and the error falls by another 12 dB.

## Pitch hold

A self-oscillating ladder goes flat as its cells saturate: at full resonance, by 2.5 semitones in the
default circuit. `Circuit::pitch_hold` divides each cell's bias by that cell's own large-signal gain, so
the pole stays where the knob put it at any level.

| oscillating at 880 Hz | circuit | pitch hold |
|---|---|---|
| four low poles, resonance 7.5 | −251 cents | −17 cents |
| four high poles, resonance 7.5 | −211 cents | −22 cents |
| two low and two high, resonance 7.5 | −228 cents | −36 cents |

It is off by default, because the circuit has no such thing.

## What is proved

[`proofs/`](proofs/README.md) has Lean 4 proofs that the discretised filter balances its energy and stays
bounded for ever, for every setting of the switches and under any modulation. For four low-pass poles
they also show that the closed loop has only one solution. The integer code behind its loops and ring
buffer is verified with Google Anneal on the compiler's own intermediate code.

**Every step is proved accurate as it is made.** The filter puts the curves of a step into the circuit's
equations and works out a bound for their distance from the exact solution. A step that could be off by more than
10⁻⁷ of the circuit's smallest level (−140 dB) at any instant is cut in two. The proof says that the bound holds
for every circuit, every setting of the switches, every input and every movement of the controls. So the accuracy does
not rest on having tried the right settings.

It is about one step at a time and about real numbers. Rounding, what the errors of many steps add up to, and the
way back to samples are measured, not proved. The [proofs' page](proofs/README.md) lists all that is open.

Steps are cut down to 1/64 of a tick and no further. `Effort::unproven` counts those that did not pass even
then. There were none in the measurements on this page. In a stress test that throws every control and a far too
loud input about at random in every tick, up to 1 % of them are left.

## Where it comes from

Solving a circuit in continuous time over short frames and sampling only the result is due to Rémy
Müller and Thomas Hélie. Their [2017 paper](https://hal.science/hal-01550618) does it at order 2 for a
sampled input, and Müller's [2021 thesis](https://theses.hal.science/tel-03783502) goes on to methods
of higher order. We know the thesis from its abstract only. The projection kernel is
[CB-SPMP's](https://github.com/zerosize-audio/cb-spmp).

We found no earlier description of these parts, or of the four together:

- edges at exact times going into a nonlinear filter, with the solver restarted at each one;
- the ladder's 16 equations split into two complex ladders with one scalar equation each, which makes
  order 8 affordable per voice;
- a following nonlinear stage evaluated at the solver's nodes and sharing its one projection;
- pitch hold.

This rests on a literature search, and the thesis is the first place to look for a counterexample. If you
know of one, please open an issue.

## Status

EXCO is new, and its API may still change before 1.0. It needs Rust 1.89 or newer.

```sh
cargo test --release
```

## Credits

The painting on the banner and the social card is by **Anatoliy Griaznov**.

The code is under the [MIT license](LICENSE).

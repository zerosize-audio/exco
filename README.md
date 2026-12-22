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
   and the loop are solved together, with no unit delay and no frequency warping.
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

The audio path never allocates. It uses AVX2 and FMA where the CPU has them, NEON on ARM, and plain Rust
elsewhere. There are no dependencies.

### The parts

| type | what it is for |
|---|---|
| `Voice` | one voice's filter. It takes blocks of any number of ticks, so the modulators can run at the host's rate, the filter's, or anything between |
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
different circuits, so their sounds are not compared. What is measured is what no circuit does: aliasing,
and a cutoff that drifts from where it was set. For that they are all put to the same work: a resonance
that peaks 12 dB above DC, and enough drive for 10 % distortion.

![Spectra of a 1.76 kHz saw through a 6 kHz low-pass at 48 kHz. EXCO shows only harmonics down to −190 dB up to 21 kHz; VCV Fundamental has aliases up to −78 dB, JUCE to −40 dB and Surge XT to −34 dB](docs/spectra.png)

*A 1.76 kHz saw into a 6 kHz low-pass, each filter at 48 kHz as shipped. The two orange lines above
20 kHz in EXCO's spectrum are where the half-band filter has not closed yet.*

Everything between the harmonics from 20 Hz to 20 kHz, in dB relative to the signal:

| filter | 220 Hz at 1.5 kHz | 1.76 kHz at 6 kHz | 3.52 kHz at 12 kHz | the same inside a 4× oversampler |
|---|---|---|---|---|
| **EXCO** | **−153** | **−153** | **−129** | |
| [VCV Fundamental](https://github.com/VCVRack/Fundamental) VCF | −75 | −71 | −67 | −121 / −126 / −130 |
| [Surge XT](https://github.com/surge-synthesizer/sst-filters) Vintage Ladder | −44 | −30 | −22 | −94 / −79 / −78 |
| [JUCE](https://github.com/juce-framework/JUCE) `LadderFilter` | −49 | −35 | −29 | −103 / −83 / −74 |
| [DaisySP](https://github.com/electro-smith/DaisySP) `LadderFilter` | −53 | −36 | −28 | −104 / −86 / −77 |
| Huovilainen, as in Csound ([MoogLadders](https://github.com/ddiakopoulos/MoogLadders)) | −42 | −28 | −23 | −95 / −81 / −80 |
| D'Angelo and Välimäki ([MoogLadders](https://github.com/ddiakopoulos/MoogLadders)) | −45 | −41 | oscillates | −98 / −98 / −119 |
| [FunDSP](https://github.com/SamiPerttu/fundsp) `moog` | −152 | −46 | −25 | −159 / −157 / −137 |

![Left: aliasing against time per sample for each filter, as shipped and oversampled. Right: how far the resonant peak drifts from the cutoff between 100 Hz and 16 kHz](docs/tradeoff.png)

Of these eight filters at 48 kHz as shipped, EXCO has the least aliasing, and it is the only one whose
resonance stays in tune up to 15 kHz. That is all these measurements show: inside a 4× oversampler,
FunDSP's filter aliases even less, and nobody has compared how they sound.

**What it costs.** One voice of EXCO takes 533 ns per sample at 48 kHz on a 2.3 GHz Xeon, about 2.6 % of
a core. As shipped, the others take 16 to 276 ns. Four of the seven stay cheaper even inside a 4×
oversampler, and VCV's and Surge's code computes four voices in the time shown. If their aliasing at 4× is
low enough for you and the drift in the right-hand panel does not matter, that is the better deal.

**What it buys.** The resonance stays where the knob puts it: from 100 Hz to 15 kHz its peak moves by
0.1 cents and its height by 0.3 dB. Nothing has to be tuned by hand, and nothing starts to
oscillate on the way up. Oversampling by 4 moves the others' curves up by two octaves.

[`comparison/`](comparison) has the harness, the exact commits and the settings.

## Close to its circuit

How well the equations are solved is a separate question. The reference integrates them with classical
Runge-Kutta at 64 steps per tick, restarted at each edge, and shares nothing with EXCO's method:

| signal | error | one tick | solver passes |
|---|---|---|---|
| bass, 221 Hz into a 1 kHz low-pass | −173 dB | 146 ns | 1.03 |
| driven, 221 Hz into a 2 kHz low-pass | −185 dB | 137 ns | 1.14 |
| lead, 1.76 kHz into a 6 kHz low-pass | −153 dB | 221 ns | 2.23 |
| top, 3.52 kHz into a 15 kHz low-pass | −141 dB | 438 ns | 4.52 |
| two low and two high poles, 441 Hz at 4 kHz | −173 dB | 173 ns | 1.74 |
| four high poles, 441 Hz at 2 kHz | −151 dB | 304 ns | 2.03 |
| high-pass mix of a low-pass, 441 Hz at 2 kHz | −170 dB | 262 ns | 1.72 |

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release --example accuracy
```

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
buffer is verified with Google Anneal on the compiler's own intermediate code. The page also says what
is not proved, above all the floating-point rounding.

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

EXCO is new, and its API may still change before 1.0. It needs Rust 1.89 or newer. Next on the list is
solving several voices in one instruction stream.

```sh
cargo test --release
```

## Credits

The painting on the banner and the social card is by **Anatoliy Griaznov**.

The code is under the [MIT license](LICENSE).

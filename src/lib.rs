//! A nonlinear synthesizer filter with one to four poles, solved in continuous time.
//!
//! EXCO stands for *exact-event collocation*. The filter hears the oscillators' continuous
//! waveform, with every edge at its exact time. Between the edges it solves the circuit's
//! differential equations by 8th-order Gauss–Legendre collocation, all poles and the
//! resonance loop together. The signal is sampled once, at the very end.
//!
//! # Where to start
//!
//! - [`Voice`] is what a synthesizer uses: a filter, its control ramps and its output samples.
//! - [`Excitation`] is what it hears: curves, plus edges at exact times. [`Sampled`] draws a
//!   stream of samples on it.
//! - [`Circuit`] holds the parts that are soldered in, [`Controls`] the ones that move.
//! - [`Mix`] chooses the response, and can morph between responses at audio rate.
//! - [`Stage`] puts a circuit of your own behind the filter without aliasing. [`Vca`] is one.
//! - [`Halfband`] brings the output down to the host's rate.
//!
//! [`Filter`] and [`Projector`] are the two halves of a [`Voice`], for engines that want to
//! work with a tick's Legendre moments themselves.
//!
//! # Ticks
//!
//! The filter runs in *ticks*. A tick is one sample at the filter's rate, which is normally twice
//! the host's. Time runs from 0 to 1 across a tick, and frequencies are in radians per tick: see
//! [`per_tick`].
//!
//! # Example
//!
//! ```
//! use exco::{Circuit, Controls, Edge, Excitation, Halfband, Pole, Vca, Voice, per_tick};
//!
//! const HOST_RATE: f64 = 48_000.0;
//! const TICK_RATE: f64 = 2.0 * HOST_RATE;
//!
//! let mut voice = Voice::new(Circuit::default(), [Pole::Low; 4]);
//! let mut vca = Vca::new(1.5, 1.5, 0.0);
//! let mut halfband = Halfband::new();
//! let mut input = [Excitation::default(), Excitation::default()];
//!
//! // a 220 Hz saw through a 1 kHz low-pass
//! let (mut phase, step) = (0.0, 220.0 / TICK_RATE);
//! for _ in 0..1_000 {
//!     for tick in &mut input {
//!         tick.clear();
//!         tick.add_line(2.0 * phase - 1.0, 2.0 * (phase + step) - 1.0);
//!         phase += step;
//!         if phase >= 1.0 {
//!             phase -= 1.0;
//!             tick.add_edge(Edge { t: 1.0 - phase / step, jump: -2.0, bend: 0.0 });
//!         }
//!     }
//!     vca.ramp_to(0.8);
//!     let controls = Controls {
//!         pole: [per_tick(1_000.0, TICK_RATE); 4],
//!         resonance: 3.5,
//!         ..Controls::default()
//!     };
//!     let [older, newer] = voice.process(&input, &controls, &vca);
//!     let sample = halfband.push(older, newer);
//!     assert!(sample.abs() < 1.6);
//! }
//! ```
#![allow(clippy::inline_always)] // the solver must inline into its `#[target_feature]` entry point
#![allow(clippy::needless_range_loop)] // poles and lanes index several arrays at once
#![allow(clippy::cast_precision_loss)] // only small table indices are converted
#![allow(clippy::many_single_char_names)] // the names of the maths
#![allow(clippy::return_self_not_must_use)] // lane arithmetic
#![allow(clippy::neg_cmp_op_on_partial_ord)] // `!(a < b)` sends a NaN the safe way

mod check;
mod circuit;
mod excitation;
mod field;
mod filter;
mod halfband;
mod ladder;
mod projector;
mod series;
pub mod simd;
mod stage;
mod tableau;
mod tanh;
#[doc(hidden)]
pub mod verify_targets;
mod voice;

pub use circuit::{Circuit, Controls, Mix, Pole, per_tick};
pub use excitation::{Edge, Excitation, MAX_EDGES, Sampled};
pub use filter::{Effort, Filter, MAX_STEPS, MOMENTS, Moments};
pub use halfband::Halfband;
pub use projector::Projector;
pub use stage::{Stage, Vca};
pub use voice::{Quartet, Voice};

/// Compiles and runs the README's example.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;

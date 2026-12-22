//! The audio path never touches the heap.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

use exco::{Circuit, Controls, Edge, Excitation, Halfband, Pole, Sampled, Vca, Voice};

struct Counting;
static CALLS: AtomicU64 = AtomicU64::new(0);

// SAFETY: forwards to the system allocator unchanged.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        CALLS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's obligations are passed on.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's obligations are passed on.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

#[test]
fn blocks_do_not_allocate() {
    let mut voice = Voice::new(Circuit::default(), [Pole::Low, Pole::High, Pole::High, Pole::High]);
    let mut vca = Vca::new(1.5, 1.5, 0.03);
    let mut halfband = Halfband::new();
    let mut sampled = Sampled::default();
    let mut input = [Excitation::default(), Excitation::default()];
    let controls = Controls { pole: [0.9; 4], resonance: 7.5, ..Controls::default() };
    let before = CALLS.load(Ordering::Relaxed);
    let mut sum = 0.0;
    for n in 0..10_000 {
        for x in &mut input {
            x.clear();
            x.add_line(-1.0, 1.0);
            x.add_edge(Edge { t: f64::from(n % 97) / 97.0, jump: 2.0, bend: -1.0 });
        }
        sampled.draw_block(f64::from(n % 5), &mut input);
        vca.ramp_to(f64::from(n % 2));
        let [older, newer] = voice.process(&input, &controls, &vca);
        sum += halfband.push(older, newer);
    }
    assert!(sum.is_finite());
    assert_eq!(CALLS.load(Ordering::Relaxed), before);
}

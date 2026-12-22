//! The audio path never touches the heap.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use exco::{Circuit, Controls, Edge, Excitation, Halfband, Pole, Quartet, Sampled, Vca, Voice};

struct Counting;
thread_local! {
    /// Per thread: the test runner has threads of its own, and they do allocate.
    static CALLS: Cell<u64> = const { Cell::new(0) };
}

// SAFETY: forwards to the system allocator unchanged.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        CALLS.with(|calls| calls.set(calls.get() + 1));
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
    let mut quartet = Quartet::new([Circuit::default(); 4], [[Pole::Low; 4]; 4]);
    let mut vca = Vca::new(1.5, 1.5, 0.03);
    let mut halfband = Halfband::new();
    let mut sampled = Sampled::default();
    let mut input = [Excitation::default(), Excitation::default()];
    let controls = Controls { pole: [0.9; 4], resonance: 7.5, ..Controls::default() };
    let before = CALLS.get();
    let mut sum = 0.0;
    for n in 0..10_000_u16 {
        for x in &mut input {
            x.clear();
            x.add_line(-1.0, 1.0);
            x.add_edge(Edge { t: f64::from(n % 97) / 97.0, jump: 2.0, bend: -1.0 });
        }
        sampled.draw_block(f64::from(n % 5), &mut input);
        vca.ramp_to(f64::from(n % 2));
        let [older, newer] = voice.process(&input, &controls, &vca);
        sum += halfband.push(older, newer);
        if n % 100 == 0 {
            quartet.wake(usize::from(n / 100 % 4));
            quartet.sleep(usize::from(n / 100 % 3));
        }
        for [older, newer] in quartet.process([&input; 4], &[controls; 4], &[vca; 4]) {
            sum += older + newer;
        }
    }
    assert!(sum.is_finite());
    assert_eq!(CALLS.get(), before);
}

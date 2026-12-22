//! Tells the crate whether it is optimised.
//!
//! The solver has to be inlined into one function to be fast. Without optimisation that only makes a
//! stack frame of several megabytes, more than an audio thread has.

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(optimised)");
    if std::env::var("OPT_LEVEL").is_ok_and(|level| level != "0") {
        println!("cargo::rustc-cfg=optimised");
    }
}

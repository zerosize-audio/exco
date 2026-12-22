//! Compiles the C++ filters that `fetch.sh` has fetched.

use std::path::{Path, PathBuf};

fn main() {
    let external = Path::new("external");
    assert!(external.join("JUCE").exists(), "run comparison/fetch.sh first");
    println!("cargo::rerun-if-changed=adapters");
    println!("cargo::rerun-if-changed=external");
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());

    // Everything in VCF.cpp before the module that uses the filter.
    let vcf = std::fs::read_to_string(external.join("Fundamental/src/VCF.cpp")).unwrap();
    let end = vcf.find("struct VCF : Module").expect("the module comes after the filter");
    let ladder = vcf[..end].replace("#include \"plugin.hpp\"", "");
    std::fs::write(out.join("vcv_ladder.inc"), ladder).unwrap();

    // FunDSP's filter computes in 64 bits, but its frames are floats, whose rounding would be louder than
    // what is left of its aliasing at 16x. So the filter is cut out of its source, and gets the samples as
    // they are.
    let moog = std::fs::read_to_string(external.join("fundsp/src/moog.rs")).unwrap();
    let part = |from: &str, to: &str| {
        let start = moog.find(from).unwrap_or_else(|| panic!("no `{from}` in FunDSP's filter"));
        let end = moog[start..].find(to).unwrap_or_else(|| panic!("no `{to}` in FunDSP's filter"));
        &moog[start..start + end]
    };
    let filter = part("#[derive(Default, Clone)]", "impl<F: Real, N: Size<f32>> AudioNode for Moog<F, N>");
    let tick = part("let x = ", "[convert(self.s3)].into()").replace("convert(input[0])", "input");
    let exact = format!(
        "{filter}\nimpl<F: Real, N: Size<f32>> Moog<F, N> {{\n    pub fn tick(&mut self, input: F) -> F {{\n        \
         {tick}self.s3\n    }}\n    pub fn set_rate(&mut self, rate: F) {{\n        self.sample_rate = rate;\n    }}\n}}\n"
    );
    std::fs::write(out.join("fundsp_moog.rs"), exact).unwrap();

    let cpp = || {
        let mut build = cc::Build::new();
        build.cpp(true).std("c++20").warnings(false).opt_level(3).flag_if_supported("-w");
        // as fast as the Rust side: `target-cpu=native` there, the same here
        build.flag_if_supported("-march=native").define("NDEBUG", None);
        build
    };
    cpp()
        .files(["common", "daisysp", "moog", "surge", "vcv"].map(|f| format!("adapters/{f}.cpp")))
        .file(external.join("DaisySP/Source/Filters/ladder.cpp"))
        .include(external.join("DaisySP/Source"))
        .include(external.join("MoogLadders/src"))
        .include(external.join("sst-filters/include"))
        .include(external.join("sst-basic-blocks/include"))
        .include(external.join("simde"))
        .include(external.join("Rack/include"))
        .include(&out)
        .compile("filters");

    let juce = external.join("JUCE/modules");
    cpp().file("adapters/juce.cpp").include(&juce).compile("juce_ladder");
    for module in ["juce_dsp", "juce_audio_formats", "juce_audio_basics", "juce_core"] {
        cpp()
            .file("adapters/juce_modules.cpp")
            .include(&juce)
            .define("JUCE_MODULE", Some(format!("<{module}/{module}.cpp>").as_str()))
            .out_dir(out.join(module))
            .compile(module);
    }
}

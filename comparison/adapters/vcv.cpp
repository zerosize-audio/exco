// The ladder of VCV Rack's Fundamental VCF, low-pass output. Resonance 0 to 10, as its knob maps it.
// It computes four voices at once; one of them is used here. The module around it needs all of
// Rack, so the build cuts the filter itself out of VCF.cpp.
#include "adapter.h"

#include <simd/functions.hpp>
using namespace rack;
#include "vcv_ladder.inc"

struct Vcv final : Subject
{
    LadderFilter<simd::float_4> filter;
    LadderFilter<simd::float_4>::Frame frame;
    double rate;

    explicit Vcv(double rate) : rate(rate) { frame.computeHighpass = false; }
    void set(double hz, double resonance) override
    {
        frame.cutoff = float(std::min(hz / rate, 0.499));
        frame.resonance = float(resonance);
    }
    void process(const double *in, double *out, size_t n) override
    {
        for (size_t i = 0; i < n; i++)
        {
            frame.input = float(in[i]);
            filter.process(frame);
            out[i] = frame.lowpass[0];
        }
    }
};
SUBJECT(vcv, Vcv)

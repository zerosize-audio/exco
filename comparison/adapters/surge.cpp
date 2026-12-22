// Surge XT's "Vintage Ladder" (type 1, Runge-Kutta), from sst-filters. Resonance 0 to 1. It computes
// four voices at once; one of them is used here.
#include "adapter.h"

#include <sst/basic-blocks/simd/setup.h>
#include <sst/filters.h>

#include <algorithm>
#include <cmath>

struct VintageLadder final : Subject
{
    static constexpr auto type = sst::filters::fut_vintageladder;
    static constexpr auto subtype = sst::filters::st_vintage_type1;
    sst::filters::QuadFilterUnitState state{};
    sst::filters::FilterUnitQFPtr run = sst::filters::GetQFPtrFilterUnit(type, subtype);
    sst::filters::FilterCoefficientMaker<> maker;

    explicit VintageLadder(double rate)
    {
        maker.setSampleRateAndBlockSize(float(rate), 32);
        std::fill(state.active, state.active + 4, 0xffffffff);
        state.sampleRate = float(rate);
        state.sampleRateInv = float(1 / rate);
    }
    void set(double hz, double resonance) override
    {
        maker.Reset();
        maker.MakeCoeffs(float(12 * std::log2(hz / 440)), float(resonance), type, subtype, nullptr, false);
        maker.updateState(state);
        // no glide from the last setting
        std::fill(state.dC, state.dC + sst::filters::n_cm_coeffs, SIMD_MM(setzero_ps)());
    }
    void process(const double *in, double *out, size_t n) override
    {
        for (size_t i = 0; i < n; i++)
            out[i] = SIMD_MM(cvtss_f32)(run(&state, SIMD_MM(set1_ps)(float(in[i]))));
    }
};
SUBJECT(surge_ladder, VintageLadder)

// Two published models from the MoogLadders collection: Huovilainen's (as in Csound's
// `moogladder`), resonance 0 to 1, and D'Angelo and Välimäki's, resonance 0 to 4.
#include "adapter.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>

#include "HuovilainenModel.h"
#include "ImprovedModel.h"

template <typename Model> struct Moog final : Subject
{
    Model filter;
    explicit Moog(double rate) : filter(float(rate)) {}
    void set(double hz, double resonance) override
    {
        filter.SetCutoff(float(hz));
        filter.SetResonance(float(resonance));
    }
    void process(const float *in, float *out, size_t n) override
    {
        std::memcpy(out, in, n * sizeof(float));
        filter.Process(out, uint32_t(n));
    }
};
SUBJECT(huovilainen, Moog<HuovilainenMoog>)
SUBJECT(dangelo, Moog<ImprovedMoog>)

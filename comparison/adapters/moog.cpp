// Two published models from the MoogLadders collection: Huovilainen's (as in Csound's
// `moogladder`), resonance 0 to 1, and D'Angelo and Välimäki's, resonance 0 to 4.
//
// Both compute in 64 bits already. Only their buffers are floats, whose rounding would be louder than
// what is left of their aliasing at 16x, so here the buffers are in 64 bits too.
#include "adapter.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iterator>
#include <stdint.h>

#define float double
#include "HuovilainenModel.h"
#include "ImprovedModel.h"
#undef float

template <typename Model> struct Moog final : Subject
{
    Model filter;
    explicit Moog(double rate) : filter(rate) {}
    void set(double hz, double resonance) override
    {
        filter.SetCutoff(hz);
        filter.SetResonance(resonance);
    }
    void process(const double *in, double *out, size_t n) override
    {
        std::memcpy(out, in, n * sizeof(double));
        filter.Process(out, uint32_t(n));
    }
};
SUBJECT(huovilainen, Moog<HuovilainenMoog>)
SUBJECT(dangelo, Moog<ImprovedMoog>)

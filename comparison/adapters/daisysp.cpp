// DaisySP's LadderFilter, 24 dB low-pass. Resonance 0 to 1.8.
#include "adapter.h"

#include <Filters/ladder.h>

struct Daisy final : Subject
{
    daisysp::LadderFilter filter;
    explicit Daisy(double rate)
    {
        filter.Init(float(rate));
        filter.SetPassbandGain(0.f);
        filter.SetInputDrive(1.f);
    }
    void set(double hz, double resonance) override
    {
        filter.SetFreq(float(hz));
        filter.SetRes(float(resonance));
    }
    void process(const double *in, double *out, size_t n) override
    {
        for (size_t i = 0; i < n; i++)
            out[i] = filter.Process(float(in[i]));
    }
};
SUBJECT(daisysp, Daisy)

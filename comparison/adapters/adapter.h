// One interface for all the C++ filters: 64 bits in and out, at a fixed rate. A filter
// that works on floats gets its input rounded to them.
#pragma once
#include <cstddef>

struct Subject
{
    virtual ~Subject() = default;
    /// `resonance` runs over the range that the filter itself documents.
    virtual void set(double cutoff_hz, double resonance) = 0;
    virtual void process(const double *in, double *out, size_t n) = 0;
};

// clang-format off
#define SUBJECT(name, Type)                                                                        \
    extern "C" {                                                                                   \
    Subject *name##_new(double rate) { return new Type(rate); }                                    \
    }

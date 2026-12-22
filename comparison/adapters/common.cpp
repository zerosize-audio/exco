#include "adapter.h"

extern "C" {
void subject_set(Subject *s, double cutoff_hz, double resonance) { s->set(cutoff_hz, resonance); }
void subject_process(Subject *s, const double *in, double *out, size_t n) { s->process(in, out, n); }
void subject_free(Subject *s) { delete s; }
}

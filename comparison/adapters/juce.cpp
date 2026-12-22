// juce::dsp::LadderFilter, 24 dB low-pass, at its default drive. Resonance 0 to 1.
#include "adapter.h"

#define JUCE_GLOBAL_MODULE_SETTINGS_INCLUDED 1
#define JUCE_STANDALONE_APPLICATION 0
#define JUCE_USE_CURL 0
#define JUCE_WEB_BROWSER 0
#define JUCE_DISPLAY_SPLASH_SCREEN 0
#define DONT_SET_USING_JUCE_NAMESPACE 1
#include <juce_dsp/juce_dsp.h>

struct JuceLadder final : Subject
{
    // `processSample` and the smoothers' update are protected; `process` calls them like this
    struct Open : juce::dsp::LadderFilter<float>
    {
        using LadderFilter::processSample;
        using LadderFilter::updateSmoothers;
    } filter;

    explicit JuceLadder(double rate)
    {
        filter.prepare({rate, 512, 1});
        filter.setMode(juce::dsp::LadderFilterMode::LPF24);
    }
    void set(double hz, double resonance) override
    {
        filter.setCutoffFrequencyHz(float(hz));
        filter.setResonance(float(resonance));
        filter.reset(); // the controls jump there
    }
    void process(const double *in, double *out, size_t n) override
    {
        for (size_t i = 0; i < n; i++)
        {
            filter.updateSmoothers();
            out[i] = filter.processSample(float(in[i]), 0);
        }
    }
};
SUBJECT(juce, JuceLadder)

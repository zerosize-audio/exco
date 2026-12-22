#!/usr/bin/env bash
# Fetches the filters that exco is compared with, at fixed commits, into comparison/external.
# They stay under their own licences (GPL-3.0, AGPL-3.0, MIT, ISC); none of it is part of exco.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p external

fetch() { # name, repository, commit, paths...
  local dir="external/$1" url="$2" commit="$3"
  shift 3
  if [[ "$(git -C "$dir" rev-parse HEAD 2>/dev/null)" != "$commit" ]]; then
    rm -rf "$dir"
    git init -q "$dir"
    git -C "$dir" remote add origin "$url"
    git -C "$dir" sparse-checkout set --no-cone "$@"
    git -C "$dir" fetch -q --depth 1 --filter=blob:none origin "$commit"
    git -C "$dir" checkout -q FETCH_HEAD
  fi
  echo "$dir $commit"
}

fetch JUCE https://github.com/juce-framework/JUCE 2c30378c68f3a28774cb91b27bd2321992767d96 \
  /LICENSE.md /modules/juce_core/ /modules/juce_audio_basics/ /modules/juce_audio_formats/ \
  /modules/juce_dsp/ /modules/juce_events/ /modules/juce_data_structures/
fetch sst-filters https://github.com/surge-synthesizer/sst-filters 83ca02c12b21e66032d8e83a072a2f3258279ee8 /LICENSE /include/
fetch sst-basic-blocks https://github.com/surge-synthesizer/sst-basic-blocks d062d0fd6c61a5b44afbebfedfb8606152ae9c01 /LICENSE.md /include/
fetch simde https://github.com/simd-everywhere/simde 71fd833d9666141edcd1d3c109a80e228303d8d7 /COPYING /simde/
fetch Fundamental https://github.com/VCVRack/Fundamental ce3326407eb49ba188509b07912d58772b22e284 /LICENSE.md /src/VCF.cpp
fetch Rack https://github.com/VCVRack/Rack 061ccf63c1758599396ac1bb10d47345d9d34076 /LICENSE.md /include/
fetch DaisySP https://github.com/electro-smith/DaisySP 2c72eaf9eac5fc0dca1919d65d606da907832618 /LICENSE /Source/Filters/ /Source/Utility/
fetch fundsp https://github.com/SamiPerttu/fundsp 8479a70d813d539c67a908f88e65f6b0b344122e /LICENSE-MIT /LICENSE-APACHE /src/moog.rs
fetch MoogLadders https://github.com/ddiakopoulos/MoogLadders a968ec6ddfe1cf9b228faea277cb0e66a060639a /LICENSE /README.md /src/

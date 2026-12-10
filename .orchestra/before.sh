#!/usr/bin/env bash
# Run before starting work on the `oka` repository.
#
# Fetches the prebuilt Mathlib artifacts. Without this the first `lake build` compiles
# Mathlib from source, which takes hours; with it, a full build of this project is a
# couple of minutes.

set -uo pipefail

# Into the repository. By hand, that is the directory above this script's. orchestra runs a copy
# of this script from outside the repository (since chrisflav/orchestra#236), with the checkout
# as the working directory: there is no lakefile.toml above the copy, so it stays put.
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
if [ -f "$here/lakefile.toml" ]; then
  cd "$here" || exit 1
fi

lake exe cache get

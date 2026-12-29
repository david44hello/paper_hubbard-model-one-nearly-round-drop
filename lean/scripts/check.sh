#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Adapted from the large-drop and zero-doping verification scripts. See NOTICE.
set -euo pipefail
CDPATH='' cd -- "$(dirname -- "$0")/.."

# Requires Python 3.11 or later. Only the full check and --compare invoke Lake.
case "$*" in
    --test|--scan) exec python3 -B scripts/audit.py "$1" ;;
    ''|--compare) ;;
    *) echo 'Usage: scripts/check.sh [--test | --scan | --compare]' >&2; exit 2 ;;
esac

for file in lean-toolchain lakefile.toml lake-manifest.json RegistrySolution.lean \
            DropChallenge.lean comparator.json CLAIM_MAP.tsv PrintAxioms.lean \
            FROZEN_STATEMENTS_SHA256SUMS; do
    if [[ ! -s "$file" ]]; then
        echo "Missing or empty release input: $file" >&2
        exit 1
    fi
done

# The release records lean/ paths. Check this tree even if it has been renamed.
sed -E 's@^([[:xdigit:]]{64} [ *])lean/@\1@' FROZEN_STATEMENTS_SHA256SUMS |
    sha256sum --strict --check -
python3 -B scripts/audit.py --scan

if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake || -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked package cache is missing Mathlib.olean.' >&2
        exit 1
    fi
    lake exe cache get
fi

# Build both default targets before reading axiom reports from imported modules.
lake --no-cache build
python3 -B scripts/audit.py --after-build

if [[ ${1-} == --compare ]]; then
    prefix=$(lean --print-prefix)
    export PATH="$prefix/bin:$PATH"
    lake --no-cache comparator --config=comparator.json
    echo 'PASS Build, source scan, solution axiom checks and statement comparison.'
else
    echo 'PASS Build, source scan and solution axiom checks.'
fi

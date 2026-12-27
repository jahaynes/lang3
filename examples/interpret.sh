#!/bin/sh
set -e
if ! command -v interpret >/dev/null 2>&1; then
    echo "interpret.sh: 'interpret' not found on PATH; run 'stack install interpreters' from the repo root, and check that stack's install directory (usually ~/.local/bin) is on PATH" >&2
    exit 127
fi

cd "$(dirname "$0")"
interpret -I ./multi-module multi-module/main.l3

#!/bin/sh
# Usage: install.sh [editor command]. Run it again after changing the grammar.
set -e
cd "$(dirname "$0")"

editor=$1
if [ -z "$editor" ]; then
    for c in code codium; do
        if command -v "$c" >/dev/null 2>&1; then
            editor=$c
            break
        fi
    done
fi

if [ -z "$editor" ]; then
    echo "install.sh: neither 'code' nor 'codium' found on PATH; pass your editor's command as an argument" >&2
    exit 127
fi

if ! command -v zip >/dev/null 2>&1; then
    echo "install.sh: 'zip' not found on PATH" >&2
    exit 127
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# A .vsix is a zip with the extension's files under extension/.
mkdir "$tmp/extension"
cp -R package.json language-configuration.json syntaxes "$tmp/extension"
(cd "$tmp" && zip -qr lang3.vsix extension)

"$editor" --install-extension "$tmp/lang3.vsix" --force
echo "Reload any open editor windows to pick it up."

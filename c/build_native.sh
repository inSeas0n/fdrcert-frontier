#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SRC_FILE="$REPO_ROOT/c/fdrcert_avx512.c"
OUT_DIR="$REPO_ROOT/artifacts/build"
mkdir -p "$OUT_DIR"

EXT="so"
if [[ "$(uname -s)" == "Darwin" ]]; then
  EXT="dylib"
fi
OUT_LIB="$OUT_DIR/libfdrcert_avx512.$EXT"

EXTRA_FLAGS=()
if [[ "${1:-}" == "--avx512" ]]; then
  EXTRA_FLAGS+=("-mavx512f")
fi

CC_BIN="${CC:-cc}"
"$CC_BIN" -O2 -std=c11 -ffp-contract=off -shared -fPIC "${EXTRA_FLAGS[@]}" \
  "$SRC_FILE" -o "$OUT_LIB" -lm

echo "Built $OUT_LIB"

#!/bin/sh
# Run from any working directory. No access to the research tree is required.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LEAN_IMPORT_WORKERS="${LEAN_IMPORT_WORKERS:-1}"
case "${1:-}" in
  --sources) exec python3 -B scripts/check.py ;;
  --cache) lake exe cache get ;;
  --review) ;;
  '') ;;
  *) echo "usage: ./verify.sh [--sources|--cache|--review]" >&2; exit 2 ;;
esac
python3 -B scripts/check.py
lake env lean --version
if [ "${1:-}" != --review ]; then
  lake build
fi
mkdir -p .lake/audit
log=$(mktemp .lake/audit/review.XXXXXX)
if ! lake env lean -j1 -s131072 -M10500 -DElab.async=false -DwarningAsError=true Review.lean >"$log" 2>&1; then
  cat "$log" >&2
  exit 1
fi
cat "$log"
python3 -B scripts/check.py --axioms "$log"
lake env leanchecker --verbose HeleniusEndToEnd
printf '%s\n' 'PASS: exact statements, six axiom reports and final-module kernel replay'

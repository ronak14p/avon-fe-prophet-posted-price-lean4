#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
export SOURCE_DATE_EPOCH=1704067200
export PYTHONDONTWRITEBYTECODE=1
lean --version
lake build
if grep -Enw 'sorry|admit|axiom|unsafe|native_decide' Prophet.lean Prophet/*.lean; then
    echo 'Unexpected proof token' >&2
    exit 1
fi
python3 make_audit.py
lake env lean Audit.lean > axioms.txt
lake env lean Hypotheses.lean > hypotheses.txt
python3 make_audit.py --check
python3 verify.py | tee verification.txt
if ! tectonic -C -Z deterministic-mode --keep-logs main.tex > .lake/typeset.log 2>&1; then
    cat .lake/typeset.log >&2
    exit 1
fi
if grep -E 'Overfull|Underfull|Warning|undefined references' main.log; then
    echo 'Typesetting check failed' >&2
    exit 1
fi
rm main.log
pages=$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')
test "$pages" = 13
echo "PASS $pages pages"
sha256sum --check SHA256SUMS.txt

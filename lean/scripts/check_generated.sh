#!/usr/bin/env bash
# Regenerate the four generated files from the built package and compare them with the committed copies:
#   corpus/tree_index.txt        (scripts/TreeIndex.lean, from the compiled library)
#   PricedGrammars/Audit.lean    (scripts/audit_regen.py, from the index)
#   Book/Audit.lean              (scripts/book_audit_regen.py, from the Book sources)
#   docs/BOOK_LABELS.md          (scripts/book_labels.py, from the Book docstring heads)
# and check the counts printed in README.md, CHANGELOG.md and docs/ARCHITECTURE.md (scripts/doc_counts.py --check).
# Exit 0 when all of them agree; otherwise print which drifted and exit 1. Run from the package root after
# `lake build PricedGrammars Book` (python3 required).
set -euo pipefail
cd "${PG_DIR:-$(dirname "$(dirname "$(readlink -f "$0")")")}"
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
status=0
TREE_INDEX_OUT="$tmp/tree_index.txt" lake -d .. env lean scripts/TreeIndex.lean > /dev/null
if cmp -s "$tmp/tree_index.txt" corpus/tree_index.txt; then echo "generated: corpus/tree_index.txt matches the built library"
else echo "DRIFT: corpus/tree_index.txt differs from the built library (regenerate: lake -d .. env lean scripts/TreeIndex.lean)" >&2; status=1; fi
python3 scripts/audit_regen.py --out "$tmp/Audit.lean" > /dev/null
if cmp -s "$tmp/Audit.lean" PricedGrammars/Audit.lean; then echo "generated: PricedGrammars/Audit.lean matches the index"
else echo "DRIFT: PricedGrammars/Audit.lean differs from the index (regenerate: python3 scripts/audit_regen.py)" >&2; status=1; fi
python3 scripts/book_audit_regen.py --out "$tmp/BookAudit.lean" > /dev/null
if cmp -s "$tmp/BookAudit.lean" Book/Audit.lean; then echo "generated: Book/Audit.lean matches the Book sources"
else echo "DRIFT: Book/Audit.lean differs from the Book sources (regenerate: python3 scripts/book_audit_regen.py)" >&2; status=1; fi
python3 scripts/book_labels.py --out "$tmp/BOOK_LABELS.md" > /dev/null
if cmp -s "$tmp/BOOK_LABELS.md" docs/BOOK_LABELS.md; then echo "generated: docs/BOOK_LABELS.md matches the Book docstring heads"
else echo "DRIFT: docs/BOOK_LABELS.md differs from the Book docstring heads (regenerate: python3 scripts/book_labels.py)" >&2; status=1; fi
if PG_DIR="$PWD" python3 scripts/doc_counts.py --check; then :
else echo "DRIFT: a printed count differs, or a module is missing from its hub (counts: python3 scripts/doc_counts.py)" >&2; status=1; fi
exit $status

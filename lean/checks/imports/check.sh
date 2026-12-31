#!/bin/bash
# imports/check.sh [PKG] [--deep] [--selftest]     the import lines of a BUILT package (PKG: the folder of its sources, default the one this folder stands in)
# imports/check.sh [PKG] --modules MODULE…         the same for single built modules, which no roll-up need import yet
# Reads the package only; everything it writes goes to ${CHECK_WORK:-PKG/../.lake/checks}/imports.
#  1 the package (or the modules) is built, nothing to rebuild; the hubs are current (hubs.py --check; not with --modules)
#  2 every import line is used by its module; it is public exactly where a public declaration's statement or exposed body needs it;
#    every use is covered by the module's own lines (plan.py finds nothing to change)
#  3 the text: public lines first, then plain, each alphabetical; no Mathlib hub, no Lean import; <= 100 characters; known reasons only
#  4 `lake shake --keep-implied --keep-prefix` proposes nothing but the extension modules it keeps everywhere; each proposal left is
#    listed with its reason in SHAKE_LEFT.tsv
#  --deep: each line kept for a reason found by compiling (instance, tactic, name) is taken out and its file compiled: it must fail
#  --selftest: faults are planted in a copy of the sources; the check must see each (selftest.py)
# One STATUS line; on FAIL it names the files to read. CHECK_JOBS: how many files --deep compiles at once (default 4).
set -u
T="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"; PKG="${PG_DIR:-$(cd "$T/../.." && pwd)}"; deep=; self=; mods=(); m=
for a in "$@"; do case "$a" in
  --deep) deep=1;; --selftest) self=1;; --modules) m=1;; --*) echo "STATUS: FAIL unknown option $a"; exit 2;;
  *) if [ -n "$m" ]; then a=${a#PricedGrammars.}; mods+=("PricedGrammars.$a"); else PKG="$(cd "$a" && pwd)" || { echo "STATUS: FAIL no package $a"; exit 2; }; fi;; esac; done
[ -z "$m" ] || [ ${#mods[@]} -gt 0 ] || { echo "STATUS: FAIL --modules needs a module"; exit 2; }
O=${CHECK_WORK:-$PKG/../.lake/checks}/imports; mkdir -p "$O/tmp"; O="$(cd "$O" && pwd)"
export TMPDIR="$O/tmp" PYTHONDONTWRITEBYTECODE=1
cd "$PKG" || { echo "STATUS: FAIL no package $PKG"; exit 2; }; f=""
roots=(PricedGrammars Book); [ -n "$m" ] && roots=("${mods[@]}")
[ -n "$m" ] || PG_DIR="$PKG" python3 "$T/hubs.py" --check > "$O/hubs.log" 2>&1 || { echo "STATUS: FAIL hubs out of date $O/hubs.log"; exit 1; }
lake -d .. build --no-build "${roots[@]}" > "$O/nobuild.log" 2>&1 || { echo "STATUS: FAIL the package is not built $O/nobuild.log"; exit 1; }
lake -d .. env lean --run "$T/needs.lean" "$O/needs.tsv" "${roots[@]}" > "$O/needs.log" 2>&1 || { echo "STATUS: FAIL dump $O/needs.log"; exit 1; }
python3 "$T/source_uses.py" "$PKG" "$PKG/../.lake/build/lib/lean" ${mods[@]+"${mods[@]}"} >> "$O/needs.tsv" 2> "$O/source_uses.err" || { echo "STATUS: FAIL source uses $O/source_uses.err"; exit 1; }
python3 "$T/plan.py" "$PKG" "$O/needs.tsv" --out "$O" > "$O/plan.log" 2>&1; rc=$?
if [ $rc -gt 1 ] || grep -q Traceback "$O/plan.log"; then echo "STATUS: FAIL plan $O/plan.log"; exit 1; fi
[ $rc = 0 ] || f="$f form($(grep -c . "$O/DIFF.tsv") lines, $O/DIFF.tsv)"
lake -d .. shake --keep-implied --keep-prefix "${roots[@]}" > "$O/shake.txt" 2> "$O/shake.err"
grep -qE "^error|^✖|uncaught" "$O/shake.err" && f="$f shake($O/shake.err)"
python3 "$T/text.py" "$PKG" "$O/needs.tsv" "$O/shake.txt" "$O" ${mods[@]+"${mods[@]}"} > "$O/check.log" 2>&1 || f="$f text-or-shake($O/CHECK_FAULTS.tsv)"
if [ -n "$deep" ]; then python3 "$T/deep.py" "$PKG" "$O/deep" "${CHECK_JOBS:-4}" > "$O/deep.log" 2>&1 || f="$f deep($O/deep.log)"; fi
if [ -n "$self" ]; then python3 "$T/selftest.py" "$PKG" "$O/needs.tsv" "$O/selftest" > "$O/selftest.log" 2>&1 || f="$f selftest($O/selftest.log)"; fi
[ -z "$f" ] && echo "STATUS: OK imports: $(head -1 "$O/check.log")${self:+; $(tail -1 "$O/selftest.log" | cut -c12-)}" || { echo "STATUS: FAIL$f"; exit 1; }

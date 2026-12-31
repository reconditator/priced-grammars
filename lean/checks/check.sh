#!/usr/bin/env bash
# The checks of the library, by name: `check.sh help` lists them. They need `lake`, python3 and nothing else.
#
# Never pipe `lake` through a truncating filter, and cross-check every count
# against an independent source (docs/VERIFICATION.md). Nothing here caps
# output — `tee` passes the full stream through, and the audit is a
# whitelist (only the three standard mathlib axioms pass), so it cannot be
# fooled by a smuggled axiom the way a `sorryAx`-only blacklist could.
set -euo pipefail

# The sources are the folder above this one, or the one PG_DIR names; the package (lakefile.toml, .lake) is the folder above them.
HERE="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
cd "${PG_DIR:-$HERE/..}"
export PG_DIR="$PWD" PYTHONDONTWRITEBYTECODE=1
if [ ! -f ../lakefile.toml ] || ! grep -q 'name = "priced-grammars"' ../lakefile.toml; then
    echo "error: $PWD does not hold the sources of the package priced-grammars" >&2; exit 2
fi

# The two axiom records, the library's and the statement layer's: the names of the declaration index and of the
# theorems of Book/. The declarations they leave out (private ones among them) are read by scripts/EnvCheck.lean.
AUDIT_SRCS="PricedGrammars/Audit.lean Book/Audit.lean"
# The only axiom dependencies a clean proof may report.
ALLOWED_AXIOMS='propext|Classical\.choice|Quot\.sound'
# A decl-starting `axiom`, allowing attribute and private/protected prefixes,
# plus bare `sorry` / `admit`. Tested against every axiom form; `\b` keeps it
# off identifiers like `axiomatic`. Do NOT move this into a markdown table:
# escaping its `|` as `\|` makes GNU grep -E treat them as literal pipes, which
# is how a fence can silently match nothing.
# The module system adds `public` / `meta` as declaration modifiers, so
# `public axiom` must trip the fence exactly as `axiom` does. The scan reads
# text and is the quick look; what holds of the compiled declarations is
# checked by scripts/EnvCheck.lean (the `audit` command).
FENCE_RE='\bsorry\b|\badmit\b|^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((public|private|protected|meta|unsafe|noncomputable)[[:space:]]+)*axiom\b'
# Any line that imports a module of this package, in every form the module system has (`public`, `private`, `meta`,
# `import all`, the bare root), and the ones Classical/ may have.
IMPORT_RE='\bimport[[:space:]]+(all[[:space:]]+)?(PricedGrammars|Book)\b'
CLASSICAL_RE='^[^:]*:[0-9]+:((public|private|meta)[[:space:]]+)*import[[:space:]]+(all[[:space:]]+)?PricedGrammars\.Classical(\.[^[:space:]]+)?[[:space:]]*(--.*)?$'

usage() {
    cat <<'EOF'
usage: bash checks/check.sh [command]

  check            build + audit + fence + generated + example + names (default; a few minutes on a built library)
  build [target]   lake build of both libraries, or of the named target
  audit            axiom audit of PricedGrammars/Audit.lean and Book/Audit.lean, with count + whitelist check, then
                   the check of every compiled declaration and of the imports (scripts/EnvCheck.lean)
  fence            scan sources for sorry / admit / axiom declarations; Classical/ imports only itself
  generated        regenerate the index, the two axiom records, the label table and the printed counts, compare with the
                   committed files
  example          compare the README's example with scripts/ReadmeExample.lean and compile it against the built library
  names            the declaration names, module paths and signatures quoted by the README, docs/ and the hubs
                   (scripts/DocNames.lean; docs/VERIFICATION.md says what it reads)

  long             lint + headers + imports + docstrings + duplicates + hypotheses + unread (about an hour)
  lint             the linters of mathlib and batteries over every module (checks/lint.py)
  headers          every module docstring has its three sections (checks/headers.py)
  imports          every import line is needed, and is what `lake shake` keeps (checks/imports/)
  docstrings       the names the docstrings quote exist (checks/docstring_names.py)
  duplicates       no statement stands under two names (checks/duplicates.py)
  hypotheses       the assumptions of every statement of Book/ can hold together (checks/hypotheses/)
  unread           no hypothesis that the proof does not read, the accepted ones apart (checks/unread_hypotheses/)
  selftest         faults planted for each of the long checks; every one has to be seen

A long check takes the options of its script after its name; checks/README.md describes them. CHECK_JOBS is the number of
processes at once (default: half the cores), CHECK_WORK the folder for what they write (default .lake/checks at the top of
the repository).
EOF
}

# Reject stray arguments on subcommands that take none, so a typo like
# `audit Some/Other.lean` fails loudly instead of silently auditing the
# wrong (default) thing.
no_extra_args() {
    if [ "$#" -gt 0 ]; then
        echo "error: '$SUBCMD' takes no arguments (got: $*)" >&2
        return 2
    fi
}

# With no target: both libraries, the library and the statement layer (a bare `lake build` would build only
# the lakefile's default targets).
do_build() { if [ "$#" -eq 0 ]; then lake -d .. build PricedGrammars Book; else lake -d .. build "$@"; fi; }

do_audit() {
    no_extra_args "$@"
    local src
    for src in $AUDIT_SRCS; do
        audit_one "$src"
    done
    lake -d .. env lean scripts/EnvCheck.lean
}

audit_one() {
    local AUDIT_SRC="$1"
    local out declared reported leftover
    out=$(mktemp)
    # Self-clearing RETURN trap: a plain `trap ... RETURN` is NOT scoped to this
    # function — it stays armed and re-fires on the CALLER's return (do_check),
    # where `out` is out of scope and `set -u` turns "$out" into a fatal unbound
    # variable, failing `check` even after the audit passed. `trap - RETURN`
    # unregisters it on this function's own return, so it fires exactly once.
    trap 'rm -f -- "${out:?}"; trap - RETURN' RETURN
    # Full, untruncated output to the console AND to $out for counting.
    lake -d .. env lean "$AUDIT_SRC" | tee "$out"

    declared=$(grep -c '^#print axioms' "$AUDIT_SRC")
    # Lean wraps long axiom lists across lines, so every count and token scan
    # below runs on a whitespace-joined copy of the report. A per-line parse
    # is wrong twice: the record count under-reads, and — the dangerous
    # direction — a continuation line's tokens never reach the whitelist, so
    # an axiom appearing there would pass unexamined. Joining first closes both.
    normalized=$(tr '\n' ' ' < "$out" | tr -s ' ')
    reported=$(printf '%s\n' "$normalized" \
        | grep -oE 'depends on axioms:|does not depend on any axioms' | wc -l || true)
    if [ "$declared" -ne "$reported" ]; then
        echo "AUDIT MISMATCH: ${reported} report lines vs ${declared} '#print axioms' declarations (output truncated or incomplete)" >&2
        return 1
    fi

    # Every 'depends on axioms:' record must carry a complete bracketed list;
    # a truncated final record would otherwise drop out of the tokenizer
    # silently and read as a pass.
    with_axioms=$(printf '%s\n' "$normalized" | grep -oE 'depends on axioms:' | wc -l || true)
    lists=$(printf '%s\n' "$normalized" | grep -oE 'depends on axioms: \[[^]]*\]' | wc -l || true)
    if [ "$with_axioms" -ne "$lists" ]; then
        echo "AUDIT MALFORMED: ${with_axioms} 'depends on axioms:' records but ${lists} complete bracketed lists" >&2
        return 1
    fi

    # Whitelist gate: extract each bracketed axiom list from the joined stream
    # and tokenize it; flag anything that is not one of the three standard
    # mathlib axioms. Anchoring on the literal phrase keeps declaration names
    # out of the token stream entirely, so primed names (`foo'` prints as
    # 'foo'') cannot break the parse the way a quote-paired name field did.
    # Catches sorryAx AND the axioms native_decide adds AND any declared `axiom`
    # that a declaration of the record depends on.
    leftover=$(printf '%s\n' "$normalized" \
        | grep -oE 'depends on axioms: \[[^]]*\]' \
        | sed -E 's/^depends on axioms: \[//; s/\]$//' \
        | tr ',' '\n' \
        | sed -E 's/[[:space:]]//g' \
        | grep -v '^$' \
        | grep -vxE "$ALLOWED_AXIOMS" || true)
    if [ -n "$leftover" ]; then
        echo "AUDIT FAILED: non-standard axiom(s) in dependency report:" >&2
        printf '%s\n' "$leftover" | sort -u >&2
        return 1
    fi
    echo "audit passed (${AUDIT_SRC}): ${reported}/${declared} declarations reported; only [propext, Classical.choice, Quot.sound]"
}

do_fence() {
    no_extra_args "$@"
    local status=0
    grep -rEn "$FENCE_RE" PricedGrammars/ PricedGrammars.lean Book/ Book.lean || status=$?
    case "$status" in
        0) echo "FENCE VIOLATION: forbidden tokens found (listed above)" >&2; return 1 ;;
        1) echo "fence clean: no sorry / admit / axiom declarations (library and statement layer)" ;;
        *) echo "fence: grep failed with status $status" >&2; return "$status" ;;
    esac
    # Classical/ is general mathematics in mathlib's namespaces and must stay independent of the
    # grammar library: no module under it may import a PricedGrammars module outside Classical/.
    # Two greps, each with its own status: a failed read is not a clean result.
    local imports
    status=0
    imports=$(grep -rEn "$IMPORT_RE" PricedGrammars/Classical/ PricedGrammars/Classical.lean) || status=$?
    if [ "$status" -gt 1 ]; then echo "fence: grep failed with status $status" >&2; return "$status"; fi
    status=0
    printf '%s\n' "$imports" | grep -v '^$' | grep -vE "$CLASSICAL_RE" || status=$?
    case "$status" in
        0) echo "FENCE VIOLATION: PricedGrammars/Classical/ imports the grammar library (listed above)" >&2; return 1 ;;
        1) echo "fence clean: PricedGrammars/Classical/ imports nothing outside itself" ;;
        *) echo "fence: grep failed with status $status" >&2; return "$status" ;;
    esac
}

do_generated() {
    no_extra_args "$@"
    bash scripts/check_generated.sh
}

do_example() {
    no_extra_args "$@"
    # The README's `lean` blocks, taken together, are the script below its licence header, line for line.
    if ! diff <(awk '/^```lean$/{f=1; next} /^```/{f=0} f' README.md) \
              <(awk 'f; /^-\/$/{f=1}' scripts/ReadmeExample.lean); then
        echo "EXAMPLE DRIFT: the README's example (<) differs from scripts/ReadmeExample.lean (>)" >&2; return 1
    fi
    lake -d .. env lean scripts/ReadmeExample.lean
    echo "example compiled: scripts/ReadmeExample.lean (the README's running example)"
}

do_names() {
    no_extra_args "$@"
    lake -d .. env lean scripts/DocNames.lean
}

do_check() {
    no_extra_args "$@"
    do_build
    do_audit
    do_fence
    do_generated
    do_example
    do_names
    echo "CHECK PASSED: build, axiom audit, fence, generated files, README example and documented names all clean"
}

# The long checks. Each prints STATUS: OK or STATUS: FAIL as its last line.
WORK="${CHECK_WORK:-$(cd .. && pwd)/.lake/checks}"
JOBS="${CHECK_JOBS:-$(( ($(nproc 2>/dev/null || sysctl -n hw.ncpu) + 1) / 2 ))}"
export CHECK_WORK="$WORK" CHECK_JOBS="$JOBS"
do_lint() { python3 "$HERE"/lint.py "$@"; }
do_headers() { python3 "$HERE"/headers.py "$@"; }
do_imports() { bash "$HERE"/imports/check.sh "$@"; }
do_docstrings() { python3 "$HERE"/docstring_names.py "$@"; }
do_duplicates() { mkdir -p "$WORK/duplicates"; TMPDIR="$WORK/duplicates" python3 "$HERE"/duplicates.py "$@"; }
do_unread() { python3 "$HERE"/unread_hypotheses/check.py "$@"; }
do_hypotheses() {
    if [ "$#" -eq 0 ]; then set -- --all --secs 120; fi
    python3 "$HERE"/hypotheses/check.py --threads "$JOBS" "$@"
}
do_long() {
    no_extra_args "$@"
    local leg failed=""
    for leg in headers docstrings duplicates imports unread hypotheses lint; do
        echo "== $leg"
        "do_$leg" || failed="$failed $leg"
    done
    if [ -n "$failed" ]; then echo "LONG CHECKS FAILED:$failed" >&2; return 1; fi
    echo "LONG CHECKS PASSED: headers, docstrings, duplicates, imports, unread, hypotheses, lint"
}
do_selftest() {
    no_extra_args "$@"
    local leg failed=""
    for leg in lint headers imports docstrings duplicates hypotheses; do
        echo "== $leg"
        "do_$leg" --selftest || failed="$failed $leg"
    done
    # the check of the unread hypotheses reads its planted faults at the head of every run
    if [ -n "$failed" ]; then echo "SELF-TEST FAILED:$failed" >&2; return 1; fi
    echo "SELF-TEST PASSED: every planted fault was seen"
}

SUBCMD="${1:-check}"
if [ "$#" -gt 0 ]; then shift; fi
case "$SUBCMD" in
    build) do_build "$@" ;;
    audit) do_audit "$@" ;;
    fence) do_fence "$@" ;;
    generated) do_generated "$@" ;;
    example) do_example "$@" ;;
    names) do_names "$@" ;;
    check) do_check "$@" ;;
    lint|headers|imports|docstrings|duplicates|hypotheses|unread) "do_$SUBCMD" "$@" ;;
    long) do_long "$@" ;;
    selftest) do_selftest "$@" ;;
    help|-h|--help) usage ;;
    *) echo "error: unknown command '$SUBCMD'" >&2; usage >&2; exit 2 ;;
esac

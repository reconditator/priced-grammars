#!/usr/bin/env bash
# validate.sh [quick | full | STEP...]: checks this repository, in its container or on a machine that has what it needs.
# `bash validate.sh help` says what the steps are. Everything it makes lies in this folder, where git does not look: .lake/ and validation/.
set -uo pipefail
TOP="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
LOGS="${VALIDATE_LOGS:-$TOP/validation}"
JOBS="${VALIDATE_JOBS:-$(( ($(nproc 2>/dev/null || sysctl -n hw.ncpu) + 1) / 2 ))}"
PY="${PYTHON:-}"
if [ -z "$PY" ]; then if [ -x "$TOP/python/.venv/bin/python" ]; then PY="$TOP/python/.venv/bin/python"; else PY=python3; fi; fi

LEAN="build audit fence generated example names"
QUICK="$LEAN python links"
LONG="headers docstrings duplicates imports unread ruff python-slow hypotheses lint"

usage() {
    cat <<'EOF'
usage: bash validate.sh [quick | full | STEP...]

  quick        the steps of the first three groups (default)
  full         these and the long steps
  STEP...      only the steps named; `lean` stands for the first group

  the library  build      compile the library and the book's statements (nothing to do when they are compiled)
               audit      the axioms: only propext, Classical.choice and Quot.sound, for every compiled declaration
               fence      no sorry, no admit, no axiom declaration; the general mathematics imports only itself
               generated  the index, the axiom records, the label table and the printed counts are what the library gives
               example    the example of lean/README.md compiles
               names      the names, paths and signatures that the library's pages quote exist
  the package  python     its tests, without the slow ones
  the books    links      the links from the books into the library: the file, the line, the name

  long steps   headers, docstrings, duplicates, imports, unread, hypotheses, lint     lean/checks/README.md
               ruff, python-slow                                                      the package's lint and its slow tests

Needs lake (Lean's elan installs it) and a Python with the packages of python/requirements-lock.txt: python/.venv if it is
there, else python3, or the one that PYTHON names. A step that reads the compiled library runs `build` first; `build` fetches
mathlib's compiled files if they are not in .lake/ yet. When they cannot be had it stops; ALLOW_SOURCE_BUILD=1 then
compiles mathlib from its sources (hours, the same result). What is compiled stays in .lake/ for the next run.
Each step writes a log into validation/ (VALIDATE_LOGS names another folder). VALIDATE_JOBS is the number of processes at once
(default: half the cores; the long steps take up to 3 GB for each, `unread` 9 GB for its one).
EOF
}

steps=""
[ "$#" -gt 0 ] || set -- quick
for a in "$@"; do case "$a" in
    quick|--quick) steps="$steps $QUICK" ;;
    full|--full) steps="$steps $QUICK $LONG" ;;
    lean) steps="$steps $LEAN" ;;
    help|-h|--help) usage; exit 0 ;;
    *) case " $QUICK $LONG " in *" $a "*) steps="$steps $a" ;; *) echo "error: no step '$a'" >&2; usage >&2; exit 2 ;; esac ;;
esac; done

# What reads the compiled library needs it built.
case " $steps " in *" build "*) ;; *)
    for s in $steps; do case "$s" in fence|headers|links|python|python-slow|ruff) ;; *) steps="build $steps"; break ;; esac; done ;;
esac
mkdir -p "$LOGS" || exit 2
LOGS="$(cd "$LOGS" && pwd)"
unset PG_DIR
export PYTHONDONTWRITEBYTECODE=1 CHECK_JOBS="$JOBS" PRICED_GRAMMARS="$TOP/lean"

tests() {
    cd "$TOP/python" || return 1
    "$PY" -c 'import numpy, scipy, threadpoolctl, pytest, xdist' || { echo "$PY lacks a package of python/requirements-lock.txt"; return 1; }
    PYTHONPATH="$TOP/python" "$PY" -m pytest -n "$JOBS" -q -p no:cacheprovider "$@"
}

# mathlib's compiled files, into .lake/packages. A download that did not end is taken up again. `lake build` would compile
# all of mathlib without a word if they were missing, so their presence is asked here.
mathlib() {
    cd "$TOP" || return 1
    local olean=.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean own=""
    case "${MATHLIB_CACHE_DIR:-}" in "$TOP"/.lake/*) own="$MATHLIB_CACHE_DIR" ;; esac      # the container's: inside this folder
    if [ -f "$olean" ] && { [ -z "$own" ] || [ -z "$(ls -A "$own" 2>/dev/null)" ]; }; then return 0; fi
    if { ! lake exe cache get || [ ! -f "$olean" ]; } && [ "${ALLOW_SOURCE_BUILD:-0}" != 1 ]; then
        echo "mathlib's compiled files could not all be fetched. Run again; if that does not help, remove .lake/packages and run again. ALLOW_SOURCE_BUILD=1 compiles what is missing from its sources (hours, the same result)"; return 1
    fi
    if [ -n "$own" ]; then rm -rf -- "${own:?}"; fi      # the archives, 5 GB; what they held is unpacked
}

build() {
    mathlib && LEAN_NUM_THREADS="$JOBS" bash "$TOP/lean/checks/check.sh" build
}

run() {
    case "$1" in
        build) build ;;
        python) tests ;;
        python-slow) tests -m "slow and not timing" ;;
        ruff) cd "$TOP/python" && "$PY" -m ruff check --no-cache scfg examples tools tests ;;
        links) "$PY" "$TOP/lean/checks/links.py" ;;
        *) bash "$TOP/lean/checks/check.sh" "$1" ;;
    esac
}

case " $steps " in *" build "*) [ -d "$TOP/.lake/build/lib/lean/Book" ] || echo "the first run fetches mathlib and compiles the library; $LOGS/build.log grows meanwhile" ;; esac
failed=""; count=0; start=$SECONDS
for s in $steps; do
    t=$SECONDS
    if ( run "$s" ) > "$LOGS/$s.log" 2>&1; then
        printf 'ok    %-12s %5d s   %s\n' "$s" $((SECONDS - t)) "$(tail -1 "$LOGS/$s.log" | cut -c1-150)"
    else
        printf 'FAIL  %-12s %5d s   %s\n' "$s" $((SECONDS - t)) "$LOGS/$s.log"
        tr '\r' '\n' < "$LOGS/$s.log" | tail -30 | sed 's/^/      | /'
        failed="$failed $s"
        [ "$s" != build ] || break      # nothing after it could be read
    fi
    count=$((count + 1))
done
if [ -n "$failed" ]; then echo "STATUS: FAIL$failed (logs in $LOGS)"; exit 1; fi
echo "STATUS: OK $count steps in $((SECONDS - start)) s"

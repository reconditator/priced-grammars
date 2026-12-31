#!/usr/bin/env python3
"""lint.py [--jobs N] [--work DIR] [--modules M ...] [--accepted TSV] [--reuse] [--selftest]: the linters over every module of the library.

Each module of `PricedGrammars` (the axiom record apart) is copied into the work folder as `LintCopy.lean`. After its last import line the copy gets
every `linter.style.*` option of the pinned mathlib that is switched by true or false, and four more; at its end it gets the command `#lint`, which runs
the environment linters of batteries. Lean elaborates the copy, and what it says is read. The options are asked of mathlib at every run, not listed here.

A module is clean when `#lint` reports no error and no linter prints a line. The return code is not asked: a style linter warns and leaves it at 0.
What is let through stands in accepted/lint.tsv, and the list is read both ways: a fault that is not on it fails, and so does a row that no longer fires.
A second, textual check: in a `variable` line `[Fintype X]` stands before `[DecidableEq X]`.

--reuse     judge the answers of the last run in the work folder; nothing is elaborated
--selftest  plant faults in copies of two modules; each has to be seen
Needs a built package. Writes only into the work folder (default .lake/checks/lint). A whole run takes 20 to 60 minutes. Last line: STATUS."""
import argparse
import collections
import concurrent.futures
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.environ.get("PG_DIR") or os.path.dirname(HERE))
LEFT_OUT = {"linter.style.commandStart", "linter.style.longFile", "linter.style.longFileDefValue"}
FOUR_MORE = ["linter.unusedTactic", "linter.unnecessarySimpa", "linter.unusedVariables", "linter.dupNamespace"]
FLAGS = ["-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true", "-DmaxSynthPendingDepth=3", "-DmaxErrors=100000"]
ASK = """import Mathlib
open Lean
#eval show IO Unit from do
  for (n, d) in (← Lean.getOptionDecls).toList do
    if n.toString.startsWith "linter." then
      IO.println s!"{n} :: {match d.defValue with | .ofBool _ => "Bool" | _ => "other"}"
"""


def end(code, text):
    print(f"STATUS: {code} {text}")
    sys.exit(0 if code == "OK" else 1)


def read(p):
    with open(p, encoding="utf-8", errors="replace") as f:
        return f.read()


def write(p, t):
    with open(p, "w", encoding="utf-8") as f:
        f.write(t)


def lake_env():
    """the environment and the compiler `lake env` gives, asked once"""
    r = subprocess.run(["lake", "-d", "..", "env"], cwd=ROOT, capture_output=True, text=True)
    if r.returncode:
        end("FAIL", "lint: `lake env` does not run in " + ROOT)
    env = dict(os.environ, **dict(l.split("=", 1) for l in r.stdout.split("\n") if "=" in l))
    lean = subprocess.run(["lake", "-d", "..", "env", "which", "lean"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    return env, lean


def options(work, env, lean):
    """the block of `set_option` lines, from the pinned mathlib"""
    write(work + "/Ask.lean", ASK)
    r = subprocess.run([lean, work + "/Ask.lean"], cwd=ROOT, env=env, capture_output=True, text=True)
    rows = [l.split(" :: ") for l in r.stdout.split("\n") if l.startswith("linter.style.")]
    if r.returncode or not rows:
        print((r.stdout + r.stderr)[:2000])
        end("FAIL", "lint: mathlib's linter options could not be read")
    kept = [n for n, k in rows if n not in LEFT_OUT]
    names = sorted([n for n, k in rows if n not in LEFT_OUT and k == "Bool"] + FOUR_MORE)
    # last, for once it is on it refuses some of the `set_option` lines after it
    last = "linter.style.setOption"
    names = [n for n in names if n != last] + ([last] if last in names else [])
    print(f"linter options: {len(rows)} of mathlib's style, {len(kept)} after the three left out, {len(names) - len(FOUR_MORE)} of them switches; "
          f"with the four others {len(names)} are set")
    return "".join(f"set_option {n} true\n" for n in names)


def copy_of(text, block):
    """the module with the options after its last import and `#lint` at its end"""
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    at = -1
    for i, l in enumerate(lines):
        if l.startswith("/-!"):
            break
        if re.match(r"(public |meta |public meta )?import ", l):
            at = i
    return "\n".join(lines[:at + 1]) + "\n" + block + "\n".join(lines[at + 1:]) + "\n#lint\n" if at >= 0 else text + "\n#lint\n"


def lint(module, text, work, block, env, lean):
    d = f"{work}/copies/{module.replace('.', '_')}"
    os.makedirs(d, exist_ok=True)
    write(d + "/rc", "")
    write(d + "/LintCopy.lean", copy_of(text, block))
    r = subprocess.run([lean, *FLAGS, d + "/LintCopy.lean"], cwd=ROOT, env=env, capture_output=True)
    # what went to stderr comes after what went to stdout, so that a trace does not cut a message in two
    with open(d + "/out.txt", "wb") as f:
        f.write(r.stdout + r.stderr)
    write(d + "/rc", str(r.returncode))


def accepted(path):
    errors, messages, order = {}, [], None
    for l in read(path).split("\n"):
        c = l.split("\t")
        if l.startswith("#") or len(c) < 3:
            continue
        if c[0] == "ERRORS":
            errors[c[1]] = int(c[2])
        elif c[0] == "MESSAGE":
            messages.append(c[1])
        elif c[0] == "BINDER" and c[1] == "order-violations":
            order = int(c[2])
        else:
            end("FAIL", f"lint: a row of {path} that is not understood: {l[:80]}")
    return errors, messages, order


SAID = re.compile(r"^([^\s:]*LintCopy\.lean):(\d+):(\d+): (error|warning|information)(?:\[[^\]]*\])?: (.*)$")
BY = re.compile(r"set_option (linter\.[A-Za-z.]+) false")
FOUND = re.compile(r"-- Found (\d+) errors?")


def verdict(modules, work, errors, messages):
    """{module: why it is not clean}; how many modules carry nothing at all; how often each accepted message was printed"""
    red, clean, passed = {}, 0, collections.Counter()
    for m in modules:
        d = f"{work}/copies/{m.replace('.', '_')}"
        rc = read(d + "/rc").strip() if os.path.exists(d + "/rc") else ""
        if not rc:
            red[m] = "no answer: it was not linted"
            continue
        out = read(d + "/out.txt")
        blocks, cur = [], None
        for l in out.split("\n"):
            x = SAID.match(l)
            if x:
                cur = [x[5], []]
                blocks.append(cur)
            elif cur:
                cur[1].append(l)
        found, said = None, []
        for msg, body in blocks:
            x = FOUND.match(msg)
            if x:
                found = int(x[1])
            elif msg in messages:
                passed[msg] += 1
            else:
                by = BY.search("\n".join([msg, *body]))
                said.append(by[1] if by else "no linter named")
        if found is None and "-- All linting checks passed!" in out:
            found = 0
        # an instance without a name is called after the file it is compiled in, so in the copy it has another name than in the library
        renamed = sum(l.startswith("#check") and "__stdin" in l for l in out.split("\n"))
        n = None if found is None else found - renamed
        why = []
        if found is None:
            why.append("no report of `#lint` in the output")
        if said:
            why.append(f"{len(said)} lines of linters: {'; '.join(sorted(set(said)))}")
        if out.count("__stdin") - 2 * renamed:
            why.append("a name with `__stdin` outside the lines that explain it")
        if "deprecat" in out:
            why.append("a deprecated name is used")
        if n and errors.get(m) != n:
            why.append(f"{n} errors of `#lint`, " + (f"the list accepts {errors[m]}" if m in errors else "not on the accepted list"))
        if not n and m in errors:
            why.append(f"a stale row: the list accepts {errors[m]} errors and there are none")
        if n == 0 and rc != "0" and not why and not renamed:
            why.append(f"return code {rc} with a clean report")
        clean += n == 0 and not said and "deprecat" not in out
        if why:
            red[m] = "; ".join(why)
    for m in errors:
        if m not in modules:
            red[m] = "a stale row: no such module was linted"
    return red, clean, passed


def binder_order():
    """the `variable` lines in which `[DecidableEq X]` stands before `[Fintype X]`"""
    bad, lines, pairs = [], 0, 0
    for d, _, fs in os.walk(ROOT + "/PricedGrammars"):
        for f in sorted(fs):
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            for k, l in enumerate(read(p).split("\n"), 1):
                if not l.startswith("variable"):
                    continue
                lines += 1
                seen = {}
                for i, b in enumerate(re.findall(r"\[([^\[\]]*)\]", l)):
                    x = re.match(r"\s*(?:\w+\s*:\s*)?(\w+)\s+(\w+)\s*$", b)
                    if x:
                        seen.setdefault(x[2], {}).setdefault(x[1], i)
                for c in seen.values():
                    if "Fintype" in c and "DecidableEq" in c:
                        pairs += 1
                        if c["DecidableEq"] < c["Fintype"]:
                            bad.append(f"{os.path.relpath(p, ROOT)}:{k}")
    print(f"binder order: {lines} `variable` lines, {pairs} with both classes, {len(bad)} in the wrong order")
    return bad


def selftest(work, block, env, lean):
    text = read(ROOT + "/PricedGrammars/Skeleton/Basic.lean")
    w = work + "/selftest"
    cases = {"Clean": text, "LongLine": text.rstrip("\n") + "\n-- " + "x" * 110 + "\n",
             "NoDoc": "import PricedGrammars.Skeleton.Basic\n\ndef planted_without_docstring : Nat := 0\n"}
    for k, t in cases.items():
        lint(k, t, w, block, env, lean)
    msgs = accepted(HERE + "/accepted/lint.tsv")[1]
    red = lambda mods, errs: verdict(mods, w, errs, msgs)[0]
    checks = [("the module as it stands is clean", red(["Clean"], {}) == {}),
              ("a line of 113 characters is reported", "longLine" in red(["LongLine"], {}).get("LongLine", "")),
              ("the return code alone would have passed it", read(w + "/copies/LongLine/rc").strip() == "0"),
              ("a definition without a docstring is reported", "not on the accepted list" in red(["NoDoc"], {}).get("NoDoc", "")),
              ("a wrong number on the list is reported", "accepts 99" in red(["NoDoc"], {"NoDoc": 99}).get("NoDoc", "")),
              ("a row that no longer fires is reported", "stale" in red(["Clean"], {"Clean": 1}).get("Clean", "")),
              ("a module without an answer is reported", "no answer" in red(["Missing"], {}).get("Missing", ""))]
    for t, ok in checks:
        print("ok   " if ok else "WRONG", t)
    bad = sum(not ok for _, ok in checks)
    end("FAIL" if bad else "OK", f"lint self-test: {len(checks) - bad} of {len(checks)}")


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--jobs", type=int, default=int(os.environ.get("CHECK_JOBS") or max(1, (os.cpu_count() or 2) // 2)))
    a.add_argument("--work", default=os.path.dirname(ROOT) + "/.lake/checks/lint")
    a.add_argument("--modules", nargs="+")
    a.add_argument("--accepted", default=HERE + "/accepted/lint.tsv")
    a.add_argument("--reuse", action="store_true")
    a.add_argument("--selftest", action="store_true")
    a = a.parse_args()
    work = os.path.abspath(a.work)
    os.makedirs(work, exist_ok=True)
    if not a.reuse:
        env, lean = lake_env()
        block = options(work, env, lean)
        if a.selftest:
            selftest(work, block, env, lean)
    files = [os.path.relpath(os.path.join(d, f), ROOT) for d, _, fs in os.walk(ROOT + "/PricedGrammars") for f in fs
             if f.endswith(".lean") and f != "Audit.lean"]
    modules = sorted(f[:-5].replace(os.sep, ".") for f in files)
    if a.modules:
        unknown = set(a.modules) - set(modules)
        if unknown:
            end("FAIL", "lint: no such module: " + ", ".join(sorted(unknown)))
        modules = sorted(set(a.modules))
    if not a.reuse:
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
            todo = [ex.submit(lint, m, read(f"{ROOT}/{m.replace('.', '/')}.lean"), work, block, env, lean) for m in modules]
            for k, t in enumerate(concurrent.futures.as_completed(todo), 1):
                t.result()
                if k % 500 == 0:
                    print(f"{k} of {len(modules)} modules", flush=True)
    errors, messages, order = accepted(a.accepted)
    if a.modules:
        errors = {m: n for m, n in errors.items() if m in modules}
    red, clean, passed = verdict(modules, work, errors, messages)
    print(f"modules linted: {len(modules)}, clean: {clean}; accepted rows: {len(errors)}")
    for m, n in passed.items():
        print(f"  let through {n} times: {m}")
    wrong = binder_order()
    for m, w in list(red.items())[:60]:
        print(f"  {m}: {w}")
    for w in wrong[:20]:
        print("  binder order:", w)
    if len(wrong) != (order or 0):
        red["binder order"] = ""
    end("FAIL" if red else "OK", f"lint: {len(modules)} modules, {len(red)} faults")


if __name__ == "__main__":
    main()

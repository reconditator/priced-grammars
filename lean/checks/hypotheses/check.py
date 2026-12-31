#!/usr/bin/env python3
"""check.py [<package root>, default the one this folder stands in] [--changed-since <commit>] [--all] [--names <list>] [--library <list>] [--selftest]
                       [--slots] [--no-instances] [--resume] [--work DIR] [--threads N] [--secs S] [--clash S]
         [--memory-max SIZE]

WHAT IT ASKS. A theorem whose assumptions can never hold together is true and says nothing, and Lean does not complain. For every
statement of the Book this check asks whether its assumptions can hold together. A statement is cut into BRANCHES: one way down
through its "for all", "and", "if and only if", "or" and "there is", as far as the last assumption on that way. So an assumption
that sits inside a conclusion ("..., and if A then B") is asked about too.

For every branch, two searches:
  CLASH     Can the library refute the branch? For each assumption the search tries to prove its opposite from the other assumptions
            and the theorems of the library. A hit is a proof of False which Lean's kernel has checked. It is tried a second time with
            a rule and one of its productions at hand: a hit only then means the assumptions hold on the empty grammar alone.
  INSTANCE  Are there values (a grammar, a charge, a law, numbers ...) at which all assumptions of the branch hold? An instance counts
            only as a proof the kernel has checked, without `sorry`. The values and proofs come from values.tsv where the branch has
            lines there, else from a search over the small grammars of Store*.lean and the library's witnesses, or from
            Hand.lean. The store (every Store module and Hand) is audited at each compilation: three standard axioms only.

WHAT THE ANSWERS MEAN.
  clash      A finding: this branch says nothing. Cure the statement. A witness may show on purpose that a condition of a theorem is met
             because nothing falls under it; such a hit is printed at every run all the same, and its docstring says so to the reader.
  instance   The assumptions hold together at the values printed beside it. Whether that case is an interesting one, a reader judges.
  undecided  Neither search came to an end. This is NOT a pass. It says that nobody has shown the branch to speak of anything;
             the reason is printed (what could not be proved at the values tried, or that time ran out). The cure is an instance:
             lines in values.tsv, or a theorem in Hand.lean:  theorem name : sat% <statement> "<path>" := <proof>
  finding    A theorem named in findings.tsv, applied to the assumptions of the branch, gives False, and the kernel took it:
             no values exist, the branch says nothing. Cure the statement, then take the line out. The file is empty when nothing is owed.
No list calls a statement right. hints.tsv says which values to try first and nothing else: every run makes the proof anew.

WHAT IT CANNOT SEE.
  - The clash search goes TWO theorems deep: an opposite that needs a third library theorem on the way is not found (planted case
    clash_three_deep), nor one that needs a calculation, an induction or a case split.
  - A clash the library has no theorem for stays hidden. Such a branch comes out as undecided, never as right.
  - An instance shows that the assumptions can hold, not that the statement says what the page says, nor that every assumption is needed.
  - An instance is looked for at one universe level, the lowest.
  - `--changed-since` reads the texts: statements that changed, and statements that speak of a definition that changed. A new library
    theorem that would refute an old statement, or a change in an instance without a name, is seen by --all only.
  - What is compiled is what is checked. Build the package first (`lake build --no-build` is asked whether there is something left to build).

THE RUNS. --changed-since <commit>: the statements changed since a commit. --all: every statement of the Book. --names <file>: those named in
the file, one to a line. --library <file>: CLASH only, for theorems of the library. --selftest: the planted cases. --no-instances: CLASH only.
--names <file> --slots: no search; writes slots.txt, the branches of those statements with the variables and assumptions that need a value or a proof.
A statement whose computation does not come back is printed as NO ANSWER; ask it again with --names and --no-instances.
--resume: goes on with the answers of a run that was cut off, in the same work folder and on the same package.

COST, measured at 6 threads on a busy machine of 20 cores. The support files are compiled once for each state of the package: 15 minutes. --all with
--secs 120: 40 minutes more for 5,320 statements, 7,063 branches. --library with 11,557 theorems: 12 minutes at 2 threads.
A search that ran out of time is repeated once at the end of the run with four times the time.
--memory-max 24G: each compilation runs under that limit, where the machine has systemd.
Writes only under --work (default .lake/checks/hypotheses). report.tsv there has one line for each branch.
Last line: STATUS: FAIL (a clash, a branch lost, an instance by hand that no longer fits, another axiom in the store),
OTHER (undecided branches, or findings), OK (an instance for every branch)."""
import argparse
import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = HERE
STORES = open(SRC + "/stores.txt", encoding="utf-8").read().split() if os.path.exists(SRC + "/stores.txt") else []
MODULES = ["Chains", "Engine", "Light", "Sat", "Store", "Store2", "Store3", "Store4", "Store5", "Store6", "Store7", "Deep"] + STORES + ["Facts", "Hand", "Audit", "Planted"]
# what the planted cases must give: C a clash, N a clash once there is a rule, U undecided, I an instance; per statement, the set of its branches' answers
PLANTED = {"clash_order": "C", "clash_productive": "C", "only_empty": "N", "only_no_rule": "N", "clash_inside": "C", "clash_library": "C",
           "f1_as_it_stood": "CI", "clash_two_notions": "C", "clash_empty_side": "CI", "clash_exists": "C", "clash_two_deep": "C",
           "clash_three_deep": "U", "sound": "I"}


def text_of(m):
    """a support file as it is compiled: those that read the whole store get the import lines of stores.txt, the newest first"""
    t = open(f"{SRC}/{m}.lean", encoding="utf-8").read()
    at = {"Check": "import Store12\n", "Facts": "import Store12\n", "Audit": "import Hand\n"}.get(m)
    if at:
        if at not in t:
            die(f"{m}.lean lost its line {at.strip()}")
        more = [x for x in reversed(STORES) if f"import {x}\n" not in t]
        t = t.replace(at, at + "".join(f"import {x}\n" for x in more), 1)
    return t


def die(msg):
    print("STATUS: FAIL " + msg)
    sys.exit(1)


class Lean:
    def __init__(self, root, work, threads, memory):
        self.root, self.work, self.threads, self.memory = root, work, threads, memory
        os.makedirs(work + "/src", exist_ok=True), os.makedirs(work + "/olean", exist_ok=True), os.makedirs(work + "/tmp", exist_ok=True)
        self.lean = subprocess.run(["lake", "-d", "..", "env", "which", "lean"], cwd=root, capture_output=True, text=True).stdout.strip()
        r = subprocess.run(["lake", "-d", "..", "env", "printenv", "LEAN_PATH"], cwd=root, capture_output=True, text=True)
        if r.returncode:
            die("lake env does not run in " + root)
        self.path = r.stdout.strip().split("\n")[-1] + ":" + work + "/olean"
        t = open(root + "/../lakefile.toml", encoding="utf-8").read()
        m = re.search(r"(?m)^\[leanOptions\]\n(.*?)(?=^\[|\Z)", t, re.S)
        self.opts = ["-D" + re.sub(r'[ \t"]', "", l.split("#")[0]) for l in (m[1] if m else "").split("\n")
                     if "=" in l.split("#")[0] and "linter" not in l]

    def run(self, module, env=None, olean=False):
        """compile one of our files; (return code, output)"""
        e = dict(os.environ, LEAN_PATH=self.path, TMPDIR=self.work + "/tmp", LEAN_NUM_THREADS=str(self.threads), **(env or {}))
        c = ["nice", "-n", "15", self.lean, *self.opts, "--root=" + self.work + "/src"]
        if olean:
            c += ["-o", f"{self.work}/olean/{module}.olean"]
        if self.memory and shutil.which("systemd-run"):
            c = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=" + self.memory, "-p", "MemorySwapMax=0"] + c
        s = time.time()
        r = subprocess.run(c + [f"{self.work}/src/{module}.lean"], cwd=self.root, env=e, capture_output=True, text=True)
        open(f"{self.work}/{module}.log", "w", encoding="utf-8").write(r.stdout + r.stderr)
        self.secs = time.time() - s
        return r.returncode, r.stdout + r.stderr


def package_state(root):
    """what the support files depend on: every compiled file of the package (name, size, time) and the toolchain"""
    h = hashlib.sha256(open(root + "/../lean-toolchain", "rb").read())
    for lib in ("PricedGrammars", "Book"):
        for d, ds, fs in os.walk(f"{root}/../.lake/build/lib/lean/{lib}", followlinks=True):
            ds.sort()
            for f in sorted(fs):
                if f.endswith(".olean"):
                    s = os.stat(os.path.join(d, f))
                    h.update(f"{os.path.join(d, f)} {s.st_size} {s.st_mtime_ns}\n".encode())
    return h.hexdigest()


def without_misfits(L, o):
    """an instance by hand whose statement changed is taken out of the work copy of Hand.lean; its name"""
    f = f"{L.work}/src/Hand.lean"
    t = open(f, encoding="utf-8").read().split("\n")
    at = [int(x) for x in re.findall(r"Hand\.lean:(\d+):\d+: error", o)]
    i = max((h for h, l in enumerate(t) if re.match(r"theorem \S+", l) and at and h < at[0]), default=None)
    if i is None:
        return None
    j = min((h for h in range(i + 1, len(t)) if re.match(r"(theorem|/--|end|open|section)", t[h])), default=len(t))
    n = t[i].split()[1]
    t[i:j] = [""] * (j - i)
    open(f, "w", encoding="utf-8").write("\n".join(t))
    return n


def prepare(L):
    """the support files, compiled where they or the package changed; the store of facts. Returns the instances by hand that no longer fit."""
    kf = L.work + "/state.json"
    old = json.load(open(kf)) if os.path.exists(kf) else {}
    new, key = {}, package_state(L.root)
    for m in MODULES + ["List", "Slots", "Check"]:
        t = text_of(m).encode()
        if m in ("Facts", "List", "Slots", "Check", "Audit"):
            new[m] = hashlib.sha256(key.encode() + t).hexdigest()
        else:
            key = new[m] = hashlib.sha256(key.encode() + t).hexdigest()
        if old.get(m) == new[m]:
            if m == "Hand":
                new["lost"] = old.get("lost", [])
            continue
        open(f"{L.work}/src/{m}.lean", "wb").write(t)
        if m in ("List", "Slots", "Check"):
            continue
        if m == "Facts":
            r, o = L.run(m, {"OUT": L.work + "/facts.tsv", "ALL": "1", "THREADS": str(L.threads)})
        elif m == "Audit":
            r, o = L.run(m)
            last = [l for l in o.split("\n") if l.startswith("AUDIT ")]
            if r or not last or not last[0].endswith(" 0 with other axioms"):
                json.dump({k: v for k, v in new.items() if k != m}, open(kf, "w"))
                die(f"the axioms of the store: {last[0] if last else 'no answer'}: {L.work}/Audit.log")
            print(last[0], flush=True)
        else:
            r, o = L.run(m, olean=True)
        gone = []
        while r and m == "Hand":
            n = without_misfits(L, o)
            if n is None:
                break
            gone.append(n)
            r, o = L.run(m, olean=True)
        if m == "Hand":
            new["lost"] = gone
        if r:
            json.dump({k: v for k, v in new.items() if k != m}, open(kf, "w"))
            die(f"the support file {m}.lean does not compile: {L.work}/{m}.log")
        print(f"{m} {L.secs:.0f} s", flush=True)
    json.dump(new, open(kf, "w"))
    return new.get("lost", [])


HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec|meta|scoped|local)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|inductive|class(?:\s+inductive)?|instance|opaque|axiom)\b[ \t]*([^\s:({\[⦃]*)")


def declarations(text):
    """full name -> text that matters (a theorem: its statement; anything else: all of it), comments and blank space aside"""
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", " ", text)
    out, stack, cur, buf, unnamed = {}, [], None, [], 0

    def close():
        if cur:
            b = "\n".join(buf)
            if cur[0] in ("theorem", "lemma"):
                d = 0
                for i, ch in enumerate(b):
                    d += (ch in "([{⟨⦃") - (ch in ")]}⟩⦄")
                    if d == 0 and b.startswith(":=", i):
                        b = b[:i]
                        break
            out[cur[1]] = " ".join(b.split())
    for l in text.split("\n"):
        m = re.match(r"(namespace|section|end|mutual)\b\s*(\S*)", re.sub(r"^(?:@\[[^\]]*\]\s*|public\s+|noncomputable\s+)*(?=section)", "", l))
        h = HEAD.match(l)
        if m or h or re.match(r"(open|variable|universe|set_option|attribute|import|export|alias|notation|#)\b", l):
            close()
            cur, buf = None, []
        if m:
            if m[1] == "end":
                if stack:
                    stack.pop()
            else:
                stack.append(m[2] if m[1] == "namespace" else None)
        if h:
            n = h[2]
            if not n:
                unnamed += 1
                n = f"(instance {unnamed} without a name)"
            ns = ".".join(x for x in stack if x)
            cur = (h[1], n[7:] if n.startswith("_root_.") else (ns + "." if ns else "") + n)
        if re.match(r"variable\b", l):      # a changed variable line touches everything below it
            out.setdefault("(variables)", "")
            out["(variables)"] += " ".join(l.split()) + "|"
        if cur:
            buf.append(l)
    close()
    return out


def changed(root, commit):
    if not shutil.which("git"):
        die("--changed-since needs git")
    # the package is a folder of its repository: every name is asked for, and given, relative to that folder
    r = subprocess.run(["git", "-C", root, "diff", "--relative", "--name-only", commit, "--", "*.lean"], capture_output=True, text=True)
    if r.returncode:
        die("git does not know " + commit)
    new = subprocess.run(["git", "-C", root, "ls-files", "-o", "--exclude-standard", "--", "*.lean"], capture_output=True, text=True).stdout
    names, notes = [], []
    for f in sorted(set((r.stdout + new).split())):
        if not re.match(r"(PricedGrammars|Book)/", f) or f.endswith("Audit.lean"):
            continue
        o = subprocess.run(["git", "-C", root, "show", f"{commit}:./{f}"], capture_output=True, text=True)
        a = declarations(o.stdout) if o.returncode == 0 else {}
        b = declarations(open(f"{root}/{f}", encoding="utf-8").read()) if os.path.exists(f"{root}/{f}") else {}
        ch = [n for n in b if a.get(n) != b[n]]
        if "(variables)" in ch:
            ch = list(b)
        for n in ch:
            (notes if n.startswith("(") else names).append(f"{f}: {n}" if n.startswith("(") else n)
    return names, [n for n in notes if "(variables)" not in n]


def main():
    p = argparse.ArgumentParser(add_help=True, usage=__doc__.replace("%", "%%"))
    p.add_argument("root", nargs="?", default=os.environ.get("PG_DIR") or os.path.dirname(os.path.dirname(HERE)))
    p.add_argument("--changed-since")
    p.add_argument("--all", action="store_true")
    p.add_argument("--names")
    p.add_argument("--library")
    p.add_argument("--selftest", action="store_true")
    p.add_argument("--work")
    p.add_argument("--threads", type=int, default=4)
    p.add_argument("--secs", type=int, default=20)
    p.add_argument("--clash", type=int, default=20)
    p.add_argument("--memory-max", default="")
    p.add_argument("--no-instances", action="store_true")
    p.add_argument("--slots", action="store_true")
    p.add_argument("--resume", action="store_true")
    a = p.parse_args()
    if sum(map(bool, (a.changed_since, a.all, a.names, a.library, a.selftest))) != 1:
        die("one of --changed-since, --all, --names, --library, --selftest")
    root = os.path.abspath(a.root)
    a.work = os.path.abspath(a.work or os.path.join(os.environ.get("CHECK_WORK") or root + "/../.lake/checks", "hypotheses"))
    r = subprocess.run(["lake", "-d", "..", "build", "--no-build", "PricedGrammars", "Book"], cwd=root, capture_output=True, text=True)
    if r.returncode:
        die("what is compiled is not what stands in the sources: run `lake build` first")
    L = Lean(root, a.work, a.threads, a.memory_max)
    lost = prepare(L)
    w = a.work
    env = {"OUT": w + "/list.txt"}
    if a.library or a.names:
        env["NAMES"] = os.path.abspath(a.library or a.names)
    if a.changed_since:
        names, notes = changed(root, a.changed_since)
        open(w + "/changed.txt", "w", encoding="utf-8").write("\n".join(names) + "\n")
        env["CHANGED"] = w + "/changed.txt"
        for n in notes:
            print("not followed:", n)
        print(f"declarations with a changed text: {len(names)}")
    if a.selftest:
        open(w + "/list.txt", "w").write("".join(f"Planted.{n}\n" for n in PLANTED))
    else:
        r, o = L.run("List", env)
        if r or "listed" not in o:
            die(f"the statements could not be listed: {w}/List.log")
        for l in o.split("\n"):
            if l.startswith(("missing", "notheorem")):
                print(l)
    listed = [l.strip() for l in open(w + "/list.txt", encoding="utf-8") if l.strip()]
    if not listed:
        print("STATUS: OK no statement to check")
        return 0
    if a.slots:
        r, o = L.run("Slots", {"LIST": w + "/list.txt", "OUT": w + "/slots.txt"})
        n = open(w + "/slots.txt", encoding="utf-8").read().count("## ") if not r else 0
        if r or not n:
            die(f"the branches could not be written: {w}/Slots.log")
        print(f"STATUS: OK {len(listed)} statements, {n} branches {w}/slots.txt")
        return 0
    if a.all and os.path.exists(SRC + "/values.tsv"):
        for n in sorted({l.split("\t")[0] for l in open(SRC + "/values.tsv", encoding="utf-8") if l.strip()} - set(listed)):
            print("values for a statement that is not in the Book:", n)
    env = {"LIST": w + "/list.txt", "FACTS": w + "/facts.tsv", "OUT": w + "/check.tsv", "HINTS": SRC + "/hints.tsv", "CLASH": str(a.clash),
           "SECS": "0" if a.library or a.no_instances else str(a.secs), "THREADS": str(a.threads)}
    if os.path.exists(SRC + "/values.tsv"):
        env["VALUES"] = SRC + "/values.tsv"
    if os.path.exists(SRC + "/stores.txt"):
        env["LATER"] = SRC + "/stores.txt"
    if os.path.exists(SRC + "/findings.tsv") and not a.library and not a.no_instances:
        env["FINDINGS"] = SRC + "/findings.tsv"
    rows, todo, again = [], listed, 0
    keep = f"{w}/rows.tsv"          # every answer as soon as a process ends: --resume goes on from there
    if a.resume and os.path.exists(keep):
        rows = [l.rstrip("\n").split("\t") for l in open(keep, encoding="utf-8")]
        done = {c[1] for c in rows if c[0] in "SEH"}
        todo = [n for n in listed if n not in done]
        print(f"taken from the run before: {len(listed) - len(todo)} statements")
    else:
        open(keep, "w").close()
    while todo:
        # a process that had to give up a computation ends early; the rest goes to a new one
        open(w + "/list.txt", "w", encoding="utf-8").write("\n".join(todo) + "\n")
        open(w + "/check.tsv", "w").close()
        r, o = L.run("Check", env)
        new = [l.rstrip("\n").split("\t") for l in open(w + "/check.tsv", encoding="utf-8")]
        new = [c for c in new if len(c) > 1]
        rows += [c for c in new if c[0] != "Z"]
        seen = {c[1] for c in new if c[0] in "SEH"}
        open(keep, "a", encoding="utf-8").write("".join("\t".join(c) + "\n" for c in new if c[0] != "Z"))
        if r or not new or new[-1][0] != "Z" or not seen:
            die(f"the check did not come to its end: {w}/Check.log")
        todo = [n for n in todo if n not in seen]
        if todo:
            again += 1
            print(f"process {again} ended, {len(todo)} statements left", flush=True)
    # a search that ran out of time says more about the load of the machine than about the branch: those statements once more, with four times the time
    slow = [] if a.library or a.no_instances or a.selftest else sorted({c[1] for c in rows if c[0] == "U" and c[4].startswith("out of time")})
    if slow:
        print(f"once more, with {4 * a.secs} s: {len(slow)} statements", flush=True)
        open(w + "/list.txt", "w", encoding="utf-8").write("\n".join(slow) + "\n")
        open(w + "/check.tsv", "w").close()
        r, o = L.run("Check", dict(env, SECS=str(4 * a.secs)))
        new = [l.rstrip("\n").split("\t") for l in open(w + "/check.tsv", encoding="utf-8")]
        new = [c for c in new if len(c) > 1 and c[0] != "Z"]
        better = {(c[1], c[2]) for c in new if c[0] in "IFCN"}
        rows = [c for c in rows if not (c[0] == "U" and (c[1], c[2]) in better)] + [c for c in new if c[0] in "IFCN"]
        open(keep, "w", encoding="utf-8").write("".join("\t".join(c) + "\n" for c in rows))
    branches, got, late, wrong = {}, collections.defaultdict(dict), {}, []
    for c in rows:
        if c[0] == "S":
            branches[c[1]] = int(c[3])
        elif c[0] in "CNIUF":
            got[c[1]][c[2]] = c
        elif c[0] == "T":
            late[(c[1], c[2])] = c
        elif c[0] in "EH":
            wrong.append((c[1], "error: " + c[2] if c[0] == "E" else "a computation in it did not come back in time"))
    with open(w + "/report.tsv", "w", encoding="utf-8") as f:
        for n in listed:
            if n in branches and not branches[n]:
                f.write(f"{n}\t\tassumes nothing\t\n")
            for q, c in got[n].items():
                word = {"C": "clash", "N": "clash once there is a rule", "I": "instance", "F": "finding: the assumptions contradict each other", "U": "undecided"}[c[0]]
                more = " (the clash search ran out of time)" if (n, q) in late else ""
                f.write(f"{n}\t{q}\t{word}\t{' | '.join(c[3:])}{more}\n")
    if a.selftest:
        bad = []
        for n, want in PLANTED.items():
            have = "".join(sorted({c[0] for c in got["Planted." + n].values()}))
            ok = have == want and len(got["Planted." + n]) == branches.get("Planted." + n)
            bad += [] if ok else [n]
            print(f"planted {n}: {have or '-'}, expected {want}{'' if ok else '   <-- WRONG'}")
        for x in wrong:
            print("WRONG", *x)
        print(f"STATUS: {'FAIL' if bad or wrong else 'OK'} {len(PLANTED) - len(bad)} of {len(PLANTED)} planted cases come out as they must, {w}/report.tsv")
        return 1 if bad or wrong else 0
    clash = [c for n in listed for c in got[n].values() if c[0] in "CN"]
    und = [c for n in listed for c in got[n].values() if c[0] == "U"]
    inst = sum(c[0] == "I" for n in listed for c in got[n].values())
    if not a.library and not a.no_instances:
        done = {x[0] for x in wrong}
        wrong += [(n, "branches without an answer") for n in listed if n not in done and len(got[n]) != branches.get(n)]
    else:
        wrong += [(n, "no answer") for n in listed if n not in branches and n not in {x[0] for x in wrong}]
    for c in clash:
        print("CLASH" if c[0] == "C" else "CLASH ONCE THERE IS A RULE", c[1], c[2], "|", c[3], "| by", c[4])
    finds = [c for n in listed for c in got[n].values() if c[0] == "F"]
    for c in finds:
        print("finding: no values satisfy the assumptions", c[1], c[2], "| by", c[3])
    for x in wrong:
        print("NO ANSWER", *x)
    for x in lost:
        print("INSTANCE BY HAND NO LONGER FITS", x)
    for c in und[:200]:
        print("undecided", c[1], c[2], "|", c[4] + (" (the clash search ran out of time)" if (c[1], c[2]) in late else ""))
    if len(und) > 200:
        print(f"... and {len(und) - 200} more undecided branches in {w}/report.tsv")
    nothing = sum(branches.get(n) == 0 for n in listed)
    full = sum(bool(branches.get(n)) and len(got[n]) == branches[n] and all(c[0] in "IF" for c in got[n].values()) for n in listed)
    if a.library or a.no_instances:
        for k in late:
            print("the clash search ran out of time", *k)
        s = f"{len(listed)} statements, instances not asked for, {sum(branches.values())} branches: {len(clash)} clashes, {len(late)} out of time"
        code = "FAIL" if clash or wrong else "OTHER" if late else "OK"
    else:
        s = (f"{len(listed)} statements: {nothing} assume nothing, {full} have an instance or a finding for every branch; branches: {inst} with an instance, "
             f"{len(finds)} findings, "
             f"{len(und)} undecided, {len(clash)} clashes")
        code = "FAIL" if clash or wrong or lost else "OTHER" if und or finds else "OK"
    print(f"STATUS: {code} {s}{f', {len(wrong)} without an answer' if wrong else ''}{f', {len(lost)} instances by hand no longer fit' if lost else ''} {w}/report.tsv")
    return {"OK": 0, "FAIL": 1, "OTHER": 2}[code]


if __name__ == "__main__":
    sys.exit(main())

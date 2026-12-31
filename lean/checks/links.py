#!/usr/bin/env python3
"""links.py [--books DIR] [--selftest]: the links from the books into the library.

Reads the books beside this package (`../books`, or --books): every link of the HTML pages and of the maps (`.html`, and the column `link` of the
`.tsv`), and every link inside the PDFs. For a link into the repository, relative or by its address on the web (`…/blob/<tag>/…`):

  * the file exists;
  * the line, or both ends of the range, exist in it;
  * where the link shows a declaration's name, the last part of the name stands in the lines it points at.

Each of these failing is a fault. So is a book whose PDF should lead into the library and has no such link (the Complete), and a page of a book that
is linked and not there. A link to a place on a page that the page does not have is counted and printed, and is no fault: it opens the page.
Links that leave the repository are counted, not opened. Stdlib only; nothing has to be built.
--selftest plants a missing file, a line past the end, a wrong name and a missing page; each has to be seen. Last line: STATUS."""
import argparse
import collections
import functools
import html
import os
import re
import sys
import urllib.parse
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.environ.get("PG_DIR") or os.path.dirname(HERE))
A = re.compile(r"<a\b([^>]*)>(.*?)</a>", re.S)
HREF = re.compile(r"""\bhref\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+))""")
ID = re.compile(r"""\b(?:id|name)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+))""")
LINES = re.compile(r"^L(\d+)(?:-L(\d+))?$")
NAME = re.compile(r"^[^\s()]+$")


@functools.lru_cache(maxsize=None)
def lines_of(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        return f.read().split("\n")


@functools.lru_cache(maxsize=None)
def ids_of(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        return {html.unescape(a or b or c) for a, b, c in ID.findall(f.read())}


def pdf_links(data):
    """the targets of the link annotations of a PDF, those in compressed object streams too"""
    parts = [data]
    for m in re.finditer(rb"stream\r?\n", data):
        try:
            d = zlib.decompressobj().decompress(data[m.end():])
        except zlib.error:
            continue
        if b"/URI" in d:
            parts.append(d)
    out = []
    for p in parts:
        for m in re.finditer(rb"/URI\s*\(((?:\\.|[^\\()])*)\)", p):
            out.append(re.sub(rb"\\(.)", rb"\1", m[1]).decode("utf-8", "replace"))
    return out


class Check:
    def __init__(self, root):
        self.root, self.n, self.faults, self.notes = root, collections.Counter(), [], []

    def link(self, src, target, text=None):
        """one link, found in the file src; True when it leads into the library"""
        t = html.unescape(target)
        u = urllib.parse.urlsplit(t)
        if u.scheme in ("http", "https"):
            m = re.match(r"/[^/]+/[^/]+/blob/[^/]+/((?:lean|python|books)/.*)$", u.path)
            if not m:
                self.n["links that leave the repository"] += 1
                return False
            path = os.path.join(self.root, urllib.parse.unquote(m[1]))
        elif u.scheme:
            self.n["links that leave the repository"] += 1
            return False
        else:
            path = os.path.normpath(os.path.join(os.path.dirname(src), urllib.parse.unquote(u.path))) if u.path else src
        where = os.path.relpath(src, self.root)
        lib = path.startswith(PKG + os.sep)
        if not os.path.exists(path):
            self.faults.append(f"{where}: no such file: {t}")
            return lib
        if not lib:
            self.n["links between pages"] += 1
            if u.fragment and path.endswith(".html") and urllib.parse.unquote(u.fragment) not in ids_of(path):
                self.notes.append(f"{where}: the page has no such place: {t}")
            return False
        self.n["links into the library"] += 1
        m = LINES.match(u.fragment)
        if u.fragment and not m:
            self.faults.append(f"{where}: not a line: {t}")
        elif m:
            a, b, all_ = int(m[1]), int(m[2] or m[1]), lines_of(path)
            if not 1 <= a <= b <= len(all_):
                self.faults.append(f"{where}: {os.path.relpath(path, self.root)} has {len(all_)} lines: {t}")
            elif text and NAME.match(text):
                self.n["names looked up at their lines"] += 1
                if text.split(".")[-1] not in " ".join(all_[a - 1:b]):
                    self.faults.append(f"{where}: {text} does not stand there: {t}")
        return True

    def file(self, p):
        before = self.n["links into the library"]
        if p.endswith(".html"):
            with open(p, encoding="utf-8", errors="replace") as f:
                t = f.read()
            for at, body in A.findall(t):
                h = HREF.search(at)
                if h:
                    text = html.unescape(re.sub(r"<[^>]*>", "", body)).replace("\u200b", "").strip()
                    self.link(p, h[1] or h[2] or h[3] or "", text)
        elif p.endswith(".tsv"):
            head = None
            for l in lines_of(p):
                c = l.split("\t")
                if l.startswith("#") or not l:
                    continue
                if head is None:
                    head = c
                    if "link" not in head:
                        break
                    continue
                row = dict(zip(head, c))
                if not re.match(r"printed as ", row.get("link") or "printed as "):   # a part that another entry prints: words, no link
                    self.link(p, row["link"], row.get("lean_name"))
        elif p.endswith(".pdf"):
            with open(p, "rb") as f:
                for t in pdf_links(f.read()):
                    self.link(p, t)
            n = self.n["links into the library"] - before
            print(f"{os.path.relpath(p, self.root)}: {n} links into the library")
            if not n and "(Complete)" in os.path.basename(p):
                self.faults.append(f"{os.path.relpath(p, self.root)}: no link into the library")
        self.n["files read"] += 1


def selftest():
    c = Check(os.path.dirname(PKG))
    src = os.path.join(c.root, "books", "planted.html")
    f = os.path.relpath(PKG, os.path.dirname(src)) + "/PricedGrammars.lean"
    good = f + "#L1", "Copyright"
    first = next(i for i, l in enumerate(lines_of(PKG + "/PricedGrammars.lean"), 1) if "Copyright" in l)
    c.link(src, f"{f}#L{first}", good[1])
    clean = not c.faults
    for t, x in ((f + "x#L1", None), (f + "#L99999", None), (f"{f}#L{first}", "No.suchName"), ("nowhere.html", None)):
        c.link(src, t, x)
    ok = clean and len(c.faults) == 4 and pdf_links(b"x stream\n" + zlib.compress(b"/A<</URI(../a\\(b\\).lean#L1)>>")) == ["../a(b).lean#L1"]
    print(f"STATUS: {'OK' if ok else 'FAIL'} links self-test: a good link passes, {len(c.faults)} of 4 planted faults seen")
    return 0 if ok else 1


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--books")
    a.add_argument("--selftest", action="store_true")
    a = a.parse_args()
    if a.selftest:
        return selftest()
    root = os.path.dirname(PKG)
    books = os.path.abspath(a.books or os.path.join(root, "books"))
    files = sorted(os.path.join(d, f) for d, _, fs in os.walk(books) for f in fs if f.endswith((".html", ".tsv", ".pdf")))
    if not files:
        print(f"STATUS: FAIL links: no books in {books}")
        return 1
    c = Check(root)
    for f in files:
        c.file(f)
    for k, v in c.n.items():
        print(f"{k}: {v}")
    for x, l in (("FAULT", c.faults), ("note", c.notes)):
        for t in l[:200]:
            print(x, t)
        if len(l) > 200:
            print(f"... and {len(l) - 200} more")
    if not c.n["links into the library"]:
        c.faults.append("none leads into the library")
    print(f"STATUS: {'FAIL' if c.faults else 'OK'} links: {c.n['links into the library']} into the library in {len(files)} files, {len(c.faults)} faults; "
          f"{len(c.notes)} links to a place that its page does not have")
    return 1 if c.faults else 0


if __name__ == "__main__":
    sys.exit(main())

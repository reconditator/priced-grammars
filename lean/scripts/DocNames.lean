/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
import Book

/-!
# The names the documentation quotes

Reads `README.md`, `docs/*.md` (the generated label table apart), the roll-up and the folder hubs,
and compares what they quote with the built library. `docs/VERIFICATION.md` lists what fails and
what is not read. In short:

* prose: names, module paths and file paths in code spans (a span may be broken over lines);
* `lean` blocks: every name; for a theorem, that it exists, that it is in the module named in the
  comment above it, that it has every binder the page gives it, and that the page gives every named
  explicit hypothesis it has; for a structure, its fields;
* other code blocks: module names and file paths.

A name is known when it is a run of consecutive components of the name of a declaration or of a
module, mathlib included. A command file, not a module of the library. Run from the package root
after `lake build PricedGrammars Book`:

    lake -d .. env lean scripts/DocNames.lean
-/

open Lean Meta

namespace DocNames

/-- Tokens that look like names and are not in the modules this file imports: two names of scripts, one
of batteries, mathlib's grammars (not imported by the library), the prefix the README writes before
`<N>`, and the section variables `Rec`, `SRec` of the signatures. -/
def allowed : List String :=
  ["native_decide", "FENCE_RE", "ALLOW_SOURCE_BUILD", "runLinter", "ContextFreeGrammar",
   "Mathlib.Computability.ContextFreeGrammar", "PricedGrammars.Book.Chapter", "Rec", "SRec"]

def fileEndings : List String :=
  [".lean", ".md", ".txt", ".py", ".json", ".sh", ".toml", ".yml", ".cff"]

/-- Folders in which a file quoted without its folder is looked for. -/
def fileRoots : List System.FilePath := [".", "..", "docs", "scripts", "checks", "PricedGrammars", "corpus"]

def keywords : List String :=
  ["theorem", "lemma", "def", "structure", "where", "fun", "Type", "Prop", "Sort", "import", "open",
   "example", "change", "at", "simp", "if", "then", "else", "let", "have", "by", "in"]

/-- Symbols that bind the names after them. -/
def binderSymbols : List String :=
  ["(", "{", "[", "∀", "∃", "fun", "∑", "∏", "⨆", "⨅", "∫⁻", "∀ᵐ", "Σ"]

def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.' || isLetterLike c || isSubScriptAlnum c

structure Known where
  /-- Runs of components of declaration and module names, joined by dots. -/
  names : Std.HashSet String := {}
  /-- Runs of components of module names, joined by slashes. -/
  paths : Std.HashSet String := {}

/-- Insert every run of consecutive components of `c`, joined by `sep`. -/
def addRuns (set : Std.HashSet String) (c : List String) (sep : String) : Std.HashSet String :=
  Id.run do
    let mut set := set
    for i in [0:c.length] do
      for j in [i+1:c.length+1] do
        set := set.insert (sep.intercalate ((c.take j).drop i))
    return set

def getKnown : CoreM Known := do
  let env ← getEnv
  let mut k : Known := {}
  for (n, _) in env.constants.toList do
    unless n.isInternalDetail do k := { k with names := addRuns k.names (n.toString.splitOn ".") "." }
  for m in env.header.moduleNames do
    let c := m.toString.splitOn "."
    k := { k with names := addRuns k.names c "." }
    if c.head! == "PricedGrammars" || c.head! == "Book" then
      k := { k with paths := addRuns k.paths c "/" }
  return k

def startsWithLetter (s : String) : Bool := !s.isEmpty && (s.front.isAlpha || isLetterLike s.front)

/-- Dotted, every component starting with a letter (so `4.33.0` and `Q.1` are not names). -/
def isDotted (s : String) : Bool :=
  let c := s.splitOn "."
  c.length > 1 && c.all startsWithLetter

/-- A name with underscores long enough to be meant as a lemma's name (`m_p` is mathematics). -/
def isUnderscored (s : String) : Bool :=
  !s.contains '.' && s.length ≥ 8 && s.front.isAlpha && s.contains '_' &&
    (s.splitOn "_").all (·.length ≥ 2)

/-- One word with a capital after a lower-case letter or with two capitals: `chargedLfp`, `NoSink`. -/
def isCamel (s : String) : Bool :=
  s.length ≥ 5 && s.all (·.isAlphanum) && s.front.isAlpha && s.any (·.isLower) &&
    (s.drop 1).any (·.isUpper)

def isFile (s : String) : Bool := fileEndings.any (s.endsWith ·)

def fileExists (s : String) : IO Bool :=
  fileRoots.anyM fun r => (r / s).pathExists

/-- Length without primes: one or two letters are a variable. -/
def bareLength (s : String) : Nat := (s.toList.filter (· != '\'')).length

/-- Is the name `t` known, directly or as dot notation on a variable (`P.output`, `hG.foo`)? -/
def knownName (k : Known) (t : String) : Bool :=
  k.names.contains t ||
    match t.splitOn "." with
    | h :: rest => !rest.isEmpty && (bareLength h ≤ 2 || h.front.isLower) &&
        rest.all (fun x => k.names.contains x || x.isNat)
    | [] => false

/-- A path, or a file: `none` when `t` is neither, otherwise whether it is there. -/
def pathOk (k : Known) (t : String) : IO (Option Bool) := do
  let s := if t.endsWith "/" then (t.dropEnd 1).toString else t
  if s.startsWith "." || s.startsWith "/" || s.isEmpty then return none
  if isFile s then return some (← fileExists s)
  if !s.contains '/' then return none
  let c := s.splitOn "/"
  if (← fileExists s) || k.paths.contains s then return some true
  if c.all fun x => x.length ≥ 3 && x.front.isUpper && x.all (·.isAlphanum) then return some false
  return none

/-- The files named in a text, taken word by word (file names may have hyphens), and the other words. -/
def splitFiles (s : String) : Array String × String := Id.run do
  let mut files := #[]; let mut rest := #[]
  for w in (s.splitOn " ") do
    let w' := ((w.dropWhile fun c => !nameChar c && c != '/').dropEndWhile fun c => !nameChar c).toString
    if isFile w' && w'.all fun c => nameChar c || c == '/' || c == '-' then files := files.push w'
    else rest := rest.push w
  return (files, " ".intercalate rest.toList)

/-- Split into runs of name characters and slashes, and single other characters (spaces dropped). -/
def tokenize (s : String) : Array String := Id.run do
  let mut out := #[]; let mut cur := ""
  for c in s.toList do
    if nameChar c || c == '/' then cur := cur.push c
    else
      if !cur.isEmpty then out := out.push cur; cur := ""
      if !c.isWhitespace then out := out.push (String.singleton c)
  if !cur.isEmpty then out := out.push cur
  return out

/-- The dead names and paths in one code span of the prose. -/
def checkSpan (k : Known) (span : String) : IO (Array String) := do
  let whole := span.trimAscii.toString
  let (paths, rest) := splitFiles whole
  let toks := tokenize rest
  let single := toks.size == 1
  let mut bad := #[]
  for t in paths do if (← pathOk k t) == some false then bad := bad.push t
  for raw in toks do
    let t := (raw.dropEndWhile (· == '.')).toString
    if t.isEmpty || t.startsWith "." || allowed.contains t then continue
    match ← pathOk k t with
    | some ok => unless ok do bad := bad.push t
    | none =>
      if t.contains '/' then continue
      let isName := if single then isDotted t || isUnderscored t || isCamel t
        else isDotted t && t.front.isUpper || isUnderscored t
      if isName && !knownName k t then bad := bad.push t
  return bad

/-- Lines joined into one text; a line ending inside a dotted name is joined without a space. -/
def joinLines (ls : Array (Nat × String)) : Array (Nat × Char) := Id.run do
  let mut out := #[]
  for (n, l) in ls do
    let l := l.trimAscii.toString
    if let some (_, c) := out.back? then
      if c != '.' || !(l.front.isAlpha) then out := out.push (n, ' ')
    for c in l.toList do out := out.push (n, c)
  return out

/-- The code spans of a paragraph with the line each starts on, and whether the backticks pair up. -/
def spans (ls : Array (Nat × String)) : Array (Nat × String) × Bool := Id.run do
  let mut out := #[]; let mut inside := false; let mut cur := ""; let mut start := 0
  for (n, c) in joinLines ls do
    if c == '`' then
      if inside then out := out.push (start, cur)
      inside := !inside; cur := ""; start := n
    else if inside then cur := cur.push c
  return (out, !inside)

/-- Identifiers bound somewhere in a block: after a binder symbol, up to a separator. -/
def boundNames (toks : Array String) : Std.HashSet String := Id.run do
  let mut set : Std.HashSet String := {}
  let mut i := 0
  while i < toks.size do
    if binderSymbols.contains toks[i]! then
      let quant := !(["(", "{", "["] : List String).contains toks[i]!
      let mut j := i + 1; let mut names := #[]
      while j < toks.size && startsWithLetter toks[j]! && !toks[j]!.contains '.' do
        names := names.push toks[j]!; j := j + 1
      if j < toks.size && (quant || [":", "|", "∈"].contains toks[j]!) then
        for n in names do set := set.insert n
    i := i + 1
  return set

/-- The names in the round and curly binders between a theorem's name and its colon. -/
def headBinders (sig : Array String) : Array String := Id.run do
  let mut out := #[]; let mut depth := 0; let mut i := 0
  while i < sig.size do
    let t := sig[i]!
    if depth == 0 && t == ":" then break
    if ["(", "{", "[", "⟨"].contains t then
      if depth == 0 && t != "[" then
        let mut j := i + 1; let mut names := #[]
        while j < sig.size && startsWithLetter sig[j]! do names := names.push sig[j]!; j := j + 1
        if j < sig.size && sig[j]! == ":" then out := out ++ names
      depth := depth + 1
    else if [")", "}", "]", "⟩"].contains t then depth := depth - 1
    i := i + 1
  return out

def resolve (n : String) : CoreM (Option Name) := do
  let env ← getEnv
  let n := n.toName
  return [n, `PricedGrammars ++ n].find? env.contains

/-- Compare a printed theorem with the library's. -/
def checkTheorem (name : String) (sig : Array String) : CoreM (Array String) := do
  let some n ← resolve name | return #[name]
  let some info := (← getEnv).find? n | return #[name]
  let (all, hyps) ← MetaM.run' <| forallTelescope info.type fun xs _ => do
    let mut all : Array String := #[]; let mut hyps : Array String := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.userName.hasMacroScopes then continue
      all := all.push d.userName.toString
      if d.binderInfo.isExplicit && (← isProp d.type) then hyps := hyps.push d.userName.toString
    return (all, hyps)
  let mut bad := #[]
  for b in headBinders sig do
    unless all.contains b do bad := bad.push s!"{name} has no binder `{b}`"
  for h in hyps do
    unless sig.contains h do bad := bad.push s!"{name}: its hypothesis `{h}` is not on the page"
  return bad

/-- Compare a printed structure with the library's: the same fields in the same order. -/
def checkStructure (name : String) (lines : Array String) : CoreM (Array String) := do
  let some n ← resolve name | return #[name]
  let env ← getEnv
  unless isStructure env n do return #[s!"{name} is not a structure"]
  let mut printed := #[]
  for l in lines do
    let t := l.trimAscii.toString
    let f := (t.takeWhile nameChar).toString
    if startsWithLetter f && (t.drop f.length).trimAsciiStart.toString.startsWith ":" then
      printed := printed.push f
  let fields := (getStructureFields env n).map toString
  if printed == fields then return #[]
  return #[s!"{name} has the fields {fields}, the page prints {printed}"]

/-- One `lean` block. -/
def checkLean (k : Known) (ls : Array (Nat × String)) : CoreM (Array (Nat × String)) := do
  let mut bad := #[]
  -- comments: their code spans, consecutive comment lines read together
  let mut code := #[]; let mut comment := #[]
  for (n, l) in ls.push (0, "") do
    let parts := l.splitOn "--"
    let c := "--".intercalate (parts.drop 1)
    if parts.length > 1 && !(l.startsWith "/--") then comment := comment.push (n, c)
    if parts.length == 1 || l.startsWith "/--" || !(parts.head!.all Char.isWhitespace) then
      let (sp, _) := spans comment
      for (m, s) in sp do for b in ← checkSpan k s do bad := bad.push (m, b)
      comment := #[]
    unless l.startsWith "/--" do code := code.push (n, parts.head!)
  let bound := boundNames (tokenize ("\n".intercalate (code.map (·.2)).toList))
  let ownDecl := code.filterMap fun (_, l) =>
    ["def ", "theorem "].findSome? fun kw =>
      if l.startsWith kw then some ((l.drop kw.length).takeWhile nameChar).toString else none
  -- the module named in the comment above each line
  let mut above : Std.HashMap Nat String := {}
  let mut mod := ""
  for (n, l) in ls do
    if l.trimAscii.isEmpty then mod := ""
    let w := (((l.dropWhile (· == '-')).trimAscii.toString.splitOn " ").head!)
    if l.startsWith "-- " && isDotted w && w.front.isUpper then mod := w
    above := above.insert n mod
  -- every name of the code
  let isExample := code.any fun (_, l) => l.startsWith "import "
  for (n, l) in code do
    for raw in tokenize l do
      let t := (raw.dropWhile (· == '.')).toString
      let t := (t.dropEndWhile (· == '.')).toString
      unless startsWithLetter t do continue
      if keywords.contains t || bound.contains t || ownDecl.contains t || t.contains '/' then continue
      if t.contains '.' then
        let h := (t.splitOn ".").head!
        let ok := k.names.contains t || (bound.contains h || bareLength h ≤ 2 || h.front.isLower ||
          raw.startsWith ".") && ((t.splitOn ".").drop 1).all fun x => k.names.contains x || x.isNat
        unless ok do bad := bad.push (n, t)
      else if bareLength t > 2 && !k.names.contains t && !allowed.contains t then bad := bad.push (n, t)
  if isExample then return bad     -- a program, compiled by the check of the example
  -- declarations
  let mut i := 0
  while i < code.size do
    let (n, l) := code[i]!
    let some kw := ["theorem ", "lemma ", "structure "].find? (l.startsWith ·) | i := i + 1; continue
    let name := (((l.drop kw.length).takeWhile nameChar).toString.dropEndWhile (· == '.')).toString
    let mut body := #[(l.drop (kw.length + name.length)).toString]
    i := i + 1
    while i < code.size && ((code[i]!).2.startsWith " " || (code[i]!).2.isEmpty) do
      body := body.push (code[i]!).2; i := i + 1
    let found ← if kw == "structure " then checkStructure name (body.extract 1 body.size)
      else checkTheorem name (tokenize (" ".intercalate body.toList))
    for b in found do bad := bad.push (n, b)
    let printed := above.getD n ""
    if let some idx := (← resolve name).bind (← getEnv).getModuleIdxFor? then
      let real := (← getEnv).header.moduleNames[idx.toNat]!
      if printed != "" && real != `PricedGrammars ++ printed.toName && real != printed.toName then
        bad := bad.push (n, s!"{name} is in {real}, the page says {printed}")
  return bad

/-- A code block that is not Lean: module names and file paths. -/
def checkOther (k : Known) (ls : Array (Nat × String)) : IO (Array (Nat × String)) := do
  let mut bad := #[]
  for (n, l) in ls do
    let (paths, rest) := splitFiles l
    for t in paths do if (← pathOk k t) == some false then bad := bad.push (n, t)
    for raw in tokenize rest do
      let t := (raw.dropEndWhile (· == '.')).toString
      let isMod := ["PricedGrammars.", "Book.", "Mathlib."].any (t.startsWith ·) && !isFile t
      if isMod then unless k.names.contains t do bad := bad.push (n, t)
      else if (← pathOk k t) == some false then bad := bad.push (n, t)
  return bad

def checkFile (k : Known) (f : System.FilePath) : CoreM (Array (Nat × String)) := do
  let mut bad := #[]
  let mut par := #[]; let mut block := #[]; let mut fence : Option String := none
  let mut n := 0
  for line in (← IO.FS.readFile f).splitOn "\n" ++ [""] do
    n := n + 1
    if line.startsWith "```" || (fence.isNone && line.trimAscii.isEmpty) then
      if fence.isNone then
        let (sp, paired) := spans par
        unless paired do bad := bad.push ((par[0]!).1, "a backtick without its partner")
        for (m, s) in sp do for b in ← checkSpan k s do bad := bad.push (m, b)
        par := #[]
      if line.startsWith "```" then
        match fence with
        | none => fence := some (line.drop 3).trimAscii.toString; block := #[]
        | some lang =>
          bad := bad ++ (← if lang == "lean" then checkLean k block
            else if lang == "mermaid" then pure #[] else checkOther k block)
          fence := none
    else if fence.isSome then block := block.push (n, line)
    else par := par.push (n, line)
  if fence.isSome then bad := bad.push (n, "a code block without its end")
  return bad

end DocNames

open DocNames in
#eval show CoreM Unit from do
  let k ← getKnown
  let mut files : Array System.FilePath := #["README.md", "CHANGELOG.md", "PricedGrammars.lean"]
  for e in (← System.FilePath.readDir "docs") do
    if e.fileName.endsWith ".md" && e.fileName != "BOOK_LABELS.md" then files := files.push e.path
  for e in (← System.FilePath.readDir "PricedGrammars") do
    if e.fileName.endsWith ".lean" && e.fileName != "Audit.lean" then files := files.push e.path
  let mut count : Nat := 0
  for f in files do
    for (n, b) in ← checkFile k f do
      count := count + 1
      IO.println s!"{f}:{n}: {b}"
  if count == 0 then
    IO.println s!"doc names: every name, path and signature read in {files.size} pages and hubs is in the library"
  else throwError "doc names: {count} of the names, paths and signatures quoted are not in the library"

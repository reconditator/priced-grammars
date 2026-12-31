/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
import PricedGrammars

/-!
# The declaration index generator

Writes `corpus/tree_index.txt`: one line per declaration of the library with a public name
(auxiliaries the compiler generates included; private declarations, recursors and the names Lean
marks as internal left out), tab-separated — kind, full name, module, the type on one line — sorted, with a two-line header.
A command file, not a module of the library: it imports the root and runs. Run from the package root after
`lake build PricedGrammars`:

    lake -d .. env lean scripts/TreeIndex.lean

`TREE_INDEX_OUT=<path>` writes elsewhere (the verification check writes to a temporary file and compares).
The file sets the one printing option of the package that changes a printed type (`pp.unicode.fun`), so the
command above gives the committed index with or without the `-D` options of the lakefile.
-/

set_option pp.unicode.fun true

open Lean

def kindTag : ConstantInfo → Option String
  | .thmInfo _    => some "thm"
  | .defnInfo _   => some "def"
  | .axiomInfo _  => some "ax"
  | .inductInfo _ => some "ind"
  | .ctorInfo _   => some "ctor"
  | .opaqueInfo _ => some "opaque"
  | .recInfo _    => none
  | .quotInfo _   => none

def ourModule (m : Name) : Bool :=
  (`PricedGrammars).isPrefixOf m

def oneLine (s : String) : String :=
  let ws := s.map (fun c => if c.isWhitespace then ' ' else c)
  " ".intercalate ((ws.splitOn " ").filter (· ≠ ""))

#eval show MetaM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternalDetail then continue
    let some tag := kindTag ci | continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    unless ourModule m do continue
    let ty ← Meta.ppExpr ci.type
    let tyStr := oneLine (ty.pretty (width := 100000))
    let tyStr := if tyStr.length > 100000 then String.ofList (tyStr.toList.take 100000) ++ " …[truncated]" else tyStr
    lines := lines.push s!"{tag}\t{n}\t{m}\t{tyStr}"
  let sorted := lines.qsort (· < ·)
  let header := s!"# tree_index: {sorted.size} declarations (PricedGrammars; compiler-generated auxiliaries included)\n# kind\tname\tmodule\ttype (single line)\n"
  let out := (← IO.getEnv "TREE_INDEX_OUT").getD "corpus/tree_index.txt"
  IO.FS.writeFile out (header ++ "\n".intercalate sorted.toList ++ "\n")
  IO.println s!"{out}: {sorted.size} declarations"

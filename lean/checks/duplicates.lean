/- The hashes of the statements, read by duplicates.py. One line per theorem and per definition of the library:

     thm\t<name>\t<module>\t<hash of the statement>
     def\t<name>\t<module>\t<hash of the type>:<hash of the body>

   The hash is `Expr.hash` of the elaborated term after its universe parameters are renamed `u0`, `u1`, …, so equal
   statements have equal hashes whatever their bound variables and universes are called, implicit arguments included.
   Two different statements could share a hash; a group is therefore read before it is called a duplicate.

   The companions the compiler makes of an inductive type (`casesOn`, `recOn`, `noConfusion`, …) are left out.

   In lean/, after `lake build`:   DUPLICATES_OUT=<file> lake -d .. env lean checks/duplicates.lean
-/
import PricedGrammars

open Lean

def ourModule (m : Name) : Bool := (`PricedGrammars).isPrefixOf m

/-- Rename the universe parameters canonically so `u` versus `u_1` does not split
alpha-equal statements. -/
def canonLevels (lps : List Name) (e : Expr) : Expr :=
  let subst := lps.zipIdx.map fun (n, i) => (n, Level.param (Name.mkSimple s!"u{i}"))
  e.replaceLevel fun l => match l with
    | .param n => (subst.lookup n).map id
    | _ => none

#eval show MetaM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let out := (← IO.getEnv "DUPLICATES_OUT").getD "../.lake/statement_hashes.txt"
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternalDetail then continue
    -- two inductive types without recursion have equal companions, and nobody can delete one
    if isAuxRecursor env n || isNoConfusion env n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    unless ourModule m do continue
    match ci with
    | .thmInfo t =>
      let ty := canonLevels t.levelParams t.type
      lines := lines.push s!"thm\t{n}\t{m}\t{ty.hash}"
    | .defnInfo d =>
      let ty := canonLevels d.levelParams d.type
      let v := canonLevels d.levelParams d.value
      lines := lines.push s!"def\t{n}\t{m}\t{ty.hash}:{v.hash}"
    | _ => pure ()
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile out ("\n".intercalate sorted.toList ++ "\n")
  IO.println s!"statement hashes written: {sorted.size} declarations -> {out}"

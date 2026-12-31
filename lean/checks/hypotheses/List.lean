import Book
import Chains
/- List.lean -- the theorems of the Book (or those named in NAMES, of any module), for check.py.
   CHANGED=<declarations whose text changed>: only the statements that are named there or speak, through any number of definitions, of one that is.
   OUT=<list> -/
open Lean Meta HY
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let out := (← IO.getEnv "OUT").getD "list.txt"
  let lines (v : String) : IO (Option (Array Name)) := do
    match ← IO.getEnv v with
    | some f => return some ((← IO.FS.lines f).filterMap fun l => if l.trimAscii.toString == "" then none else some l.trimAscii.toString.toName)
    | none => return none
  let mut ns : Array Name := #[]
  match ← lines "NAMES" with
  | some a =>
    for n in a do
      match env.find? n with
      | some ci => if ci.isTheorem then ns := ns.push n else IO.println s!"notheorem {n}"
      | none => IO.println s!"missing {n}"
  | none =>
    for (n, ci) in env.constants.map₁.toList do
      if ci.isTheorem && !n.isInternalDetail && (modOf env n).toString.startsWith "Book.Chapter" then ns := ns.push n
  if let some ch ← lines "CHANGED" then
    let changed : Std.HashSet Name := ch.foldl (·.insert ·) {}
    let lib (c : Name) : Bool := let m := modOf env c; (`PricedGrammars).isPrefixOf m || (`Book).isPrefixOf m
    -- what a constant speaks of: its type, and what a definition or a structure says
    let ofIt (c : Name) : Array Name := match env.find? c with
      | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
      | some (.inductInfo i) => i.ctors.foldl (fun a k => a ++ ((env.find? k).map (·.type.getUsedConstants)).getD #[]) i.type.getUsedConstants
      | some ci => ci.type.getUsedConstants
      | none => #[]
    -- backwards: everything of the library that reaches a changed declaration
    let mut users : Std.HashMap Name (Array Name) := {}
    for (n, ci) in env.constants.map₁.toList do
      if lib n && !ci.isTheorem then for c in ofIt n do if lib c then users := users.insert c ((users.getD c #[]).push n)
    let mut seen := changed
    let mut todo := ch
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      for u in users.getD c #[] do unless seen.contains u do seen := seen.insert u; todo := todo.push u
    let reach := seen
    ns := ns.filter fun n => changed.contains n || (ofIt n).any reach.contains
  let sorted := if (← IO.getEnv "NAMES").isSome then ns else ns.qsort fun a b => a.toString < b.toString
  IO.FS.writeFile out (String.join (sorted.toList.map fun n => s!"{n}\n"))
  IO.println s!"listed {sorted.size}"

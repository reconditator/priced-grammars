/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
import PricedGrammars
import Book

/-!
# The check of the built environment

Reads the compiled library and statement layer, not their sources, and fails when

* a constant of a module of `PricedGrammars` or `Book` is, or depends on, an axiom other than
  `propext`, `Classical.choice` and `Quot.sound`. Every constant is read: private, unsafe and
  compiler-generated ones too, whether or not anything uses them (the two records of
  `#print axioms` commands list only what the declaration index and the statement files name);
* a module of `PricedGrammars.Classical` imports a module of the package outside
  `PricedGrammars.Classical`, in any form of `import`;
* a file under `PricedGrammars/` or `Book/` was not read, because nothing imports it (the two
  records are not modules of the package; empty files are passed over).

It reads the terms the compiler stored and does not check their proofs again. A command file, not a
module of the library. Run in `lean/` after `lake build PricedGrammars Book`:

    lake -d .. env lean scripts/EnvCheck.lean
-/

open Lean

namespace EnvCheck

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The files that hold the axiom records. -/
def records : List Name := [`PricedGrammars.Audit, `Book.Audit]

def ours (m : Name) : Bool := (`PricedGrammars).isPrefixOf m || (`Book).isPrefixOf m

def isClassical (m : Name) : Bool := (`PricedGrammars.Classical).isPrefixOf m

/-- The constants of our modules. -/
def ourConstants (env : Environment) : Array Name := Id.run do
  let mods := env.header.moduleNames
  let mut out := #[]
  for (c, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? c then
      if ours mods[i.toNat]! then out := out.push c
  return out

/-- Everything the constants `start` depend on, themselves included. -/
def closure (env : Environment) (start : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := start.foldl (·.insert ·) {}
  let mut todo := start
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    let some ci := env.find? c | continue
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do
        seen := seen.insert d
        todo := todo.push d
  return seen

/-- The constants of `among` that depend on one of `bad`. Read only after a failure. -/
def dependents (env : Environment) (among : NameSet) (bad : Array Name) : NameSet := Id.run do
  let mut users : NameMap (Array Name) := {}
  for c in among do
    let some ci := env.find? c | continue
    for d in ci.getUsedConstantsAsSet do
      users := users.insert d ((users.getD d #[]).push c)
  let mut seen : NameSet := bad.foldl (·.insert ·) {}
  let mut todo := bad
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    for d in users.getD c #[] do
      unless seen.contains d do
        seen := seen.insert d
        todo := todo.push d
  return seen

/-- The imports that take a module of `Classical` out of it. -/
def strayImports (env : Environment) : Array String := Id.run do
  let mut out := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if isClassical m then
      for i in data.imports do
        if ours i.module && !isClassical i.module then
          out := out.push s!"{m} imports {i.module}"
  return out

/-- The nonempty files of the package that no loaded module comes from. -/
def unread (env : Environment) : IO (Array String) := do
  let loaded : NameSet := env.header.moduleNames.foldl (·.insert ·) {}
  let mut out := #[]
  for dir in ["PricedGrammars", "Book"] do
    for f in ← System.FilePath.walkDir dir do
      if f.extension != some "lean" || (← f.isDir) || (← f.metadata).byteSize == 0 then continue
      let m := (f.withExtension "").components.foldl Name.mkStr Name.anonymous
      unless loaded.contains m || records.contains m do out := out.push f.toString
  return out

end EnvCheck

open EnvCheck in
#eval show CoreM Unit from do
  let env ← getEnv
  let own := ourConstants env
  let reached := closure env own
  let mut faults := 0
  let bad := reached.toArray.filter fun c =>
    ((env.find? c).map ConstantInfo.isAxiom).getD false && !allowedAxioms.contains c
  if !bad.isEmpty then
    faults := faults + bad.size
    IO.println s!"axioms outside the three: {bad}"
    let hit := dependents env reached bad
    let ownHit := own.filter hit.contains
    IO.println s!"{ownHit.size} declarations of the package are one or depend on one, among them:"
    for c in ownHit.toList.take 20 do IO.println s!"  {privateToUserName c}"
  for s in strayImports env do
    faults := faults + 1
    IO.println s!"import out of Classical: {s}"
  for f in ← unread env do
    faults := faults + 1
    IO.println s!"not built, nothing imports it: {f}"
  if faults > 0 then throwError "environment check: {faults} faults"
  IO.println s!"environment check: {own.size} constants, private and unsafe ones included, depend on no axiom \
    beyond {allowedAxioms}; Classical imports nothing outside itself; every file was read"

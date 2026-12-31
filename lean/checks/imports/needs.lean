/-
needs.lean -- dump, for every module of the package, the modules it uses (the raw data of `lake shake`).
usage (in the package): lake -d .. env lean --run needs.lean OUT ROOT…       (the package must be built)
OUT lines, tab separated:
  M  <module> <own 0/1> <reverse-use 0/1> <import>…    import = flags "p" public, "m" meta, "a" all, then ":" name
  N  <module> <kind> <used module> <using declaration> <used declaration>
     kind: pub | priv | mpub | mpriv;  the using declaration is "-" for a use the elaborator recorded (tactic, notation, attribute)
  I  <module> <kind> <used module> …                   a use through an attribute given elsewhere (needed only if already visible)
  S  <module> <namespace>…                             the namespaces the module declares
The rules for `kind` are those of Lake/CLI/Shake.lean (`calcNeeds`) of the pinned toolchain.
-/
import Lean
open Lean

def isDeclMeta' (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    if declName.isStr && (declName.getString!.startsWith "match_" || declName.getString! == "_unsafe_rec")
    then declName.getPrefix else declName
  isMarkedMeta env inferFor || isDeclMeta env inferFor

def kindStr (exported isMeta : Bool) : String :=
  match exported, isMeta with
  | true, false => "pub" | false, false => "priv" | true, true => "mpub" | false, true => "mpriv"

abbrev Uses := Std.HashMap (Nat × Bool × Bool) (Name × Name)

def usesOf (env : Environment) (reserved : NameSet) (ind : Std.HashMap Name (Array ModuleIdx)) (i : Nat) :
    Uses × Uses := Id.run do
  let mut d : Uses := {}
  let mut x : Uses := {}
  for ci in env.header.moduleData[i]!.constants do
    let pubCI? := guard (!isPrivateName ci.name) *> (env.setExporting true).find? ci.name
    let k := (pubCI?.isSome, isDeclMeta' env ci.name)
    let mut parts := #[(k, ci.type)]
    if let some e := ci.value? (allowOpaque := true) then
      let k' := if k.2 then k else (pubCI?.any (·.hasValue (allowOpaque := true)), false)
      parts := parts.push (k', e)
    for (k, e) in parts do
      for c in e.getUsedConstants do
        if reserved.contains c then continue
        let c := if c.isStr && c.getString!.startsWith "_simp_" then c.getPrefix else c
        let some j := env.getModuleIdxFor? c | continue
        let m := k.2 && !isDeclMeta' env c
        if j.toNat != i then
          unless d.contains (j.toNat, k.1, m) do d := d.insert (j.toNat, k.1, m) (ci.name, c)
          for im in ind[c]?.getD #[] do
            unless im.toNat == i || x.contains (im.toNat, k.1, m) do
              x := x.insert (im.toNat, k.1, m) (ci.name, c)
  return (d, x)

unsafe def main (args : List String) : IO UInt32 := do
  let out :: roots := args | IO.eprintln "usage: OUT ROOT…"; return 2
  initSearchPath (← findSysroot)
  let roots := roots.toArray.map String.toName
  let imps : Array Import := roots.map ({ module := · })
  let (_, s) ← importModulesCore imps (isExported := true) |>.run
  let s := s.markAllExported
  let mut env ← finalizeImport s (isModule := true) imps {} (leakEnv := true) (loadExts := false)
  let is := indirectModUseExt.toEnvExtension.getState env
  let newState ← indirectModUseExt.addImportedFn is.importedEntries { env := env, opts := {} }
  env := indirectModUseExt.toEnvExtension.setState (asyncMode := .sync) env { is with state := newState }
  let ind := indirectModUseExt.getState env
  let names := env.header.moduleNames
  let own (n : Name) := roots.any (·.isPrefixOf n)
  let mut reserved : NameSet := {}
  for (c, _) in env.constants do
    if isReservedName env c then reserved := reserved.insert c
  let e := env; let r := reserved
  let mut tasks : Array (Nat × Task (Uses × Uses)) := #[]
  for i in [0:names.size] do
    if own names[i]! then tasks := tasks.push (i, Task.spawn fun _ => usesOf e r ind i)
  let h ← IO.FS.Handle.mk out .write
  for i in [0:names.size] do
    let fl := env.header.moduleData[i]!.imports.toList.map fun im =>
      (if im.isExported then "p" else "") ++ (if im.isMeta then "m" else "") ++
      (if im.importAll then "a" else "") ++ ":" ++ im.module.toString
    h.putStrLn <| "\t".intercalate <| ["M", names[i]!.toString, if own names[i]! then "1" else "0",
      if isExtraRevModUse env i then "1" else "0"] ++ fl
  for i in [0:names.size] do
    let mut ns : Array Name := #[]
    for (x, es) in env.header.moduleData[i]!.entries do
      if (privateToUserName x).getString! == "namespacesExt" then ns := es.map unsafeCast
    unless ns.isEmpty do
      h.putStrLn <| "\t".intercalate <| ["S", names[i]!.toString] ++ (ns.toList.map (·.toString (escape := false)))
  for (i, t) in tasks do
    let (d, x) := t.get
    let mut d := d
    for use in getExtraModUses env i do
      let j := (env.getModuleIdx? use.module).get!
      unless d.contains (j.toNat, use.isExported, use.isMeta) do
        d := d.insert (j.toNat, use.isExported, use.isMeta) (`«-», `«-»)
    let show' (n : Name) := ((n.toString (escape := false)).replace "\n" " ").replace "\t" " "
    for ((j, p, m), (a, b)) in d.toList do
      h.putStrLn s!"N\t{names[i]!}\t{kindStr p m}\t{names[j]!}\t{show' a}\t{show' b}"
    for ((j, p, m), (a, b)) in x.toList do
      h.putStrLn s!"I\t{names[i]!}\t{kindStr p m}\t{names[j]!}\t{show' a}\t{show' b}"
  h.flush
  return 0

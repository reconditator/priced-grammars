import Book
import Store
import Store2
import Store3
import Store4
import Store7
import Store8
import Store9
import Store10
import Store11
import Store12
import Deep
/- Facts.lean -- the store of facts: every conjunct (below ∀, ∧, ∃) of every theorem of the library, with its head predicate and
   the witness objects it speaks of.  Read by Engine.lean.   OUT=<tsv> -/
open Lean Meta
def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.modules[i.toNat]!.module
  | none => .anonymous
def isOurs (m : Name) : Bool := m.toString.startsWith "Store" || m == `Deep
def isW (m : Name) : Bool := isOurs m || (`PricedGrammars.Witness).isPrefixOf m || ((m.toString.splitOn "Witness").length > 1) || (`Book).isPrefixOf m
  || ((m.toString.splitOn "Counterexample").length > 1)
structure Row where
  path : String
  head : Name
  np : Nat
  nd : Nat
  g : List Name
partial def leaves (all : Bool) (W : Std.HashSet Name) (env : Environment) (e : Expr) (path : String) (np nd : Nat) (d : Nat) : MetaM (Array Row) := do
  let e := e.consumeMData.headBeta
  match e with
  | .letE _ _ v b _ => leaves all W env (b.instantiate1 v) path np nd d
  | .forallE .. =>
    if d == 0 then return #[]
    forallTelescope e fun xs b => do
      let mut np := np
      let mut nd := nd
      for x in xs do
        if ← isProp (← inferType x) then np := np+1 else nd := nd+1
      leaves all W env b (path ++ "A") np nd (d-1)
  | _ =>
  if e.isAppOfArity ``And 2 then
    return (← leaves all W env (e.getArg! 0) (path ++ "1") np nd d) ++ (← leaves all W env (e.getArg! 1) (path ++ "2") np nd d)
  else if e.isAppOfArity ``Exists 2 && d > 0 then
    let f := e.getArg! 1
    let r ← withLocalDeclD `x (e.getArg! 0) fun x => leaves all W env (f.beta #[x]) (path ++ "C") np nd (d-1)
    return r.push ⟨path, ``Exists, np, nd, []⟩
  else if all && e.isAppOfArity ``Iff 2 && d > 0 then
    return (← leaves all W env (e.getArg! 1) (path ++ "m") (np+1) nd (d-1)) ++ (← leaves all W env (e.getArg! 0) (path ++ "n") (np+1) nd (d-1))
  else
    let hd := match e.getAppFn with | .const a _ => a | _ => .anonymous
    if hd == .anonymous || hd == ``Iff || hd == ``Or || hd == ``HEq then return #[]
    if !all && hd == ``Eq then return #[]
    let g := e.getUsedConstants.toList.filter fun c => W.contains (modOf env c) && (env.find? c).any (·.isDefinition)
    return #[⟨path, hd, np, nd, g⟩]
def one (ALL : Bool) (env : Environment) (W : Std.HashSet Name) (n : Name) (ci : ConstantInfo) : MetaM String := do
  let m := modOf env n
  if ci.isTheorem then
    if (`Book).isPrefixOf m then return ""
    let t0 ← IO.monoMsNow
    let rs ← tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000000 }) <| withCurrHeartbeats <| leaves (ALL || W.contains m) W env ci.type "" 0 0 4)
      (fun _ => do IO.println s!"skipped {n}"; return #[])
    let t1 ← IO.monoMsNow
    if t1 - t0 > 2000 then IO.println s!"slow {t1-t0} {n}"
    return String.join (rs.toList.map fun r => s!"F\t{n}\t{m}\t{r.path}\t{r.head}\t{r.np}\t{r.nd}\t{" ".intercalate (r.g.map toString)}\n")
  else if ci.isDefinition then
    let (hd, k) ← withCurrHeartbeats <| forallTelescope ci.type fun xs b => do
      return (match b.getAppFn with | .const a _ => a | .sort _ => `Sort | _ => .anonymous, xs.size)
    if !W.contains m && (hd == `PricedGrammars.Skeleton || hd == `PricedGrammars.CountableSkeleton || !(`PricedGrammars).isPrefixOf hd) then return ""
    return s!"D\t{n}\t{m}\t{hd}\t{k}\t{if W.contains m then 1 else 0}\t{" ".intercalate ((ci.type.getUsedConstants.toList.filter fun c => W.contains (modOf env c) && (env.find? c).any (·.isDefinition)).map toString)}\n"
  else return ""
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let ALL := (← IO.getEnv "ALL").isSome
  let W : Std.HashSet Name := env.header.moduleNames.foldl (fun s m => if isW m then s.insert m else s) {}
  let L : Std.HashSet Name := env.header.moduleNames.foldl (fun s m => if (`PricedGrammars).isPrefixOf m || (`Book).isPrefixOf m || isOurs m then s.insert m else s) {}
  -- FACTSOF=<module>: the facts of one module alone, to be put behind the others
  let only := (← IO.getEnv "FACTSOF").getD ""
  let mut cs : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if L.contains (modOf env n) && (only == "" || (modOf env n).toString == only) && (ci.isTheorem || ci.isDefinition) && !n.isInternalDetail then cs := cs.push (n, ci)
  let cctx ← readThe Core.Context
  let cst ← getThe Core.State
  let k := ((← IO.getEnv "THREADS").getD "4").toNat!
  let mut ts := #[]
  for i in [0:k] do
    let act : MetaM String := do
      let mut o := ""
      for h : j in [0:cs.size] do
        if j % k == i then
          o := o ++ (← one ALL env W cs[j].1 cs[j].2)
      return o
    ts := ts.push (← (IO.asTask (prio := .dedicated) (do let (a, _) ← (act.run').toIO cctx cst; pure a) : IO _))
  let h ← IO.FS.Handle.mk ((← IO.getEnv "OUT").getD "f.tsv") .write
  for t in ts do
    match t.get with
    | .ok s => h.putStr s
    | .error e => IO.println s!"{e}"
  h.flush

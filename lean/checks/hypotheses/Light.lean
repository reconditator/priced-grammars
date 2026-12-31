import Book
import Engine
/- Light.lean -- the light search: a goal from the assumptions in the context and the library's theorems, `d` theorems deep. -/
open Lean Meta Elab Term Tactic HY

structure L where
  facts : Std.HashMap Name (DiscrTree Fact)
  deadline : Nat
  lit : Bool := false          -- numbers as values, arithmetic by tactic
abbrev LM := ReaderT L MetaM

/-- a closed arithmetic goal -/
def arith (g : MVarId) : MetaM Bool := do
  try
    let r ← withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 }) <|
      Term.TermElabM.run' <| Tactic.run g (do Tactic.evalTactic (← `(tactic| first | positivity | norm_num | simp)))
    return r.isEmpty
  catch _ => return false

def lateL : LM Bool := return (← IO.monoMsNow) > (← read).deadline

/-- the assumption's head is a definition of the library whose body speaks of the goal's head -/
def opensTo (env : Environment) (t : Expr) (goal : Name) : Bool := Id.run do
  if goal == .anonymous then return false
  let h := headOf t
  unless h != goal && isLib env h do return false
  let some (.defnInfo d) := env.find? h | return false
  let body (e : Expr) : Name := Id.run do
    let mut b := e
    while b.isLambda do b := b.bindingBody!
    return headOf b
  let h' := body d.value
  if h' == goal then return true
  if let some (.defnInfo d) := env.find? h' then
    if isLib env h' then return body d.value == goal
  return false

mutual
/-- prove all goals, propositions first, the ones without metavariables before the others; assumptions before theorems -/
partial def lightAll (gs : List MVarId) (d : Nat) : LM Bool := do
  if ← lateL then return false
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  if gs.isEmpty then return true
  let mut props : Array (MVarId × Bool) := #[]
  for g in gs do
    let t ← instantiateMVars (← g.getType)
    if (← isClass? t).isSome then
      if let some e ← (try synthInstance? t catch _ => pure none) then
        if ← isDefEq (mkMVar g) e then return ← lightAll (gs.filter (· != g)) d
      if !t.hasExprMVar then return false
    if ← isProp t then props := props.push (g, t.hasExprMVar)
  if props.isEmpty then
    -- a value nobody determined: any variable of the context of that type
    let g := gs.head!
    for x in ← g.withContext getLCtx do
      if x.isImplementationDetail then continue
      let s ← Meta.saveState
      if ← (try isDefEq x.type (← g.getType) catch _ => pure false) then
        if ← isDefEq (mkMVar g) x.toExpr then if ← lightAll gs.tail! d then return true
      s.restore
    if (← read).lit then
      let ty ← instantiateMVars (← g.getType)
      if ty.isConstOf ``Nat || ty.isConstOf ``Real || ty.isConstOf ``NNReal || ty.isConstOf ``ENNReal then
        let one ← mkNumeral ty 1
        let two ← mkNumeral ty 2
        let l := if ty.isConstOf ``Nat then [two, one] else [one, two]
        for v in l do
          let s ← Meta.saveState
          if ← isDefEq (mkMVar g) v then if ← lightAll gs.tail! d then return true
          s.restore
      else if let some e ← (try synthInstance? (← mkAppM ``Inhabited #[ty]) catch _ => pure none) then
        if ← isDefEq (mkMVar g) (← mkAppOptM ``Inhabited.default #[ty, e]) then return ← lightAll gs.tail! d
    return false
  let (g, _) := (props.find? (!·.2)).getD props[0]!
  let rest := gs.filter (· != g)
  light g rest d
/-- one goal, then the rest -/
partial def light (g : MVarId) (rest : List MVarId) (d : Nat) : LM Bool := g.withContext do
  if ← lateL then return false
  let t ← instantiateMVars (← g.getType)
  if t.isForall then
    let (_, g') ← g.intro1P
    return ← light g' rest d
  for x in ← getLCtx do
    if x.isImplementationDetail then continue
    unless ← isProp x.type do continue
    let s ← Meta.saveState
    -- the assumption itself, or an assumption with premises of its own
    let r ← withReducible (try some <$> g.apply x.toExpr catch _ => pure none)
    -- a predicate of the library that is itself a "for all"
    let r ← if r.isNone && isLib (← getEnv) (headOf x.type) && (← whnfD x.type).isForall then
        (try some <$> g.apply x.toExpr catch _ => pure none) else pure r
    -- an assumption in the program's words that says, once its definition is opened, what the goal says in others
    let r ← if r.isNone && opensTo (← getEnv) x.type (headOf t) then
        (try some <$> withDefault (g.apply x.toExpr) catch _ => pure none) else pure r
    if let some subs := r then
      if subs.isEmpty || d > 0 then
        if ← lightAll (rest ++ subs) (if subs.isEmpty then d else d-1) then return true
    s.restore
  if (← read).lit && !t.hasExprMVar && [``LT.lt, ``LE.le, ``Eq, ``Ne, ``Membership.mem, ``True].contains (headOf t) then
    let s ← Meta.saveState
    if ← tryCatchRuntimeEx (arith g) (fun _ => pure false) then if ← lightAll rest d then return true
    s.restore
  if t.isAppOfArity ``LE.le 4 then
    let s ← Meta.saveState
    if let some subs ← (try some <$> g.apply (← mkConstWithFreshMVarLevels ``le_of_lt) catch _ => pure none) then
      if ← lightAll (rest ++ subs) 0 then return true
    s.restore
  if d == 0 then return false
  if let some tr := (← read).facts[headOf t]? then
    let fs ← (try tr.getMatch t catch _ => pure #[])
    let fs := fs.qsort fun a b => a.np < b.np
    let mut n := 0
    for f in fs do
      if ← lateL then return false
      if n ≥ 150 then break
      if f.np > 9 then continue
      n := n + 1
      let s ← Meta.saveState
      let r ← (try
        let (pf, ty, ms) ← mkFact f
        unless ← withReducibleAndInstances (isDefEq ty t) do throwError "no"
        g.assign pf
        let mut subs := #[]
        for m in ms do
          let m ← instantiateMVars m
          if m.isMVar then subs := subs.push m.mvarId! else subs := subs ++ (← getMVars m)
        pure (some subs.toList)
        catch _ => pure none)
      if let some subs := r then
        if ← lightAll (rest ++ subs) (d-1) then return true
      s.restore
  return false
end

/-- relations every theorem speaks of: a theorem that ends in one and names nothing of the library there is not used backwards -/
def generic : List Name := [``LT.lt, ``LE.le, ``Eq, ``Ne, ``Membership.mem, ``Not, ``Exists, ``Nonempty, ``Finite, ``Summable, ``HasSubset.Subset]

def loadCtx (path : String) (wantHeads : Std.HashSet Name) (skip : Std.HashSet String := {}) : MetaM Ctx := do
  let env ← getEnv
  let mut trees : Std.HashMap Name (DiscrTree Fact) := {}
  let mut defs : Std.HashMap Name (Array (Name × Nat)) := {}
  let mut cover : Std.HashMap Name (Std.HashSet Name) := {}
  let lines ← IO.FS.lines path
  let mut nf := 0
  for l in lines do
    let c := (l.splitOn "\t").toArray
    if skip.contains c[2]! then continue
    if c[0]! == "D" then
      let hd := c[3]!.toName
      unless hd == .anonymous || hd == `Sort do
        defs := defs.insert hd ((defs.getD hd #[]).push (c[1]!.toName, c[4]!.toNat!))
        for w in ((c[6]!.splitOn " ").filter (· != "")).map String.toName do cover := cover.insert w ((cover.getD w {}).insert hd)
    else
      let hd := c[4]!.toName
      let g := ((c[7]!.splitOn " ").filter (· != "")).map String.toName
      for w in g do cover := cover.insert w ((cover.getD w {}).insert hd)
      if !(`HY.Store).isPrefixOf c[1]!.toName && (hd == ``Iff || hd == ``Exists || hd == ``HEq || hd == ``Or) then continue
      unless wantHeads.contains hd do continue
      let some ci := env.find? c[1]!.toName | continue
      let f : Fact := { name := ci.name, path := c[3]!, np := c[5]!.toNat!, nd := c[6]!.toNat!, g := g.toArray,
                        store := (`HY.Store).isPrefixOf ci.name }
      let r ← try some <$> (withNewMCtxDepth do let (_, ty, _) ← mkFact f; return (← DiscrTree.mkPath ty, ty.getUsedConstants.any (isLib env))) catch _ => pure none
      if let some (ks, names) := r then
        if f.np == 0 || f.store || !generic.contains hd || names then
          trees := trees.insert hd ((trees.getD hd {}).insertKeyValue ks f)
          nf := nf + 1
  IO.println s!"facts {nf} heads {trees.size} object types {defs.size}"
  return { facts := trees, defs, cover, cache := ← IO.mkRef {}, fails := ← IO.mkRef {}, used := ← IO.mkRef #[], gpos := ← IO.mkRef {}, gneg := ← IO.mkRef {}, gdef := ← IO.mkRef {}, best := ← IO.mkRef (0, "", ""), plainNo := ← IO.mkRef false, news := ← IO.mkRef {}, trace := (← IO.getEnv "TRACE").isSome }



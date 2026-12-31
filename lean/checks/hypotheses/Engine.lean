import Chains
import Book
/- Engine.lean -- the search for an instance at which all the assumptions of a chain hold together.
   Depth-first: objects first (a witness grammar of the library that carries most of the predicates asked for), then the open
   assumptions by the library's own facts, then values by small defaults; a closed assumption is proved by facts, by opening its
   definition, or by a short list of tactics.  Everything found is a term the kernel checks. -/
open Lean Meta Elab Term Tactic
namespace HY

structure Fact where
  name : Name
  path : String
  np : Nat
  nd : Nat
  g : Array Name
  store : Bool
  deriving Inhabited

instance : BEq Fact := ⟨fun a b => a.name == b.name && a.path == b.path⟩

structure Ctx where
  facts : Std.HashMap Name (DiscrTree Fact)
  defs : Std.HashMap Name (Array (Name × Nat))      -- objects by the head of their type
  cover : Std.HashMap Name (Std.HashSet Name)       -- object ↦ the predicates some fact states of it
  heads : Std.HashSet Name := {}                    -- the predicates the present chain asks for
  given : Array (Name × String) := #[]               -- values by the name of the variable (from the values file)
  vals : Std.HashMap String (Array (String × String × String)) := {}
  storeDefs : Array Name := #[]                     -- the store's objects without parameters
  hint : Array Name := #[]                          -- objects to try first (from the hints file)
  deadline : Nat := 0
  cap : Nat := 1000000                              -- the most (in thousands of heartbeats) one tactic may use
  cache : IO.Ref (Std.HashMap Expr (Option Expr × Nat))
  fails : IO.Ref (Std.HashMap String Nat)
  used : IO.Ref (Array Name)
  trace : Bool := false
  plain : Bool := false                             -- the first search order: no return to an earlier choice
  perProp : Nat := 1000000                          -- the most time (ms) one closed assumption may take
  storeOnly : Bool := false                         -- grammars of the store only
  gpos : IO.Ref (Std.HashMap Expr Expr)             -- closed assumptions proved in any statement of this process, with the proof
  gneg : IO.Ref (Std.HashMap Expr Nat)              -- closed assumptions not proved, with the effort spent
  gdef : IO.Ref (Std.HashMap Expr (Array Expr))     -- type ↦ its short list of values
  best : IO.Ref (Nat × String × String)             -- the attempt that came furthest: assumptions met, the one that failed, the values
  plainNo : IO.Ref Bool                             -- the last assumption that failed is false by arithmetic
  roots : Array MVarId := #[]                       -- the values of the statement
  met : Nat := 0                                    -- assumptions met so far
  level : Nat := 0                                  -- the effort of the present strategy
  news : IO.Ref (Std.HashMap MVarId (Array MVarId)) -- a value with parameters of its own ↦ these parameters

abbrev M := ReaderT Ctx TermElabM

def timeUp : M Bool := return (← IO.monoMsNow) > (← read).deadline

def clean1 (s : String) : String := " ".intercalate (((s.replace "\n" " ").splitOn " ").filter (· ≠ ""))

def say (d : Nat) (x : MetaM MessageData) : M Unit := do
  if (← read).trace then
    let t ← IO.monoMsNow
    let m ← (try (do addMessageContextFull (← x)) catch _ => pure m!"?")
    IO.eprintln s!"[{(t % 1000000)}] {d} {(clean1 (← m.toString)).take 300}"

def withHB {α} (n : Nat) (x : TermElabM α) : TermElabM (Option α) := do
  let s ← Term.saveState
  try
    let r ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) (withCurrHeartbeats (some <$> x)))
      (fun _ => pure none)
    if r.isNone then s.restore
    return r
  catch _ => s.restore; return none

/-- The proof term, the type and the new metavariables of a fact. -/
def mkFact (f : Fact) : MetaM (Expr × Expr × Array Expr) := do
  let c ← mkConstWithFreshMVarLevels f.name
  let mut pf := c
  let mut ty ← inferType c
  let mut ms := #[]
  let red (t : Expr) : Expr := Id.run do
    let mut t := t
    for _ in [0:20] do
      match t with
      | .mdata _ b => t := b
      | .letE _ _ v b _ => t := b.instantiate1 v
      | _ => if t.isHeadBetaTarget then t := t.headBeta else break
    return t
  ty := red ty
  for ch in f.path.toList do
    match ch with
    | 'A' =>
      let (xs, _, b) ← forallMetaTelescope ty
      pf := mkAppN pf xs; ty := b; ms := ms ++ xs
    | 'm' =>
      let a := ty.getArg! 0
      let m ← mkFreshExprMVar a
      pf := mkApp4 (mkConst ``Iff.mp) a (ty.getArg! 1) pf m; ty := ty.getArg! 1; ms := ms.push m
    | 'n' =>
      let b := ty.getArg! 1
      let m ← mkFreshExprMVar b
      pf := mkApp4 (mkConst ``Iff.mpr) (ty.getArg! 0) b pf m; ty := ty.getArg! 0; ms := ms.push m
    | '1' => pf := mkApp3 (mkConst ``And.left) (ty.getArg! 0) (ty.getArg! 1) pf; ty := ty.getArg! 0
    | '2' => pf := mkApp3 (mkConst ``And.right) (ty.getArg! 0) (ty.getArg! 1) pf; ty := ty.getArg! 1
    | _ =>
      let p := ty.getArg! 1
      let w ← mkAppM ``Classical.choose #[pf]
      pf ← mkAppM ``Classical.choose_spec #[pf]
      ty := p.beta #[w]
    ty := red ty
  return (pf, ty, ms)

def isLib (env : Environment) (n : Name) : Bool :=
  let m := modOf env n
  (`PricedGrammars).isPrefixOf m || (`Book).isPrefixOf m || (`Store).isPrefixOf m || (`HY.Store).isPrefixOf n

/-- Definitions of witness objects in a type, two levels deep: what `simp` may open. -/
def openable (env : Environment) (t : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let ok (n : Name) : Bool := isLib env n && (env.find? n).any (·.isDefinition) && !n.isInternalDetail
  let mut front := t.getUsedConstants.filter ok
  for _ in [0:3] do
    let mut next : Array Name := #[]
    for n in front do
      unless out.contains n do
        out := out.push n
        if let some v := (env.find? n).bind (·.value?) then next := next ++ v.getUsedConstants.filter ok
    front := next
  return out.extract 0 30

def runTac (g : MVarId) (s : TSyntax `tactic) (hb : Nat) : M Bool := do
  if ← timeUp then return false
  let r ← withHB (min hb (← read).cap) do
    let gs ← Tactic.run g (evalTactic s *> done)
    unless gs.isEmpty do throwError "left"
    let p ← instantiateMVars (mkMVar g)
    if p.hasSorry || p.hasExprMVar then throwError "sorry"
  return r.isSome

/-- give a goal its value; an opaque goal (made by `change`, `intro`, `constructor`) is assigned by hand -/
def setTo (g : MVarId) (e : Expr) : MetaM Bool := do
  if ← g.isAssigned then return ← isDefEq (mkMVar g) e
  if (← g.getKind).isSyntheticOpaque then
    unless ← isDefEq (← inferType e) (← g.getType) do return false
    g.assign e
    return true
  isDefEq (mkMVar g) e

def fail (t : Expr) : M Unit := do
  let s := toString (← withOptions (fun o => o.setBool `pp.proofs false) (ppExpr t))
  (← read).fails.modify fun h => h.insert s ((h.getD s 0) + 1)

/-- a goal that some part of a hypothesis of the context states -/
def fromContext (g : MVarId) : M Bool := g.withContext do
  let rec parts (n : Nat) (p t : Expr) : MetaM (Array (Expr × Expr)) := do
    match n with
    | 0 => return #[(p, t)]
    | n+1 =>
      let t := (← instantiateMVars t).consumeMData.headBeta
      if t.isAppOfArity ``And 2 then
        return (← parts n (mkApp3 (mkConst ``And.left) (t.getArg! 0) (t.getArg! 1) p) (t.getArg! 0)) ++
          (← parts n (mkApp3 (mkConst ``And.right) (t.getArg! 0) (t.getArg! 1) p) (t.getArg! 1))
      return #[(p, t)]
  for x in ← getLCtx do
    if x.isImplementationDetail then continue
    unless ← isProp x.type do continue
    for (p, t) in ← parts 12 x.toExpr x.type do
      let s ← Meta.saveState
      if ← (try withReducibleAndInstances (isDefEq t (← g.getType)) catch _ => pure false) then g.assign p; return true
      s.restore
      if t.isForall then
        if let some [] ← (try some <$> g.apply p catch _ => pure none) then return true
        s.restore
  return false

/-- some hypothesis of the context that a fact without assumptions denies -/
def refuted (g : MVarId) : M Bool := g.withContext do
  let some tr := (← read).facts[``Not]? | return false
  for x in ← getLCtx do
    if x.isImplementationDetail then continue
    unless ← isProp x.type do continue
    let nt := mkNot (← instantiateMVars x.type)
    for f in ← (try tr.getMatch nt catch _ => pure #[]) do
      unless f.store && f.np == 0 do continue
      let s ← Meta.saveState
      let r ← (try
          let (pf, ty, _) ← mkFact f
          if ← isDefEq ty nt then
            g.assign (← mkAppOptM ``absurd #[none, some (← g.getType), some x.toExpr, some (← instantiateMVars pf)]); pure true
          else pure false
        catch _ => pure false)
      if r then return true
      s.restore
  return false

/-- the names a written value may use without prefix -/
def withOpenDecls {α} (x : TermElabM α) : TermElabM α := do
  let ns : List Name := [`HY.Store, `PricedGrammars, `PricedGrammars.Condensation, `PricedGrammars.Skeleton, `PricedGrammars.CountableSkeleton, `PricedGrammars.DepthTail, `MeasureTheory, `ProbabilityTheory, `PricedGrammars.CriticalPair, `Filter, `Topology]
  withTheReader Core.Context (fun c => { c with openDecls := ns.map (.simple · []) ++ c.openDecls }) x

def isClosed (t : Expr) : Bool := !t.hasExprMVar

/-- Is `t` headed by a predicate for which there are facts? -/
def headOf (t : Expr) : Name := match t.consumeMData.getAppFn with | .const c _ => c | _ => .anonymous

def natDefaults : Array Nat := #[2, 1, 3, 0, 4, 5]

def defaults' (ty : Expr) : M (Array Expr) := do
  let ty ← instantiateMVars ty
  let tyw ← whnfR ty
  let s (t : TermElabM Expr) : M (Array Expr) := do
    match ← withHB 2000 (Term.withoutErrToSorry do
        let e ← t; synthesizeSyntheticMVarsNoPostponing; let e ← instantiateMVars e
        if e.hasSorry || e.hasExprMVar then throwError "sorry"
        return e) with
    | some e => return #[e] | none => return #[]
  let nums (l : List (TSyntax `term)) : M (Array Expr) := do
    let mut o := #[]
    for q in l do o := o ++ (← s (elabTermEnsuringType q ty))
    return o
  match tyw with
  | .sort (.succ _) | .sort (.mvar _) | .sort (.param _) =>
    return (← s (elabTerm (← `(Fin 2)) ty)) ++ (← s (elabTerm (← `(ℕ)) ty)) ++ (← s (elabTerm (← `(Fin 3)) ty)) ++
      (← s (elabTerm (← `(Unit)) ty)) ++ (← s (elabTerm (← `(ℝ)) ty))
  | .forallE _ _ b _ =>
    -- constant functions, and the identity; uniform rows
    let mut o := #[]
    if let .forallE _ D _ _ := b then
      if D.isAppOf `PricedGrammars.Skeleton.Production && D.getAppNumArgs == 4 then
        o := o ++ (← s (elabTermEnsuringType (← `(fun _ _ => 1)) ty))
        let u ← mkConstWithFreshMVarLevels `HY.Store.uniform
        o := o ++ (← s (pure (mkAppN u (D.getAppArgs.extract 0 3))))
    if !b.hasLooseBVars then
      if (← whnfR b).isSort then
        o := o ++ (← s (elabTermEnsuringType (← `(fun _ => Fin 2)) ty))
      else
        for q in [← `(fun _ => Set.univ), ← `(fun _ => 1), ← `(fun _ => 1/2), ← `(fun _ => 2), ← `(fun x => x), ← `(fun _ => 0),
            ← `(fun _ => default)] do
          o := o ++ (← s (elabTermEnsuringType q ty))
    else
      for q in [← `(fun _ => Set.univ), ← `(fun _ => Function.Embedding.refl _), ← `(fun _ => Equiv.refl _), ← `(fun _ _ => 1), ← `(fun _ _ => 1/2), ← `(fun _ => 1), ← `(fun _ _ => 2), ← `(fun _ _ => 0), ← `(fun _ => default),
          ← `(fun _ _ => default), ← `(fun _ => Classical.arbitrary _)] do
        o := o ++ (← s (elabTermEnsuringType q ty))
    return o
  | _ =>
    let h := headOf tyw
    if h == ``Nat || h == ``Int then return ← nums [← `(2), ← `(1), ← `(3), ← `(0), ← `(5)]
    if h == ``Real || h == ``NNReal || h == ``Rat || h == ``ENNReal || h == ``NNRat then
      return ← nums [← `(1/2), ← `(1), ← `(2), ← `(1/4), ← `(3), ← `(0), ← `(1/3), ← `(5)]
    if h == ``Complex then return ← nums [← `(1/2), ← `(2), ← `(1), ← `(0), ← `(Complex.I)]
    if h == ``Set then return ← nums [← `(Set.univ), ← `({default}), ← `({x | True}), ← `({0}), ← `(∅)]
    if h == ``Finset then return ← nums [← `(Finset.univ), ← `({default}), ← `({0}), ← `({1}), ← `({0, 1}), ← `(∅)]
    if h == ``Fin then return ← nums [← `(0), ← `(1), ← `(2)]
    if h == ``Function.Embedding then return ← nums [← `(Function.Embedding.refl _), ← `(⟨_, by assumption⟩)]
    if h == ``Equiv then return ← nums [← `(Equiv.refl _)]
    let mut o ← nums [← `(0), ← `(1), ← `(default)]
    -- constructors without arguments
    if let some (.inductInfo i) := (← getEnv).find? h then
      for c in i.ctors do
        if let some (.ctorInfo ci) := (← getEnv).find? c then
          if ci.numFields == 0 then
            o := o ++ (← s (do elabTermEnsuringType (mkIdent (rootNamespace ++ c)) ty))
    o := o ++ (← nums [← `(⟨_, by assumption⟩), ← `(Classical.arbitrary _)])
    return o

/-- the short list for a type without variables is made once in a process -/
def defaults (ty : Expr) : M (Array Expr) := do
  let ty ← instantiateMVars ty
  if ty.hasFVar || ty.hasMVar then return ← defaults' ty
  if let some l := (← (← read).gdef.get)[ty]? then return l
  let mut l := #[]
  for e in ← defaults' ty do unless l.contains e do l := l.push e
  if l.all fun e => !e.hasMVar && !e.hasFVar then unless ← timeUp do (← read).gdef.modify (·.insert ty l)
  return l

/-- Objects of the library whose type can be `ty`, those that carry most of the asked predicates first. -/
def objects (ty : Expr) (params : Bool) : M (Array Expr) := do
  let c ← read
  let h := headOf (← whnfR ty)
  unless isLib (← getEnv) h do return #[]
  let some ds := c.defs[h]? | return #[]
  let score (n : Name) : Nat :=
    (if c.hint.contains n then 1000 else 0) + (if (`HY.Store).isPrefixOf n then 5 else 0) +
      (if c.storeOnly && (`HY.Store).isPrefixOf n && n != `HY.Store.stuck then 500 else 0) + (if c.storeOnly && n == `PricedGrammars.CriticalPair.branchOrHalt then 400 else 0) +
      2 * ((c.cover.getD n {}).fold (fun k p => if c.heads.contains p then k+1 else k) 0)
  let ds := ds.map fun (n, k) => (n, k, score n)
  let ds := ds.qsort fun a b => a.2.2 > b.2.2 || (a.2.2 == b.2.2 && a.1.toString < b.1.toString)
  let mut out := #[]
  for (n, k, sc) in ds.extract 0 400 do
    if k > 0 && !params then continue
    if sc == 0 && out.size ≥ 4 then break
    if out.size ≥ 14 then break
    let s ← Term.saveState
    let e ← mkConstWithFreshMVarLevels n
    let (xs, _, b) ← forallMetaBoundedTelescope (← inferType e) k
    if ← (try isDefEq b ty catch _ => pure false) then out := out.push (mkAppN e xs) else s.restore
    s.restore
  return out

/-- the metavariables of a goal's type, first occurrence first -/
def openIn (t : Expr) : MetaM (Array MVarId) := do
  let t ← instantiateMVars t
  return (← getMVars t)

mutual

/-- All goals together. -/
partial def solve (gs : List MVarId) (d : Nat) : M Bool := do
  if ← timeUp then return false
  -- drop the assigned, close instances that can be closed
  let mut props : Array MVarId := #[]
  let mut data : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    let t ← instantiateMVars (← g.getType)
    if (← isClass? t).isSome && !t.hasExprMVar then
      if let some e ← withHB 20000 (synthInstance? t >>= fun | some e => pure e | none => throwError "none") then
        g.assign e; continue
    if ← isProp t then props := props.push g else data := data.push g
  if props.isEmpty then
    -- values nobody asks anything of
    let some g0 := data[0]? | return true
    let mut g := g0
    if let some o ← data.findM? (isObj ·) then g := o; return ← value g (data.toList.filter (· != g)) d
    let rest := data.toList.drop 1
    let t ← instantiateMVars (← g.getType)
    if t.hasExprMVar && rest.length > 0 && !(← g.getType).isMVar then
      -- first the values its type speaks of
      let ms ← openIn t
      if let some m := ms.find? (fun m => rest.contains m) then
        return ← value m (g :: rest.filter (· != m)) d
    return ← value g rest d
  -- a closed assumption: prove it now
  for g in props do
    let t ← instantiateMVars (← g.getType)
    if isClosed t then
      say d (do return m!"closed {t}")
      unless ← proveClosed g d do return false
      return ← solve ((props.filter (· != g)).toList ++ data.toList) d
  let all := props.toList ++ data.toList
  -- an object to choose: grammars first, then the other structures of the library
  for g in data do
    let t ← instantiateMVars (← g.getType)
    if t.getAppFn.isMVar || t.isForall then continue
    let h := headOf (← whnfR t)
    if h == `PricedGrammars.Skeleton || h == `PricedGrammars.CountableSkeleton then
      return ← value g (all.filter (· != g)) d
  if let some g ← data.findM? (isObj ·) then
    return ← value g (all.filter (· != g)) d
  -- the open assumption with fewest matching facts
  let mut best : Option (MVarId × Array Fact) := none
  for g in props do
    let t ← instantiateMVars (← g.getType)
    if (← isClass? t).isSome then continue
    if let some tr := (← read).facts[headOf t]? then
      let fs ← (try tr.getUnify t catch _ => pure #[])
      if fs.isEmpty then continue
      if best.all (fun b => fs.size < b.2.size) then best := some (g, fs)
  if let some (g, fs) := best then
    let rest := all.filter (· != g)
    let fs := order fs
    let mut n := 0
    for f in fs do
      if ← timeUp then return false
      if n ≥ 40 then break
      n := n + 1
      let s ← Term.saveState
      if let some subs ← applyFact g f then
        say d (do return m!"fact {f.name} {f.path} for {← g.getType}; asks {subs.length}")
        if subs.length == 0 || d > 0 then
          if ← solve (rest ++ subs) (if f.np == 0 then d else d - 1) then return true
      s.restore
  -- an equation: read it as a definition
  for g in props do
    let t ← instantiateMVars (← g.getType)
    if t.isAppOfArity ``Eq 3 then
      let s ← Term.saveState
      if ← (try isDefEq (t.getArg! 1) (t.getArg! 2) catch _ => pure false) then
        g.assign (← mkEqRefl (t.getArg! 1)); if true then
          if ← solve (all.filter (· != g)) d then return true
      s.restore
  -- open its definition, when that is a choice or a list
  for g in props do
    let t ← instantiateMVars (← g.getType)
    if ← branches t then
      let s ← Term.saveState
      if let some subs ← openAll g t then
        if ← solve (all.filter (· != g) ++ subs) d then return true
      s.restore
  -- a value of the first open assumption
  for g in props do
    let t ← instantiateMVars (← g.getType)
    let ms ← openIn t
    -- the value on which no other depends first
    for m in ms do
      if (← m.getType).hasExprMVar && (← instantiateMVars (← m.getType)).hasExprMVar then continue
      return ← value m (all.filter (· != m)) d
    if let some m := ms[0]? then return ← value m (all.filter (· != m)) d
  return false

/-- a value whose type is a structure of the library with known objects -/
partial def isObj (g : MVarId) : M Bool := do
  let t ← instantiateMVars (← g.getType)
  if t.getAppFn.isMVar || t.isForall then return false
  let h := headOf (← whnfR t)
  return isLib (← getEnv) h && (← read).defs.contains h

/-- Choose a value for `g`, then go on. -/
partial def value (g : MVarId) (rest : List MVarId) (d : Nat) : M Bool := do
  if ← timeUp then return false
  let t ← instantiateMVars (← g.getType)
  if (← isClass? t).isSome then
    if let some e ← withHB 20000 (synthInstance? t >>= fun | some e => pure e | none => throwError "none") then
      if ← setTo g e then return ← solve rest d
  let cands ← g.withContext do
    let mut st : Array Expr := #[]
    unless t.isSort || (← isObj g) do
      for n in (← read).storeDefs do
        let some ci := (← getEnv).find? n | continue
        if ← withReducible (try isDefEq ci.type t catch _ => pure false) then st := st.push (mkConst n)
    return (← objects t (d > 0)) ++ st ++ (← defaults t)
  -- a grammar gets a share of the time, so that a wrong first choice does not use it all
  let gr := (let h := headOf (← whnfR t); h == `PricedGrammars.Skeleton || h == `PricedGrammars.CountableSkeleton)
  let whole := (← read).deadline
  for e in cands do
    if ← timeUp then return false
    let now ← IO.monoMsNow
    let part := if gr && cands.size > 1 then min whole (now + max 2000 ((whole - now) / 3)) else whole
    let s ← Term.saveState
    if ← withReader (fun c => { c with deadline := part }) (tryValue g e t rest d) then return true
    s.restore
  -- build it: the fields of a structure of the library become values and assumptions of their own
  let tw ← whnfR t
  if d > 0 && isLib (← getEnv) (headOf tw) then
    if let some (.inductInfo i) := (← getEnv).find? (headOf tw) then
      if i.ctors.length == 1 && !i.isRec && i.numIndices == 0 then
        let s ← Term.saveState
        let r ← withHB 20000 (g.withContext do g.constructor)
        if let some subs := r then
          say d (do return m!"build {(← g.getDecl).userName} : {t}")
          if ← solve (rest ++ subs) (d-1) then return true
        s.restore
  if cands.isEmpty then fail (mkApp (mkConst `no_value) t)
  return false

partial def tryValue (g : MVarId) (e : Expr) (t : Expr) (rest : List MVarId) (d : Nat) : M Bool := do
    let ok ← g.withContext do
      let ty ← inferType e
      if ← (try isDefEq ty (← g.getType) catch _ => pure false) then
        try setTo g e catch _ => pure false
      else
        -- a parametrised object: new parameters
        pure false
    say d (do return m!"value {(← g.getDecl).userName} : {t} := {e} {ok}")
    if ok then
      let new := (← getMVars (← instantiateMVars e)).toList.filter fun m => m != g && !rest.contains m
      if ← solve (rest ++ new) d then return true
    else
      -- objects with parameters are rebuilt so that their parameters are fresh here
      if let .const n _ := e.getAppFn then
        if (← read).defs.fold (fun b _ v => b || v.any (·.1 == n)) false then
          let c ← mkConstWithFreshMVarLevels n
          let (xs, _, b) ← forallMetaBoundedTelescope (← inferType c) e.getAppNumArgs
          if ← (try isDefEq b (← g.getType) catch _ => pure false) then
            if ← setTo g (mkAppN c xs) then
              if ← solve (rest ++ (xs.map (·.mvarId!)).toList) (d-1) then return true
    return false

partial def order (fs : Array Fact) : Array Fact :=
  let k (f : Fact) : Nat := (if f.store then 0 else 1) + 4 * f.np + f.nd / 2 + (if f.path.contains 'C' then 30 else 0)
  fs.qsort fun a b => k a < k b || (k a == k b && a.name.toString < b.name.toString)

/-- Use a fact for a goal: what it still asks for. -/
partial def applyFact (g : MVarId) (f : Fact) : M (Option (List MVarId)) := g.withContext do
  let r ← withHB 20000 do
    let (pf, ty, ms) ← mkFact f
    unless ← withReducibleAndInstances (isDefEq ty (← g.getType)) <||> isDefEq ty (← g.getType) do throwError "no"
    g.assign (← instantiateMVars pf)          -- not by `isDefEq`: for a proof it says yes without assigning an opaque goal
    let mut subs := #[]
    for m in ms do
      let m ← instantiateMVars m
      if m.isMVar then subs := subs.push m.mvarId! else subs := subs ++ (← getMVars m)
    return subs
  if r.isSome then (← read).used.modify (·.push f.name)
  return r.map fun a => (a.foldl (fun l m => if l.contains m then l else l ++ [m]) [])

/-- A closed assumption. -/
partial def proveClosed (g : MVarId) (d : Nat) : M Bool := g.withContext do
  if ← timeUp then return false
  let t ← instantiateMVars (← g.getType)
  let key := t
  let c ← read
  let cachable := !t.hasFVar
  if cachable then
    if let some (r, d') := (← c.cache.get)[key]? then
      match r with
      | some p => g.assign p; return true
      | none => if d ≤ d' then return false
    if !t.hasExprMVar && !t.hasLevelMVar then
      if let some p := (← c.gpos.get)[key]? then g.assign p; return true
      if let some e := (← c.gneg.get)[key]? then if 10 * c.level + d ≤ e then fail t; return false
  let now ← IO.monoMsNow
  let ok ← withReader (fun c => { c with deadline := min c.deadline (now + c.perProp) }) (proveClosedCore g t d)
  if cachable && !(← timeUp) then
    if ok then
      let p ← instantiateMVars (mkMVar g)
      unless p.hasExprMVar || p.hasLevelMVar do
        c.cache.modify (·.insert key (some p, d))
        unless key.hasLevelMVar do c.gpos.modify (·.insert key p)
    else
      c.cache.modify (·.insert key (none, d))
      unless key.hasLevelMVar || key.hasExprMVar do c.gneg.modify (·.insert key (10 * c.level + d))
  unless ok do fail t
  return ok

partial def proveClosedCore (g : MVarId) (t : Expr) (d : Nat) : M Bool := do
  let env ← getEnv
  let c ← read
  -- what the context says: every part of a hypothesis; a hypothesis the store refutes
  if t.hasFVar then
    if ← fromContext g then return true
    if ← refuted g then return true
  -- assumption, reflexivity, instances
  if ← runTac g (← `(tactic| first | assumption | exact trivial | rfl | infer_instance)) 5000 then return true
  -- numbers only: arithmetic before the library's theorems
  let plain := !(t.getUsedConstants.any (isLib env))
  if plain then
    if ← runTac g (← `(tactic| (intros; first | norm_num | positivity | simp))) 20000 then return true
    -- plainly false: no more effort
    if !t.hasFVar then
      let no ← mkFreshExprMVar (mkNot t)
      if ← runTac no.mvarId! (← `(tactic| norm_num)) 10000 then (← read).plainNo.set true; return false
    if ← runTac g (← `(tactic| (intros; norm_num [Metric.mem_ball, Real.dist_eq, Set.mem_Icc, Set.mem_Ioo, Complex.dist_eq]; done))) 20000 then return true
  -- facts
  if let some tr := c.facts[headOf t]? then
    let fs ← (try tr.getMatch t catch _ => pure #[])
    let mut n := 0
    for f in order fs do
      if ← timeUp then return false
      if f.np > 0 && d == 0 then continue
      if n ≥ 12 then break
      n := n + 1
      let s ← Term.saveState
      if let some subs ← applyFact g f then
        if ← solve subs (if f.np == 0 then d else d - 1) then return true
      s.restore
  let ids := (openable env t).map fun n => mkIdent (rootNamespace ++ n)
  if ← runTac g (← `(tactic| decide)) 20000 then return true
  if ← runTac g (← `(tactic| (intros; first | positivity | norm_num | omega))) 20000 then return true
  if !ids.isEmpty then
    if ← runTac g (← `(tactic| (intros; simp [$[$ids:ident],*]; done))) 60000 then return true
    if ← runTac g (← `(tactic| (intros; norm_num [$[$ids:ident],*]; done))) 60000 then return true
  -- open the goal
  let s ← Term.saveState
  if let some subs ← openGoal g t then
    if ← solve subs d then return true
  s.restore
  -- cases on finite variables
  if ← runTac g (← `(tactic| (intro x; fin_cases x <;> simp [$[$ids:ident],*]; done))) 60000 then return true
  if ← runTac g (← `(tactic| (intro x y; fin_cases x <;> fin_cases y <;> simp [$[$ids:ident],*]; done))) 60000 then return true
  return false

/-- Does the assumption open, in a few steps, to a disjunction, an existence or a list? -/
partial def branches (t : Expr) : M Bool := do
  let mut t := t.consumeMData
  for _ in [0:4] do
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 || t.isAppOfArity ``Or 2 then return true
    let h := headOf t
    let env ← getEnv
    if let some (.inductInfo i) := env.find? h then return isLib env h && i.ctors.length == 1
    if (env.find? h).any (·.isDefinition) && isLib env h then
      match ← unfoldDefinition? t with
      | some t' => t := t'.consumeMData.headBeta
      | none => return false
    else return false
  return false

partial def openAll (g : MVarId) (t : Expr) : M (Option (List MVarId)) := g.withContext do
  let mut g := g
  let mut t := t
  for _ in [0:5] do
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then return some (← g.constructor)
    if t.isAppOfArity ``Or 2 then return some (← g.apply (mkConst ``Or.inl))
    let env ← getEnv
    if let some (.inductInfo _) := env.find? (headOf t) then return ← (try some <$> g.constructor catch _ => pure none)
    match ← unfoldDefinition? t with
    | some t' => t := t'.consumeMData.headBeta; g ← g.change t
    | none => return none
  return none

/-- One step into the goal: introduce, split, open a definition or a structure. -/
partial def openGoal (g : MVarId) (t : Expr) : M (Option (List MVarId)) := g.withContext do
  let env ← getEnv
  let t := t.consumeMData
  if t.isForall then
    let (_, g') ← g.intro1P
    return some [g']
  if t.isLet || t.isHeadBetaTarget then return some [← g.change (← whnfCore t)]
  if t.isAppOfArity ``And 2 || t.isAppOfArity ``Iff 2 then return some (← g.constructor)
  if t.isAppOfArity ``Exists 2 then return some (← g.constructor)
  if t.isAppOfArity ``Or 2 then
    let s ← Term.saveState
    let [a] ← g.apply (mkConst ``Or.inl) | return none
    if ← solve [a] 1 then return some []
    s.restore
    let [b] ← g.apply (mkConst ``Or.inr) | return none
    return some [b]
  let h := headOf t
  if h == ``LE.le && t.getAppNumArgs == 4 then
    if (← whnfR (t.getArg! 0)).isForall then
      let s ← Term.saveState
      if let some r ← withHB 5000 (do let (_, g') ← g.intro1P; return [g']) then return some r
      s.restore
  if (env.find? h).any (·.isDefinition) then
    if let some t' ← unfoldDefinition? t then return some [← g.change t']
    return none
  if isLib env h then
    if let some (.inductInfo i) := env.find? h then
      if i.ctors.length == 1 then
        return ← (try some <$> g.constructor catch _ => pure none)
  return none

end

/-- numbers a condition may ask for beyond the first defaults -/
def moreNumbers (ty : Expr) : M (Array Expr) := do
  let h := headOf (← whnfR ty)
  let mut o := #[]
  let l : List (TSyntax `term) ←
    if h == ``Real || h == ``Int || h == ``Rat then pure [← `(-1), ← `(-2), ← `(3/4), ← `(4), ← `(10)]
    else if h == ``NNReal || h == ``ENNReal then pure [← `(3/4), ← `(4), ← `(10)]
    else if h == ``Nat then pure [← `(4), ← `(7), ← `(10)] else pure []
  for q in l do
    if let some e ← withHB 2000 (Term.withoutErrToSorry do
        let e ← elabTermEnsuringType q ty; synthesizeSyntheticMVarsNoPostponing; instantiateMVars e) then o := o.push e
  return o

/-- For a variable called `γ` a charge is tried first, for `m` shares, for `Q` rows: only the order, never a verdict. -/
def byName (nm : Name) (cands : Array Expr) : Array Expr := Id.run do
  let v := (nm.eraseMacroScopes).toString
  let has (w : String) : Bool := (v.splitOn w).length > 1
  let want : List String :=
    if has "γ" || has "charge" then ["Charge"] else if v.startsWith "m" || v.startsWith "x" || has "share" then ["Shares", "X"]
    else if has "Γ" then ["Solved"] else if v.startsWith "Q" || v.startsWith "P" || has "rows" then ["Rows", "Law", "Priced"] else []
  let fits (e : Expr) : Bool := match e.getAppFn with
    | .const n _ => (`HY.Store).isPrefixOf n && want.any fun w => (n.toString.splitOn w).length > 1
    | _ => false
  return cands.filter fits ++ cands.filter (!fits ·)

/-- all the values an assumption or a variable speaks of, through the types of these values too -/
partial def speaksOf (g : MVarId) : M (Std.HashSet MVarId) := do
  let news ← (← read).news.get
  let mut seen : Std.HashSet MVarId := {}
  let mut todo : Array Expr := #[(← g.getDecl).type]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if !e.hasExprMVar then continue
    for m in (e.collectMVars {}).result do
      if seen.contains m then continue
      seen := seen.insert m
      let some dc := (← getMCtx).findDecl? m | continue
      todo := todo.push dc.type
      if let some a := (← getMCtx).eAssignment.find? m then todo := todo.push a
      for n in news.getD m #[] do todo := todo.push (mkMVar n)
  return seen

/-- an object with parameters, with parameters of its own -/
partial def freshen (e : Expr) : MetaM Expr := do
  if !e.hasExprMVar then return e
  match e.getAppFn with
  | .const n _ =>
    let c ← mkConstWithFreshMVarLevels n
    let (xs, _, _) ← forallMetaBoundedTelescope (← inferType c) e.getAppNumArgs
    return mkAppN c xs
  | _ => return e

/-- the short list of values for a type, the likely ones first -/
partial def candidates (g : MVarId) (t : Expr) (k : Nat) : M (Array Expr) := g.withContext do
  let env ← getEnv
  let tw ← whnfR t
  let hd := headOf tw
  let mut st : Array Expr := #[]
  -- what the statement supplied
  let mut cx : Array Expr := #[]
  unless t.isSort do
    for x in ← getLCtx do
      if x.isImplementationDetail then continue
      if ← (try withReducible (isDefEq x.type t) catch _ => pure false) then cx := cx.push x.toExpr
  let gr := hd == `PricedGrammars.Skeleton || hd == `PricedGrammars.CountableSkeleton
  unless t.isSort || gr do
    for n in (← read).storeDefs do
      let some ci := env.find? n | continue
      if ← withReducible (try isDefEq ci.type t catch _ => pure false) then st := st.push (mkConst n)
  let num := [``Real, ``Nat, ``NNReal, ``ENNReal, ``Int].contains hd
  let ob ← objects t true
  let ob := if (← read).storeOnly && isLib env hd then
      let own := ob.filter fun e => (`HY.Store).isPrefixOf e.getAppFn.constName || e.getAppFn.constName == `PricedGrammars.CriticalPair.branchOrHalt
      if own.isEmpty then ob.extract 0 2 else own
    else ob
  let ob := ob.filter fun e => !st.contains e
  let mut de ← defaults t
  if hd == ``Fin then
    let n := tw.getArg! 0
    for i in [0:3] do
      let h ← mkFreshExprMVar (← mkAppM ``LT.lt #[mkNatLit i, n])
      de := de.push (← mkAppOptM ``Fin.mk #[n, mkNatLit i, h])
  if let .forallE _ a b _ := tw then
    if k > 0 && !b.hasLooseBVars && !(← whnfR b).isSort then
      -- a sequence that stands still
      let m ← mkFreshExprMVar b
      let inner ← candidates m.mvarId! b (k-1)
      let have' := de
      for e in inner.extract 0 6 do
        let e ← freshen e
        let f := Expr.lam `x a e .default
        unless have'.contains f do de := de.push f
  let mo ← moreNumbers t
  return cx ++ (if num then de ++ ob ++ st ++ mo else st ++ ob ++ de)

/-- why a choice failed: `none` everything may be to blame, `some s` the values in `s` -/
abbrev Blame := Option (Std.HashSet MVarId)
def Blame.or (a b : Blame) : Blame := match a, b with
  | some a, some b => some (b.fold (·.insert ·) a)
  | _, _ => none

/-- The first strategy: the grammars, then the other values from left to right, each from a short list; every assumption is proved, with little
    effort, as soon as the values it speaks of are there.  When an assumption fails, the search goes back to the last value it speaks of;
    the values in between are left alone.  `.ok ()` is success. -/
partial def csp (gs : List MVarId) (d : Nat) : M (Except Blame Unit) := do
  if ← timeUp then return .error none
  let mut met := (← read).met
  let mut open' : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    let t ← instantiateMVars (← g.getType)
    if !t.hasExprMVar then
      if (← isClass? t).isSome then
        if let some e ← withHB 20000 (synthInstance? t >>= fun | some e => pure e | none => throwError "none") then
          g.assign e; continue
        if ← runTac g (← `(tactic| (classical infer_instance))) 5000 then continue
        if ← runTac g (← `(tactic| exact Fintype.ofFinite _)) 5000 then continue
      if ← isProp t then
        (← read).plainNo.set false
        let ok ← proveClosed g d
        say d (do return m!"L closed {if ok then "yes" else "NO"} {t}")
        unless ok do
          if !(← (← read).plainNo.get) && met ≥ (← (← read).best.get).1 then
            let vs ← (← read).roots.filterMapM fun r => do
              let v ← instantiateMVars (mkMVar r)
              if v.isMVar || (← r.withContext (isProof v)) then return none
              return some s!"{(← r.getDecl).userName.eraseMacroScopes} := {((clean1 (toString (← r.withContext (ppExpr v)))).take 120).toString}"
            let ps := clean1 (toString (← withOptions (fun o => o.setBool `pp.proofs false) (g.withContext (ppExpr t))))
            if met + 1 > (← (← read).best.get).1 then (← read).best.set (met + 1, ps, "; ".intercalate vs.toList)
          return .error (some (← speaksOf g))
        met := met + 1
        continue
    open' := open'.push g
  let mut all := open'
  for g in open' do for m in ← openIn (← g.getType) do unless all.contains m || (← m.isAssigned) do all := all.push m
  let some _ := all[0]? | return .ok ()
  let mut pick : Option MVarId := none
  for g in all do
    let h := headOf (← whnfR (← instantiateMVars (← g.getType)))
    if h == `PricedGrammars.Skeleton || h == `PricedGrammars.CountableSkeleton then pick := some g; break
  if pick.isNone then
    for g in all do
      let t ← instantiateMVars (← g.getType)
      if !t.hasExprMVar && !(← isProp t) then pick := some g; break
  let some g := pick | return .error none
  let rest := all.toList.filter (· != g)
  let t ← instantiateMVars (← g.getType)
  let hd := headOf (← whnfR t)
  let pair := [``Subtype, ``Sigma, ``PSigma, ``Prod].contains hd
  let cands ← if pair then pure #[] else candidates g t 1
  let gr := hd == `PricedGrammars.Skeleton || hd == `PricedGrammars.CountableSkeleton
  let ours : Std.HashSet Name := (← read).defs.fold (fun s _ v => v.foldl (fun s x => s.insert x.1) s) {}
  let whole := (← read).deadline
  let nm := (← g.getDecl).userName
  let cands := if gr then cands.extract 0 8 else byName nm cands
  say d (do return m!"L pick {(← g.getDecl).userName} : {t} from {cands.toList}")
  let mut first := true
  let mut blame : Blame := some (← speaksOf g)
  for e in cands do
    say d (do return m!"L try {(← g.getDecl).userName} := {e}")
    if ← timeUp then return .error none
    let now ← IO.monoMsNow
    let part := if gr && cands.size > 1 then min whole (now + max 1500 (if first then (whole - now) * 5 / 10 else (whole - now) / 3)) else whole
    first := false
    let s ← Term.saveState
    let ok ← g.withContext do
      let e ← (match e.getAppFn with
        | .const n _ => do
          if e.getAppNumArgs > 0 && ours.contains n then
            let c ← mkConstWithFreshMVarLevels n
            let (xs, _, _) ← forallMetaBoundedTelescope (← inferType c) e.getAppNumArgs
            pure (mkAppN c xs)
          else pure e
        | _ => pure e : MetaM Expr)
      if ← (try isDefEq (← inferType e) (← g.getType) catch _ => pure false) then (try setTo g e catch _ => pure false) else pure false
    if ok then
      let new := (← getMVars (← instantiateMVars (mkMVar g))).toList.filter fun m => !rest.contains m
      unless new.isEmpty do (← read).news.modify (·.insert g new.toArray)
      match ← withReader (fun c => { c with deadline := part, met := met }) (csp (rest ++ new) d) with
      | .ok _ => return .ok ()
      | .error b =>
        -- the values made only for this choice are this choice's
        let b := b.map fun b => if new.any b.contains then b.insert g else b
        if let some q := b then
          unless q.contains g || new.any q.contains do s.restore; return .error b
        -- out of the grammar's share of the time: not to blame on earlier values
        let b := if b.isNone && gr && !(← IO.monoMsNow) > whole then some {} else b
        blame := blame.or b
    s.restore
  if pair || (d > 0 && isLib (← getEnv) hd) then
    let s ← Term.saveState
    if let some subs ← withHB 20000 (g.withContext do g.constructor) then
      say d (do return m!"L parts of {(← g.getDecl).userName}: {subs.length}")
      (← read).news.modify (·.insert g subs.toArray)
      match ← withReader (fun c => { c with met := met }) (csp (rest ++ subs) (if pair then d else d-1)) with
      | .ok _ => return .ok ()
      | .error b => blame := blame.or b
    s.restore
  if cands.isEmpty then fail (mkApp (mkConst `no_value) t)
  return .error (blame.map (·.erase g))

/-- The first strategy: the grammars, then the other values from left to right, each from a short list; every assumption is proved, with little
    effort, as soon as the values it speaks of are there. -/
partial def leftToRight (gs : List MVarId) (d : Nat) : M Bool := do
  if ← timeUp then return false
  let mut open' : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then continue
    let t ← instantiateMVars (← g.getType)
    if !t.hasExprMVar then
      if (← isClass? t).isSome then
        if let some e ← withHB 20000 (synthInstance? t >>= fun | some e => pure e | none => throwError "none") then
          g.assign e; continue
        if ← runTac g (← `(tactic| (classical infer_instance))) 5000 then continue
        if ← runTac g (← `(tactic| exact Fintype.ofFinite _)) 5000 then continue
      if ← isProp t then
        let ok ← proveClosed g d
        say d (do return m!"L closed {if ok then "yes" else "NO"} {t}")
        unless ok do return false
        continue
    open' := open'.push g
  -- variables that turned up inside others
  let mut all := open'
  for g in open' do for m in ← openIn (← g.getType) do unless all.contains m || (← m.isAssigned) do all := all.push m
  let some _ := all[0]? | return true
  let mut pick : Option MVarId := none
  for g in all do
    let h := headOf (← whnfR (← instantiateMVars (← g.getType)))
    if h == `PricedGrammars.Skeleton || h == `PricedGrammars.CountableSkeleton then pick := some g; break
  if pick.isNone then
    for g in all do
      let t ← instantiateMVars (← g.getType)
      if !t.hasExprMVar && !(← isProp t) then
        -- a type that a grammar still to choose will fix is not chosen by itself
        pick := some g; break
  let some g := pick | return false
  let rest := all.toList.filter (· != g)
  let t ← instantiateMVars (← g.getType)
  let hd := headOf (← whnfR t)
  let pair := [``Subtype, ``Sigma, ``PSigma, ``Prod].contains hd
  let cands ← if pair then pure #[] else g.withContext do
    let mut st : Array Expr := #[]
    unless t.isSort || (← isObj g) do
      for n in (← read).storeDefs do
        let some ci := (← getEnv).find? n | continue
        if ← withReducible (try isDefEq ci.type t catch _ => pure false) then st := st.push (mkConst n)
    let num := [``Real, ``Nat, ``NNReal, ``ENNReal, ``Int].contains (headOf (← whnfR t))
    let ob ← objects t true
    let ob := if (← read).storeOnly && isLib (← getEnv) (headOf (← whnfR t)) then
        let own := ob.filter fun e => (`HY.Store).isPrefixOf e.getAppFn.constName || e.getAppFn.constName == `PricedGrammars.CriticalPair.branchOrHalt
        if own.isEmpty then ob.extract 0 2 else own
      else ob
    let de ← defaults t
    let mo ← moreNumbers t
    return if num then de ++ ob ++ st ++ mo else ob ++ st ++ de
  let gr := (let h := headOf (← whnfR t); h == `PricedGrammars.Skeleton || h == `PricedGrammars.CountableSkeleton)
  let ours : Std.HashSet Name := (← read).defs.fold (fun s _ v => v.foldl (fun s x => s.insert x.1) s) {}
  let whole := (← read).deadline
  let nm := (← g.getDecl).userName
  let cands := if gr then cands.extract 0 6 else byName nm cands
  say d (do return m!"L pick {(← g.getDecl).userName} : {t} from {cands.toList}")
  let mut first := true
  for e in cands do
    say d (do return m!"L try {(← g.getDecl).userName} := {e}")
    if ← timeUp then return false
    let now ← IO.monoMsNow
    let part := if gr && cands.size > 1 then min whole (now + max 1500 (if first then (whole - now) * 6 / 10 else (whole - now) / 3)) else whole
    first := false
    let s ← Term.saveState
    let ok ← g.withContext do
      let e ← (match e.getAppFn with
        | .const n _ => do
          if e.getAppNumArgs > 0 && ours.contains n then
            let c ← mkConstWithFreshMVarLevels n
            let (xs, _, _) ← forallMetaBoundedTelescope (← inferType c) e.getAppNumArgs
            pure (mkAppN c xs)
          else pure e
        | _ => pure e : MetaM Expr)
      if ← (try isDefEq (← inferType e) (← g.getType) catch _ => pure false) then (try setTo g e catch _ => pure false) else pure false
    if ok then
      let new := (← getMVars (← instantiateMVars (mkMVar g))).toList.filter fun m => !rest.contains m
      if ← withReader (fun c => { c with deadline := part }) (leftToRight (rest ++ new) d) then return true
    s.restore
  -- its fields one by one
  if pair || (d > 0 && isLib (← getEnv) hd) then
    let s ← Term.saveState
    if let some subs ← withHB 20000 (g.withContext do g.constructor) then
      say d (do return m!"L parts of {(← g.getDecl).userName}: {subs.length}")
      if ← leftToRight (rest ++ subs) (if pair then d else d-1) then return true
    s.restore
  return false

/-- The proof of `sat e path`: a metavariable for each value and assumption, `k` to solve them all together in the innermost
    context, then the values the statement supplies are abstracted on the way back. -/
partial def skeleton (env : Environment) (e : Expr) (path : List Step) (gs : Array MVarId)
    (k : Array MVarId → M Bool) : M (Option Expr) := do
  match path with
  | [] => if ← k gs then return some (mkConst ``True.intro) else return none
  | s :: rest =>
    let e ← openE env e
    match s, e with
    | .all, .forallE n t b _ =>
      let m ← mkFreshExprMVar t (userName := n)
      let body ← withLocalDeclD n t fun x => do mkLambdaFVars #[x] (← sat env (b.instantiate1 x) rest)
      let u ← getLevel t
      let some pf ← skeleton env (b.instantiate1 m) rest (gs.push m.mvarId!) k | return none
      return mkApp4 (mkConst ``Exists.intro [u]) t body m pf
    | .ex, _ =>
      let f := e.getArg! 1
      let n := match f with | .lam n .. => n | _ => `x
      withLocalDeclD n (e.getArg! 0) fun x => do
        let b := f.beta #[x]
        withLocalDeclD `h b fun h => do
          let some pf ← skeleton env b rest gs k | return none
          mkLambdaFVars #[x, h] (← instantiateMVars pf)
    | .andL, _ | .iffL, _ | .orL, _ => skeleton env (e.getArg! 0) rest gs k
    | .andR, _ | .iffR, _ | .orR, _ => skeleton env (e.getArg! 1) rest gs k
    | _, _ => throwError "skeleton: path does not fit"

structure Found where
  proof : Expr
  type : Expr
  values : Array (Name × String)
  types : Array Expr := #[]                         -- the types chosen

/-- the predicates a chain asks for -/
def asked (t : Expr) (path : List Step) : MetaM (Std.HashSet Name) := do
  let env ← getEnv
  let t ← sat env t path
  return t.getUsedConstants.foldl (fun s n => s.insert n) {}

def inhabit (ty : Expr) (path : List Step) (depth : Nat := 3) : M (Option Found) := do
  let env ← getEnv
  let vals ← IO.mkRef #[]
  let types ← IO.mkRef #[]
  let some pf ← skeleton env ty path #[] fun goals => do
      -- the values somebody wrote down for this statement, by the name of the variable, in the order of the statement
      let giv := (← read).given
      let plain := (← read).plain
      let mut extra : List MVarId := []
      let mut k := 0
      for g in goals do
        k := k + 1
        let nm := (← g.getDecl).userName
        -- a value is given by the name of its variable, or by its place `#k` among the variables and assumptions
        let some (_, src) := giv.find? (fun x => x.1 == Name.mkSimple s!"#{k}" || (!nm.hasMacroScopes && x.1 == nm)) | continue
        let ty ← instantiateMVars (← g.getType)
        let bad (m : String) : M Unit := do (← read).best.set (1000, s!"#{k} {nm.eraseMacroScopes} : {((clean1 (toString (← ppExpr ty))).take 500).toString}", "BAD VALUE " ++ ((clean1 m).take 900).toString)
        match Parser.runParserCategory (← getEnv) `term src with
        | .error m => if plain then continue else bad m; return false
        | .ok stx =>
        let s ← Term.saveState
        let r ← (try
            tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000000 }) <| withCurrHeartbeats <|
              g.withContext <| Term.withoutErrToSorry do
                let e ← withOpenDecls (elabTermEnsuringType stx ty)
                synthesizeSyntheticMVarsNoPostponing
                let e ← instantiateMVars e
                if e.hasSorry then throwError "sorry"
                if ← isProp ty then
                  unless ← g.isAssigned do g.assign e
                else unless ← isDefEq (mkMVar g) e do throwError "no: {← instantiateMVars (mkMVar g)} against {e}"
                return Except.ok e)
              (fun e => do return Except.error (← e.toMessageData.toString))
          catch e => do return Except.error (← e.toMessageData.toString) : TermElabM (Except String Expr))
        match r with
        | .ok e => extra := extra ++ (← getMVars e).toList
        | .error m =>
          let ms := (← Core.getMessageLog).toList.filter (·.severity == .error)
          let ms ← ms.mapM fun m => m.data.toString
          s.restore
          if plain then continue        -- a value read off an earlier instance; the search goes on without it
          bad (m ++ " || " ++ " | ".intercalate ms); return false
      let gl := goals.toList ++ extra.filter (!goals.contains ·)
      withReader (fun c => { c with roots := goals }) do
      let now ← IO.monoMsNow
      let whole := (← read).deadline
      let s ← Term.saveState
      -- with values given, the search with return to an earlier choice; without, the plain one. Three strategies, each with a part of the time: left to right with little effort, with more, then the search by facts
      let mut ok ← withReader (fun c => { c with cap := 400, perProp := 1500, storeOnly := true, level := 1, deadline := now + (whole - now) * (if plain then 40 else 45) / 100 }) (do
        if plain then leftToRight gl 1 else return (← csp gl 1) matches .ok _)
      unless ok do
        s.restore
        (← read).cache.set {}
        ok ← withReader (fun c => { c with cap := 4000, perProp := 5000, level := 2, storeOnly := !plain, deadline := now + (whole - now) * (if plain then 70 else 85) / 100 }) (do
          if plain then leftToRight gl 2 else return (← csp gl 2) matches .ok _)
      unless ok do
        s.restore
        (← read).cache.set {}
        ok ← withReader (fun c => { c with cap := 20000, level := 3 }) (solve gl depth)
      unless ok do return false
      for g in goals do
        let v ← instantiateMVars (mkMVar g)
        if ← isProof v then continue
        if ← (try isType v catch _ => pure false) then unless ← isProp v do types.modify (·.push v)
        let nm := (← g.getDecl).userName
        let s ← g.withContext (ppExpr v)
        vals.modify (·.push (nm, (((s.pretty 100000).replace "\n" " ").take 160).toString))
      return true
    | return none
  let pf ← instantiateMVars pf
  -- universe levels nobody fixed
  let pf ← do
    let ls := (collectLevelMVars {} pf).result
    for l in ls do unless ← isLevelMVarAssigned l do assignLevelMVar l .zero
    instantiateMVars pf
  if pf.hasExprMVar then
    say 0 (do return m!"left open: {← (← getMVars pf).toList.mapM fun m => m.getType}")
    return none
  let T ← inferType pf
  return some ⟨pf, T, ← vals.get, ← types.get⟩

end HY

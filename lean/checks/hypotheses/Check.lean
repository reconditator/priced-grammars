import Book
import Light
import Sat
import Store4
import Store7
import Store12
import Hand
import Planted
/- Check.lean -- the check itself, started by check.py, which says in plain words what it does and what it cannot see.
   For every branch of every statement of LIST: (1) CLASH, can the library's theorems refute one of its assumptions from the others;
   (2) INSTANCE, a proof the kernel checks that all of them hold together for some values.
   LIST=<statements, one per line> FACTS=<tsv> OUT=<tsv> HINTS=<tsv> [VALUES=<tsv>] [FINDINGS=<tsv>] [LATER=<file: the store modules added since, for branches with values only>] CLASH=<secs per branch> SECS=<secs per branch, 0: no instances> THREADS=
   [KEEP=<tsv: statement, path of branches to do>]   Rows (tab):
     S statement module branches | C … path assumption theorems (a clash) | N … (a clash once a rule and one of its productions are there)
     T … path (the clash search ran out of time) | I … path ms how values (an instance) | U … path ms reason | F … path theorem (a finding: the theorem refutes the assumptions) | E statement error | H statement (hung) -/
open Lean Meta Elab Term Tactic HY
open scoped ENNReal NNReal Topology Matrix

/-- the opposite of a proposition, in the form a theorem would conclude -/
def opposites (t : Expr) : MetaM (Array (Expr × (Expr → Expr → MetaM Expr))) := do
  let t := (← instantiateMVars t).consumeMData
  let mut o : Array (Expr × (Expr → Expr → MetaM Expr)) := #[]
  if t.isAppOfArity ``Not 1 then return #[(t.getArg! 0, fun h p => return mkApp h p)]
  o := o.push (mkNot t, fun h p => return mkApp p h)
  if t.isAppOfArity ``LT.lt 4 then
    o := o.push (← mkAppM ``LE.le #[t.getArg! 3, t.getArg! 2], fun h p => do mkAppM ``not_lt_of_ge #[p, h])
    o := o.push (← mkAppM ``Eq #[t.getArg! 2, t.getArg! 3], fun h p => do mkAppM ``ne_of_lt #[h, p] >>= fun e => pure e)
  if t.isAppOfArity ``LE.le 4 then
    o := o.push (← mkAppM ``LT.lt #[t.getArg! 3, t.getArg! 2], fun h p => do mkAppM ``not_lt_of_ge #[h, p])
  if t.isAppOfArity ``Eq 3 then
    o := o.push (← mkAppM ``Ne #[t.getArg! 1, t.getArg! 2], fun h p => return mkApp p h)
    o := o.push (← mkAppM ``Ne #[t.getArg! 2, t.getArg! 1], fun h p => do return mkApp p (← mkEqSymm h))
    let lt ← (try some <$> mkAppM ``LT.lt #[t.getArg! 1, t.getArg! 2] catch _ => pure none)
    if let some lt := lt then
      o := o.push (lt, fun h p => do mkAppM ``ne_of_lt #[p, h])
      o := o.push (← mkAppM ``LT.lt #[t.getArg! 2, t.getArg! 1], fun h p => do mkAppM ``ne_of_gt #[p, h])
  if t.isAppOfArity ``IsEmpty 1 then
    o := o.push (← mkAppM ``Nonempty #[t.getArg! 0], fun h p => return mkApp (mkApp (mkApp (mkConst ``not_isEmpty_of_nonempty [← getLevel (t.getArg! 0)]) (t.getArg! 0)) p) h)
  if t.isAppOfArity ``Ne 3 then
    o := o.push (← mkAppM ``Eq #[t.getArg! 1, t.getArg! 2], fun h p => return mkApp h p)
  return o

/-- walk the chain; `k` gets the assumptions -/
partial def walk {α : Type} [Inhabited α] (env : Environment) (e : Expr) (path : List Step) (hs : Array Expr) (k : Array Expr → MetaM α) : MetaM α := do
  match path with
  | [] => k hs
  | s :: rest =>
    let e ← openE env e
    match s, e with
    | .all, .forallE n t b bi => do
      let p ← isProp t
      withLocalDecl n bi t fun x => walk env (b.instantiate1 x) rest (if p then hs.push x else hs) k
    | .ex, _ =>
      let f := e.getArg! 1
      let n := match f with | .lam n .. => n | _ => `x
      withLocalDeclD n (e.getArg! 0) fun x => do
        let b := f.beta #[x]
        withLocalDeclD `h b fun _ => walk env b rest hs k
    | .andL, _ | .iffL, _ | .orL, _ => walk env (e.getArg! 0) rest hs k
    | .andR, _ | .iffR, _ | .orR, _ => walk env (e.getArg! 1) rest hs k
    | _, _ => throwError "path"

partial def parts (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then parts (e.getArg! 0) ++ parts (e.getArg! 1) else #[e]

/-- what the assumptions "for every rule (and production)" say at the rule `R` and its production `p`, as further assumptions -/
def readAt (R p : Expr) (hs : Array Expr) : MetaM (Array Expr) := do
  let mut new : Array Expr := #[]
  for h in hs do
    let t := (← instantiateMVars (← inferType h)).consumeMData
    if let .forallE _ d b _ := t then
      if ← withNewMCtxDepth (isDefEq d (← inferType R)) then
        let mut b := (b.instantiate1 R).consumeMData
        if let .forallE _ d' b' _ := b then
          if ← withNewMCtxDepth (isDefEq d' (← inferType p)) then b := b'.instantiate1 p
        for q in parts b do if ← isProp q then new := new.push q
  return new

/-- a rule `R₀` and a production `p₀` of it, for the first grammar of the context, with what the assumptions "for every rule" say there -/
def withRule {α : Type} (hs : Array Expr) (k : Array Expr → Array Expr → MetaM α) : MetaM α := do
  for x in ← getLCtx do
    if x.isImplementationDetail then continue
    let t ← instantiateMVars x.type
    for (S, P, n) in [(`PricedGrammars.Skeleton, `PricedGrammars.Skeleton.Production, 2), (`PricedGrammars.CountableSkeleton, `PricedGrammars.CountableSkeleton.Production, 1)] do
      if t.isAppOf S && t.getAppNumArgs == n then
        return ← withLocalDeclD `R₀ (t.getArg! 0) fun R => do
          withLocalDeclD `p₀ (← mkAppM P #[x.toExpr, R]) fun p => do
            let new ← readAt R p hs
            let rec go (i : Nat) (acc : Array Expr) : MetaM α :=
              if h : i < new.size then withLocalDeclD (Name.mkSimple s!"at{i}") new[i] fun x => go (i+1) (acc.push x) else k (hs ++ acc) (#[R, p] ++ acc)
            go 0 #[]
  k hs #[]

/-- an assumption "there is x with A and B" gives x, A and B as assumptions of their own -/
partial def openAssumptions {α : Type} (hs : List Expr) (acc : Array Expr) (k : Array Expr → MetaM α) : MetaM α := do
  match hs with
  | [] => k acc
  | h :: rest =>
    let t := (← instantiateMVars (← inferType h)).consumeMData
    let nm ← h.fvarId!.getUserName
    if t.isAppOfArity ``Exists 2 then
      let f := t.getArg! 1
      withLocalDeclD (match f with | .lam n .. => n | _ => `x) (t.getArg! 0) fun x =>
        withLocalDeclD nm (f.beta #[x]).headBeta fun y => openAssumptions (y :: rest) (acc.push h) k
    else if t.isAppOfArity ``And 2 then
      withLocalDeclD nm (t.getArg! 0) fun a => withLocalDeclD nm (t.getArg! 1) fun b =>
        openAssumptions (a :: b :: rest) (acc.push h) k
    else openAssumptions rest (acc.push h) k

/-- (1) for one branch: "" nothing found, "T" out of time, else the row -/
def clash (facts : Std.HashMap Name (DiscrTree Fact)) (secs : Nat) (n : Name) (ci : ConstantInfo) (p : List Step) (rule : Bool) : MetaM String := do
  let env ← getEnv
  let with' (hs : Array Expr) (k : Array Expr → Array Expr → MetaM String) : MetaM String := if rule then withRule hs k else k hs #[]
  walk env ci.type p #[] fun hs => openAssumptions hs.toList #[] fun hs => with' hs fun hs extra => do
    let dl := (← IO.monoMsNow) + secs*1000
    for x in hs do
      let t ← inferType x
      for (goal, close) in ← (try opposites t catch _ => pure #[]) do
        if (← IO.monoMsNow) > dl then return "T"
        let s ← Meta.saveState
        let g ← mkFreshExprMVar goal
        let ok ← (try tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := 40000000 }) <| withCurrHeartbeats <|
            (light g.mvarId! [] 2).run { facts, deadline := dl }) (fun _ => pure false) catch _ => pure false)
        if ok then
          let pf ← instantiateMVars g
          let r ← (try
            let e ← instantiateMVars (← close x pf)
            if e.hasExprMVar then pure none else
            let needs := extra.any fun y => e.containsFVar y.fvarId!
            let e ← instantiateMVars (← mkLambdaFVars (← getLCtx).getFVars e)
            check e
            for l in (collectLevelMVars {} e).result do unless ← isLevelMVarAssigned l do assignLevelMVar l .zero
            let e ← instantiateMVars e
            let d : Declaration := .thmDecl { name := n ++ `clash, levelParams := ci.levelParams, type := ← instantiateMVars (← inferType e), value := e }
            match env.addDeclCore 0 1000 d none with | .ok _ => pure (some needs) | .error _ => pure none
            catch _ => pure none)
          if let some needs := r then
            let used := (pf.getUsedConstants.filter fun c => isLib env c && (env.find? c).any (·.isTheorem)).toList.map toString
            let what := (toString (← ppExpr t)).replace "\n" " "
            return s!"{if needs then "N" else "C"}\t{(← x.fvarId!.getUserName)} : {what.take 200}\t{" ".intercalate used}"
        s.restore
    return ""

def clean (s : String) : String := ((s.replace "\n" " ").replace "\t" " ")

/-- kernel check, and no `sorry` -/
def kernelOk (nm : Name) (f : Found) : MetaM (Option String) := do
  let env ← getEnv
  let d : Declaration := .thmDecl { name := nm, levelParams := [], type := ← instantiateMVars f.type, value := f.proof }
  match env.addDeclCore 0 1000 d none with
  | .error _ => return some "kernel"
  | .ok _ =>
    let bad := f.proof.getUsedConstants.filter fun a => (env.find? a).any (·.isAxiom) && a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    return if bad.isEmpty then none else some s!"axioms {bad}"


/-- the instances written by hand: the proposition ↦ the theorem of the module `Hand` that proves it, without `sorry` -/
def hands : MetaM (Std.HashMap Expr Name) := do
  let env ← getEnv
  let mut m : Std.HashMap Expr Name := {}
  for (n, ci) in env.constants.map₁.toList do
    if ci.isTheorem && (`HY.Hand).isPrefixOf n && !n.isInternalDetail && ci.type.isAppOf ``Exists then
      let ax ← collectAxioms n
      if ax.all fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound then m := m.insert ci.type n
  return m

/-- (2) for one branch: the row, and whether the instance has no empty type -/
def instanceRow (c c0 : Ctx) (secs : Nat) (hints : Std.HashMap String (Array Name)) (hand : Std.HashMap Expr Name)
    (n : Name) (ci : ConstantInfo) (ty ty0 : Expr) (p : List Step) : TermElabM (String × Bool) := do
  let env ← getEnv
  let t0 ← IO.monoMsNow
  if let some a := hand[← sat env ty0 p]? then return (s!"I\t{n}\t{pathStr p}\t0\tby hand: {a}\t\n", false)
  let heads ← asked ci.type p
  -- a branch no value is given for is searched with the first stores alone: the objects of the later ones serve the values that name them
  -- a path written `~path` gives values for that search too
  let all := c.vals.getD s!"{n}" #[]
  let old := all.filterMap fun (q, a, b) => if q == "~" ++ pathStr p then some (pathStr p, a, b) else none
  let own := all.any fun (q, _, _) => q == pathStr p
  let c := if !own && (!old.isEmpty || all.all fun (q, _, _) => q != "") then { c0 with plain := true, vals := c.vals.insert s!"{n}" old } else c
  c.fails.set {}; c.used.set #[]; c.best.set (0, "", "")
  let hint := hints.getD s!"{n}" #[]
  let given := (c.vals.getD s!"{n}" #[]).filterMap fun (q, a, b) => if q == "" || q == pathStr p then some (q, a, b) else none
  let given := (given.filter (·.1 != "") ++ given.filter (·.1 == "")).map fun (_, a, b) => (Name.mkSimple a, b)
  let storeDefs := c.storeDefs
  let sc (n : Name) : Nat := (c.cover.getD n {}).fold (fun k p => if heads.contains p then k+1 else k) 0
  let storeDefs := storeDefs.qsort fun a b => sc a > sc b || (sc a == sc b && a.toString < b.toString)
  let c := { c with deadline := t0 + secs*1000, heads, hint, given, storeDefs }
  let s ← Term.saveState
  let r ← tryCatchRuntimeEx (some <$> (inhabit ty p).run c) (fun _ => return none)
  let t1 ← IO.monoMsNow
  let late := if t1 - t0 ≥ secs*1000 then "out of time; " else ""
  match r with
  | some (some f) =>
    let k ← try kernelOk (n ++ `inhabited) f catch _ => pure (some "check")
    -- no type of the instance is empty: then neither a clash nor "only without a rule" is left to look for
    let full ← f.types.allM fun t => do return (← (try synthInstance? (← mkAppM ``Nonempty #[t]) catch _ => pure none)).isSome
    let v := "; ".intercalate (f.values.toList.map fun (a, b) => s!"{a} := {clean b}")
    match k with
    | none => return (s!"I\t{n}\t{pathStr p}\t{t1-t0}\tfound\t{v}\n", full)
    | some e => return (s!"U\t{n}\t{pathStr p}\t{t1-t0}\tthe kernel did not take the instance found ({e})\t{v}\n", false)
  | _ =>
    let fs := (← c.fails.get).toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1.length < b.1.length))
    let fs := (fs.extract 0 3).toList.map fun (a, _) => ((clean a).take 220).toString
    let b ← c.best.get
    let far := if b.1 == 0 then "" else s!"{b.1 - 1} assumptions met, then not proved: {((clean b.2.1).take 700).toString}\tat {((clean b.2.2).take 1200).toString}"
    if far != "" then return (s!"U\t{n}\t{pathStr p}\t{t1-t0}\t{late}{far}\n", false)
    return (s!"U\t{n}\t{pathStr p}\t{t1-t0}\t{late}{if fs.isEmpty then "no values found" else "not proved at the values tried: " ++ " ¦ ".intercalate fs}\n", false)

/-- a finding: the theorem `thm`, applied to assumptions of the branch, gives `False`; checked by the kernel. The row, or why not -/
def findingRow (n : Name) (ci : ConstantInfo) (p : List Step) (thm : Name) : MetaM String := do
  let env ← getEnv
  let some ti := env.find? thm | return s!"U\t{n}\t{pathStr p}\t0\tthe finding names no theorem {thm}\n"
  let ax ← collectAxioms thm
  if ax.any fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound then return s!"U\t{n}\t{pathStr p}\t0\tthe finding's theorem {thm} uses axioms {ax}\n"
  walk env ci.type p #[] fun hs => openAssumptions hs.toList #[] fun _ => do
    let us ← ti.levelParams.mapM fun _ => mkFreshLevelMVar
    let e : Expr := Lean.mkConst thm us
    let (ms, _, concl) ← forallMetaTelescopeReducing (← inferType e)
    unless concl.consumeMData.isConstOf ``False do return s!"U\t{n}\t{pathStr p}\t0\tthe finding's theorem {thm} does not conclude False\n"
    let xs := (← getLCtx).getFVars
    -- the theorem's assumptions, each by one of the branch's, with return to an earlier choice where a later one fails
    let rec go (l : List Expr) : MetaM Bool := do
      match l with
      | [] => pure true
      | m :: rest =>
        if ← m.mvarId!.isAssigned then return ← go rest
        unless ← isProp (← instantiateMVars (← inferType m)) do return ← go rest
        for x in xs do
          let s ← Meta.saveState
          if ← (try isDefEq (← inferType m) (← inferType x) <&&> isDefEq m x catch _ => pure false) then
            if ← go rest then return true
          s.restore
        return false
    unless ← go ms.toList do return s!"U\t{n}\t{pathStr p}\t0\tthe finding's theorem {thm} does not apply to the assumptions\n"
    let ms' ← ms.mapM instantiateMVars
    for m in ms' do
      if m.isMVar then
        if (← isClass? (← inferType m)).isSome then m.mvarId!.assign (← synthInstance (← inferType m))
        else return s!"U\t{n}\t{pathStr p}\t0\tthe finding's theorem {thm} leaves an argument open\n"
    let e ← instantiateMVars (mkAppN e ms)
    let e ← instantiateMVars (← mkLambdaFVars xs e)
    check e
    for l in (collectLevelMVars {} e).result do unless ← isLevelMVarAssigned l do assignLevelMVar l .zero
    let e ← instantiateMVars e
    let d : Declaration := .thmDecl { name := n ++ `finding, levelParams := ci.levelParams, type := ← instantiateMVars (← inferType e), value := e }
    match env.addDeclCore 0 1000 d none with
    | .ok _ => return s!"F\t{n}\t{pathStr p}\t{thm}\n"
    | .error _ => return s!"U\t{n}\t{pathStr p}\t0\tthe kernel did not take the finding by {thm}\n"

def job (c c0 : Ctx) (finds : Std.HashMap String Name) (csecs secs : Nat) (hints : Std.HashMap String (Array Name)) (hand : Std.HashMap Expr Name) (keep : Option (Std.HashSet String))
    (n : Name) (ci : ConstantInfo) (h : IO.FS.Stream) : TermElabM Unit := do
  let env ← getEnv
  let ty := ci.type.instantiateLevelParams ci.levelParams (← ci.levelParams.mapM fun _ => mkFreshLevelMVar)
  let ty0 := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
  let cs ← chains env ci.type
  -- every row is written as it comes: a computation that never returns loses its own branch and the ones after it, no more
  h.putStr s!"S\t{n}\t{modOf env n}\t{cs.size}\n"
  h.flush
  for p in cs do
    let mut o := ""
    if let some k := keep then unless k.contains s!"{n}\t{pathStr p}" do continue
    if let some t := finds[s!"{n}\t{pathStr p}"]? then
      let s ← Term.saveState
      let r ← try findingRow n ci p t catch e => pure s!"U\t{n}\t{pathStr p}\t0\tthe finding by {t}: {clean (← e.toMessageData.toString)}\n"
      s.restore
      h.putStr r
      h.flush
      continue
    -- an instance first: where there is one with a rule in it, no clash is left to look for
    let mut row := ""
    if secs > 0 then
      let s ← Term.saveState
      let (r, full) ← instanceRow c c0 secs hints hand n ci ty ty0 p
      s.restore
      row := r
      if full then
        h.putStr r
        h.flush
        continue
    if csecs > 0 then
      let s ← Term.saveState
      let look (rule : Bool) : TermElabM String := do try clash c.facts csecs n ci p rule catch e => do pure s!"T\t{clean (← e.toMessageData.toString)}"
      -- first by themselves; then with a rule and one of its productions at hand
      let mut r ← look false
      if r == "" || r.startsWith "T" then
        let r' ← look true
        if r' != "" && !(r'.startsWith "T" && r != "") then r := r'
      s.restore
      if r != "" then o := o ++ s!"{r.take 1}\t{n}\t{pathStr p}\t{r.drop 2}\n"
      if (r.startsWith "C" || r.startsWith "N") && row.startsWith "U" then
        h.putStr o
        h.flush
        continue
    h.putStr (o ++ row)
    h.flush

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
run_meta do
  let env ← getEnv
  let get (s d : String) : IO String := do return (← IO.getEnv s).getD d
  let secs := (← get "SECS" "12").toNat!
  let csecs := (← get "CLASH" "20").toNat!
  let two (f : String) : IO (Array (List String)) := do return (← IO.FS.lines f).map (·.splitOn "\t")
  let mut hints : Std.HashMap String (Array Name) := {}
  if let some f ← IO.getEnv "HINTS" then
    for l in ← two f do if let [a, b] := l then hints := hints.insert a (((b.splitOn " ").filter (· != "")).map String.toName).toArray
  let mut vals : Std.HashMap String (Array (String × String × String)) := {}
  if let some f ← IO.getEnv "VALUES" then
    for l in ← two f do if let [a, q, v, t] := l then vals := vals.insert a ((vals.getD a #[]).push (q, v, t))
  let keep : Option (Std.HashSet String) ← match ← IO.getEnv "KEEP" with
    | some f => do pure (some ((← IO.FS.lines f).foldl (fun s l => s.insert l.trimAsciiEnd.toString) {}))
    | none => pure none
  let mut finds : Std.HashMap String Name := {}
  if let some f ← IO.getEnv "FINDINGS" then
    for l in ← two f do if let a :: q :: t :: _ := l then finds := finds.insert s!"{a}\t{q}" t.toName
  let st := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk (← get "OUT" "check.tsv") .write)
  let mut mine : Array (Name × ConstantInfo) := #[]
  for l in ← IO.FS.lines (← get "LIST" "") do
    let n := l.trimAscii.toString.toName
    match env.find? n with
    | some ci => mine := mine.push (n, ci)
    | none => st.putStr s!"E\t{n}\tno such theorem in what is compiled\n"
  let facts ← get "FACTS" ""
  let mut hs : Std.HashSet Name := {}
  for l in ← IO.FS.lines facts do if l.startsWith "F" then hs := hs.insert ((l.splitOn "\t")[4]!.toName)
  let c ← loadCtx facts hs
  let later : Std.HashSet String ← match ← IO.getEnv "LATER" with
    | some f => do pure ((((← IO.FS.readFile f).replace "\n" " ").splitOn " ").foldl (fun s m => if m == "" then s else s.insert m) {})
    | none => pure {}
  let c0 ← if later.isEmpty then pure c else loadCtx facts hs later
  -- the store's objects that stand by themselves, functions included
  let mut sd : Array Name := #[]
  let mut sd0 : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    unless env.header.moduleNames[i]!.toString.startsWith "Store" do continue
    for n in env.header.moduleData[i]!.constNames do
      let some (.defnInfo di) := env.find? n | continue
      if !(`HY.Store).isPrefixOf n || n.isInternalDetail then continue
      if ← isInstance n then continue
      if (← isProp di.type) || (match di.type with | .forallE _ d _ _ => d.isSort | _ => false) then continue
      sd := sd.push n
      unless later.contains env.header.moduleNames[i]!.toString do sd0 := sd0.push n
  let c := { c with storeDefs := sd, vals }
  let c0 := { c0 with storeDefs := sd0, vals }
  let hand ← hands
  IO.println s!"instances by hand {hand.size}"
  let next ← IO.mkRef 0
  let hung ← IO.mkRef 0
  let cctx ← readThe Core.Context
  let cst ← getThe Core.State
  let mut tasks := #[]
  for _ in [0:(← get "THREADS" "4").toNat!] do
    let act : CoreM Unit := (do
      repeat
        let j ← next.modifyGet fun j => (j, j+1)
        -- a computation given up goes on inside this process: after two of them the process ends and check.py starts a new one with the rest
        if (← hung.get) ≥ 2 then break
        if h : j < mine.size then
          let (n, ci) := mine[j]
          -- every statement in a task of its own, with fresh caches: a computation nothing interrupts loses one statement only, and says so
          let c := { c with cache := ← IO.mkRef {}, fails := ← IO.mkRef {}, used := ← IO.mkRef #[], best := ← IO.mkRef (0, "", ""), plainNo := ← IO.mkRef false, news := ← IO.mkRef {} }
          let c0 := { c0 with cache := ← IO.mkRef {}, fails := ← IO.mkRef {}, used := ← IO.mkRef #[], best := ← IO.mkRef (0, "", ""), plainNo := ← IO.mkRef false, news := ← IO.mkRef {} }
          let one : CoreM Unit := do
            try Meta.MetaM.run' (TermElabM.run' (job c c0 finds csecs secs hints hand keep n ci st)) catch e =>
              st.putStr s!"E\t{n}\t{clean (← e.toMessageData.toString)}\n"
          let t ← (IO.asTask (prio := .dedicated) (do let _ ← one.toIO cctx cst; pure ()) : IO _)
          let k ← Meta.MetaM.run' (do return (← chains (← getEnv) ci.type).size)
          let limit := (← IO.monoMsNow) + k * (secs * 1500 + csecs * 2000 + 60000) + 15000
          let mut fin := false
          while !fin do
            IO.sleep 20
            if ← IO.hasFinished t then fin := true
            else if (← IO.monoMsNow) > limit then
              IO.cancel t; fin := true
              hung.modify (· + 1)
              st.putStr s!"H\t{n}\n"; st.flush
        else break)
    tasks := tasks.push (← (IO.asTask (prio := .dedicated) (do let _ ← act.toIO cctx cst; pure ()) : IO _))
  for t in tasks do
    match t.get with | .ok _ => pure () | .error e => IO.println s!"task: {e}"
  st.putStr s!"Z\t{mine.size}\n"
  st.flush
  if (← hung.get) > 0 then IO.Process.exit 0

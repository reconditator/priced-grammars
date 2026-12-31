/- Unread hypotheses (a check, no part of the library). Run by check.py.

   Lists every hypothesis of a theorem that neither the rest of its statement nor its proof reads,
   the lemmas of the package beneath the proof followed. Lean's own linters look at the arguments in
   front of the colon and at variable names. They pass a hypothesis that the proof takes and throws
   away, `(fun _ => t) h`; one that is handed to a lemma that ignores it; one inside the conclusion,
   `⟨fun x _ => …, …⟩`; and every name that starts with an underscore. Here the elaborated proof is
   read against the elaborated statement.

   One line per finding, fields apart by tabs:
   <kind> <theorem> <module> <hypothesis> <key> <doc> <binder> <rule> <twins>
   (<key> a hash of the theorem's type, universe names left out; <doc> its docstring on one line;
   <binder> the binder of the elaborated statement that the hypothesis is, or is a member of;
   <rule> where the list names a rule for the hypothesis, `ok …` or `no …`, what checkRule found;
   <twins> the theorems of the list that the proof names)
     top         an argument in front of the colon that is a proposition
     instance    an instance argument in front of the colon (`[Countable V]`, `[DecidableEq V]`)
     inner       a hypothesis inside the conclusion, under any `∀`, `∧`, `∨`, `∃`, `¬`
     part        one member of a hypothesis `A ∧ B` or `∃ x, A x`, the rest of it being read
     direction   `A ↔ B` where the proof of one side does not read the other: it holds outright
     given       the Book only: a lemma asks the hypothesis only under a condition,
                 `foo (fun x _ => h x)`, and the statement asks it always
     underscore  a hypothesis or an instance whose name starts with an underscore, read or not:
                 Lean's linter passes it over, so the name goes, or the hypothesis
     told        the docstring says that a hypothesis is kept though the proof does not read it, and
                 nothing above is found in the theorem: the sentence is out of date, or it speaks
                 of a shape that is left out below and a person has to say that it is true

   HOW IT READS.
   (1) The proof is freed of what it does not use: an argument handed to a function that ignores it,
       a `have` nobody reads, an argument that a lemma of the package does not read, itself or
       through the lemmas beneath it. What only fed those counts as unread.
   (2) Statement and proof are walked together, binder by binder, through `∀`, `∧`, `∨`, `∃`, `↔`,
       `¬`. Where the proof is a lemma of the package and the statement goes on, the lemma's own
       proof is read in its place, also where the proof takes a piece of it, `(lemma x).2`, or
       carries it over, `(lemma x).imp_right f`. A hypothesis that is a conjunction or an existence
       is taken apart, and a lemma that is handed the whole is asked which members it reads. Where
       the proof splits something (`obtain`, `rcases`, `by_cases`), every branch is walked, and a
       hypothesis is unread where no branch reads it.
       A `let x := a; …` in the statement, in front of a binder or inside the conclusion, is
       carried out: the statement goes on behind it.
   (3) A binder is reported when it occurs neither in the rest of the statement nor in the rest of
       the proof.

   WHAT IT LEAVES OUT, by shape alone; no theorem, file or list can add to this:
     generated    a declaration with no text in the source (equation lemmas, projections,
                  `congr_simp`): nobody wrote its hypotheses.
     Mathlib      a lemma from outside the package counts as reading what it is given.
     variables    arguments that are data (a rule, a vector): not hypotheses.
     splits       what a case split or a pattern gives the proof beyond the hypothesis itself: a
                  member not read is `part`, on the hypothesis, not on the split.
     equivalences what stands inside one side of `A ↔ B`, a member of `B ∧ C` or a hypothesis under
                  a binder there: without it the statement would say more one way and less
                  the other.
     definitions  a conclusion that is a defined property (`MonotoneOn f s`, `Set.InjOn f s`, a
                  predicate of the program): its hypotheses are the definition's, and the statement
                  cannot say the property without them.
     rewritings   a proof that first rewrites the statement (`rw …; refine …`), or proves it by
                  an equivalence of Mathlib's: in front of the colon every hypothesis is read
                  against the whole proof as always, inside the conclusion the walk ends there.
     types        a binder inside a type or a motive (`⨆ y, ⨆ _ : 0 < y, f y`, `∃ _ : A, B`, a
                  rewriting): it belongs to the wording, not to the proof.
     bundles      the members of a structure the program defines (an admissible grammar, a chart):
                  the tool asks whether the bundle is read, not which member.
   What a person judges to stay is not decided here: the theorem's docstring says why it stays, and
   unread_accepted.tsv, beside the wrapper, holds the same sentence, the key and the judge.

   Run by the wrapper; the package is that of the working directory. UNREAD_OUT is the file written,
   UNREAD_ROOTS the name prefixes read, UNREAD_PART `i/n` the i-th of n shares of the theorems;
   UNREAD_ONLY, for a look at some theorems, a file with their full names, one a line. -/
@@IMPORTS@@
open Lean Meta

namespace UnreadHypotheses

/-- what stands where a lemma was handed an argument that it does not read -/
opaque Gone : Unit := ()

/-- for each theorem of the package met so far, which of its arguments its proof does not read, the
lemmas beneath it followed; and the proofs already freed of what they throw away -/
structure Known where
  ignored : Std.HashMap Name (Array Bool) := {}
  proofs : Std.HashMap Name Expr := {}
  members : Std.HashMap Name (Array (Array Bool)) := {}

abbrev K := StateRefT Known MetaM

/-- the theorems that are followed: the package's own, and those of this file. Mathlib's lemmas
count as reading what they are given -/
def followed (c : Name) : CoreM (Option TheoremVal) := do
  let env ← getEnv
  let some (.thmInfo ti) := env.find? c | return none
  match env.getModuleIdxFor? c with
  | none => return some ti
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    return if (`PricedGrammars).isPrefixOf m || (`Book).isPrefixOf m then some ti else none

/-- a projection, a case split or a pattern match on a pair or a witness that is given explicitly is
carried out -/
partial def opened (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    match e with
    | .proj ``And i s => match s.getAppFnArgs with
      | (``And.intro, #[_, _, a, b]) => return .visit (if i == 0 then a else b)
      | _ => return .continue
    | _ =>
      match e.getAppFnArgs with
      | (``And.left, #[_, _, s]) => match s.getAppFnArgs with
        | (``And.intro, #[_, _, a, _]) => return .visit a
        | _ => return .continue
      | (``And.right, #[_, _, s]) => match s.getAppFnArgs with
        | (``And.intro, #[_, _, _, b]) => return .visit b
        | _ => return .continue
      | _ =>
        let .const c _ := e.getAppFn | return .continue
        let split := [``And.casesOn, ``And.rec, ``Exists.casesOn, ``Exists.rec]
        if split.contains c || (← isMatcher c) then
          let e' ← whnfCore e
          if e' != e then return .visit e'
        return .continue)

/-- a statement or a proof with the `let`s in front of it carried out -/
partial def unlet (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ a b _ => unlet (b.instantiate1 a)
  | e => e

/-- `lambdaTelescope`, with the `let`s between the binders carried out: a `let` takes no argument,
so the binders stand in the order in which the lemma is given its arguments -/
partial def binders {α : Type} (v : Expr) (k : Array Expr → Expr → K α) (xs : Array Expr := #[]) :
    K α := do
  match unlet v with
  | .lam n a b bi => withLocalDecl n bi a fun x => binders (b.instantiate1 x) k (xs.push x)
  | e => k xs e

/-- the members of a hypothesis `A ∧ B` or `∃ x, A x`, as local variables, and the hypothesis
put together from them -/
partial def members {α : Type} [Inhabited α] (t : Expr) (k : Expr → Array Expr → K α) : K α := do
  match (unlet t).getAppFnArgs with
  | (``And, #[a, b]) =>
    members a fun x xs => members b fun y ys =>
      k (mkApp4 (mkConst ``And.intro) a b x y) (xs ++ ys)
  | (``Exists, #[α, p]) =>
    withLocalDeclD (match p with | .lam n .. => n | _ => `x) α fun w =>
      members (p.beta #[w]) fun y ys => do
        let u ← getLevel α
        k (mkApp4 (mkConst ``Exists.intro [u]) α p w y) (ys)
  | _ => withLocalDeclD `h t fun x => k x #[x]

/-- how many members `members` finds -/
partial def countMembers (t : Expr) : Nat :=
  match (unlet t).getAppFnArgs with
  | (``And, #[a, b]) => countMembers a + countMembers b
  | (``Exists, #[_, p]) => match p with
    | .lam _ _ b _ => countMembers b
    | _ => 1
  | _ => 1

/-- a pair or a witness written out, without the members marked in `gone` -/
partial def without (e : Expr) (gone : Array Bool) : Expr :=
  if gone.isEmpty then e else if gone.all id then mkConst ``Gone else
  match e.getAppFnArgs with
  | (``And.intro, #[a, b, x, y]) =>
    let n := countMembers a
    mkApp4 (mkConst ``And.intro) a b (without x (gone.extract 0 n))
      (without y (gone.extract n gone.size))
  | (``Exists.intro, #[α, p, w, y]) => mkApp4 e.getAppFn α p w (without y gone)
  | _ => e

/-- a pair or a witness written out -/
def writtenOut (e : Expr) : Bool := e.isAppOfArity ``And.intro 4 || e.isAppOfArity ``Exists.intro 4

/-- the lemmas of Lean itself that only carry a clause from one conjunction to another: they are
opened like those of the package -/
def carriers : List Name := [``And.imp, ``And.imp_left, ``And.imp_right, ``And.symm]

mutual

/-- the proof without what it throws away: `(fun _ => t) a` is `t`, `have _ := a; t` is `t`, and an
argument that a lemma of the package does not read, itself or through the lemmas beneath it, is
gone. Bottom up, so that what fed only those goes too -/
partial def strip (e : Expr) : StateRefT (Std.HashMap ExprStructEq Expr) K Expr := do
  if let some r := (← get)[(⟨e⟩ : ExprStructEq)]? then return r
  let r ← match e with
    | .lam _ t b bi => return e.updateLambda! bi t (← strip b)
    | .letE _ t v b nd => do
      let b' ← strip b
      if !b'.hasLooseBVar 0 then pure (b'.lowerLooseBVars 1 1)
      else pure (e.updateLet! t (← strip v) b' nd)
    | .mdata _ b => strip b
    | .proj _ _ b => return e.updateProj! (← strip b)
    | .app .. => do
      let mut f ← strip e.getAppFn
      let args := e.getAppArgs
      let mut i := 0
      while i < args.size do
        match f with
        | .lam _ _ b _ =>
          if b.hasLooseBVar 0 then break
          f := b.lowerLooseBVars 1 1; i := i + 1
        | _ => break
      let ig ← match f with
        | .const c _ =>
          let rest := args.size - i
          if (c == ``And.left || c == ``And.right) && rest > 3 then
            let own ← (ignoredByPiece (mkAppN f (args.extract i (i + 3))) (rest - 3) : K _)
            pure (#[false, false, false] ++ own)
          else (ignored c : K (Array Bool))
        | .proj ``And _ _ => (ignoredByPiece f (args.size - i) : K (Array Bool))
        | _ => pure #[]
      let mut as := #[]
      for a in args[i:], k in [0:args.size] do
        if ig.getD k false then as := as.push (mkConst ``Gone) else
          let a ← strip a
          let a ← match f with
            | .const c _ => if writtenOut a then
                pure (without a ((← (unreadMembers c : K _)).getD k #[])) else pure a
            | _ => pure a
          as := as.push a
      pure (mkAppN f as)
    | _ => pure e
  modify (·.insert ⟨e⟩ r)
  return r

/-- which arguments of a theorem are hypotheses or instances that neither the rest of its statement
nor its proof reads -/
partial def ignored (c : Name) : K (Array Bool) := do
  if let some a := (← get).ignored[c]? then return a
  modify fun s => { s with ignored := s.ignored.insert c #[] }
  let some ti ← followed c | return #[]
  let v ← proofOf ti
  let a ← try
      binders v fun xs b => do
        let ty ← instantiateForall ti.type xs
        let mut out := #[]
        for h : i in [0:xs.size] do
          let x := xs[i]
          let d ← x.fvarId!.getDecl
          let hyp ← pure d.binderInfo.isInstImplicit <||> isProp d.type
          let read ← pure (ty.containsFVar x.fvarId! || b.containsFVar x.fvarId!) <||>
            (xs[i+1:].toArray.anyM fun y => return (← inferType y).containsFVar x.fvarId!)
          out := out.push (hyp && !read)
        return if out.any id then out else #[]
    catch _ => pure #[]
  modify fun s => { s with ignored := s.ignored.insert c a }
  return a

/-- which members of the hypotheses `A ∧ B` and `∃ x, A x` of a lemma neither the rest of its
statement nor its proof reads: argument by argument, in the order of `members` -/
partial def unreadMembers (c : Name) : K (Array (Array Bool)) := do
  if let some a := (← get).members[c]? then return a
  modify fun s => { s with members := s.members.insert c #[] }
  let some ti ← followed c | return #[]
  let v ← proofOf ti
  let a ← try
      binders v fun xs b => do
        let ty ← instantiateForall ti.type xs
        let mut out := #[]
        for h : i in [0:xs.size] do
          let x := xs[i]
          let t ← inferType x
          if countMembers t < 2 && !t.isAppOf ``Exists then out := out.push #[false] else
            let later ← liftMetaM (mkForallFVars xs[i+1:] ty)
            let us ← members t fun w ws => do
              let e ← opened (b.replaceFVar x w)
              let (e, _) ← (strip e).run {}
              let r ← opened (later.replaceFVar x w)
              return ws.map fun y => !(e.containsFVar y.fvarId! || r.containsFVar y.fvarId!)
            out := out.push us
        return out
    catch _ => pure #[]
  modify fun s => { s with members := s.members.insert c a }
  return a

/-- the proof of a theorem, freed of what it throws away -/
partial def proofOf (ti : TheoremVal) : K Expr := do
  if let some v := (← get).proofs[ti.name]? then return v
  let (v, _) ← (strip ti.value).run {}
  modify fun s => { s with proofs := s.proofs.insert ti.name v }
  return v

/-- the head of a proof, as far as it can be carried out: a lemma of the package gives way to its
own proof, a projection or a case split of a pair to the piece it takes, once the pair is there.
Where nothing of the kind stands in front, or it gets stuck, the answer is `none` -/
partial def opening (v : Expr) (fuel : Nat := 40) : K (Option Expr) := do
  if fuel == 0 then return none
  let v := v.consumeMData
  let again (w : Expr) : K (Option Expr) := return some ((← opening w (fuel - 1)).getD w)
  let part (s : Expr) (i : Nat) : K (Option Expr) := do
    let s := (← opening s (fuel - 1)).getD s
    match s.consumeMData.getAppFnArgs with
    | (``And.intro, #[_, _, a, b]) => again (if i == 0 then a else b)
    | _ => return none
  match v with
  | .proj ``And i s => return ← part s i
  | .letE _ _ a b _ => return ← again (b.instantiate1 a)
  | _ => pure ()
  if v.isApp && v.getAppFn.isLambda then return ← again v.headBeta
  match v.getAppFnArgs with
  | (``And.left, #[_, _, s]) => return ← part s 0
  | (``And.right, #[_, _, s]) => return ← part s 1
  | _ => pure ()
  let .const c us := v.getAppFn | return none
  let args := v.getAppArgs
  if c == ``id && args.size ≥ 2 then
    return ← again (mkAppN args[1]! (args.extract 2 args.size))
  if c == ``And.casesOn || c == ``And.rec || c == ``Exists.casesOn || c == ``Exists.rec then
    -- `And.casesOn : motive, t, minor` after two parameters, `And.rec : motive, minor, t`
    let (t, m) := if c == ``And.casesOn || c == ``Exists.casesOn then (3, 4) else (4, 3)
    let some s := args[t]? | return none
    let some f := args[m]? | return none
    let s := (← opening s (fuel - 1)).getD s
    match s.consumeMData.getAppFnArgs with
    | (``And.intro, #[_, _, a, b]) | (``Exists.intro, #[_, _, a, b]) =>
      return ← again (mkAppN (mkApp2 f a b).headBeta (args.extract 5 args.size))
    | _ => return none
  if ← isMatcher c then
    let e ← whnfCore v
    if e != v then return ← again e
    return none
  let ti? ← if carriers.contains c then pure (match (← getEnv).find? c with
      | some (.thmInfo ti) => some ti
      | _ => none) else followed c
  let some ti := ti? | return none
  let w ← if carriers.contains c then pure ti.value else proofOf ti
  let w := ((w.instantiateLevelParams ti.levelParams us).beta args).consumeMData
  return some ((← opening w (fuel - 1)).getD w)

/-- for a piece taken out of a lemma's conclusion, `(lemma x).2`, and then applied: which of the
arguments that follow its proof does not read -/
partial def ignoredByPiece (f : Expr) (n : Nat) : K (Array Bool) := do
  if f.hasLooseBVars then return #[]
  let some g ← opening f | return #[]
  lambdaBoundedTelescope g n fun xs b => do
    let mut out := #[]
    for h : i in [0:xs.size] do
      let x := xs[i]
      let hyp ← isProp (← x.fvarId!.getType) <||> pure false
      let read ← pure (b.containsFVar x.fvarId!) <||>
        (xs[i+1:].toArray.anyM fun y => return (← inferType y).containsFVar x.fvarId!)
      out := out.push (hyp && !read)
    return out

end

/-- a text on one line, its spaces single -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ ""))

structure Finding where
  kind : String
  hyp : Expr
  ctx : LocalContext
  /-- the binder of the statement that the hypothesis is, or is a member of -/
  name : Name
  whole : Expr
  /-- the statement that follows the hypothesis -/
  rest : Expr

/-- `given`: whether the hypotheses a proof hands on more loosely than it could are asked for too
(the Book, whose proofs are names put together) -/
structure Ctx where
  given : Bool

abbrev M := ReaderT Ctx (StateRefT (Array Finding) K)

/-- `members`, inside the walk -/
def membersM (t : Expr) (k : Expr → Array Expr → M Unit) : M Unit := fun c s =>
  members t fun x xs => k x xs c s

def report (kind : String) (t : Expr) (n : Name) (whole : Expr := t)
    (rest : Expr := mkConst ``True) : M Unit := do
  let l ← getLCtx
  modify (·.push ⟨kind, t, l, n, whole, rest⟩)

/-- where the proof hands `fun x h => k x` to a lemma, `k` a hypothesis of the statement and `h` not
read, the lemma asks `k` only under `h` and the statement asks it always. Only proofs are entered: a
type or a motive has binders of its own, and the binders of a case split are what the split gives -/
partial def handed (hyps : Array Expr) (v : Expr) (arg := false) : M Unit := do
  unless (← read).given do return
  match v with
  | .lam .. =>
    lambdaTelescope v fun xs b => do
      if arg && hyps.contains b.consumeMData.getAppFn then
        for x in xs do
          if !b.containsFVar x.fvarId! && (← x.fvarId!.getBinderInfo).isExplicit then
            let a ← inferType x
            if ← (isProp a <||> pure false) then report "given" a .anonymous
      handed hyps b
  | .letE n t a b _ => withLetDecl n t a fun x => handed hyps (b.instantiate1 x)
  | .mdata _ b | .proj _ _ b => handed hyps b arg
  | .app .. =>
    let f := v.getAppFn
    if f.isLambda then handed hyps f
    let split ← match f with
      | .const c _ => pure (isCasesOnRecursor (← getEnv) c) <||> isMatcher c
      | _ => pure false
    for a in v.getAppArgs do
      if ← (isProof a <||> pure false) then handed hyps a (!split)
  | _ => pure ()

/-- the hypotheses at hand: the local variables that are proofs -/
def atHand : MetaM (Array Expr) := do
  let mut r := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if ← (isProp d.type <||> pure false) then r := r.push d.toExpr
  return r

/-- whether the statement goes on: a binder, a conjunction, a choice, an existence, an
equivalence, a negation -/
def goesOn (ty : Expr) : Bool :=
  ty.isForall || (match ty.getAppFn with
    | .const c _ => c == ``And || c == ``Or || c == ``Exists || c == ``Iff || c == ``Not
    | _ => false)

/-- the branches of a proof that splits something it does not have as a pair at hand
(`obtain ⟨x, hx⟩ := lemma`, `rcases h with h | h`, `by_cases h : p`): each with the number of
things the split gives it.
Only splits whose branches all prove the statement as it stands -/
def branches (v : Expr) : MetaM (Array (Expr × Nat)) := do
  let .const c _ := v.getAppFn | return #[]
  let args := v.getAppArgs
  let constant (m : Expr) : Bool := match m with
    | .lam _ _ b _ => !b.hasLooseBVar 0
    | _ => false
  let one (i n : Nat) (last : Nat) : MetaM (Array (Expr × Nat)) := do
    if args.size ≤ i || args.size > last then return #[]
    return #[(args[i]!, n)]
  let two (i j : Nat) (last : Nat) : MetaM (Array (Expr × Nat)) := do
    if args.size ≤ max i j || args.size > last then return #[]
    return #[(args[i]!, 1), (args[j]!, 1)]
  if c == ``And.casesOn || c == ``Exists.casesOn then
    if constant (args.getD 2 default) then return ← one 4 2 5
  else if c == ``And.rec || c == ``Exists.rec then
    if constant (args.getD 2 default) then return ← one 3 2 5
  else if c == ``Exists.elim then return ← one 4 2 5
  else if c == ``And.elim then return ← one 3 2 5
  else if c == ``Nonempty.casesOn then
    if constant (args.getD 1 default) then return ← one 3 1 4
  else if c == ``Nonempty.rec then
    if constant (args.getD 1 default) then return ← one 2 1 4
  else if c == ``Or.casesOn then
    if constant (args.getD 2 default) then return ← two 4 5 6
  else if c == ``Or.rec then
    if constant (args.getD 2 default) then return ← two 3 4 6
  else if c == ``Or.elim then return ← two 4 5 6
  else if c == ``dite then return ← two 3 4 5
  else if c == ``Decidable.byCases then return ← two 3 4 5
  else if c == ``Classical.byCases then return ← two 2 3 4
  else if let some m ← matchMatcherApp? v then
    let .lam .. := m.motive | return #[]
    let ok ← lambdaTelescope m.motive fun xs b => return !xs.any (b.containsFVar ·.fvarId!)
    if ok && m.remaining.isEmpty then
      return m.alts.zip m.altNumParams
  return #[]

/-- a name that starts with an underscore: Lean's linter passes over it, read or not -/
def underscored (n : Name) : Bool := !n.hasMacroScopes && n.isStr && n.getString!.startsWith "_"

partial def walk (top : Bool) (kind : String) (ty v : Expr) (depth : Nat := 0) : M Unit := do
  let ty := unlet ty
  let v := v.consumeMData
  match v with
  | .letE n t a b _ =>
    return ← withLetDecl n t a fun x => walk top kind ty (b.instantiate1 x) depth
  | _ => pure ()
  if v.isApp && v.getAppFn.isLambda then
    return ← walk top kind ty (← (strip v.headBeta).run' {}) depth
  -- a lemma of the package where the statement still goes on: its own proof is read in its place
  if goesOn ty && depth < 40 && !v.isLambda then
    if let some w ← opening v then
      let w ← if v.getAppArgs.any writtenOut then opened w else pure w
      return ← walk top kind ty w (depth + 1)
    -- a split: a hypothesis counts as unread where no branch reads it
    let bs ← branches v
    unless bs.isEmpty do
      let had ← get
      let mut seen : Option (Array (String × Finding)) := none
      for (b, n) in bs do
        set (#[] : Array Finding)
        lambdaBoundedTelescope b n fun xs e => do
          if xs.size == n then walk top kind ty e.headBeta (depth + 1)
        let fs ← (← get).mapM fun f => do
          let s ← withLCtx f.ctx {} do ppExpr f.hyp
          return (f.kind ++ " " ++ s.pretty (width := 100000), f)
        seen := some <| match seen with
          | none => fs
          | some old => old.filter fun (s, _) => fs.any (·.1 == s)
      set (had ++ (seen.getD #[]).map (·.2))
      return
  match ty with
  | .forallE n a b bi =>
    let .lam _ _ vb _ := v | return ← (if depth == 0 then do handed (← atHand) v else pure ())
    let a := a.consumeMData
    if underscored n then
      if ← (pure bi.isInstImplicit <||> isProp a <||> pure false) then
        report "underscore" a n a (if b.hasLooseBVars then mkConst ``True else b)
    if ← (isProp a <||> pure false) then
      if bi.isInstImplicit then
        withLocalDecl n bi a fun x => do
          let b' := b.instantiate1 x; let v' := vb.instantiate1 x
          if !(b'.containsFVar x.fvarId! || v'.containsFVar x.fvarId!) then
            report (if top then "instance" else kind) a n a b'
          walk top kind b' v' depth
      else membersM a fun x xs => do
        let b' := b.instantiate1 x
        let v' ← if xs.size > 1 || x != xs[0]! then do
            (strip (← opened (vb.instantiate1 x))).run' {}
          else pure (vb.instantiate1 x)
        let b'' ← if xs.size > 1 then opened b' else pure b'
        let un := xs.filter fun y => !(b''.containsFVar y.fvarId! || v'.containsFVar y.fvarId!)
        if un.size == xs.size then report kind a n a b'
        else if kind != "direction" then for y in un do report "part" (← inferType y) n a b''
        if kind != "direction" then walk top kind b' v' depth
    else
      withLocalDecl n bi a fun x => do
        let b' := b.instantiate1 x; let v' := vb.instantiate1 x
        let read := b'.containsFVar x.fvarId! || v'.containsFVar x.fvarId!
        if top && bi.isInstImplicit && !read then
          report "instance" a n a b'
        walk top kind b' v' depth
  | _ =>
    let inner := "inner"
    match ty.getAppFnArgs, v.getAppFnArgs with
    | (``And, #[a, b]), (``And.intro, #[_, _, x, y]) =>
      walk false inner a x depth; walk false inner b y depth
    | (``Or, #[a, _]), (``Or.inl, #[_, _, x]) => walk false inner a x depth
    | (``Or, #[_, b]), (``Or.inr, #[_, _, x]) => walk false inner b x depth
    | (``Exists, #[_, p]), (``Exists.intro, #[_, _, w, x]) => walk false inner (p.beta #[w]) x depth
    | (``Iff, #[a, b]), (``Iff.intro, #[_, _, x, y]) =>
      walk false "direction" (← mkArrow a b) x depth
      walk false "direction" (← mkArrow b a) y depth
    | (``Not, #[a]), _ =>
      if v.isLambda then walk false inner (← mkArrow a (mkConst ``False)) v depth
    | _, _ =>
      if depth == 0 then handed (← atHand) v

def readTheorem (ti : TheoremVal) (given := true) : K (Array Finding) := do
  let v ← proofOf ti
  let (_, r) ← ((walk true "top" ti.type v).run ⟨given⟩).run #[]
  return r

/-! ### the planted faults, one of each kind, and the clean cases that must pass -/

/-- a defined property, for the clean cases -/
def MonotoneAt (f : Nat → Nat) : Prop := ∀ a b, a ≤ b → f a ≤ f b

theorem plant_top (n : Nat) (h : 0 < n) : n = n := (fun _ => rfl) h
theorem plant_have (n : Nat) (h : 0 < n) : n = n := by have _k : 1 ≤ n := h; exact rfl
theorem plant_instance (α : Type) [Inhabited α] (a : α) : a = a := rfl
theorem plant_inner (n : Nat) : n = n ∧ ∀ m : Nat, m < n → m ≤ m :=
  ⟨rfl, fun m _ => Nat.le_refl m⟩
theorem plant_part (n m : Nat) (h : n = m ∧ 0 < n) : m = n := h.1.symm
theorem plant_part_pattern (n : Nat) : (∃ k, 0 < k ∧ n = k) → ∃ k, k = n :=
  fun ⟨k, _, e⟩ => ⟨k, e.symm⟩
theorem plant_direction (n : Nat) : 0 < n + 1 ↔ n = n :=
  ⟨fun _ => rfl, fun _ => Nat.succ_pos n⟩
theorem plant_definition : ∀ s : Nat → Prop, (∀ x, s x → True) := fun _ _ _ => trivial
theorem asks_less (p : Nat → Prop) (h : ∀ n, 0 < n → p n) : p 1 := h 1 Nat.one_pos
theorem plant_given (p : Nat → Prop) (h : ∀ n, p n) : p 1 := asks_less p (fun n _ => h n)
theorem beneath (n : Nat) (_h : 0 < n) : n = n := rfl
theorem beneath_two (n : Nat) (h : 0 < n) : n = n := beneath n h
theorem plant_beneath (n : Nat) (h : 0 < n) : n = n ∧ True := ⟨beneath_two n h, trivial⟩
theorem beneath_inner (n : Nat) : n = n ∧ ∀ m : Nat, m < n → m ≤ m := plant_inner n
theorem plant_beneath_bare : ∀ n : Nat, 0 < n → n = n := beneath_two
theorem plant_underscore (n : Nat) (_h : 0 < n) : 1 ≤ n := _h
theorem beneath_pair (n : Nat) (h : 0 < n ∧ n < 9) : n ≤ 9 ∧ ∀ m : Nat, m < n → m < 9 ∨ m = m :=
  match h with
  | ⟨_, b⟩ => ⟨Nat.le_of_lt b, fun _ _ => Or.inr rfl⟩
theorem plant_beneath_pair (n : Nat) (h : 0 < n ∧ n < 9) :
    n ≤ 9 ∧ ∀ m : Nat, m < n → m < 9 ∨ m = m := beneath_pair n h
theorem asks_pair (n : Nat) (h : 0 < n ∧ n < 9) : 1 ≤ n ∧ n ≤ 9 := ⟨h.1, Nat.le_of_lt h.2⟩
theorem clean_pair (n : Nat) (a : 0 < n) (b : n < 9) : 1 ≤ n ∧ n ≤ 9 := asks_pair n ⟨a, b⟩
theorem plant_carried (n : Nat) : n = n ∧ ∀ m : Nat, m < n → m ≤ m + 1 :=
  (plant_inner n).imp_right fun h m hm => Nat.le_succ_of_le (h m hm)
theorem plant_taken (n : Nat) : ∀ m : Nat, m < n → m ≤ m := (plant_inner n).2
theorem plant_obtain (n : Nat) : n = n ∧ ∀ m : Nat, m < n → ∃ k, m < k := by
  obtain ⟨k, _⟩ : ∃ k, n < k := ⟨n + 1, Nat.lt_succ_self n⟩
  exact ⟨rfl, fun m _ => ⟨m + 1 + (k - k), by omega⟩⟩
theorem plant_split (n : Nat) (h : n = 0 ∨ 0 < n) : n = n ∧ ∀ m : Nat, m < n → m ≤ m + n := by
  rcases h with _ | _
  · exact ⟨rfl, fun m _ => Nat.le_add_right m n⟩
  · exact ⟨rfl, fun m _ => Nat.le_add_right m n⟩
theorem plant_let (n : Nat) : let k := n + 1; k = k ∧ ∀ m : Nat, m < k → m ≤ m := by
  intro k; exact ⟨rfl, fun m _ => Nat.le_refl m⟩
theorem plant_let_beneath (n : Nat) : let k := n + 1; k = k ∧ ∀ m : Nat, m < k → m ≤ m :=
  plant_let n
theorem plant_let_binder (n : Nat) : let k := n + 1; ∀ m : Nat, m < k → m ≤ m := by
  intro k m _; exact Nat.le_refl m
theorem plant_let_handed (n m : Nat) (h : m < n + 1) : m ≤ m := plant_let_binder n m h
theorem plant_let_inside (n : Nat) : n = n ∧ let k := n + 1; ∀ m : Nat, m < k → m ≤ m :=
  ⟨rfl, plant_let_binder n⟩
theorem plant_let_part (n : Nat) (h : let k := n + 1; 0 < k ∧ 0 < n) : 1 ≤ n := h.2
theorem clean_let (n : Nat) : let k := n + 1; k = k ∧ ∀ m : Nat, m < k → m ≤ n := by
  intro k; exact ⟨rfl, fun m h => Nat.le_of_lt_succ h⟩
theorem clean_split (n : Nat) (h : n = 0 ∨ 0 < n) : 0 ≤ n ∧ ∀ m : Nat, m < n → m + 1 ≤ n := by
  rcases h with e | _
  · exact ⟨Nat.zero_le n, fun m k => absurd k (e ▸ Nat.not_lt_zero m)⟩
  · exact ⟨Nat.zero_le n, fun _ k => k⟩
theorem clean_beneath (n : Nat) (h : 0 < n) : 1 ≤ n ∧ True :=
  ⟨plant_underscore n h, trivial⟩
theorem clean_equivalence (n : Nat) : n = 0 ↔ n = 0 ∧ n ≤ 1 :=
  ⟨fun h => ⟨h, h ▸ Nat.zero_le 1⟩, fun h => h.1⟩
theorem clean_side (n : Nat) : n = 0 ↔ ∀ m : Nat, 0 < m → n = 0 :=
  ⟨fun h _ _ => h, fun h => h 1 Nat.one_pos⟩
theorem clean_top (n : Nat) (h : 0 < n) : 1 ≤ n := h
theorem clean_part (n m : Nat) (h : n = m ∧ 0 < n) : m = n ∧ 0 < n := ⟨h.1.symm, h.2⟩
theorem clean_statement (n : Nat) (h : 0 < n) : (⟨n, h⟩ : {k // 0 < k}).1 = n := rfl
theorem clean_instance (α : Type) [Inhabited α] : ∃ a : α, a = a := ⟨default, rfl⟩
theorem clean_definition : MonotoneAt fun n => n := fun _ _ h => h
theorem clean_definition_unread : MonotoneAt fun _ => 0 := fun _ _ _ => Nat.le_refl 0
theorem clean_name (n : Nat) (h : 0 < n) : 1 ≤ n := clean_top n h

/-! the rules: a hypothesis that each of them covers, and one that it does not -/

theorem pos_of_five_le (n : Nat) (h : 5 ≤ n) : 0 < n := by omega
theorem rule_implied (n : Nat) (_a : 0 < n) (b : 5 ≤ n) : 5 ≤ n := b
theorem rule_not_implied (n m : Nat) (_a : 0 < n) (b : 5 ≤ m) : 5 ≤ m := b
theorem rule_only_itself (n : Nat) (_a : 1 ≤ n) : n = n := rfl
theorem itself (n : Nat) (h : 1 ≤ n) : 1 ≤ n := h
theorem criterion (f : Nat → Nat) (h : ∀ a b, a ≤ b → f a ≤ f b) (_ : f 0 = 0) : f 0 ≤ f 1 :=
  h 0 1 (Nat.zero_le 1)
theorem rule_witness : ∃ f : Nat → Nat, (∀ a b, a ≤ b → f a ≤ f b) ∧ f 0 ≠ 0 :=
  ⟨fun _ => 1, fun _ _ _ => Nat.le_refl 1, Nat.one_ne_zero⟩
theorem rule_no_witness : ∃ f : Nat → Nat, (∀ a, a = 5 → f a ≤ 1) ∧ f 0 ≠ 0 :=
  ⟨fun _ => 1, fun _ _ => Nat.le_refl 1, Nat.one_ne_zero⟩
def half (n : Nat) : Nat := n / 2
theorem rule_defined (n m : Nat) : n = n ∧ (m ≠ 5 → half m = half m) := ⟨rfl, fun _ => rfl⟩
theorem rule_range (n m : Nat) : n = n ∧ (m ≠ 0 → half n = half n) := ⟨rfl, fun _ => rfl⟩

/-- theorem, rule, what it names, whether it covers the hypothesis (the first one found) -/
def rulesExpected : List (Name × String × String × Bool) :=
  let p := "UnreadHypotheses."
  [(``rule_implied, "implied", p ++ "pos_of_five_le", true),
   (``rule_not_implied, "implied", p ++ "pos_of_five_le", false),
   (``rule_only_itself, "implied", p ++ "itself", false),
   (``rule_witness, "witness", p ++ "criterion", true),
   (``rule_no_witness, "witness", p ++ "criterion", false),
   (``rule_defined, "defined", p ++ "half", true), (``rule_range, "defined", p ++ "half", false),
   (``rule_range, "object", "range", true), (``rule_defined, "object", "range", false),
   (``rule_range, "object", "Nat.lt", false), (``rule_range, "none", "", false)]

def expected : List (Name × List String) :=
  [(``plant_top, ["top"]), (``plant_have, ["top"]), (``plant_instance, ["instance"]),
   (``plant_inner, ["inner"]), (``plant_part, ["part"]), (``plant_part_pattern, ["part"]),
   (``plant_direction, ["direction", "direction"]), (``plant_definition, ["top"]),
   (``plant_given, ["given"]), (``beneath, ["underscore", "top"]), (``beneath_two, ["top"]),
   (``plant_beneath, ["top"]), (``beneath_inner, ["inner"]), (``plant_beneath_bare, ["top"]),
   (``beneath_pair, ["part", "inner"]), (``plant_beneath_pair, ["part", "inner"]),
   (``plant_carried, ["inner"]), (``plant_taken, ["top"]), (``plant_obtain, ["inner"]),
   (``plant_split, ["inner"]), (``plant_let, ["inner"]), (``plant_let_beneath, ["inner"]),
   (``plant_let_binder, ["top"]), (``plant_let_handed, ["top"]), (``plant_let_inside, ["inner"]),
   (``plant_let_part, ["part"]), (``clean_let, []), (``clean_split, []), (``clean_pair, []),
   (``plant_underscore, ["underscore"]), (``clean_beneath, []), (``clean_equivalence, []),
   (``clean_side, []), (``clean_top, []), (``clean_part, []), (``clean_statement, []),
   (``clean_instance, []), (``clean_name, []), (``clean_definition, []),
   (``clean_definition_unread, [])]

/-! ### the rules: what a row of the list says of its hypothesis, held against the statement -/

/-- the predicates that say what kind of object a variable is -/
def objects : List Name := [
  `PricedGrammars.Skeleton.IsPositiveCharge,
  `PricedGrammars.Skeleton.IsShareVector,
  `PricedGrammars.Skeleton.IsClosedShare,
  `PricedGrammars.Skeleton.IsProperLaw,
  `PricedGrammars.Skeleton.IsSubcriticalLaw,
  `PricedGrammars.Skeleton.IsPositiveLaw,
  `PricedGrammars.CountableSkeleton.IsShareProfile,
  `PricedGrammars.StageClock.IsSlackCheckpoints,
  `StrictMono,
  `MeasureTheory.IsProbabilityMeasure]

/-- a hypothesis that keeps a number in its range: a comparison of a variable with `0`, `1`, `2`
or `⊤` -/
def isRange (h : Expr) : Bool :=
  let h := match h.consumeMData.getAppFnArgs with
    | (``Not, #[a]) => a
    | _ => h.consumeMData
  let (f, as) := h.getAppFnArgs
  let bound (e : Expr) : Bool := match e.consumeMData.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => n ≤ 2
    | (`Top.top, _) => true
    | _ => false
  let var (e : Expr) : Bool := (e.consumeMData.getAppFn).isFVar
  [`LT.lt, `LE.le, `Ne, `GT.gt, `GE.ge].contains f && as.size ≥ 2 &&
    (let a := as[as.size - 2]!; let b := as.back!; (var a && bound b) || (bound a && var b))

/-- `object`: the hypothesis says of a variable of the statement what kind of object it is -/
def checkObject (support : Name) (f : Finding) : MetaM (Except String String) := do
  let h ← instantiateMVars f.hyp
  if support == `range then
    return if isRange h then .ok "a number kept in its range"
      else .error "it is no comparison of a variable with 0, 1, 2 or ⊤"
  let .const c _ := h.consumeMData.getAppFn | return .error "it is no predicate of a variable"
  unless c == support do return .error s!"its predicate is {c}"
  unless objects.contains c do return .error s!"{c} is not on the list of kinds of objects"
  unless h.getAppArgs.any (·.getAppFn.isFVar) do return .error "it speaks of no variable"
  return .ok "it says what kind of object a variable is"

/-- `defined`: the definition stands in what follows the hypothesis, applied to a variable the
hypothesis speaks of. That it has no value of its own otherwise is for a reader to judge -/
def checkDefined (support : Name) (f : Finding) : MetaM (Except String String) := do
  unless (← getEnv).contains support do return .error s!"there is no {support}"
  let vars := (collectFVars {} f.hyp).fvarSet
  let hit := f.rest.find? fun e => e.isAppOf support && e.hasAnyFVar vars.contains
  return if hit.isSome then .ok "the definition stands under the hypothesis"
    else .error s!"{support} is not applied below it to a variable of the hypothesis"

/-- `implied`: the named lemma proves the hypothesis from the others, those that follow it
included; the hypothesis itself is taken away -/
def checkImplied (support : Name) (f : Finding) : MetaM (Except String String) := do
  let some (.thmInfo L) := (← getEnv).find? support | return .error s!"there is no lemma {support}"
  let bad := (← collectAxioms support).filter
    fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
  unless bad.isEmpty do return .error s!"{support} rests on {bad}"
  let mut decls := []
  for d in f.ctx do if !d.isImplementationDetail then decls := d :: decls
  withLCtx f.ctx {} <| withLocalInstances decls.reverse <| forallTelescope f.rest fun _ _ => do
    let mut have_ := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← (isProp d.type <||> pure false) then
        if !(← withReducible (isDefEq d.type f.hyp)) then have_ := have_.push d
    let us ← mkFreshLevelMVars L.levelParams.length
    let (ms, bs, concl) ← forallMetaTelescope (L.type.instantiateLevelParams L.levelParams us)
    unless ← isDefEq concl f.hyp do return .error s!"{support} proves another statement"
    for _ in [0:3] do
      for m in ms, b in bs do
        if ← m.mvarId!.isAssigned then continue
        let t ← instantiateMVars (← inferType m)
        if ← (isProp t <||> pure false) then
          for d in have_ do
            if !(← m.mvarId!.isAssigned) then
              if ← isDefEq d.type t then m.mvarId!.assign d.toExpr
        if b.isInstImplicit && !(← m.mvarId!.isAssigned) then
          if let some i ← observing? (synthInstance t) then discard <| isDefEq m i
    for m in ms do
      let m' ← instantiateMVars m
      if m'.hasExprMVar then
        return .error s!"{support} asks more: {← ppExpr (← instantiateMVars (← inferType m))}"
      for d in ← getLCtx do
        if m'.containsFVar d.fvarId && (← isProp d.type) then
          if ← withReducible (isDefEq d.type f.hyp) then
            return .error s!"{support} is given the hypothesis itself"
    check (← instantiateMVars (mkAppN (mkConst support us) ms))
    return .ok "proved from the other hypotheses"

/-- the clauses of a statement, its variables left to be filled in: `k` is asked at each in turn,
until it says yes -/
partial def anyClause (e : Expr) (k : Expr → MetaM Bool) (fuel : Nat := 40) : MetaM Bool := do
  if fuel == 0 then return false
  let e := unlet (← instantiateMVars e)
  if ← k e then return true
  match e with
  | .forallE _ a b _ =>
    if ← (isProp a <||> pure false) then
      if ← anyClause a k (fuel - 1) then return true
    let m ← mkFreshExprMVar a
    anyClause (b.instantiate1 m) k (fuel - 1)
  | _ => match e.getAppFnArgs with
    | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) =>
      if ← anyClause a k (fuel - 1) then return true
      anyClause b k (fuel - 1)
    | (``Not, #[a]) => anyClause a k (fuel - 1)
    | (``Exists, #[α, p]) =>
      let m ← mkFreshExprMVar α
      anyClause (p.beta #[m]) k (fuel - 1)
    | _ => return false

/-- `witness`: the hypothesis is, the variables filled in, a clause of the statement of the named
criterion; the answer says whether what follows it agrees as well -/
def checkWitness (support : Name) (f : Finding) : MetaM (Except String String) := do
  let some (.thmInfo T) := (← getEnv).find? support | return .error s!"there is no theorem {support}"
  withLCtx f.ctx {} do
    let whole : Option Expr ← do
      if f.whole.isAppOf ``And || f.whole.isAppOf ``Exists || f.kind == "instance" then
        pure (some f.whole)
      else pure (some (← mkArrow f.whole f.rest))
    let seek (h : Expr) : MetaM Bool := withoutModifyingState do
      let us ← mkFreshLevelMVars T.levelParams.length
      anyClause (T.type.instantiateLevelParams T.levelParams us) fun e => do
        if e.getAppFn.isMVar || h.isForall != e.isForall then return false
        let s ← saveState
        if ← withReducible (isDefEq e h) <||> pure false then return true
        s.restore; return false
    let part ← seek f.hyp
    if let some w := whole then
      if ← seek w then return .ok "the clause is the criterion's"
    return if part then .ok "the hypothesis is the criterion's" else
      .error s!"{support} has no such clause"

/-- a row of the list held against its finding -/
def checkRule (rule support : String) (f : Finding) : MetaM (Except String String) := do
  let s := support.toName
  tryCatchRuntimeEx (match rule with
    | "witness" => checkWitness s f
    | "implied" => checkImplied s f
    | "defined" => checkDefined s f
    | "object" => checkObject s f
    | _ => return .error s!"there is no rule {rule}")
    fun e => return .error (← e.toMessageData.toString)

/-- the words with which a docstring says that a hypothesis is kept unread -/
def tells (doc : String) : Bool :=
  (doc.splitOn "Kept, though the proof does not read it").length > 1

end UnreadHypotheses

open UnreadHypotheses in
#eval show MetaM Unit from do
  let env ← getEnv
  for (n, ks) in expected do
    let some (.thmInfo ti) := env.find? n | throwError "planted {n} is missing"
    let got := (← (readTheorem ti).run' {}).toList.map (·.kind)
    unless got == ks do throwError "SELFTEST {n}: found {got}, planted {ks}"
  let one (n : Name) : MetaM Finding := do
    let some (.thmInfo ti) := env.find? n | throwError "planted {n} is missing"
    let some f := (← (readTheorem ti).run' {})[0]? | throwError "SELFTEST {n}: nothing found"
    return f
  for (n, rule, s, good) in rulesExpected do
    match ← checkRule rule s (← one n) with
    | .ok m => unless good do throwError "SELFTEST rule {rule} {s} on {n} passed: {m}"
    | .error m => if good then throwError "SELFTEST rule {rule} {s} on {n} failed: {m}"
  unless tells "a. Kept, though the proof does not read it: b." && !tells "Kept." do
    throwError "SELFTEST tells"
  IO.println s!"SELFTEST ok {expected.length} faults and clean cases, {rulesExpected.length} rules"

open UnreadHypotheses in
#eval show MetaM Unit from (StateRefT'.run' · {}) <| show K Unit from do
  let some out ← IO.getEnv "UNREAD_OUT" | return
  let roots := (((← IO.getEnv "UNREAD_ROOTS").getD "PricedGrammars").splitOn ",").map
    String.toName
  let env ← getEnv
  let h ← IO.FS.Handle.mk out .write
  let part := (((← IO.getEnv "UNREAD_PART").getD "0/1").splitOn "/").map (·.toNat!)
  let only ← match ← IO.getEnv "UNREAD_ONLY" with
    | some f => pure <| some ((← IO.FS.lines f).foldl (init := ({} : Std.HashSet Name)) fun s l =>
        s.insert l.trimAscii.toString.toName)
    | none => pure none
  let rules : Std.HashMap (String × String × String) (String × String) ←
    match ← IO.getEnv "UNREAD_RULES" with
    | some f => pure <| (← IO.FS.lines f).foldl (init := {}) fun m l => match l.splitOn "\t" with
        | [k, c, h, r, s] => m.insert (k, c, h) (r, s)
        | _ => m
    | none => pure {}
  let listed : Std.HashSet Name := rules.fold (init := {}) fun s k _ => s.insert k.2.1.toName
  let mut n := 0; let mut k := 0; let mut failed := 0; let mut j := 0
  for (c, ci) in env.constants.map₁.toList do
    let .thmInfo ti := ci | continue
    let some i := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[i.toNat]!
    unless roots.any (·.isPrefixOf m) do continue
    if let some s := only then unless s.contains c do continue
    if c.isInternalDetail || (← findDeclarationRanges? c).isNone then continue
    j := j + 1
    unless j % part[1]! == part[0]! do continue
    n := n + 1
    let us := (List.range ti.levelParams.length).map fun i => mkLevelParam (.num `u i)
    let key := (ti.type.instantiateLevelParams ti.levelParams us).hash
    let doc := oneLine ((← findDocString? env c).getD "")
    let twins := ti.value.getUsedConstants.toList.filter fun d => d != c && listed.contains d
    let twins := " ".intercalate (twins.map (·.toString))
    try
      let fs ← withCurrHeartbeats (readTheorem ti (given := (`Book).isPrefixOf m))
      if fs.isEmpty && tells doc then
        k := k + 1
        h.putStrLn s!"told\t{c}\t{m}\tthe docstring says so\t{key}\t{doc}\t\t\t{twins}"
      for f in fs do
        let s ← withLCtx f.ctx {} do ppExpr f.hyp
        k := k + 1
        let w ← withLCtx f.ctx {} do ppExpr f.whole
        let w := oneLine (w.pretty (width := 100000))
        let w := if f.name.isAnonymous || f.name.hasMacroScopes then w else s!"({f.name} : {w})"
        let s := oneLine (s.pretty (width := 100000))
        let told ← match rules[(f.kind, c.toString, s)]? with
          | some (r, a) => match ← withCurrHeartbeats (checkRule r a f) with
            | .ok m => pure s!"ok {m}"
            | .error m => pure s!"no {m}"
          | none => pure ""
        h.putStrLn s!"{f.kind}\t{c}\t{m}\t{s}\t{key}\t{doc}\t{w}\t{oneLine told}\t{twins}"
    catch e =>
      failed := failed + 1
      let why := oneLine ((← e.toMessageData.toString).take 200).toString
      h.putStrLn s!"failed\t{c}\t{m}\t{why}\t{key}\t\t\t\t"
  IO.println s!"READ {n} theorems, {k} findings, {failed} not read"

import Lean
/- Chains.lean -- what "its hypotheses can hold together" means for a statement, as a proposition Lean checks.

   A statement's type is a tree: ∀-binders, ∧, ↔, ∨, ∃ and leaves.  A CHAIN is one way down that tree to a leaf, cut after its
   last binder that assumes something (a proposition, or a variable of a structure that may have no element).  For each maximal
   chain `sat` writes the proposition "there are values for all the binders on the way, each assumption included":
     ∀ x : A, B  ↦  ∃ x : A, sat B      (for a hypothesis A this is A itself, together with everything below it)
     A ∧ B, A ↔ B, A ∨ B  ↦  sat of the side the chain takes
     ∃ x, B x    ↦  ∀ x, B x → sat (B x)      (the statement supplies x; the assumptions below must be met for what it supplies)
   A premise that can never hold, at the head of the statement or inside its conclusion, makes one of these false. -/
open Lean Meta
namespace HY

inductive Step | all | andL | andR | iffL | iffR | orL | orR | ex
  deriving BEq, Repr, Hashable, Inhabited

def Step.str : Step → String
  | .all => "A" | .andL => "1" | .andR => "2" | .iffL => "l" | .iffR => "r" | .orL => "p" | .orR => "q" | .ex => "E"
def Step.ofChar : Char → Step
  | 'A' => .all | '1' => .andL | '2' => .andR | 'l' => .iffL | 'r' => .iffR | 'p' => .orL | 'q' => .orR | _ => .ex
def pathStr (p : List Step) : String := String.join (p.map Step.str)
def pathOf (s : String) : List Step := s.toList.map Step.ofChar

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.modules[i.toNat]!.module
  | none => .anonymous

/-- A packaging definition of the Book is opened; a `let` is instantiated; metadata dropped. -/
def openE (env : Environment) (e : Expr) : MetaM Expr := do
  let mut e := (← instantiateMVars e).consumeMData.headBeta
  for _ in [0:20] do
    match e with
    | .letE _ _ v b _ => e := (b.instantiate1 v).consumeMData.headBeta
    | .mdata _ b => e := b
    | _ =>
      if let .const c _ := e.getAppFn then
        if (`Book).isPrefixOf (modOf env c) && (env.find? c).any (·.isDefinition) then
          if let some e' ← unfoldDefinition? e then e := e'.consumeMData.headBeta; continue
      break
  return e

/-- Can a variable of this type fail to exist by itself?  (structures and inductive types of the library, subtypes, sets as types) -/
def isObject (env : Environment) (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  let t := t.consumeMData
  let rec hd (t : Expr) : Expr := match t with | .forallE _ _ b _ => hd b | .mdata _ b => hd b | t => t.getAppFn
  match hd t with
  | .const c _ => return (`PricedGrammars).isPrefixOf (modOf env c) || (`Book).isPrefixOf (modOf env c) ||
      c == ``Subtype || c == `Set.Elem || c == `Finset
  | _ => return false

partial def chainsAux (env : Environment) (e : Expr) (path : List Step) (lastPrem : List Step) : MetaM (Array (List Step)) := do
  let e ← openE env e
  match e with
  | .forallE n t b bi =>
    -- `… → False` denies its last assumption: that one is what the statement refutes, not something it assumes
    if (← isProp t) && !b.hasLooseBVars && (← openE env b).isConstOf ``False then return #[lastPrem]
    let prem ← if ← isProp t then pure true else if bi.isInstImplicit then pure (← isClassProp t) else isObject env t
    let p := path ++ [.all]
    withLocalDecl n bi t fun x => chainsAux env (b.instantiate1 x) p (if prem then p else lastPrem)
  | _ =>
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Iff 2 || e.isAppOfArity ``Or 2 then
      let (l, r) := if e.isAppOfArity ``And 2 then (Step.andL, Step.andR) else
        if e.isAppOfArity ``Iff 2 then (.iffL, .iffR) else (.orL, .orR)
      let a ← chainsAux env (e.getArg! 0) (path ++ [l]) lastPrem
      return a ++ (← chainsAux env (e.getArg! 1) (path ++ [r]) lastPrem)
    else if e.isAppOfArity ``Exists 2 then
      let f := e.getArg! 1
      let t := e.getArg! 0
      let n := match f with | .lam n .. => n | _ => `x
      withLocalDeclD n t fun x => chainsAux env (f.beta #[x]) (path ++ [.ex]) lastPrem
    else return #[lastPrem]
where isClassProp (t : Expr) : MetaM Bool := do isProp t

/-- The maximal chains of a statement. -/
def chains (env : Environment) (e : Expr) : MetaM (Array (List Step)) := do
  let cs ← chainsAux env e [] []
  let mut out : Array (List Step) := #[]
  for c in cs do
    if c.isEmpty || out.contains c then continue
    if cs.any (fun d => c != d && c.isPrefixOf d) then continue
    out := out.push c
  return out

/-- The satisfiability proposition of a chain. -/
partial def sat (env : Environment) (e : Expr) (path : List Step) : MetaM Expr := do
  match path with
  | [] => return mkConst ``True
  | s :: rest =>
    let e ← openE env e
    match s, e with
    | .all, .forallE n t b _ =>
      withLocalDeclD n t fun x => do
        let r ← sat env (b.instantiate1 x) rest
        mkAppM ``Exists #[← mkLambdaFVars #[x] r]
    | .ex, _ =>
      let f := e.getArg! 1
      let n := match f with | .lam n .. => n | _ => `x
      withLocalDeclD n (e.getArg! 0) fun x => do
        let b := f.beta #[x]
        withLocalDeclD `h b fun h => do mkForallFVars #[x, h] (← sat env b rest)
    | .andL, _ | .iffL, _ | .orL, _ => sat env (e.getArg! 0) rest
    | .andR, _ | .iffR, _ | .orR, _ => sat env (e.getArg! 1) rest
    | _, _ => throwError "sat: path does not fit"

end HY

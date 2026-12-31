/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.PositiveCharge
public import PricedGrammars.Skeleton.ReachProductivity
public import PricedGrammars.Skeleton.TruncatedDerivation
import PricedGrammars.ChargedOperator.Productivity

/-!
# Grammar skeletons: reach, preconditioning, charges, derivations and cost families

This file names the objects that decide whether a skeleton with a charge on its
productions is an admissible grammar — every rule has a production, every rule is reachable from
the start rule, every rule is productive, and the charge is positive on every active production
(the predicate itself, `Skeleton.IsAdmissibleGrammar`, is in
`PricedGrammars.Charge.AdmissibleGrammar`). It also names the derivations, finite or
infinite, of
a skeleton, and the interface of a cost family (a charge on every skeleton).

## Main definitions

* `Skeleton.ProdFun` — a real function on productions (a charge, shares).
* `Skeleton.reachSet`, `Skeleton.IsActive`, `Skeleton.IsPreconditioned`
  — the rules reachable from a start rule (start included) as a `Finset`, active
  productions, and the predicate that every rule is reachable.
* `Skeleton.precondition`, `Skeleton.reachStart`, `Skeleton.restrictProdFun`
  — the skeleton restricted to the reachable rules, its start rule, and a production
  function restricted to it.
* `Skeleton.IsActiveCharge`, `Skeleton.maxCharge` — positivity of a charge on
  the active productions, and the greatest charge.
* `Skeleton.DerivationFamily`, `Skeleton.DerivationFamily.IsInfinite`,
  `Skeleton.InfiniteDerivation` —
  derivations, finite or infinite, as compatible families of cut derivations, and the
  infinite ones.
* `CostFamily` — a charge on every skeleton.

## Main results

* `RigidCensusPolynomial.one_le_maxDeg` — a skeleton with a rule has largest
  out-degree at least one.
* `CensusPressure.nonempty_sigma_production` — a skeleton with a rule has a production.
* `Skeleton.n_ne_zero`, `Skeleton.n_pos` — every rule of a skeleton has a
  positive number of productions.
* `Skeleton.IsPositiveCharge.isActiveCharge`, `Skeleton.isActiveCharge_stepCharge` —
  a charge positive on every production, and in particular the step charge, is an active charge
  at every start rule.
* `Skeleton.IsPreconditioned.isActiveCharge_iff` — on a skeleton preconditioned at `s`, a function
  on the productions is an active charge at `s` iff it is positive on every production.

## Modeling decisions

* **The charge is a separate function.** A charge `γ` is a value of `G.ProdFun`, separate from the
  skeleton's `cost` field, so no charge is forced above one.
* **Reach is reflexive.** `reachSet G s` is the `Finset` of `G.Reach s`, the closure of
  `{s}` under references; `s` is always a member. It is formed with classical
  decidability.
* **Preconditioning is a restriction by type.** `precondition G s` is the skeleton on the
  subtype of `reachSet G s` with the productions, multiplicities and `cost` field of the
  ambient rules; multiplicities towards rules outside the subtype are simply not
  representable. Their vanishing (the reach is closed) is a theorem, not needed to form
  the object.
* **Infinite derivations** are compatible families `f t : G.CutDerivation t R` of cut
  derivations (`trim t (f (t+1)) = f t`); a family is *infinite* when every cut still has an
  unexpanded label, i.e. the tree has a node at every distance from the root. No map from finite
  derivations to families is built here.
* **Greatest charge.** `maxCharge G γ` is the maximum of `γ` over all productions; junk
  value `0` on a skeleton with no production. The least charge is the `leastCharge` (over all
  productions; on a preconditioned skeleton every production is
  active).

## Scope

Objects and short lemmas about them only. Nothing here proves that the reach is closed under
references, that a derivation family comes from a finite derivation exactly when it is not
infinite, or that any cost family has a positive charge. The structural bound, the operator
and the fixed point live elsewhere.

## Tags

skeleton, grammar, admissibility, reach, charge, derivation, cost family
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Production functions -/

/-- A **production function**: a real number on every production `p ∈ out(R)` of every
rule `R`. Charges and share vectors are production functions. -/
abbrev ProdFun : Type _ := ∀ R : V, G.Production R → ℝ

/-- **Every rule has a production**: the out-degree `n_R` is not zero. -/
theorem n_ne_zero (R : V) : G.n R ≠ 0 :=
  Fintype.card_ne_zero

/-- **The out-degree is positive** at every rule. -/
theorem n_pos (R : V) : 0 < G.n R :=
  Fintype.card_pos

/-- The number of productions of a rule, as a positive real. -/
lemma cast_n_pos {G : Skeleton V} (R : V) : (0 : ℝ) < G.n R := by exact_mod_cast G.n_pos R

/-! ### Reach, active productions, preconditioning -/

open Classical in
/-- The **reach** of a start rule `s` as a `Finset`: the rules `R` with `G.Reach s R`,
i.e. reachable from `s` along references, `s` included. Formed with classical
decidability. -/
noncomputable def reachSet (s : V) : Finset V := Finset.univ.filter (G.Reach s)

/-- Membership in the reach is `G.Reach s`. -/
@[simp]
theorem mem_reachSet {s R : V} : R ∈ G.reachSet s ↔ G.Reach s R := by
  classical
  simp [reachSet]

/-- The start rule lies in its own reach. -/
theorem self_mem_reachSet (s : V) : s ∈ G.reachSet s :=
  (G.mem_reachSet).2 CountFlow.UsedReaches.refl

/-- A production `p ∈ out(R)` is **active** for the start rule `s` when its rule `R` is
reachable from `s`. The production itself is not otherwise read. -/
def IsActive (s : V) {R : V} (_p : G.Production R) : Prop := G.Reach s R

/-- The skeleton is **preconditioned** at `s` when every rule is reachable from `s`. -/
def IsPreconditioned (s : V) : Prop := ∀ R : V, G.Reach s R

/-- The **preconditioned skeleton** at `s`: the rules of `reachSet G s` with their
productions, multiplicities towards reachable rules, and `cost` field inherited. -/
noncomputable def precondition (s : V) : Skeleton {R : V // R ∈ G.reachSet s} where
  Production R := G.Production R.1
  eFin R := G.eFin R.1
  nonempty _ := inferInstance
  mult R p S := G.mult R.1 p S.1
  cost R p := G.cost R.1 p
  cost_nonneg R p := G.cost_nonneg R.1 p

/-- The start rule `s` as a rule of the preconditioned skeleton. -/
def reachStart (s : V) : {R : V // R ∈ G.reachSet s} := ⟨s, G.self_mem_reachSet s⟩

/-- The productions of a preconditioned rule are the ambient productions. -/
@[simp]
theorem precondition_production (s : V) (R : {R : V // R ∈ G.reachSet s}) :
    (G.precondition s).Production R = G.Production R.1 := rfl

/-- Multiplicities of the preconditioned skeleton are the ambient ones. -/
@[simp]
theorem precondition_mult (s : V) (R : {R : V // R ∈ G.reachSet s})
    (p : G.Production R.1) (S : {R : V // R ∈ G.reachSet s}) :
    (G.precondition s).mult R p S = G.mult R.1 p S.1 := rfl

/-- Out-degrees of the preconditioned skeleton are the ambient ones. -/
@[simp]
theorem precondition_n (s : V) (R : {R : V // R ∈ G.reachSet s}) :
    (G.precondition s).n R = G.n R.1 := rfl

/-- The **restriction** of a production function to the preconditioned skeleton. -/
def restrictProdFun (s : V) (γ : G.ProdFun) : (G.precondition s).ProdFun :=
  fun R p => γ R.1 p

/-- The restricted production function reads the ambient one. -/
@[simp]
theorem restrictProdFun_apply (s : V) (γ : G.ProdFun) (R : {R : V // R ∈ G.reachSet s})
    (p : G.Production R.1) : G.restrictProdFun s γ R p = γ R.1 p := rfl

/-! ### Charges -/

/-- A production function is an **active charge** at `s` when it is strictly positive on
every active production, i.e. on every production of every rule reachable from `s`. -/
def IsActiveCharge (s : V) (γ : G.ProdFun) : Prop :=
  ∀ R : V, G.Reach s R → ∀ p : G.Production R, 0 < γ R p

/-- A charge positive on every production is an active charge at every start rule. -/
theorem IsPositiveCharge.isActiveCharge {G : Skeleton V} {γ : G.ProdFun}
    (h : G.IsPositiveCharge γ) (s : V) : G.IsActiveCharge s γ :=
  fun R _ p => h R p

/-- The step charge is positive on every active production of every start rule. -/
theorem isActiveCharge_stepCharge (s : V) : G.IsActiveCharge s G.stepCharge :=
  (G.isPositiveCharge_stepCharge).isActiveCharge s

open Classical in
/-- The **greatest charge** `γ_max`: the maximum of `γ` over all productions
`⟨R, p⟩ : (R : V) × G.Production R`. Junk value `0` when the skeleton has no production. -/
noncomputable def maxCharge (γ : G.ProdFun) : ℝ :=
  if h : Nonempty ((R : V) × G.Production R) then
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 h) fun q : (R : V) × G.Production R => γ q.1 q.2
  else 0

/-- Every production's charge is at most the greatest charge. -/
theorem le_maxCharge (γ : G.ProdFun) (R : V) (p : G.Production R) : γ R p ≤ G.maxCharge γ := by
  have h : Nonempty ((R : V) × G.Production R) := ⟨⟨R, p⟩⟩
  rw [maxCharge, dif_pos h]
  exact Finset.le_sup' (fun q : (R : V) × G.Production R => γ q.1 q.2) (Finset.mem_univ ⟨R, p⟩)

/-! ### Derivations, finite or infinite -/

/-- A cut derivation **has an unexpanded label**: some branch ends in a `pending` label
rather than a fully expanded node. -/
def CutDerivation.HasPending : ∀ {t : ℕ} {R : V}, G.CutDerivation t R → Prop
  | _, _, .pending => True
  | _, R, .node p ch => ∃ S, ∃ i : Fin (G.mult R p S), CutDerivation.HasPending (ch S i)

/-- A **derivation from the rule `R`, finite or infinite**: a family of cut derivations, one per
height `t`, each the cut of the next (`trim t (cutAt (t + 1)) = cutAt t`). -/
structure DerivationFamily (R : V) where
  /-- The cut of the derivation at height `t`. -/
  cutAt : ∀ t : ℕ, G.CutDerivation t R
  /-- The cuts are compatible: cutting the height-`t + 1` cut at `t` gives the
  height-`t` cut. -/
  compat : ∀ t : ℕ, CutDerivation.trim t (cutAt (t + 1)) (Nat.le_succ t) = cutAt t

namespace DerivationFamily

variable {G}

/-- A derivation family is **infinite** when every cut still has an unexpanded label:
the tree has a node at every distance from the root. -/
def IsInfinite {R : V} (f : G.DerivationFamily R) : Prop :=
  ∀ t : ℕ, CutDerivation.HasPending G (f.cutAt t)

end DerivationFamily

/-- An **infinite derivation** from `R`: a derivation family with a node at every
distance from the root. -/
def InfiniteDerivation (R : V) : Type _ := {f : G.DerivationFamily R // f.IsInfinite}

end Skeleton

/-! ### Cost families -/

/-- A **cost family** on rules of type `V`: on every skeleton, a charge on its productions. -/
structure CostFamily (V : Type*) [Fintype V] where
  /-- The charge the family puts on the productions of a skeleton. -/
  charge : (G : Skeleton V) → G.ProdFun

/-! ### Positivity of the out-degree at a skeleton -/

namespace SolvedChargeEntropy

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

end SolvedChargeEntropy

open scoped BigOperators ENNReal in
open PricedGrammars.DerivationLaw in
/-- On a skeleton with at least one rule the largest out-degree is positive. -/
theorem RigidCensusPolynomial.one_le_maxDeg {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (s : V) :
    (1 : ℕ) ≤ G.maxDeg :=
  le_trans (Nat.one_le_iff_ne_zero.mpr (G.n_ne_zero s)) (G.n_le_maxDeg s)

open PricedGrammars.Skeleton in
open scoped ENNReal in
/-- A skeleton with a rule has a production. -/
theorem CensusPressure.nonempty_sigma_production {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (s : V) : Nonempty ((R : V) ×
    G.Production R) :=
  ⟨⟨s, (Fintype.card_pos_iff.1 (G.n_pos s)).some⟩⟩

/-- Reachability in the preconditioned skeleton is reachability in the skeleton. -/
theorem Skeleton.reach_of_reach_precondition {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) {R S : ↥(G.reachSet s)}
    (h : (G.precondition s).Reach R S) : G.Reach (↑R : V) (↑S : V) := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | step _ q _ hm ih => exact CountFlow.UsedReaches.step ih q trivial hm

open Matrix PricedGrammars.Skeleton in
open scoped Topology ENNReal NNReal in
/-- The stage ladder at `0`: stage `0` is empty, so no rule lies in it. -/
theorem DepthEnvelope.not_mem_prodStage_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (R : V) : R ∉ G.prodStage (0 : ℕ) :=
  fun h => Set.notMem_empty R h

open Matrix Filter Topology PricedGrammars.DerivationLaw in
open scoped Topology ENNReal NNReal in
/-- **The largest productive depth is at least one** on a productive skeleton (the
rule `s` witnesses that `V` is nonempty): no rule lies in `prodStage 0`. -/
theorem Skeleton.one_le_sup_depth {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive) (s : V) :
    (1 : ℕ) ≤ Finset.univ.sup G.depth := by
  have hle : G.depth s ≤ Finset.univ.sup G.depth := Finset.le_sup (Finset.mem_univ s)
  have hs := G.mem_prodStage_depth (hprod s)
  by_contra h
  have h0 : G.depth s = 0 := by omega
  rw [h0] at hs
  exact DepthEnvelope.not_mem_prodStage_zero s hs

/-- **Productivity in the preconditioned skeleton is productivity in the skeleton.** A rule of
`G.precondition s` that derives, derives in `G`: preconditioning removes rules, never
productions, so a derivation witness read in the preconditioned skeleton is one in `G`. This is
the converse of `Skeleton.isProductive_precondition`. -/
theorem Skeleton.isProductive_of_isProductive_precondition {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) {R : ↥(G.reachSet s)}
    (hR : (G.precondition s).IsProductive R) : G.IsProductive (↑R : V) := by
  induction hR with
  | @step R p _ ih =>
    refine .step p fun S hS => ?_
    exact ih ⟨S, (G.mem_reachSet).2
      (G.reach_of_reach_of_mult_ne_zero ((G.mem_reachSet).1 R.2) p hS)⟩ hS

/-- **A refused rule stays refused after preconditioning**: a rule reachable from `s` that does
not derive in `G` names a rule of `G.precondition s` that does not derive there. -/
theorem Skeleton.not_isProductive_precondition_of_not_isProductive {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) {R : V} (hR : G.Reach s R)
    (hnp : ¬G.IsProductive R) : ¬(G.precondition s).IsProductive (Subtype.mk R
    ((PricedGrammars.Skeleton.mem_reachSet G).mpr hR)) :=
  fun h => hnp (G.isProductive_of_isProductive_precondition s h)

/-- Reachability from a reachable rule lifts to the preconditioned skeleton. -/
theorem Skeleton.reach_precondition_of_reach_from {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) (R : ↥(G.reachSet s)) {S : V}
    (hS : G.Reach (↑R : V) S) : (G.precondition s).Reach R (Subtype.mk S
    ((PricedGrammars.Skeleton.mem_reachSet G).mpr
    (PricedGrammars.CountFlow.UsedReaches.trans
    ((PricedGrammars.Skeleton.mem_reachSet G).mp R.property) hS))) := by
  induction hS with
  | refl => exact CountFlow.UsedReaches.refl
  | step h q _ hm ih => exact CountFlow.UsedReaches.step ih q trivial hm

/-- **Reachability lifts to the preconditioned skeleton**: a rule reachable from `s` in `G` is
reachable from the start rule of `G.precondition s`. -/
theorem Skeleton.reach_precondition_of_reach {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) {R : V} (hR : G.Reach s R)
    (hmem : R ∈ G.reachSet s) : (G.precondition s).Reach (G.reachStart s) (Subtype.mk R hmem) := by
  induction hR with
  | refl => exact CountFlow.UsedReaches.refl
  | step h q _ hm ih =>
    exact CountFlow.UsedReaches.step (ih ((G.mem_reachSet).2 h)) q trivial hm

/-- **The preconditioned skeleton is preconditioned** at its start rule. -/
theorem Skeleton.isPreconditioned_precondition {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) : (G.precondition s).IsPreconditioned
    (G.reachStart s) :=
  fun R => G.reach_precondition_of_reach s ((G.mem_reachSet).1 R.2) R.2

/-- **Productivity lifts to the preconditioned skeleton**: a productive rule reachable from `s`
is productive in `G.precondition s`. -/
theorem Skeleton.isProductive_precondition {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) {R : V} (hR : G.IsProductive R)
    (hmem : R ∈ G.reachSet s) : (G.precondition s).IsProductive (Subtype.mk R hmem) := by
  induction hR with
  | step p _ ih =>
    exact .step p fun S hS => ih S.1 hS
      ((G.mem_reachSet).2 (G.reach_of_reach_of_mult_ne_zero ((G.mem_reachSet).1 hmem) p hS))

/-- If every rule reachable from `s` is productive, the preconditioned skeleton is productive. -/
theorem Skeleton.productive_precondition {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V)
    (hG : ∀ (R : V), G.Reach s R → G.IsProductive R) : (G.precondition s).Productive :=
  fun R => G.isProductive_precondition s (hG R.1 ((G.mem_reachSet).1 R.2)) R.2

/-- **Preconditioning a productive skeleton passes the charge-free clauses**: at any
rule, the preconditioned skeleton is preconditioned at its start and is productive. -/
theorem Skeleton.precondition_isPreconditioned_productive {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (s : V) (hp : G.Productive) :
    (G.precondition s).IsPreconditioned (G.reachStart s) ∧
    (G.precondition s).Productive :=
  ⟨G.isPreconditioned_precondition s,
    G.productive_precondition s fun R _ => hp R⟩

/-- A charge positive on the active productions at `s` restricts to a charge positive on the
active productions of the preconditioned skeleton. -/
theorem Skeleton.isActiveCharge_precondition {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (s : V) {γ : G.ProdFun}
    (hγ : G.IsActiveCharge s γ) : (G.precondition s).IsActiveCharge (G.reachStart s)
    (G.restrictProdFun s γ) :=
  fun R _ p => hγ R.1 ((G.mem_reachSet).1 R.2) p

/-- **On a preconditioned skeleton the two notions of charge agree**: when every rule is reachable
from `s`, a function on the productions is positive on every active production iff it is positive on
every production. -/
theorem Skeleton.IsPreconditioned.isActiveCharge_iff {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (hs : G.IsPreconditioned s) {γ : G.ProdFun} :
    G.IsActiveCharge s γ ↔ G.IsPositiveCharge γ :=
  ⟨fun h R p => h R (hs R) p, fun h => h.isActiveCharge s⟩

end PricedGrammars

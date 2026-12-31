/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.Refinement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.GeneralizedEMRounds
import PricedGrammars.Estimation.MergeBack
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Estimation.ShareEMWitnesses
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.RefinementForgetting
import PricedGrammars.StructureChange.ReplicatingDerivationCount

/-!
# Copies that disagree forget to no pricing

The grammar `s → ⟨A⟩⟨A⟩`, `A → a | a′` (`SplitMergeWitness.skeleton`, on `Bool`: `false` is `s`,
`true` is `A`) is annotated by two values at `A` (`SplitMergeWitness.fine`, the replicating
duplication, presented as a refinement by `SplitMergeWitness.refinement`). On the annotated grammar
the law `fineRows` — `(2/5, 1/10, 1/10, 2/5)` at the start copy on the pairs of child values,
`(9/10, 1/10)` at `A₁` and `(1/10, 9/10)` at `A₂` — is proper, strictly positive and
subcritical, so at every positive charge, on either arm, it is the output of a share vector. Its
copies of `A` disagree, and forgetting the values gives the four derivations from `s` the masses
`173/500` (the children agree) and `77/500` (they differ). Every pricing of the skeleton draws the
two children independently, so `P(a,a)·P(a′,a′) = P(a,a′)·P(a′,a)`; as `173² ≠ 77²`, no gated closed
share vector of the skeleton at any positive charge, on either arm, prices the forgotten law. The
merge back gives `A` the output `(1/2, 1/2)`; its divergence from the forgotten law,
`(173/250)·ln(173/125) + (77/250)·ln(77/125) ≈ 0.0757`, lies in `(0.075, 0.076)`, and the spread of
the copies, `2(0.9·ln 1.8 + 0.1·ln 0.2) ≈ 0.736`, in `(0.73, 0.74)`.

## Main definitions

* `SplitMergeWitness.skeleton`, `values`, `fine`, `refinement` — the grammar, the values, the
  annotated grammar and the annotation as a refinement.
* `SplitMergeWitness.fineRows` — the witness law of the annotated grammar.
* `SplitMergeWitness.leaf`, `tree` — the derivations `A → x` and `s → ⟨A⟩⟨A⟩` with children
  `x`, `y`.
* `SplitMergeWitness.startTuple`, `tupleEquiv`, `startEquiv`, `childEquiv`, `treeEquiv` — the
  productions of the copies and the derivations from `s`, read by values.

## Main results

* `SplitMergeWitness.fineRows_isProperLaw`, `fineRows_pos`, `fineRows_isSubcriticalLaw`,
  `exists_isShareVector_repricedOutput_eq` — the witness law is a pricing on either arm.
* `SplitMergeWitness.treeLawVisitation_fineRows` — it visits every rule once.
* `SplitMergeWitness.forgotten_singleton` — the forgotten masses `173/500`, `77/500`.
* `SplitMergeWitness.arm_repricedMeasure_prod_eq`, `arm_repricedMeasure_ne_forgotten` — every
  pricing of the skeleton satisfies the product identity, so none is the forgotten law.
* `SplitMergeWitness.mergeBack_repricedOutput`, `discreteRelEntropy_mergeBack`,
  `spread_mergeBack`, `kl_bounds`, `spread_bounds` — the merge back and its two measurements.
* `SplitMergeWitness.split_merge_witness` — everything in one statement.
* `SplitMergeWitness.mergeBack_fit_lt_of_complete` — the four derivations observed exactly, in the
  proportions of the forgotten law: the fit after the merge back is `1/4`, strictly below the fit of
  the annotated grammar.
* `SplitMergeWitness.mergeBack_fit_lt_of_agree` — the one observation "the children agree": the fit
  of the annotated grammar is `173/250`, the fit after the merge back is `1/2`, and every gated
  closed share vector of the skeleton has a fit of at least `1/2`, strictly more unless its output
  at `A` is `(1/2, 1/2)`.

## Modeling decisions

* **The law is read, not built.** `fineRows` is a table of rows on the annotated grammar; that it
  is a pricing output is the existence of gated closed share vectors with a given proper
  subcritical output, and its positivity makes them share vectors. No row of the skeleton is formed:
  the forgotten law is a measured push-forward and the merge back is the maximisation step.
* **The arms.** Statements on a flag read the library's `bif` forms; the skeleton and the annotated
  grammar are acyclic, so both arms price them.
* **Logarithms** are bracketed by partial sums of the series of `ln(1 − x)` and the bounds on
  `ln 2`.

## Scope

One concrete grammar and one concrete law, a labelled witness: it shows that the forgotten law of
a refinement whose copies disagree need not be the law of any pricing of the coarse grammar, and
gives the two measurements of the merge back there and its fit on two corpora; it bounds nothing in
general. The witness law is a hypothesis on the output of the annotated grammar's share vector; that
an EM run on the annotated grammar reaches one is not stated.

## Tags

witness, refinement, annotation by values, forgetting, merge back, spread of the copies
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace SplitMergeWitness

open Skeleton ReplicatingDuplication ReplicatingAnnotation GrammarCoarsening

/-- The skeleton `s → ⟨A⟩⟨A⟩`, `A → a | a′` on `Bool` (`false` is `s`, `true` is `A`; the one
production of `s` is `()`, the productions of `A` are `false` for `a` and `true` for `a′`). -/
def skeleton : Skeleton Bool where
  Production b := Bool.rec (motive := fun _ => Type) Unit Bool b
  eFin b := Bool.rec (motive := fun b => Fintype (Bool.rec (motive := fun _ => Type) Unit Bool b))
    (inferInstanceAs (Fintype Unit)) (inferInstanceAs (Fintype Bool)) b
  nonempty R := by cases R <;> infer_instance
  mult b _ c := Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 0 2 c) 0 b
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The values: one at `s`, two at `A`. -/
abbrev values (b : Bool) : Type := Bool.rec (motive := fun _ => Type) Unit Bool b

/-- The value sets are finite. -/
instance valuesFintype : ∀ b, Fintype (values b) := fun b =>
  Bool.rec (motive := fun b => Fintype (values b))
    (inferInstanceAs (Fintype Unit)) (inferInstanceAs (Fintype Bool)) b

/-- The value sets have decidable equality. -/
instance valuesDecEq : ∀ b, DecidableEq (values b) := fun b =>
  Bool.rec (motive := fun b => DecidableEq (values b))
    (inferInstanceAs (DecidableEq Unit)) (inferInstanceAs (DecidableEq Bool)) b

/-- The value sets are nonempty. -/
instance valuesNonempty : ∀ b, Nonempty (values b) := fun b =>
  Bool.rec (motive := fun b => Nonempty (values b))
    (inferInstanceAs (Nonempty Unit)) (inferInstanceAs (Nonempty Bool)) b

/-- The start carries a single value. -/
instance valuesSubsingleton : Subsingleton (values false) :=
  inferInstanceAs (Subsingleton Unit)

/-- The annotated grammar. -/
abbrev fine : Skeleton (Σ b : Bool, values b) :=
  ReplicatingDuplication.replicateGraph skeleton values

/-- The annotation by values as a refinement. -/
noncomputable abbrev refinement :
    GrammarCoarsening.Refinement fine ⟨false, ()⟩ skeleton false :=
  ReplicatingAnnotation.eraseRefinement skeleton values false ()

/-- The witness law of the annotated grammar. -/
noncomputable def fineRows : fine.ProdFun := fun x e =>
  match x, e with
  | ⟨false, _⟩, e =>
    if e.2 ⟨true, ⟨0, Nat.zero_lt_two⟩⟩ = e.2 ⟨true, ⟨1, Nat.one_lt_two⟩⟩ then 2 / 5 else 1 / 10
  | ⟨true, v⟩, e => if (show Bool from e.1) = (show Bool from v) then 9 / 10 else 1 / 10

/-- The derivation `A → x`. -/
def leaf (x : Bool) : skeleton.Derivation true :=
  .node (show skeleton.Production true from x) fun _ k => k.elim0

/-- The derivation `s → ⟨A⟩⟨A⟩` whose children derive `x` and `y`. -/
def tree (x y : Bool) : skeleton.Derivation false :=
  .node (show skeleton.Production false from ()) fun c =>
    Bool.rec (motive := fun c => Fin (skeleton.mult false () c) → skeleton.Derivation c)
      (fun k => k.elim0) (fun k => leaf (if k.val = 0 then x else y)) c

/-! ### The skeleton and its annotation -/

/-- `A` derives a terminal. -/
theorem skeleton_isProductive_true : skeleton.IsProductive true :=
  .step (show skeleton.Production true from false) fun _ hS => absurd rfl hS

/-- The skeleton is productive. -/
theorem skeleton_productive : skeleton.Productive := by
  intro b
  cases b
  · refine .step (show skeleton.Production false from ()) fun S hS => ?_
    cases S
    · exact absurd rfl hS
    · exact skeleton_isProductive_true
  · exact skeleton_isProductive_true

/-- Every rule of the skeleton is reached from `s`. -/
theorem skeleton_isPreconditioned : skeleton.IsPreconditioned false := by
  intro b
  cases b
  · exact .refl
  · exact CountFlow.UsedReaches.refl.step (show skeleton.Production false from ()) trivial
      (by decide)

/-- The skeleton is admissible at every positive charge. -/
theorem skeleton_isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar false γ :=
  ⟨skeleton_isPreconditioned, skeleton_productive, fun R _ p => hγ R p⟩

/-- Every rule of the annotated grammar is reached from the start. -/
theorem fine_isPreconditioned : fine.IsPreconditioned ⟨false, ()⟩ := by
  rintro ⟨b, v⟩
  cases b
  · exact .refl
  · obtain ⟨e, he⟩ := exists_replicateGraph_mult_ne_zero (G := skeleton) (Φ := values)
      (q := (show skeleton.Production false from ())) (R := true) (by decide) () v
    exact CountFlow.UsedReaches.refl.step e trivial he

/-- The annotated grammar is admissible at every positive charge. -/
theorem fine_isAdmissibleGrammar {γ' : fine.ProdFun} (hγ' : fine.IsPositiveCharge γ') :
    fine.IsAdmissibleGrammar ⟨false, ()⟩ γ' :=
  ⟨fine_isPreconditioned,
    ReplicatingDerivationCount.productive_replicate skeleton values skeleton_productive,
    fun R _ p => hγ' R p⟩

/-! ### The productions of the annotated grammar -/

/-- The value tuple on the two children of `s → ⟨A⟩⟨A⟩` giving the first child the value `a`
and the second the value `b`. -/
def startTuple (a b : Bool) : ValueTuple skeleton values (show skeleton.Production false from ()) :=
  fun o => Bool.rec (motive := fun S => Fin (skeleton.mult false () S) → values S)
    (fun k => k.elim0) (fun k => if k.val = 0 then a else b) o.1 o.2

/-- The value tuples on the two children of `s → ⟨A⟩⟨A⟩` are the pairs of values. -/
def tupleEquiv :
    ValueTuple skeleton values (show skeleton.Production false from ()) ≃ Bool × Bool where
  toFun c := (c ⟨true, ⟨0, Nat.zero_lt_two⟩⟩, c ⟨true, ⟨1, Nat.one_lt_two⟩⟩)
  invFun ab := startTuple ab.1 ab.2
  left_inv c := by
    refine funext fun o => ?_
    obtain ⟨S, i⟩ := o
    cases S
    · exact i.elim0
    · obtain ⟨k, hk⟩ := i
      have hk2 : k < 2 := hk
      interval_cases k <;> rfl
  right_inv _ := rfl

/-- The productions of the start copy are read by the values of the two children. -/
def startEquiv : fine.Production ⟨false, ()⟩ ≃ Bool × Bool where
  toFun e := (e.2 ⟨true, ⟨0, Nat.zero_lt_two⟩⟩, e.2 ⟨true, ⟨1, Nat.one_lt_two⟩⟩)
  invFun ab := ⟨(), startTuple ab.1 ab.2⟩
  left_inv := by
    rintro ⟨⟨⟩, c⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun o => ?_))
    obtain ⟨S, i⟩ := o
    cases S
    · exact i.elim0
    · obtain ⟨k, hk⟩ := i
      have hk2 : k < 2 := hk
      interval_cases k <;> rfl
  right_inv _ := rfl

/-- The productions of a copy of `A` are the productions of `A`. -/
def childEquiv (v : values true) : fine.Production ⟨true, v⟩ ≃ Bool where
  toFun e := e.1
  invFun x := ⟨x, fun o => Fin.elim0 o.2⟩
  left_inv := by
    rintro ⟨x, c⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun o => Fin.elim0 o.2))
  right_inv _ := rfl

/-- Every rule of the annotated grammar is the start copy or a copy of `A`. -/
theorem forall_rule {P : (Σ b : Bool, values b) → Prop} (h0 : P ⟨false, ()⟩)
    (h1 : ∀ v : Bool, P ⟨true, v⟩) : ∀ x, P x := by
  rintro ⟨b, v⟩
  cases b
  · exact h0
  · exact h1 v

/-- The witness law is strictly positive. -/
theorem fineRows_pos : fine.IsPositiveLaw fineRows := by
  have fineRows_start : ∀ a b : Bool, fineRows ⟨false, ()⟩ (startEquiv.symm (a, b)) =
      if a = b then 2 / 5 else 1 / 10 := fun _ _ => rfl
  have fineRows_child : ∀ v x : Bool, fineRows ⟨true, v⟩ ((childEquiv v).symm x) =
      if x = v then 9 / 10 else 1 / 10 := fun _ _ => rfl
  refine forall_rule (fun e => ?_) fun v e => ?_
  · rw [← startEquiv.symm_apply_apply e, fineRows_start]
    split_ifs <;> norm_num
  · rw [← (childEquiv v).symm_apply_apply e, fineRows_child]
    split_ifs <;> norm_num

/-- The witness law is proper. -/
theorem fineRows_isProperLaw : fine.IsProperLaw fineRows := by
  have fineRows_start : ∀ a b : Bool, fineRows ⟨false, ()⟩ (startEquiv.symm (a, b)) =
      if a = b then 2 / 5 else 1 / 10 := fun _ _ => rfl
  have fineRows_child : ∀ v x : Bool, fineRows ⟨true, v⟩ ((childEquiv v).symm x) =
      if x = v then 9 / 10 else 1 / 10 := fun _ _ => rfl
  refine ⟨fun R p => (fineRows_pos R p).le, forall_rule ?_ fun v => ?_⟩
  · rw [← startEquiv.symm.sum_comp, Fintype.sum_prod_type]
    simp only [fineRows_start, Fintype.sum_bool]
    norm_num
  · rw [← (childEquiv v).symm.sum_comp]
    simp only [fineRows_child, Fintype.sum_bool]
    cases v <;> norm_num

/-! ### The mean matrix and the visits of the witness law -/

/-- The start copy's production with child values `a`, `b` references the copy `⟨A, j⟩` once for
each child carrying `j`. -/
theorem mult_start_child (a b j : Bool) :
    fine.mult ⟨false, ()⟩ (startEquiv.symm (a, b)) ⟨true, j⟩ =
      (if a = j then 1 else 0) + (if b = j then 1 else 0) := by
  revert a b j
  decide

/-- The mean matrix of the witness law from a copy of `A` vanishes. -/
theorem meanMatrix_child (v : Bool) (y : Σ b : Bool, values b) :
    fine.meanMatrix fineRows ⟨true, v⟩ y = 0 := by
  have mult_child : ∀ e : fine.Production ⟨true, v⟩, fine.mult ⟨true, v⟩ e y = 0 := by
    rintro ⟨x, c⟩
    change (Finset.univ.filter fun i : Fin (skeleton.mult true x y.1) => c ⟨y.1, i⟩ = y.2).card = 0
    exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i _ => Fin.elim0 i)
  rw [meanMatrix_apply]
  exact Finset.sum_eq_zero fun e _ => by rw [mult_child, Nat.cast_zero, mul_zero]

/-- The mean matrix of the witness law from the start copy to itself vanishes. -/
theorem meanMatrix_start_start : fine.meanMatrix fineRows ⟨false, ()⟩ ⟨false, ()⟩ = 0 := by
  have mult_start_start : ∀ e : fine.Production ⟨false, ()⟩,
      fine.mult ⟨false, ()⟩ e ⟨false, ()⟩ = 0 := fun e => by
    rw [← startEquiv.symm_apply_apply e]
    generalize startEquiv e = ab
    revert ab
    decide
  rw [meanMatrix_apply]
  exact Finset.sum_eq_zero fun e _ => by rw [mult_start_start, Nat.cast_zero, mul_zero]

/-- The witness law sends one expected child from the start copy to each copy of `A`. -/
theorem meanMatrix_start_child (j : Bool) :
    fine.meanMatrix fineRows ⟨false, ()⟩ ⟨true, j⟩ = 1 := by
  have fineRows_start : ∀ a b : Bool, fineRows ⟨false, ()⟩ (startEquiv.symm (a, b)) =
      if a = b then 2 / 5 else 1 / 10 := fun _ _ => rfl
  rw [meanMatrix_apply, ← startEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [fineRows_start, mult_start_child, Fintype.sum_bool]
  cases j <;> norm_num

/-- The witness law is subcritical. -/
theorem fineRows_isSubcriticalLaw : fine.IsSubcriticalLaw fineRows := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (fineRows_pos R p).le)
    (d := fun x => if x.1 then 1 else 3) (fun x => by split_ifs <;> norm_num)
    (forall_rule ?_ fun v => ?_)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_bool]
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [Fintype.sum_unique, show (default : values false) = () from rfl, meanMatrix_start_start]
    simp only [meanMatrix_start_child]
    norm_num
  · simp only [Matrix.mulVec, dotProduct, meanMatrix_child, zero_mul, Finset.sum_const_zero]
    norm_num

/-- **The visits of the witness law** from the start: once at every rule (the start copy and
both copies of `A`). -/
theorem treeLawVisitation_fineRows (y : Σ b : Bool, values b) :
    fine.treeLawVisitation fineRows ⟨false, ()⟩ y = 1 := by
  have hsum := (Pi.hasSum.1 (hasSum_treeLawVisitation fineRows_isProperLaw
    fineRows_isSubcriticalLaw ⟨false, ()⟩)) y
  set M := (fine.meanMatrix fineRows).transpose with hM
  have hM1 : ∀ z, (M.mulVec (Pi.single ⟨false, ()⟩ 1)) z = fine.meanMatrix fineRows ⟨false, ()⟩ z :=
    fun z => by
      simp only [hM, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hM2 : M.mulVec (M.mulVec (Pi.single ⟨false, ()⟩ 1)) = 0 := by
    funext z
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h1 := hM1 x
    simp only [Matrix.mulVec, dotProduct] at h1
    rw [h1]
    obtain ⟨b, v⟩ := x
    cases b
    · rw [show v = () from rfl, meanMatrix_start_start, mul_zero]
    · rw [hM, Matrix.transpose_apply, meanMatrix_child, zero_mul]
  have hk : ∀ k, k ∉ Finset.range 2 → ((M ^ k).mulVec (Pi.single ⟨false, ()⟩ 1)) y = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by simp at hk; omega⟩
    rw [pow_add, ← Matrix.mulVec_mulVec, sq, ← Matrix.mulVec_mulVec, hM2, Matrix.mulVec_zero]
    rfl
  rw [hsum.unique (hasSum_sum_of_ne_finset_zero hk), Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, Matrix.one_mulVec, pow_one, hM1]
  obtain ⟨b, v⟩ := y
  cases b
  · rw [show v = () from rfl, meanMatrix_start_start, Pi.single_eq_same, add_zero]
  · rw [meanMatrix_start_child, Pi.single_eq_of_ne (by simp), zero_add]

/-- **The witness law is a pricing**: at every positive charge of the annotated grammar, on either
arm, it is the output of a share vector. -/
theorem exists_isShareVector_repricedOutput_eq (cut' : Bool) {γ' : fine.ProdFun}
    (hγ' : fine.IsPositiveCharge γ') :
    ∃ m' : fine.ProdFun, fine.IsShareVector m' ∧
      (fine.cutIf cut').repricedOutput γ' m' = fineRows := by
  obtain ⟨m', hm', hout⟩ := (exists_isGatedClosedShare_cutIf_repricedOutput_eq_iff
    (fine_isAdmissibleGrammar hγ') cut' fineRows_isProperLaw).2 fineRows_isSubcriticalLaw
  refine ⟨m', ⟨fun R p => pos_of_repricedOutput_ne_zero (fine.cutIf cut') γ' m' hm'.nonneg ?_,
    hm'.share⟩, hout⟩
  rw [hout]
  exact (fineRows_pos R p).ne'

/-! ### The derivations of the skeleton -/

/-- Every derivation of `A` is `A → x`. -/
theorem eq_leaf (t : skeleton.Derivation true) : ∃ x, t = leaf x := by
  cases t with
  | node x ch =>
    refine ⟨x, ?_⟩
    unfold leaf
    congr
    funext S k
    exact Fin.elim0 k

/-- Every derivation from `s` is `tree x y`. -/
theorem eq_tree (τ : skeleton.Derivation false) : ∃ x y, τ = tree x y := by
  cases τ with
  | node p ch =>
    obtain ⟨x, hx⟩ := eq_leaf (ch true ⟨0, Nat.zero_lt_two⟩)
    obtain ⟨y, hy⟩ := eq_leaf (ch true ⟨1, Nat.one_lt_two⟩)
    refine ⟨x, y, ?_⟩
    unfold tree
    obtain ⟨⟩ := p
    congr
    funext S k
    cases S
    · exact Fin.elim0 k
    · obtain ⟨k, hk⟩ := k
      have hk2 : k < 2 := hk
      interval_cases k
      · exact hx
      · exact hy

/-- The leaves of `A` are distinct. -/
theorem leaf_injective : Function.Injective leaf := fun _ _ h =>
  (Derivation.node.inj h).1

/-- The four derivations from `s` are distinct. -/
theorem tree_injective {x y x' y' : Bool} (h : tree x y = tree x' y') : x = x' ∧ y = y' := by
  have h' := eq_of_heq (Derivation.node.inj h).2
  have h0 := congrFun (congrFun h' true) ⟨0, Nat.zero_lt_two⟩
  have h1 := congrFun (congrFun h' true) ⟨1, Nat.one_lt_two⟩
  exact ⟨leaf_injective h0, leaf_injective h1⟩

/-- The derivations from `s` are the pairs of productions applied at the two children. -/
noncomputable def treeEquiv : Bool × Bool ≃ skeleton.Derivation false :=
  Equiv.ofBijective (fun xy => tree xy.1 xy.2)
    ⟨fun _ _ h => Prod.ext (tree_injective h).1 (tree_injective h).2,
      fun τ => let ⟨x, y, h⟩ := eq_tree τ; ⟨(x, y), h.symm⟩⟩

/-! ### The forgotten law of the witness law -/

/-- The fibre mass of `A → z` at the value `v`: the row of the copy `⟨A, v⟩` at `z`. -/
theorem fiberMass_leaf (z v : Bool) :
    fiberMass fineRows (leaf z) v = if z = v then 9 / 10 else 1 / 10 := by
  unfold leaf
  rw [fiberMass.eq_1, Fintype.sum_eq_single (fun o => Fin.elim0 o.2)
    (fun c hc => absurd (funext fun o => Fin.elim0 o.2) hc),
    Finset.prod_eq_one (fun o _ => Fin.elim0 o.2), mul_one]
  rfl

/-- The product over the two children of `s → ⟨A⟩⟨A⟩`. -/
theorem prod_start_refs (f : (Σ S : Bool, Fin (skeleton.mult false () S)) → ℝ) :
    ∏ o, f o = f ⟨true, ⟨0, Nat.zero_lt_two⟩⟩ * f ⟨true, ⟨1, Nat.one_lt_two⟩⟩ := by
  rw [Fintype.prod_sigma, Fintype.prod_bool]
  have h0 : ∏ i : Fin (skeleton.mult false () false), f ⟨false, i⟩ = 1 :=
    Finset.prod_eq_one fun i _ => Fin.elim0 i
  rw [h0, mul_one]
  exact Fin.prod_univ_two (fun i : Fin 2 => f ⟨true, i⟩)

/-- **The fibre masses of the witness law**: `173/500` for the two derivations whose children
apply the same production, `77/500` for the two others. -/
theorem fiberMass_tree (x y : Bool) :
    fiberMass fineRows (tree x y) () = if x = y then 173 / 500 else 77 / 500 := by
  have fineRows_start : ∀ a b : Bool, fineRows ⟨false, ()⟩ (startEquiv.symm (a, b)) =
      if a = b then 2 / 5 else 1 / 10 := fun _ _ => rfl
  unfold tree
  rw [fiberMass.eq_1]
  rw [← tupleEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [prod_start_refs]
  change ∑ a, ∑ b, fineRows ⟨false, ()⟩ (startEquiv.symm (a, b)) *
    (fiberMass fineRows (leaf x) a * fiberMass fineRows (leaf y) b) = _
  simp only [fineRows_start, fiberMass_leaf, Fintype.sum_bool]
  cases x <;> cases y <;> norm_num

/-- **The forgotten law of the witness law**: at any share vector whose output is the witness
law (either arm, any charge), forgetting the values gives the four derivations from `s` the masses
`173/500` (children agree) and `77/500` (children differ). -/
theorem forgotten_singleton (cut' : Bool) (γ' : fine.ProdFun) {m' : fine.ProdFun}
    (hout : (fine.cutIf cut').repricedOutput γ' m' = fineRows) (x y : Bool) :
    ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
        {tree x y} =
      ENNReal.ofReal (if x = y then 173 / 500 else 77 / 500) := by
  classical
  rw [arm_repricedMeasure_eq_rowsMeasure, hout,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    rowsMeasure_of_isProperLaw _ _ _ fineRows_isProperLaw,
    ← MeasureTheory.Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete,
    ← fiberMass_tree x y,
    ← tsum_fiber_eq_fiberMass (fun x e => (fineRows_pos x e).le) (tree x y) ()]
  refine tsum_congr fun u => ?_
  rw [Set.indicator_apply, RootConditioning.derivationMeasure_singleton _ fineRows_isProperLaw
    fineRows_isSubcriticalLaw]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, eraseRefinement_forgetDerivation]

/-! ### Every pricing of the skeleton draws the two children independently -/

/-- The likelihood of `tree x y` under rows of the skeleton is the product of the rows used. -/
theorem prob_tree (Q : skeleton.ProdFun) (x y : Bool) :
    (tree x y).prob Q = Q false () * (Q true x * Q true y) := by
  have hleaf : ∀ z, (leaf z).prob Q = Q true z := fun z => by
    unfold leaf
    rw [Derivation.prob_node, Finset.prod_eq_one (fun o _ => Fin.elim0 o.2), mul_one]
  unfold tree
  rw [Derivation.prob_node, prod_start_refs]
  change Q false () * ((leaf x).prob Q * (leaf y).prob Q) = _
  rw [hleaf, hleaf]

/-- The law at a gated closed share vector of the skeleton's priced skeleton (either arm, positive
charge) gives `tree x y` the product of the output rows used. -/
theorem arm_repricedMeasure_tree (cut : Bool) {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {m : skeleton.ProdFun}
    (hm : (skeleton.cutIf cut).IsGatedClosedShare m) (x y : Bool) :
    (bif cut then skeleton.cutRepricedMeasure γ m false else skeleton.repricedMeasure γ m false)
        {tree x y} =
      ENNReal.ofReal ((skeleton.cutIf cut).repricedOutput γ m false () *
        ((skeleton.cutIf cut).repricedOutput γ m true x *
          (skeleton.cutIf cut).repricedOutput γ m true y)) := by
  obtain ⟨-, -, hP, -, hsub⟩ :=
    skeleton.repricedOutput_pricing_of_isGatedClosedShare (skeleton_isAdmissibleGrammar hγ) cut hm
  rw [arm_repricedMeasure_eq_rowsMeasure, rowsMeasure_of_isProperLaw _ _ _ hP,
    RootConditioning.derivationMeasure_singleton _ hP hsub]
  exact congrArg ENNReal.ofReal (prob_tree _ x y)

/-- **Every pricing of the skeleton gives `P(a,a)·P(a′,a′) = P(a,a′)·P(a′,a)`**, on either arm, at
every positive charge and gated closed share vector. -/
theorem arm_repricedMeasure_prod_eq (cut : Bool) {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {m : skeleton.ProdFun}
    (hm : (skeleton.cutIf cut).IsGatedClosedShare m) :
    (bif cut then skeleton.cutRepricedMeasure γ m false else skeleton.repricedMeasure γ m false)
        {tree false false} *
      (bif cut then skeleton.cutRepricedMeasure γ m false else skeleton.repricedMeasure γ m false)
        {tree true true} =
    (bif cut then skeleton.cutRepricedMeasure γ m false else skeleton.repricedMeasure γ m false)
        {tree false true} *
      (bif cut then skeleton.cutRepricedMeasure γ m false else skeleton.repricedMeasure γ m false)
        {tree true false} := by
  have hP := (skeleton.repricedOutput_pricing_of_isGatedClosedShare
    (skeleton_isAdmissibleGrammar hγ) cut hm).2.2.1
  simp only [arm_repricedMeasure_tree cut hγ hm]
  have key : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ENNReal.ofReal (a * (b * b)) * ENNReal.ofReal (a * (c * c)) =
        ENNReal.ofReal (a * (b * c)) * ENNReal.ofReal (a * (c * b)) := fun a b c ha hb hc => by
    rw [← ENNReal.ofReal_mul (mul_nonneg ha (mul_nonneg hb hb)),
      ← ENNReal.ofReal_mul (mul_nonneg ha (mul_nonneg hb hc))]
    congr 1
    ring
  exact key _ _ _ (hP.1 _ _) (hP.1 _ _) (hP.1 _ _)

/-- **No pricing of the skeleton is the forgotten law**: the forgotten masses `173/500` and `77/500`
break the product identity that every pricing satisfies. Here `γ` is a positive charge, `m` is a
gated closed share vector, and `γ'` and `m'` price the fine skeleton to the rows `fineRows`. -/
theorem arm_repricedMeasure_ne_forgotten (cut : Bool) {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {m : skeleton.ProdFun}
    (hm : (skeleton.cutIf cut).IsGatedClosedShare m) (cut' : Bool) (γ' : fine.ProdFun)
    {m' : fine.ProdFun} (hout : (fine.cutIf cut').repricedOutput γ' m' = fineRows) :
    (bif cut then skeleton.cutRepricedMeasure γ m false else skeleton.repricedMeasure γ m false) ≠
      (bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation := by
  intro h
  have hp := arm_repricedMeasure_prod_eq cut hγ hm
  rw [h] at hp
  simp only [forgotten_singleton cut' γ' hout, Bool.false_eq_true, if_true, if_false] at hp
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at hp
  norm_num at hp

/-- The fibre totals over all copies of the witness law are one at every production. -/
theorem prodFiberTotal_fineRows (R : Bool) (p : skeleton.Production R) :
    refinement.prodFiberTotal fineRows R p = 1 := by
  classical
  rw [Coarsening.prodFiberTotal_apply, Coarsening.prodFiber, Finset.sum_filter,
    Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_bool]
  have himg : ∀ (b : Bool) (v : values b) (e : fine.Production ⟨b, v⟩),
      refinement.imgProd ⟨⟨b, v⟩, e⟩ = ⟨b, e.1⟩ := fun _ _ _ => rfl
  simp only [himg]
  cases R
  · obtain ⟨⟩ := p
    have hT : ∀ (y : Bool) (e : fine.Production ⟨true, y⟩),
        ((⟨true, e.1⟩ : Σ R, skeleton.Production R) = ⟨false, ()⟩) = False := fun _ _ =>
      eq_false fun h => Bool.noConfusion (congrArg Sigma.fst h)
    simp only [hT, if_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_unique]
    have hF : ∀ (e : fine.Production ⟨false, default⟩),
        ((⟨false, e.1⟩ : Σ R, skeleton.Production R) = ⟨false, ()⟩) = True := fun e =>
      eq_true (Sigma.ext rfl (heq_of_eq (show (e.1 : Unit) = () from rfl)))
    simp only [hF, if_true]
    exact fineRows_isProperLaw.2 _
  · change Bool at p
    rw [add_comm, Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun e _ =>
      if_neg fun h => Bool.noConfusion (congrArg Sigma.fst h), zero_add]
    have hrow : ∀ v : Bool, (∑ e : fine.Production ⟨true, v⟩,
        if (⟨true, e.1⟩ : Σ R, skeleton.Production R) = ⟨true, p⟩ then fineRows ⟨true, v⟩ e
          else 0) = if p = v then (9 / 10 : ℝ) else 1 / 10 := fun v => by
      rw [Finset.sum_eq_single ((childEquiv v).symm p)]
      · exact if_pos rfl
      · intro e _ he
        refine if_neg fun h => he ?_
        have h1 : (e.1 : Bool) = p := eq_of_heq (Sigma.mk.inj h).2
        rw [← (childEquiv v).symm_apply_apply e]
        exact congrArg (childEquiv v).symm h1
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [Fintype.sum_bool, hrow, hrow]
    cases p <;> norm_num

/-- A share vector of the annotated grammar is gated closed on either arm. -/
theorem isGatedClosedShare_of_isShareVector (cut' : Bool) {m' : fine.ProdFun}
    (hm' : fine.IsShareVector m') : (fine.cutIf cut').IsGatedClosedShare m' :=
  IsGatedClosedShare.of_pos (cutIf_productive fine cut'
    (ReplicatingDerivationCount.productive_replicate skeleton values skeleton_productive))
    hm'.1 hm'.2

/-- **The expected uses of the forgotten law are one at every production**. Here `γ'` is a positive
charge and `m'` is a share vector whose pricing output on the fine skeleton is the rows `fineRows`.
-/
theorem expectedCountsUnder_forgotten (cut' : Bool) {γ' : fine.ProdFun}
    (hγ' : fine.IsPositiveCharge γ') {m' : fine.ProdFun} (hm' : fine.IsShareVector m')
    (hout : (fine.cutIf cut').repricedOutput γ' m' = fineRows) :
    skeleton.expectedCountsUnder ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation) =
      fun _ _ => 1 := by
  rw [refinement.expectedCountsUnder_forgotten_eq (fine_isAdmissibleGrammar hγ') cut'
    (isGatedClosedShare_of_isShareVector cut' hm'), hout]
  funext R p
  simp only [treeLawVisitation_fineRows, one_mul]
  exact prodFiberTotal_fineRows R p

/-- The forgotten law of any share vector at any positive charge, on either arm, is a probability
law of finite mean size. -/
theorem forgotten_isProbabilityMeasure_hasFiniteMeanSize (cut' : Bool) {γ' : fine.ProdFun}
    (hγ' : fine.IsPositiveCharge γ') {m' : fine.ProdFun} (hm' : fine.IsShareVector m') :
    IsProbabilityMeasure ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation) ∧
      skeleton.HasFiniteMeanSize ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation) := by
  obtain ⟨hν1, hν2⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize
    (fine_isAdmissibleGrammar hγ') cut' (isGatedClosedShare_of_isShareVector cut' hm')
  obtain ⟨h1, h2, -⟩ := refinement.map_forgetDerivation_theory _ hν1 hν2
  exact ⟨h1, h2⟩

/-- **The merge back of the witness gives every production of a rule the same row**: `1/n_R`
(so `(1/2, 1/2)` at `A`), on either arm of each grammar, at positive charges, base shares a share
vector. -/
theorem mergeBack_repricedOutput (cut' : Bool) {γ' : fine.ProdFun}
    (hγ' : fine.IsPositiveCharge γ') {m' : fine.ProdFun} (hm' : fine.IsShareVector m')
    (hout : (fine.cutIf cut').repricedOutput γ' m' = fineRows) (cut : Bool)
    {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) {m0 : skeleton.ProdFun}
    (hm0 : skeleton.IsShareVector m0) (R : Bool) (p : skeleton.Production R) :
    (skeleton.cutIf cut).repricedOutput γ (bif cut then skeleton.cutMStep γ m0
        ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
      else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)) R p =
      1 / skeleton.n R := by
  obtain ⟨h1, h2⟩ := forgotten_isProbabilityMeasure_hasFiniteMeanSize cut' hγ' hm'
  have hN := expectedCountsUnder_forgotten cut' hγ' hm' hout
  have hmass : skeleton.ruleMass (skeleton.expectedCountsUnder
      ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)) R =
      skeleton.n R := by
    rw [hN, ruleMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rfl
  have hpos : (0 : ℝ) < skeleton.n R := by
    exact_mod_cast skeleton.n_pos R
  refine (repricedOutput_mStep skeleton false γ (skeleton_isAdmissibleGrammar hγ) cut hm0 _ h2 R
    (hmass ▸ hpos) p).trans ?_
  rw [← hmass, hN]

/-- **The divergence of the merge back from the forgotten law** of the witness: `KL =
(173/250)·ln(173/125) + (77/250)·ln(77/125)`. Here `γ'` and `γ` are positive charges, `m'` and `m0`
are share vectors, and the pricing output at `γ'` and `m'` of the fine skeleton, or of its cut
skeleton when `cut'` holds, is the witness's fine rows. -/
theorem discreteRelEntropy_mergeBack (cut' : Bool) {γ' : fine.ProdFun}
    (hγ' : fine.IsPositiveCharge γ') {m' : fine.ProdFun} (hm' : fine.IsShareVector m')
    (hout : (fine.cutIf cut').repricedOutput γ' m' = fineRows) (cut : Bool)
    {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) {m0 : skeleton.ProdFun}
    (hm0 : skeleton.IsShareVector m0) :
    InformationTheory.discreteRelEntropy
        ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
        (bif cut then skeleton.cutRepricedMeasure γ (bif cut then skeleton.cutMStep γ m0
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)) false
        else skeleton.repricedMeasure γ (bif cut then skeleton.cutMStep γ m0
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
            false) =
      ENNReal.ofReal (173 / 250 * Real.log (173 / 125) + 77 / 250 * Real.log (77 / 125)) := by
  obtain ⟨h1, h2⟩ := forgotten_isProbabilityMeasure_hasFiniteMeanSize cut' hγ' hm'
  have hmb := (arm_mStep_theory (skeleton_isAdmissibleGrammar hγ) cut hm0 _ h1 h2).1
  have hlaw : ∀ x y : Bool, (bif cut then skeleton.cutRepricedMeasure γ
      (bif cut then skeleton.cutMStep γ m0
        ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
      else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)) false
      else skeleton.repricedMeasure γ (bif cut then skeleton.cutMStep γ m0
        ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
      else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)) false)
        {tree x y} = ENNReal.ofReal (1 / 4) := fun x y => by
    refine (arm_repricedMeasure_tree cut hγ hmb x y).trans (congrArg ENNReal.ofReal ?_)
    have e1 := mergeBack_repricedOutput cut' hγ' hm' hout cut hγ hm0 false ()
    have e2 := mergeBack_repricedOutput cut' hγ' hm' hout cut hγ hm0 true x
    have e3 := mergeBack_repricedOutput cut' hγ' hm' hout cut hγ hm0 true y
    rw [e1, e2, e3]
    change 1 / ((1 : ℕ) : ℝ) * (1 / ((2 : ℕ) : ℝ) * (1 / ((2 : ℕ) : ℝ))) = 1 / 4
    norm_num
  rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv,
    ← treeEquiv.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  have hterm : ∀ x y : Bool, InformationTheory.klTerm
      (((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
        {treeEquiv (x, y)}).toReal
      ((bif cut then skeleton.cutRepricedMeasure γ (bif cut then skeleton.cutMStep γ m0
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)) false
        else skeleton.repricedMeasure γ (bif cut then skeleton.cutMStep γ m0
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
            false) {treeEquiv (x, y)}).toReal =
      ENNReal.ofReal ((if x = y then 173 / 500 else 77 / 500) *
        Real.log ((if x = y then 173 / 500 else 77 / 500) / (1 / 4)) -
        (if x = y then 173 / 500 else 77 / 500) + 1 / 4) := fun x y => by
    change InformationTheory.klTerm (((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
        {tree x y}).toReal _ = _
    rw [forgotten_singleton cut' γ' hout, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
    change InformationTheory.klTerm _ ((bif cut then skeleton.cutRepricedMeasure γ _ false
      else skeleton.repricedMeasure γ _ false) {tree x y}).toReal = _
    rw [hlaw, ENNReal.toReal_ofReal (by norm_num)]
    exact InformationTheory.klTerm_of_pos (by split_ifs <;> norm_num) (by norm_num)
  simp only [hterm, Fintype.sum_bool, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false]
  have ha : (173 / 500 : ℝ) / (1 / 4) = 173 / 125 := by norm_num
  have hb : (77 / 500 : ℝ) / (1 / 4) = 77 / 125 := by norm_num
  have hA : 0 ≤ (173 / 500 : ℝ) * Real.log (173 / 125) - 173 / 500 + 1 / 4 := by
    have h := InformationTheory.klReal_nonneg (a := 173 / 500) (b := 1 / 4) (by norm_num)
      (by norm_num)
    rwa [ha] at h
  have hB : 0 ≤ (77 / 500 : ℝ) * Real.log (77 / 125) - 77 / 500 + 1 / 4 := by
    have h := InformationTheory.klReal_nonneg (a := 77 / 500) (b := 1 / 4) (by norm_num)
      (by norm_num)
    rwa [hb] at h
  rw [ha, hb, ← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add hB hA,
    ← ENNReal.ofReal_add (add_nonneg hA hB) (add_nonneg hB hA)]
  congr 1
  ring

/-- The fibre total of the witness law at the start copy is one. -/
theorem fiberCount_start (p : skeleton.Production (refinement.vmap ⟨false, ()⟩)) :
    refinement.fiberCount fineRows ⟨false, ()⟩ p = 1 := by
  classical
  unfold Coarsening.fiberCount
  rw [Finset.filter_true_of_mem (s := Finset.univ)
    (p := fun q => refinement.emap ⟨false, ()⟩ q = p) fun q _ => rfl]
  exact fineRows_isProperLaw.2 _

/-- The fibre total of the witness law at a copy of `A` is its row. -/
theorem fiberCount_child (v p : Bool) :
    refinement.fiberCount fineRows ⟨true, v⟩ p = if p = v then 9 / 10 else 1 / 10 := by
  unfold Coarsening.fiberCount
  rw [Finset.sum_filter, Finset.sum_eq_single ((childEquiv v).symm p)]
  · exact if_pos rfl
  · intro e _ he
    refine if_neg fun h => he ?_
    rw [← (childEquiv v).symm_apply_apply e]
    exact congrArg (childEquiv v).symm h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The spread of the copies of the witness against the merge back**: `𝒮 = (9/5)·ln(9/5) +
(1/5)·ln(1/5) = 2(0.9 ln 1.8 + 0.1 ln 0.2)`. Here `γ'` and `γ` are positive charges, `m'` and `m0`
are share vectors, and the pricing output at `γ'` and `m'` of the fine skeleton, or of its cut
skeleton when `cut'` holds, is the witness's fine rows. -/
theorem spread_mergeBack (cut' : Bool) {γ' : fine.ProdFun}
    (hγ' : fine.IsPositiveCharge γ') {m' : fine.ProdFun} (hm' : fine.IsShareVector m')
    (hout : (fine.cutIf cut').repricedOutput γ' m' = fineRows) (cut : Bool)
    {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) {m0 : skeleton.ProdFun}
    (hm0 : skeleton.IsShareVector m0) :
    ∑ R', ENNReal.ofReal (fine.treeLawVisitation fineRows ⟨false, ()⟩ R') *
      ∑ p : skeleton.Production (refinement.vmap R'),
        InformationTheory.klTerm (refinement.fiberCount fineRows R' p)
          ((skeleton.cutIf cut).repricedOutput γ (bif cut then skeleton.cutMStep γ m0
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
            (refinement.vmap R') p) =
      ENNReal.ofReal (9 / 5 * Real.log (9 / 5) + 1 / 5 * Real.log (1 / 5)) := by
  have hout' := mergeBack_repricedOutput cut' hγ' hm' hout cut hγ hm0
  simp only [treeLawVisitation_fineRows, ENNReal.ofReal_one, one_mul]
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  have hT : ∀ v : Bool, ∑ p : skeleton.Production (refinement.vmap ⟨true, v⟩),
      InformationTheory.klTerm (refinement.fiberCount fineRows ⟨true, v⟩ p)
        ((skeleton.cutIf cut).repricedOutput γ (bif cut then skeleton.cutMStep γ m0
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
          (refinement.vmap ⟨true, v⟩) p) =
      ENNReal.ofReal (9 / 10 * Real.log (9 / 5) - 9 / 10 + 1 / 2) +
        ENNReal.ofReal (1 / 10 * Real.log (1 / 5) - 1 / 10 + 1 / 2) := fun v => by
    have hrow : ∀ p : Bool, InformationTheory.klTerm
        (refinement.fiberCount fineRows ⟨true, v⟩ p)
        ((skeleton.cutIf cut).repricedOutput γ (bif cut then skeleton.cutMStep γ m0
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
          true p) =
        InformationTheory.klTerm (if p = v then 9 / 10 else 1 / 10) (1 / 2) := fun p => by
      rw [fiberCount_child, hout' true p]
      norm_num [show skeleton.n true = 2 from rfl]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset Bool)) rfl fun p _ => hrow p
    refine hsum.trans ?_
    have h9 : InformationTheory.klTerm (9 / 10) (1 / 2) =
        ENNReal.ofReal (9 / 10 * Real.log (9 / 5) - 9 / 10 + 1 / 2) := by
      rw [InformationTheory.klTerm_of_pos (by norm_num) (by norm_num)]
      norm_num
    have h1 : InformationTheory.klTerm (1 / 10) (1 / 2) =
        ENNReal.ofReal (1 / 10 * Real.log (1 / 5) - 1 / 10 + 1 / 2) := by
      rw [InformationTheory.klTerm_of_pos (by norm_num) (by norm_num)]
      norm_num
    rw [Fintype.sum_bool]
    cases v
    · simp only [Bool.true_eq_false, if_false, if_true, h9, h1]
      exact add_comm _ _
    · simp only [Bool.false_eq_true, if_false, if_true, h9, h1]
  have hF : ∀ v : values false, ∑ p : skeleton.Production (refinement.vmap ⟨false, v⟩),
      InformationTheory.klTerm (refinement.fiberCount fineRows ⟨false, v⟩ p)
        ((skeleton.cutIf cut).repricedOutput γ (bif cut then skeleton.cutMStep γ m0
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          else skeleton.mStep γ m0 ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
          (refinement.vmap ⟨false, v⟩) p) = 0 := fun v =>
    Finset.sum_eq_zero fun p _ => by
      have h1 := fiberCount_start p
      have h2 := hout' false p
      change InformationTheory.klTerm (refinement.fiberCount fineRows ⟨false, ()⟩ p)
        ((skeleton.cutIf cut).repricedOutput γ _ false p) = 0
      rw [h1, h2, show skeleton.n false = 1 from rfl, Nat.cast_one, div_one]
      exact InformationTheory.klTerm_self_eq_zero zero_le_one
  rw [Finset.sum_congr rfl fun v _ => hT v, Finset.sum_congr rfl fun v _ => hF v,
    Finset.sum_const_zero, add_zero, Fintype.sum_bool]
  have hA : 0 ≤ 9 / 10 * Real.log (9 / 5) - 9 / 10 + 1 / 2 := by
    have h := InformationTheory.klReal_nonneg (a := 9 / 10) (b := 1 / 2) (by norm_num)
      (by norm_num)
    norm_num at h ⊢
    linarith
  have hB : 0 ≤ 1 / 10 * Real.log (1 / 5) - 1 / 10 + 1 / 2 := by
    have h := InformationTheory.klReal_nonneg (a := 1 / 10) (b := 1 / 2) (by norm_num)
      (by norm_num)
    norm_num at h ⊢
    linarith
  rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (add_nonneg hA hB) (add_nonneg hA hB)]
  congr 1
  ring

/-- `0.075 < (173/250)·ln(173/125) + (77/250)·ln(77/125) < 0.076`. -/
theorem kl_bounds : 75 / 1000 < 173 / 250 * Real.log (173 / 125) + 77 / 250 * Real.log (77 / 125) ∧
    173 / 250 * Real.log (173 / 125) + 77 / 250 * Real.log (77 / 125) < 76 / 1000 := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hA : Real.log (173 / 125) = Real.log 2 + Real.log (1 - 77 / 250) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hB : Real.log (77 / 125) = Real.log (1 - 48 / 125) := by norm_num
  have eA := Real.abs_log_sub_add_sum_range_le (show |(77 / 250 : ℝ)| < 1 by norm_num) 12
  have eB := Real.abs_log_sub_add_sum_range_le (show |(48 / 125 : ℝ)| < 1 by norm_num) 12
  rw [abs_le] at eA eB
  rw [hA, hB]
  generalize Real.log (1 - 77 / 250) = A at eA ⊢
  generalize Real.log (1 - 48 / 125) = B at eB ⊢
  norm_num [Finset.sum_range_succ] at eA eB
  constructor <;> linarith [eA.1, eA.2, eB.1, eB.2]

/-- `0.73 < (9/5)·ln(9/5) + (1/5)·ln(1/5) < 0.74`. -/
theorem spread_bounds : 73 / 100 < 9 / 5 * Real.log (9 / 5) + 1 / 5 * Real.log (1 / 5) ∧
    9 / 5 * Real.log (9 / 5) + 1 / 5 * Real.log (1 / 5) < 74 / 100 := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hA : Real.log (9 / 5) = Real.log 2 + Real.log (1 - 1 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hB : Real.log (1 / 5) = Real.log (1 - 1 / 5) - 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have eA := Real.abs_log_sub_add_sum_range_le (show |(1 / 10 : ℝ)| < 1 by norm_num) 6
  have eB := Real.abs_log_sub_add_sum_range_le (show |(1 / 5 : ℝ)| < 1 by norm_num) 8
  rw [abs_le] at eA eB
  rw [hA, hB]
  generalize Real.log (1 - 1 / 10) = A at eA ⊢
  generalize Real.log (1 - 1 / 5) = B at eB ⊢
  norm_num [Finset.sum_range_succ] at eA eB
  constructor <;> linarith [eA.1, eA.2, eB.1, eB.2]

/-- **Copies that disagree forget to no pricing** (a labelled witness). On `s → ⟨A⟩⟨A⟩`,
`A → a | a′` with `A` annotated by two values, the law `(2/5, 1/10, 1/10, 2/5)` at the start copy,
`(9/10, 1/10)` and `(1/10, 9/10)` at the copies of `A` is proper, strictly positive and
subcritical, and is the output of a share vector at every positive charge on either arm; at any
such share vector the forgotten law gives the four derivations from `s` the masses `173/500`,
`77/500`, `77/500`, `173/500`, which no pricing of the skeleton gives (every pricing draws the two
children independently); the merge back gives `A` the output `(1/2, 1/2)`, its divergence from the
forgotten law lies in `(0.075, 0.076)` and the spread of the copies in `(0.73, 0.74)`. -/
theorem split_merge_witness :
    fine.IsProperLaw fineRows ∧ fine.IsPositiveLaw fineRows ∧ fine.IsSubcriticalLaw fineRows ∧
    (∀ (cut' : Bool) (γ' : fine.ProdFun), fine.IsPositiveCharge γ' →
      ∃ m' : fine.ProdFun, fine.IsShareVector m' ∧
        (fine.cutIf cut').repricedOutput γ' m' = fineRows) ∧
    ∀ (cut' : Bool) (γ' m' : fine.ProdFun), fine.IsPositiveCharge γ' → fine.IsShareVector m' →
      (fine.cutIf cut').repricedOutput γ' m' = fineRows →
      (∀ x y : Bool,
        ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
          else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation) {tree x y} =
          ENNReal.ofReal (if x = y then 173 / 500 else 77 / 500)) ∧
      (∀ (cut : Bool) (γ m : skeleton.ProdFun), skeleton.IsPositiveCharge γ →
        (skeleton.cutIf cut).IsGatedClosedShare m →
        (bif cut then skeleton.cutRepricedMeasure γ m false
            else skeleton.repricedMeasure γ m false) {tree false false} *
            (bif cut then skeleton.cutRepricedMeasure γ m false
              else skeleton.repricedMeasure γ m false) {tree true true} =
          (bif cut then skeleton.cutRepricedMeasure γ m false
              else skeleton.repricedMeasure γ m false) {tree false true} *
            (bif cut then skeleton.cutRepricedMeasure γ m false
              else skeleton.repricedMeasure γ m false) {tree true false} ∧
        (bif cut then skeleton.cutRepricedMeasure γ m false
            else skeleton.repricedMeasure γ m false) ≠
          ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
            else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)) ∧
      ∀ (cut : Bool) (γ m0 : skeleton.ProdFun), skeleton.IsPositiveCharge γ →
        skeleton.IsShareVector m0 →
        (skeleton.cutIf cut).repricedOutput γ
            (bif cut then skeleton.cutMStep γ m0
              ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
            else skeleton.mStep γ m0
              ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
          true =
          (fun _ => 1 / 2) ∧
        ENNReal.ofReal (75 / 1000) < InformationTheory.discreteRelEntropy
          ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
            else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
          (bif cut then skeleton.cutRepricedMeasure γ
              (bif cut then skeleton.cutMStep γ m0
                ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                  else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
              else skeleton.mStep γ m0
                ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                  else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
            false
            else skeleton.repricedMeasure γ
              (bif cut then skeleton.cutMStep γ m0
                ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                  else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
              else skeleton.mStep γ m0
                ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                  else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
            false) ∧
        InformationTheory.discreteRelEntropy
            ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
              else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
            (bif cut then skeleton.cutRepricedMeasure γ
                (bif cut then skeleton.cutMStep γ m0
                  ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                    else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
                else skeleton.mStep γ m0
                  ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                    else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
              false
              else skeleton.repricedMeasure γ
                (bif cut then skeleton.cutMStep γ m0
                  ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                    else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
                else skeleton.mStep γ m0
                  ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                    else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
              false) <
          ENNReal.ofReal (76 / 1000) ∧
        ENNReal.ofReal (73 / 100) <
          ∑ R', ENNReal.ofReal (fine.treeLawVisitation fineRows ⟨false, ()⟩ R') *
            ∑ p : skeleton.Production (refinement.vmap R'),
              InformationTheory.klTerm (refinement.fiberCount fineRows R' p)
                ((skeleton.cutIf cut).repricedOutput γ
                  (bif cut then skeleton.cutMStep γ m0
                    ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                      else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
                  else skeleton.mStep γ m0
                    ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                      else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
                  (refinement.vmap R') p) ∧
        ∑ R', ENNReal.ofReal (fine.treeLawVisitation fineRows ⟨false, ()⟩ R') *
            ∑ p : skeleton.Production (refinement.vmap R'),
              InformationTheory.klTerm (refinement.fiberCount fineRows R' p)
                ((skeleton.cutIf cut).repricedOutput γ
                  (bif cut then skeleton.cutMStep γ m0
                    ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                      else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation)
                  else skeleton.mStep γ m0
                    ((bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
                      else fine.repricedMeasure γ' m' ⟨false, ()⟩).map refinement.forgetDerivation))
                  (refinement.vmap R') p) <
          ENNReal.ofReal (74 / 100) := by
  refine ⟨fineRows_isProperLaw, fineRows_pos, fineRows_isSubcriticalLaw,
    fun cut' γ' hγ' => exists_isShareVector_repricedOutput_eq cut' hγ',
    fun cut' γ' m' hγ' hm' hout => ⟨forgotten_singleton cut' γ' hout,
      fun cut γ m hγ hm => ⟨arm_repricedMeasure_prod_eq cut hγ hm,
        arm_repricedMeasure_ne_forgotten cut hγ hm cut' γ' hout⟩,
      fun cut γ m0 hγ hm0 => ?_⟩⟩
  obtain ⟨hk1, hk2⟩ := kl_bounds
  obtain ⟨hs1, hs2⟩ := spread_bounds
  rw [discreteRelEntropy_mergeBack cut' hγ' hm' hout cut hγ hm0,
    spread_mergeBack cut' hγ' hm' hout cut hγ hm0]
  refine ⟨funext fun p => ?_, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hk1,
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hk2,
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hs1,
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hs2⟩
  rw [mergeBack_repricedOutput cut' hγ' hm' hout cut hγ hm0 true p]
  rfl

end SplitMergeWitness

end PricedGrammars

/-! ### The fit after the merge back -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace SplitMergeWitness

open Skeleton ReplicatingDuplication ReplicatingAnnotation GrammarCoarsening

/-- A production of `A` is counted in `tree x y` once for each child that applies it, and the
production of `s` once. -/
theorem useCount_tree (x y : Bool) :
    (tree x y).useCount ⟨false, ()⟩ = 1 ∧
      ∀ z : Bool, (tree x y).useCount ⟨true, z⟩ =
        (if x = z then 1 else 0) + if y = z then 1 else 0 := by
  classical
  have hu : (tree x y).uses =
      ⟨false, ()⟩ ::ₘ ({⟨true, x⟩, ⟨true, y⟩} : Multiset (Σ T : Bool, skeleton.Production T)) := by
    cases x <;> cases y <;> rfl
  have h1 : ∀ a z : Bool, ((⟨true, z⟩ : Σ T : Bool, skeleton.Production T) = ⟨true, a⟩) ↔ a = z :=
    fun a z => ⟨fun h => (eq_of_heq (Sigma.mk.inj h).2).symm, fun h => by rw [h]⟩
  have h2 : ∀ a : Bool, (⟨false, ()⟩ : Σ T : Bool, skeleton.Production T) ≠ ⟨true, a⟩ :=
    fun a h => Bool.false_ne_true (Sigma.mk.inj h).1
  have key : ∀ {α : Type} [DecidableEq α] (o a b : α), o ≠ a → o ≠ b →
      (o ::ₘ ({a, b} : Multiset α)).count o = 1 ∧ ∀ c, c ≠ o →
        (o ::ₘ ({a, b} : Multiset α)).count c =
          (if c = a then 1 else 0) + if c = b then 1 else 0 := by
    intro α _ o a b ha hb
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Multiset.count_cons_self, Multiset.insert_eq_cons, Multiset.count_cons_of_ne ha,
        Multiset.count_singleton, if_neg hb]
    · rw [Multiset.count_cons_of_ne hc, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton, add_comm]
  have hk := key (α := Σ T : Bool, skeleton.Production T) ⟨false, ()⟩ ⟨true, x⟩ ⟨true, y⟩
    (h2 x) (h2 y)
  unfold Derivation.useCount
  rw [hu]
  refine ⟨?_, fun z => ?_⟩
  · convert hk.1
  · have h := hk.2 ⟨true, z⟩ (h2 z).symm
    simp only [h1] at h
    convert h

/-- The expected use of a production under a law on the derivations from `s`, summed over the four
derivations. -/
theorem lintegral_productionCount (q : Measure (skeleton.Derivation false)) {R : Bool}
    (p : skeleton.Production R) :
    ∫⁻ τ, DerivationLaw.derivProductionCount skeleton p τ ∂q =
      ∑ x : Bool, ∑ y : Bool, ((tree x y).useCount ⟨R, p⟩ : ℝ≥0∞) * q {tree x y} := by
  rw [lintegral_countable', ← treeEquiv.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← VisitationNeumann.useCount_cast]
  rfl

/-- **The law that gives the two agreeing derivations a half each uses every production once.** -/
theorem expectedCountsUnder_agree {q : Measure (skeleton.Derivation false)}
    (hq : ∀ x y, q {tree x y} = if x = y then 2⁻¹ else 0) :
    skeleton.expectedCountsUnder q = fun _ _ => 1 := by
  funext R p
  rw [expectedCountsUnder_apply, lintegral_productionCount]
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hs : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  cases R
  · have hp : p = () := rfl
    simp only [hp, (useCount_tree _ _).1, hq, Fintype.sum_bool]
    simp [hs]
  · simp only [(useCount_tree _ _).2 p, hq, Fintype.sum_bool]
    cases (show Bool from p) <;> simp [one_add_one_eq_two, h2]

/-- The maximisation step at a probability law of finite mean size using every production once gives
every production of a rule the same row, on either arm, at a positive charge with base shares a
share vector. -/
theorem arm_mStep_repricedOutput {q : Measure (skeleton.Derivation false)} [IsProbabilityMeasure q]
    (hfin : skeleton.HasFiniteMeanSize q)
    (hN : skeleton.expectedCountsUnder q = fun _ _ => 1) (cut : Bool) {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {m0 : skeleton.ProdFun} (hm0 : skeleton.IsShareVector m0)
    (R : Bool) (p : skeleton.Production R) :
    (skeleton.cutIf cut).repricedOutput γ
      (bif cut then skeleton.cutMStep γ m0 q else skeleton.mStep γ m0 q) R p =
        1 / skeleton.n R := by
  have hmass : skeleton.ruleMass (skeleton.expectedCountsUnder q) R = skeleton.n R := by
    rw [hN, ruleMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rfl
  have hpos : (0 : ℝ) < skeleton.n R := by
    exact_mod_cast skeleton.n_pos R
  refine (repricedOutput_mStep skeleton false γ (skeleton_isAdmissibleGrammar hγ) cut hm0 q hfin R
    (hmass ▸ hpos) p).trans ?_
  rw [← hmass, hN]

/-- At a positive charge and a gated closed share vector of the coarse grammar the row at `s` is `1`
and the rows at `A` are nonnegative with sum `1`. -/
theorem repricedOutput_rows (cut : Bool) {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {m : skeleton.ProdFun}
    (hm : (skeleton.cutIf cut).IsGatedClosedShare m) :
    (skeleton.cutIf cut).repricedOutput γ m false () = 1 ∧
      0 ≤ (skeleton.cutIf cut).repricedOutput γ m true false ∧
      0 ≤ (skeleton.cutIf cut).repricedOutput γ m true true ∧
      (skeleton.cutIf cut).repricedOutput γ m true false +
        (skeleton.cutIf cut).repricedOutput γ m true true = 1 := by
  have hP := (skeleton.repricedOutput_pricing_of_isGatedClosedShare
    (skeleton_isAdmissibleGrammar hγ) cut hm).2.2.1
  refine ⟨?_, hP.1 _ _, hP.1 _ _, ?_⟩
  · have h := hP.2 false
    exact (Fintype.sum_unique (ι := Unit)
      fun p => (skeleton.cutIf cut).repricedOutput γ m false p).symm.trans h
  · have h := hP.2 true
    exact (add_comm _ _).trans ((Fintype.sum_bool
      fun p : Bool => (skeleton.cutIf cut).repricedOutput γ m true p).symm.trans h)

/-- **The merge back lowers the fit on completely seen derivations.** Let the output of a share
vector `m'` of the annotated grammar, at a positive charge on either arm, be the witness law, and
let every derivation from `s` be observed exactly, in the proportions `173/500` (the children agree)
and `77/500` (they differ). Then, at every positive charge of the coarse grammar, on either arm, at
every base share vector, the round on the coarse grammar at the forgotten posterior has the fit
`1/4`, strictly below the fit of `m'` on the fibre data. -/
theorem mergeBack_fit_lt_of_complete (cut cut' : Bool) {γ' : fine.ProdFun}
    (hγ' : fine.IsPositiveCharge γ') {m' : fine.ProdFun} (hm' : fine.IsShareVector m')
    (hout : (fine.cutIf cut').repricedOutput γ' m' = fineRows) {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {m0 : skeleton.ProdFun} (hm0 : skeleton.IsShareVector m0)
    (d : skeleton.ObservationData false) (e : Fin d.size ≃ Bool × Bool)
    (hobs : ∀ i, (d.obs i).carrier = {tree (e i).1 (e i).2})
    (hw : ∀ i, d.weight i = if (e i).1 = (e i).2 then 173 / 500 else 77 / 500) :
    let q := ((refinement.fiberData d).posteriorMix (bif cut' then
      fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else fine.repricedMeasure γ' m' ⟨false, ()⟩)).map refinement.forgetDerivation
    let mb := bif cut then skeleton.cutMStep γ m0 q else skeleton.mStep γ m0 q
    (bif cut then skeleton.cutEmLikelihood γ d mb else skeleton.emLikelihood γ d mb) = 1 / 4 ∧
      1 / 4 < bif cut' then fine.cutEmLikelihood γ' (refinement.fiberData d) m'
        else fine.emLikelihood γ' (refinement.fiberData d) m' := by
  intro q mb
  set ν := bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
    else fine.repricedMeasure γ' m' ⟨false, ()⟩ with hν
  set μ := ν.map refinement.forgetDerivation with hμ
  have hμs : ∀ x y, μ {tree x y} = ENNReal.ofReal (if x = y then 173 / 500 else 77 / 500) :=
    forgotten_singleton cut' γ' hout
  obtain ⟨hμ1, hμ2⟩ := forgotten_isProbabilityMeasure_hasFiniteMeanSize cut' hγ' hm'
  -- the forgotten posterior is the forgotten law
  have hq : q = μ := by
    change ((refinement.fiberData d).posteriorMix ν).map refinement.forgetDerivation = μ
    rw [refinement.map_posteriorMix_fiberData, ObservationData.posteriorMix_eq]
    refine Measure.ext_of_singleton fun τ => ?_
    obtain ⟨x, y, rfl⟩ := eq_tree τ
    rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single (e.symm (x, y))]
    · have hpos : μ {tree x y} ≠ 0 := by
        rw [hμs]; split_ifs <;> simp
      have hc : (d.obs (e.symm (x, y))).carrier = {tree x y} := by rw [hobs]; simp
      rw [← hμ, hc, cond_singleton_eq_dirac μ hpos (measure_ne_top μ _), Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one, hw, hμs]
      simp
    · intro i _ hi
      have hne : tree (e i).1 (e i).2 ≠ tree x y := fun h => by
        obtain ⟨h1, h2⟩ := tree_injective h
        exact hi (by rw [← h1, ← h2]; simp)
      have hpos : μ {tree (e i).1 (e i).2} ≠ 0 := by
        rw [hμs]; split_ifs <;> simp
      rw [← hμ, hobs, cond_singleton_eq_dirac μ hpos (measure_ne_top μ _), Measure.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simpa using hne),
        smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hmbout : ∀ R p, (skeleton.cutIf cut).repricedOutput γ mb R p = 1 / skeleton.n R := by
    change ∀ R p, (skeleton.cutIf cut).repricedOutput γ
      (bif cut then skeleton.cutMStep γ m0 q else skeleton.mStep γ m0 q) R p = _
    rw [hq]
    exact arm_mStep_repricedOutput hμ2 (expectedCountsUnder_forgotten cut' hγ' hm' hout) cut hγ hm0
  have hmbg : (skeleton.cutIf cut).IsGatedClosedShare mb := by
    change (skeleton.cutIf cut).IsGatedClosedShare
      (bif cut then skeleton.cutMStep γ m0 q else skeleton.mStep γ m0 q)
    rw [hq]
    exact skeleton.isGatedClosedShare_mStep false γ (skeleton_isAdmissibleGrammar hγ) cut hm0 μ hμ2
  constructor
  · rw [arm_emLikelihood_eq_observationLikelihood, ← arm_repricedMeasure_eq_rowsMeasure,
      ObservationData.observationLikelihood_eq]
    simp_rw [hobs, arm_repricedMeasure_tree cut hγ hmbg]
    have h1 : (skeleton.cutIf cut).repricedOutput γ mb false () = 1 :=
      (hmbout false ()).trans (by norm_num [n, skeleton])
    have h2 : ∀ x, (skeleton.cutIf cut).repricedOutput γ mb true x = 1 / 2 := fun x =>
      (hmbout true x).trans (by norm_num [n, skeleton])
    have h3 : ∀ x y, (skeleton.cutIf cut).repricedOutput γ mb false () *
        ((skeleton.cutIf cut).repricedOutput γ mb true x *
          (skeleton.cutIf cut).repricedOutput γ mb true y) = 1 * (1 / 2 * (1 / 2)) := fun x y =>
      congrArg₂ (· * ·) h1 (congrArg₂ (· * ·) (h2 x) (h2 y))
    refine (Finset.prod_congr rfl fun i _ => congrArg
      (fun z => (ENNReal.ofReal z).toReal ^ d.weight i) (h3 _ _)).trans ?_
    rw [ENNReal.toReal_ofReal (by norm_num)]
    refine (ShareEMWitness.prod_rpow_weight d (by norm_num)).trans (by norm_num)
  · rw [arm_emLikelihood_eq_observationLikelihood, ← arm_repricedMeasure_eq_rowsMeasure, ← hν,
      refinement.observationLikelihood_fiberData, ObservationData.observationLikelihood_eq, ← hμ]
    have hre : ∏ i, (μ (d.obs i).carrier).toReal ^ d.weight i =
        ∏ xy : Bool × Bool, (if xy.1 = xy.2 then (173 / 500 : ℝ) else 77 / 500) ^
          (if xy.1 = xy.2 then (173 / 500 : ℝ) else 77 / 500) := by
      rw [← e.prod_comp]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hobs, hμs, hw, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
    rw [hre, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false]
    have ha : (0 : ℝ) < (173 / 500) ^ (173 / 500 : ℝ) := by positivity
    have hb : (0 : ℝ) < (77 / 500) ^ (77 / 500 : ℝ) := by positivity
    rw [← Real.log_lt_log_iff (by norm_num) (by positivity),
      Real.log_mul (mul_pos ha hb).ne' (mul_pos hb ha).ne', Real.log_mul ha.ne' hb.ne',
      Real.log_mul hb.ne' ha.ne', Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
    have h4 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
    have h1 : Real.log (173 / 125) = Real.log (173 / 500) + Real.log 4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log (77 / 125) = Real.log (77 / 500) + Real.log 4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hk := kl_bounds.1
    rw [h1, h2] at hk
    rw [h4]
    linarith

/-- The observation "the children agree" is the set of the derivations whose two
children apply the same production. -/
theorem mem_agree_iff (x y : Bool) :
    tree x y ∈ ({tree false false, tree true true} : Set (skeleton.Derivation false)) ↔ x = y := by
  constructor
  · rintro (h | h)
    · obtain ⟨h1, h2⟩ := tree_injective h; rw [h1, h2]
    · obtain ⟨h1, h2⟩ := tree_injective h; rw [h1, h2]
  · rintro rfl
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **The fit of the observation "the children agree"** at a gated closed share vector of the
coarse grammar, on either arm, at a positive charge: the sum of the squares of its row at `A`. -/
theorem arm_emLikelihood_agree (cut : Bool) {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {m : skeleton.ProdFun}
    (hm : (skeleton.cutIf cut).IsGatedClosedShare m) (d : skeleton.ObservationData false)
    (hobs : ∀ i, (d.obs i).carrier = {tree false false, tree true true}) :
    (bif cut then skeleton.cutEmLikelihood γ d m else skeleton.emLikelihood γ d m) =
      (skeleton.cutIf cut).repricedOutput γ m true false ^ 2 +
        (skeleton.cutIf cut).repricedOutput γ m true true ^ 2 := by
  obtain ⟨h1, h2, h3, -⟩ := repricedOutput_rows cut hγ hm
  rw [arm_emLikelihood_eq_observationLikelihood, ← arm_repricedMeasure_eq_rowsMeasure,
    ObservationData.observationLikelihood_eq]
  have hne : tree false false ≠ tree true true := fun h =>
    Bool.false_ne_true (tree_injective h).1
  have hO : ((bif cut then skeleton.cutRepricedMeasure γ m false
      else skeleton.repricedMeasure γ m false) {tree false false, tree true true}).toReal =
      (skeleton.cutIf cut).repricedOutput γ m true false ^ 2 +
        (skeleton.cutIf cut).repricedOutput γ m true true ^ 2 := by
    rw [Set.insert_eq, measure_union (Set.disjoint_singleton.2 hne) MeasurableSet.of_discrete,
      arm_repricedMeasure_tree cut hγ hm, arm_repricedMeasure_tree cut hγ hm, h1, one_mul, one_mul,
      ← ENNReal.ofReal_add (mul_nonneg h2 h2) (mul_nonneg h3 h3), ENNReal.toReal_ofReal
        (add_nonneg (mul_nonneg h2 h2) (mul_nonneg h3 h3))]
    ring
  simp_rw [hobs, hO]
  exact ShareEMWitness.prod_rpow_weight d (by positivity)

/-- **The merge back can give the lowest fit of the coarse grammar.** Let the output of a share
vector `m'` of the annotated grammar, at a positive charge on either arm, be the witness law, and
let every observation be "the children agree" (the two derivations `tree a a` and `tree a′ a′`).
Then the fit of `m'` on the fibre data is `173/250`. At every positive charge of the coarse
grammar, on either arm, at every base share vector, the round on the coarse grammar at the forgotten
posterior gives `A` the output `(1/2, 1/2)` and has the fit `1/2`; and every gated closed share
vector of the coarse grammar has a fit of at least `1/2`, with equality only when its output at `A`
is `(1/2, 1/2)`. -/
theorem mergeBack_fit_lt_of_agree (cut cut' : Bool) {γ' : fine.ProdFun}
    (hγ' : fine.IsPositiveCharge γ') {m' : fine.ProdFun} (hm' : fine.IsShareVector m')
    (hout : (fine.cutIf cut').repricedOutput γ' m' = fineRows) {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {m0 : skeleton.ProdFun} (hm0 : skeleton.IsShareVector m0)
    (d : skeleton.ObservationData false)
    (hobs : ∀ i, (d.obs i).carrier = {tree false false, tree true true}) :
    let q := ((refinement.fiberData d).posteriorMix (bif cut' then
      fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
        else fine.repricedMeasure γ' m' ⟨false, ()⟩)).map refinement.forgetDerivation
    let mb := bif cut then skeleton.cutMStep γ m0 q else skeleton.mStep γ m0 q
    (bif cut' then fine.cutEmLikelihood γ' (refinement.fiberData d) m'
        else fine.emLikelihood γ' (refinement.fiberData d) m') = 173 / 250 ∧
      (∀ x : Bool, (skeleton.cutIf cut).repricedOutput γ mb true x = 1 / 2) ∧
      (bif cut then skeleton.cutEmLikelihood γ d mb else skeleton.emLikelihood γ d mb) = 1 / 2 ∧
      ∀ m : skeleton.ProdFun, (skeleton.cutIf cut).IsGatedClosedShare m →
        1 / 2 ≤ (bif cut then skeleton.cutEmLikelihood γ d m else skeleton.emLikelihood γ d m) ∧
        ((bif cut then skeleton.cutEmLikelihood γ d m else skeleton.emLikelihood γ d m) = 1 / 2 →
          ∀ x : Bool, (skeleton.cutIf cut).repricedOutput γ m true x = 1 / 2) := by
  intro q mb
  set ν := bif cut' then fine.cutRepricedMeasure γ' m' ⟨false, ()⟩
    else fine.repricedMeasure γ' m' ⟨false, ()⟩ with hν
  set μ := ν.map refinement.forgetDerivation with hμ
  have hμs : ∀ x y, μ {tree x y} = ENNReal.ofReal (if x = y then 173 / 500 else 77 / 500) :=
    forgotten_singleton cut' γ' hout
  obtain ⟨hμ1, hμ2⟩ := forgotten_isProbabilityMeasure_hasFiniteMeanSize cut' hγ' hm'
  set O : Set (skeleton.Derivation false) := {tree false false, tree true true} with hOdef
  have hne : tree false false ≠ tree true true := fun h =>
    Bool.false_ne_true (tree_injective h).1
  have hμO : μ O = ENNReal.ofReal (173 / 250) := by
    rw [hOdef, Set.insert_eq, measure_union (Set.disjoint_singleton.2 hne)
      MeasurableSet.of_discrete, hμs, hμs, if_pos rfl, if_pos rfl,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμO0 : ∀ i, 0 < μ (d.obs i).carrier := fun i => by
    rw [hobs, hμO]; exact ENNReal.ofReal_pos.2 (by norm_num)
  -- the forgotten posterior
  have hq : q = d.posteriorMix μ := refinement.map_posteriorMix_fiberData d ν
  obtain ⟨hq1, hq2⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize d μ hμ2 hμO0
  have hqs : ∀ x y, d.posteriorMix μ {tree x y} = if x = y then 2⁻¹ else 0 := by
    intro x y
    have hterm : ∀ i, μ[|(d.obs i).carrier] {tree x y} = if x = y then 2⁻¹ else 0 := fun i => by
      rw [hobs, cond_apply MeasurableSet.of_discrete, hμO]
      split_ifs with h
      · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 ((mem_agree_iff x y).2 h)), hμs,
          if_pos h, ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num),
          show ((173 / 250 : ℝ)⁻¹ * (173 / 500)) = 2⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      · rw [Set.inter_singleton_eq_empty.2 fun hm => h ((mem_agree_iff x y).1 hm), measure_empty,
          mul_zero]
    rw [ObservationData.posteriorMix_eq, Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [Measure.smul_apply, hterm, smul_eq_mul, ← Finset.sum_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (d.weight_pos i).le, d.weight_sum,
      ENNReal.ofReal_one, one_mul]
  have hmbout : ∀ R p, (skeleton.cutIf cut).repricedOutput γ mb R p = 1 / skeleton.n R := by
    change ∀ R p, (skeleton.cutIf cut).repricedOutput γ
      (bif cut then skeleton.cutMStep γ m0 q else skeleton.mStep γ m0 q) R p = _
    rw [hq]
    exact arm_mStep_repricedOutput hq2 (expectedCountsUnder_agree hqs) cut hγ hm0
  have hmbg : (skeleton.cutIf cut).IsGatedClosedShare mb := by
    change (skeleton.cutIf cut).IsGatedClosedShare
      (bif cut then skeleton.cutMStep γ m0 q else skeleton.mStep γ m0 q)
    rw [hq]
    exact skeleton.isGatedClosedShare_mStep false γ (skeleton_isAdmissibleGrammar hγ) cut hm0 _ hq2
  have h2 : ∀ x : Bool, (skeleton.cutIf cut).repricedOutput γ mb true x = 1 / 2 := fun x =>
    (hmbout true x).trans (by norm_num [n, skeleton])
  refine ⟨?_, h2, ?_, fun m hm => ?_⟩
  · rw [arm_emLikelihood_eq_observationLikelihood, ← arm_repricedMeasure_eq_rowsMeasure, ← hν,
      refinement.observationLikelihood_fiberData, ObservationData.observationLikelihood_eq, ← hμ]
    simp_rw [hobs, hμO, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 173 / 250 by norm_num)]
    exact ShareEMWitness.prod_rpow_weight d (by norm_num)
  · rw [arm_emLikelihood_agree cut hγ hmbg d hobs, h2, h2]
    norm_num
  · obtain ⟨-, -, -, hsum⟩ := repricedOutput_rows cut hγ hm
    rw [arm_emLikelihood_agree cut hγ hm d hobs]
    set a := (skeleton.cutIf cut).repricedOutput γ m true false with ha
    set b := (skeleton.cutIf cut).repricedOutput γ m true true with hb
    refine ⟨by nlinarith [sq_nonneg (a - b)], fun h => ?_⟩
    have hab : a - b = 0 := by
      have : (a - b) ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    intro x
    cases x
    · rw [← ha]; linarith
    · rw [← hb]; linarith

end SplitMergeWitness

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringMeasureDecomposition
public import PricedGrammars.DerivationLaw.Entropy.SiblingInformation
public import PricedGrammars.StructureChange.ReplicatingAnnotation
public import PricedGrammars.StructureChange.ReplicatingWitnesses
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.Classical.InformationTheory.KullbackLeiblerDiscrete
import PricedGrammars.DerivationLaw.BranchingProcess.SiblingIndependenceMasses
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.ReplicatingDerivationCount

/-!
# Annotating a rule buys dependence between siblings

On the grammar `s → ⟨R⟩⟨R⟩`, `R → a | a'`, every priced law draws the two children of `s`
independently: the production applied at one child says nothing about the production applied at
the other. Give `R` two values, so that the annotated grammar has four productions
`s → ⟨R_j⟩⟨R_k⟩`, one per pair of child values, and two copies `R_1`, `R_2` of `R`. The rows

* `(.45, .05, .05, .45)` at the start copy, on the pairs `(1,1), (1,2), (2,1), (2,2)`;
* `(.9, .1)` for `R_1 → a | a'` and `(.1, .9)` for `R_2 → a | a'`

are strictly positive, proper and subcritical, so they are the pricing output of exactly one share
vector at every positive charge of the annotated grammar. Forgetting the values carries their
derivation law to a law on the derivations of the original grammar in which the two children
apply the same production with probability `.378 + .378`: the joint law of the two child
productions is `189/500` on the diagonal and `61/500` off it, each marginal is `1/2`, and the
mutual information between the two siblings is
`(189/250)·log(189/125) + (61/250)·log(61/125) ≈ 0.13750` nats. Every derivation law of proper
rows on the original grammar has sibling mutual information zero, so the forgotten law is the
pricing output of no share vector there: the annotation bought a dependence the unannotated
grammar cannot express.

## Main definitions

* `AnnotatedSiblingWitness.skeleton`, `values`, `annotated` — the grammar, the values and the
  annotated grammar (the replicating duplication).
* `AnnotatedSiblingWitness.childProd`, `child` — the production applied at a child of the root,
  as a real number.
* `AnnotatedSiblingWitness.forgetStart` — forgetting the values of a derivation from the start
  copy.

## Main results

* `AnnotatedSiblingWitness.map_pair_eq` — the joint law of the two child productions under the
  forgotten law.
* `AnnotatedSiblingWitness.map_child` — each child production is uniform on `{0, 1}`.
* `AnnotatedSiblingWitness.siblingMutualInfo_forget`, `miValue_bounds` — the sibling mutual
  information of the forgotten law, and `0.1374 < MI < 0.1376`.
* `AnnotatedSiblingWitness.annotated_sibling_witness` — everything in one statement, with the
  uniqueness of the share vector and the vanishing of the sibling mutual information under every
  pricing of the original grammar.

## Modeling decisions

* **The rows are read, not built.** The law of the annotated grammar is any assignment `Q` equal
  to the stated rows; that it is the pricing output of one share vector at every positive charge
  is the chart bijection (`existsUnique_chart_eq_of_isSubcriticalLaw`), applied to the
  annotated grammar, which is productive because the original grammar is.
* **The forgotten law is computed by the root split.** The derivation law at the start copy is
  the mixture, over its four productions, of the product of the laws of the two children
  (`derivationMeasure_eq_sum_map`); the two children are independent under that product, and
  each child's production is `.9`/`.1` by its copy. The dependence comes only from mixing over
  the start row.
* **The mutual information is Mathlib's `klDiv`** of the joint law from the product of the
  marginals, evaluated on the four points `{0, 1}²` by the finite-support formula
  `InformationTheory.klDiv_finsetSum_ofReal_smul_dirac`; the logarithms are bracketed by partial
  sums of the series of `log (1 - x)` and the bounds on `log 2`.
* **Sibling independence of every priced law** is proved in another module
  (`siblingMutualInfo_derivationMeasure`, `ne_derivationMeasure_of_siblingMutualInfo_pos`) and used
  at the proper rows `chart γ m` (`ChargedChartBijection.chart_mem`).

## Scope

One concrete grammar and one concrete law, a labelled witness: the statement is that an
annotation CAN buy sibling dependence, not a bound on how much. The selection is the pre-order
first node applying `s → ⟨R⟩⟨R⟩`, which is the root; the statistic of a child is the index of
the production it applies.

## Tags

annotation, replicating duplication, sibling mutual information, forgetting map, witness,
Kullback–Leibler divergence
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace AnnotatedSiblingWitness

open Skeleton ReplicatingDuplication ReplicatingAnnotation

/-- The skeleton `s → ⟨R⟩⟨R⟩`, `R → a | a'`: rules `s = 0`, `R = 1`; the one production of `s`
references `R` twice, the two productions of `R` are terminal. -/
def skeleton : Skeleton (Fin 2) where
  Production R := Fin (![1, 2] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R _ S := if R = 0 ∧ S = 1 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The values: one at `s`, two at `R` — the same value sets as the replica-pair witness. -/
abbrev values : Fin 2 → Type := ReplicatingWitnesses.replicaPairValues

/-- The annotated grammar: the replicating duplication of `skeleton` by `values`. -/
abbrev annotated : Skeleton (Σ R : Fin 2, values R) :=
  ReplicatingDuplication.replicateGraph skeleton values

/-- The production `s → ⟨R⟩⟨R⟩`. -/
def startProd : skeleton.Production 0 := (0 : Fin 1)

/-- The reference `(R, k)` of `s → ⟨R⟩⟨R⟩`. -/
def ref (k : Fin 2) :
    Σ S : Fin 2, Fin (skeleton.mult 0 startProd S) :=
  ⟨1, k⟩

/-- The index of the production applied at the root of a sub-derivation, as a real number. -/
def childProd : (Σ T : Fin 2, skeleton.Derivation T) → ℝ
  | ⟨T, .node q _⟩ => (((show Fin (![1, 2] T) from q) : ℕ) : ℝ)

/-- The production applied at the child at reference `(R, k)` of the root. -/
noncomputable def child (k : Fin 2) : skeleton.Derivation 0 → ℝ :=
  fun τ => childProd (skeleton.selectedChild
    (skeleton.preorderSelection 0 startProd) (ref k) τ)

/-! ### The skeleton and its annotation -/

/-- The skeleton `s → ⟨R⟩⟨R⟩`, `R → a | a'` is productive. -/
theorem skeleton_productive : skeleton.Productive := by
  have h1 : skeleton.IsProductive 1 :=
    .step (0 : Fin 2) fun S hS => absurd hS (by simp [skeleton])
  intro R
  fin_cases R
  · refine .step startProd fun S hS => ?_
    fin_cases S
    · exact absurd hS (by simp [skeleton])
    · exact h1
  · exact h1

/-- The value tuple on the children of a production of `s` sending the first child to `a` and
the second to `b`. -/
def tuple {p : skeleton.Production 0} (a b : Fin 2) : ValueTuple skeleton values p :=
  fun x => Fin.ofNat _ (if (x.2 : ℕ) = 0 then (a : ℕ) else b)

/-- For every two values `j`, `k` of `R`, the start copy in the annotated grammar of `s → ⟨R⟩⟨R⟩`,
`R → a | a'` has a production referencing exactly the copies `⟨R, j⟩` and `⟨R, k⟩`. -/
theorem exists_production_mult (j k : values 1) : ∃ e : annotated.Production ⟨0, 0⟩,
    ∀ S, annotated.mult ⟨0, 0⟩ e S =
      (if S = ⟨1, j⟩ then 1 else 0) + (if S = ⟨1, k⟩ then 1 else 0) := by
  refine ⟨⟨startProd, tuple j k⟩, ?_⟩
  revert j k
  decide

/-- The productions of a copy of `s` are read by the values of their two children. -/
def startProductionEquiv (j : values 0) : annotated.Production ⟨0, j⟩ ≃ Fin 2 × Fin 2 where
  toFun e := (e.2 ⟨1, (0 : Fin 2)⟩, e.2 ⟨1, (1 : Fin 2)⟩)
  invFun ab := ⟨startProd, tuple ab.1 ab.2⟩
  left_inv := by
    rintro ⟨p, c⟩
    obtain rfl : p = startProd := Subsingleton.elim (α := Fin 1) _ _
    refine Sigma.ext rfl (heq_of_eq (funext fun x => ?_))
    obtain ⟨S, i⟩ := x
    fin_cases S
    · exact absurd i.isLt (by simp [skeleton])
    · fin_cases i <;> exact Fin.ext (Nat.mod_eq_of_lt (c _).isLt)
  right_inv := by
    intro ab
    revert j ab
    decide

/-- The productions of a copy of `R` are the productions of `R`. -/
def childProductionEquiv (v : values 1) : annotated.Production ⟨1, v⟩ ≃ Fin 2 where
  toFun e := e.1
  invFun q := ⟨q, fun x => absurd x.2.isLt (by simp [skeleton])⟩
  left_inv := by
    rintro ⟨q, c⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun x => absurd x.2.isLt (by simp [skeleton])))
  right_inv _ := rfl

/-- Every rule of the annotated grammar is a copy of `s` or a copy of `R`. -/
theorem forall_rule {P : (Σ R : Fin 2, values R) → Prop} (h0 : ∀ j, P ⟨0, j⟩)
    (h1 : ∀ v, P ⟨1, v⟩) : ∀ x, P x := by
  rintro ⟨R, j⟩
  fin_cases R
  exacts [h0 j, h1 j]

/-! ### The law -/

/-- The row of a copy `⟨R, v⟩`: `.9` on the production of index `v`, `.1` on the other. -/
noncomputable def rowR (v q : Fin 2) : ℝ := if (q : ℕ) = (v : ℕ) then 9 / 10 else 1 / 10

/-- The row of the start copy, read by the values `a`, `b` of the two children: `.45` when they
agree, `.05` when they differ. -/
noncomputable def rowS (a b : Fin 2) : ℝ := if a = b then 9 / 20 else 1 / 20

/-- In the annotated grammar of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, the start copy's production whose two
children have the values `a`, `b` references some copy of `R` twice exactly when `a = b`. -/
theorem exists_mult_eq_two_iff (j : values 0) (a b : Fin 2) :
    (∃ v : values 1, annotated.mult ⟨0, j⟩ ⟨startProd, tuple a b⟩ ⟨1, v⟩ = 2) ↔ a = b := by
  revert j a b
  decide

variable (Q : annotated.ProdFun)
  (hQs : ∀ (j : values 0) (e : annotated.Production ⟨0, j⟩),
    Q ⟨0, j⟩ e =
      if ∃ v : values 1, annotated.mult ⟨0, j⟩ e ⟨1, v⟩ = 2 then 9 / 20 else 1 / 20)
  (hQR : ∀ (v : values 1) (e : annotated.Production ⟨1, v⟩),
    Q ⟨1, v⟩ e = if ((show Fin 2 from e.1) : ℕ) = (v : ℕ) then 9 / 10 else 1 / 10)

include hQs in
/-- The start row of the annotated grammar, read through the child values. Here `Q` has the rows
`(.45, .05, .05, .45)` at the start copy. -/
theorem Q_start (j : values 0) (a b : Fin 2) :
    Q ⟨0, j⟩ ((startProductionEquiv j).symm (a, b)) = rowS a b := by
  rw [hQs]
  exact if_congr (exists_mult_eq_two_iff j a b) rfl rfl

include hQs hQR in
/-- The law is strictly positive. Here `Q`, on the annotated grammar of `s → ⟨R⟩⟨R⟩`, `R → a | a'`,
has the rows `(.45, .05, .05, .45)` at the start copy and `(.9, .1)`, `(.1, .9)` at the two copies
of `R`. -/
theorem isPositiveLaw : annotated.IsPositiveLaw Q := by
  refine forall_rule (fun j e => ?_) (fun v e => ?_)
  · rw [hQs]
    split_ifs <;> norm_num
  · rw [hQR]
    split_ifs <;> norm_num

include hQs hQR in
/-- The law is proper: every row sums to one. Here `Q`, on the annotated grammar of `s → ⟨R⟩⟨R⟩`,
`R → a | a'`, has the rows `(.45, .05, .05, .45)` at the start copy and `(.9, .1)`, `(.1, .9)` at
the two copies of `R`. -/
theorem isProperLaw : annotated.IsProperLaw Q := by
  refine ⟨fun R p => (isPositiveLaw Q hQs hQR R p).le, forall_rule (fun j => ?_) fun v => ?_⟩
  · rw [← (startProductionEquiv j).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Q_start Q hQs, rowS, Fin.sum_univ_two]
    norm_num
  · rw [← (childProductionEquiv v).symm.sum_comp]
    simp only [show ∀ q, Q ⟨1, v⟩ ((childProductionEquiv v).symm q) = rowR v q from fun q => hQR v
        _,
      rowR, Fin.sum_univ_two]
    fin_cases v <;> norm_num

/-- The weights of the subcriticality certificate: `3` at the start copy, `1` at the copies of
`R`. -/
def certWeight (x : Σ R : Fin 2, values R) : ℕ := if x.1 = 0 then 3 else 1

/-- The child count, weighted by `certWeight`, of every production of the annotated grammar of
`s → ⟨R⟩⟨R⟩`, `R → a | a'`: `2` at the start copy, `0` at the copies of `R`. -/
theorem sum_mult_certWeight (x : Σ R : Fin 2, values R) (e : annotated.Production x) :
    ∑ y, annotated.mult x e y * certWeight y = if x.1 = 0 then 2 else 0 := by
  revert x e
  decide

include hQs hQR in
/-- The law is subcritical: the mean matrix strictly decreases the certificate weights. Here `Q`, on
the annotated grammar of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, has the rows `(.45, .05, .05, .45)` at the
start copy and `(.9, .1)`, `(.1, .9)` at the two copies of `R`. -/
theorem isSubcriticalLaw : annotated.IsSubcriticalLaw Q := by
  have hP := isProperLaw Q hQs hQR
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt hP.1 (d := fun x => (certWeight x : ℝ))
    (fun x => by unfold certWeight; split_ifs <;> norm_num) fun x => ?_
  have hrow : ∀ e : annotated.Production x, ∑ y, (annotated.mult x e y : ℝ) * (certWeight y : ℝ) =
      if x.1 = 0 then 2 else 0 := by
    intro e
    have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_mult_certWeight x e)
    push_cast at h
    rw [h]
  have hmul : (annotated.meanMatrix Q).mulVec (fun y => (certWeight y : ℝ)) x =
      ∑ e : annotated.Production x, Q x e * ∑ y, (annotated.mult x e y : ℝ) * (certWeight y : ℝ)
          := by
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hmul]
  simp only [hrow]
  have hsum : ∑ e : annotated.Production x, Q x e = 1 :=
    hP.2 x
  rw [← Finset.sum_mul, hsum, one_mul]
  unfold certWeight
  split_ifs <;> norm_num

/-! ### Reading the children of the root -/

/-- At a derivation from `s` of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, the reading of the child at reference
`(R, k)` is the production it applies. -/
theorem child_node (ch : ∀ S, Fin (skeleton.mult 0 startProd S) → skeleton.Derivation S)
    (k : Fin 2) : child k (.node startProd ch) = childProd ⟨1, ch 1 k⟩ := by
  unfold child
  rw [selectedChild_eq_of_subAt skeleton (skeleton.preorderSelection 0 startProd) (ref k)
    (a := []) ?_ (Derivation.subAt_nil _)]
  · rfl
  · rw [preorderSelection_select, Derivation.preorderFirst_node, if_pos rfl]

/-- Forgetting the values of a derivation assembled at the start copy of the annotated grammar of
`s → ⟨R⟩⟨R⟩`, `R → a | a'`, the child at reference `(R, k)` is the forgotten child at the matching
reference of the annotated production. -/
theorem child_forget_assemble (e : annotated.Production ⟨0, 0⟩)
    (b : (z : Σ y : (Σ R : Fin 2, values R), Fin (annotated.mult ⟨0, 0⟩ e y)) →
      annotated.Derivation z.1) (k : Fin 2) :
    child k ((eraseCoarsening skeleton values).forget ⟨0, 0⟩ (assembleNode e b)) =
      childProd ⟨_, eraseValues (b (occEquiv (0 : values 0) e.2 ⟨1, k⟩))⟩ := by
  rw [forget_eraseCoarsening]
  obtain ⟨p, c⟩ := e
  obtain rfl : p = startProd := Subsingleton.elim (α := Fin 1) _ _
  exact child_node _ k

/-! ### The forgotten law -/

/-- Forgetting the values of a derivation from the start copy, read as a derivation from `s`. -/
noncomputable def forgetStart : annotated.Derivation ⟨0, 0⟩ → skeleton.Derivation 0 :=
  (eraseCoarsening skeleton values).forget ⟨0, 0⟩

/-- The law of the production index at a copy `⟨R, v⟩`: mass `.9` at `v` and `.1` at the other
index, on the real line. -/
noncomputable def childLaw (v : Fin 2) : Measure ℝ :=
  ∑ q : Fin 2, ENNReal.ofReal (rowR v q) • Measure.dirac ((q : ℕ) : ℝ)

include hQs hQR in
/-- **The law of the production at a copy of `R`**: `.9`/`.1` at the copy `⟨R, v⟩`. Here `Q`, on the
annotated grammar of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, has the rows `(.45, .05, .05, .45)` at the start
copy and `(.9, .1)`, `(.1, .9)` at the two copies of `R`.
-/
theorem map_childRead (v : values 1) :
    (annotated.derivationMeasure Q (isProperLaw Q hQs hQR) ⟨1, v⟩).map
      (fun w => childProd ⟨1, eraseValues w⟩) = childLaw v := by
  have hP := isProperLaw Q hQs hQR
  have hsub := isSubcriticalLaw Q hQs hQR
  rw [derivationMeasure_eq_sum_map hP hsub,
    Measure.map_finset_sum' Measurable.of_discrete.aemeasurable,
    ← (childProductionEquiv v).symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Measure.map_smul, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    show Q ⟨1, v⟩ ((childProductionEquiv v).symm q) = rowR v q from hQR v _]
  have hconst : ((fun w => childProd ⟨1, eraseValues w⟩) ∘
      assembleNode ((childProductionEquiv v).symm q)) = fun _ => ((q : ℕ) : ℝ) := by
    funext b
    rfl
  have := isProbabilityMeasure_offspringMeasure hP hsub ((childProductionEquiv v).symm q)
  rw [hconst, Measure.map_const, measure_univ, one_smul]

include hQs hQR in
/-- **Given the start production, the two children are independent**, each with the law of its copy.
Here `Q`, on the annotated grammar of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, has the rows
`(.45, .05, .05, .45)` at the start copy and `(.9, .1)`, `(.1, .9)` at the two copies of `R`. -/
theorem map_pair_assemble (e : annotated.Production ⟨0, 0⟩) :
    (annotated.offspringMeasure Q (isProperLaw Q hQs hQR) e).map
        (fun b => (child 0 ((eraseCoarsening skeleton values).forget ⟨0, 0⟩ (assembleNode e b)),
          child 1 ((eraseCoarsening skeleton values).forget ⟨0, 0⟩ (assembleNode e b)))) =
      (childLaw (startProductionEquiv 0 e).1).prod (childLaw (startProductionEquiv 0 e).2) := by
  have hP := isProperLaw Q hQs hQR
  have hsub := isSubcriticalLaw Q hQs hQR
  set X : (z : Σ y : (Σ R : Fin 2, values R), Fin (annotated.mult ⟨0, 0⟩ e y)) →
      annotated.Derivation z.1 → ℝ := fun z w => childProd ⟨_, eraseValues w⟩ with hX
  set z0 : Σ y : (Σ R : Fin 2, values R), Fin (annotated.mult ⟨0, 0⟩ e y) :=
    occEquiv (0 : values 0) e.2 ⟨1, (0 : Fin 2)⟩ with hz0
  set z1 : Σ y : (Σ R : Fin 2, values R), Fin (annotated.mult ⟨0, 0⟩ e y) :=
    occEquiv (0 : values 0) e.2 ⟨1, (1 : Fin 2)⟩ with hz1
  have hz : z0 ≠ z1 := (occEquiv (0 : values 0) e.2).injective.ne fun h => by
    have h' := congrArg (fun x : Σ S : Fin 2, Fin (skeleton.mult 0 e.1 S) => (x.2 : ℕ)) h
    exact Nat.zero_ne_one h'
  have hfun : (fun b : (z : Σ y : (Σ R : Fin 2, values R), Fin (annotated.mult ⟨0, 0⟩ e y)) →
        annotated.Derivation z.1 =>
      (child 0 ((eraseCoarsening skeleton values).forget ⟨0, 0⟩ (assembleNode e b)),
        child 1 ((eraseCoarsening skeleton values).forget ⟨0, 0⟩ (assembleNode e b)))) =
      fun b => (X z0 (b z0), X z1 (b z1)) :=
    funext fun b => by rw [child_forget_assemble, child_forget_assemble]
  rw [hfun]
  have hprob : ∀ z : (Σ y : (Σ R : Fin 2, values R), Fin (annotated.mult ⟨0, 0⟩ e y)),
      IsProbabilityMeasure (annotated.derivationMeasure Q hP z.1) :=
    fun z => isProbabilityMeasure_derivationMeasure hP hsub z.1
  have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun z => annotated.derivationMeasure Q hP z.1)
    (X := X) fun z => Measurable.of_discrete.aemeasurable).indepFun hz
  have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (f := fun ω : (z : Σ y : (Σ R : Fin 2, values R), Fin (annotated.mult ⟨0, 0⟩ e y)) →
      annotated.Derivation z.1 => X z0 (ω z0))
    (g := fun ω : (z : Σ y : (Σ R : Fin 2, values R), Fin (annotated.mult ⟨0, 0⟩ e y)) →
      annotated.Derivation z.1 => X z1 (ω z1))
    ((Measurable.of_discrete (f := X z0)).comp (measurable_pi_apply z0)).aemeasurable
    ((Measurable.of_discrete (f := X z1)).comp (measurable_pi_apply z1)).aemeasurable).mp hind
  rw [offspringMeasure_eq]
  refine hmap.trans ?_
  have hmarg : ∀ z, (Measure.pi fun z => annotated.derivationMeasure Q hP z.1).map
      (fun ω => X z (ω z)) = (annotated.derivationMeasure Q hP z.1).map (X z) := by
    intro z
    rw [← (measurePreserving_eval (fun z => annotated.derivationMeasure Q hP z.1) z).map_eq]
    exact (Measure.map_map (Measurable.of_discrete (f := X z)) (measurable_pi_apply z)).symm
  rw [hmarg, hmarg]
  exact congrArg₂ Measure.prod (map_childRead Q hQs hQR _) (map_childRead Q hQs hQR _)

include hQs hQR in
/-- **The joint law of the two child productions under the forgotten law** is the start-row mixture
of the products of the laws of the two copies. Here `Q`, on the annotated grammar of `s → ⟨R⟩⟨R⟩`,
`R → a | a'`, has the rows `(.45, .05, .05, .45)` at the start copy and `(.9, .1)`, `(.1, .9)` at
the two copies of `R`.
-/
theorem map_pair :
    (Measure.map forgetStart
        (annotated.derivationMeasure Q (isProperLaw Q hQs hQR) ⟨0, 0⟩)).map
        (fun τ => (child 0 τ, child 1 τ)) =
      ∑ ab : Fin 2 × Fin 2, ENNReal.ofReal (rowS ab.1 ab.2) •
        (childLaw ab.1).prod (childLaw ab.2) := by
  have hP := isProperLaw Q hQs hQR
  have hsub := isSubcriticalLaw Q hQs hQR
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    derivationMeasure_eq_sum_map hP hsub,
    Measure.map_finset_sum' Measurable.of_discrete.aemeasurable,
    ← (startProductionEquiv 0).symm.sum_comp]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Measure.map_smul, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Q_start Q hQs]
  congr 1
  have h := map_pair_assemble Q hQs hQR ((startProductionEquiv 0).symm ab)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The four points `(u, v)`, `u, v ∈ {0, 1}`, of the plane. -/
def pt (q : Fin 2 × Fin 2) : ℝ × ℝ := (((q.1 : ℕ) : ℝ), ((q.2 : ℕ) : ℝ))

/-- The four points are distinct. -/
theorem pt_injective : Function.Injective pt := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [pt, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- The joint masses of the two child readings: `189/500` on the diagonal, `61/500` off it. -/
noncomputable def jointMass (q : Fin 2 × Fin 2) : ℝ := if q.1 = q.2 then 189 / 500 else 61 / 500

/-- The rows of the copies of `R` are nonnegative. -/
theorem rowR_nonneg (v q : Fin 2) : 0 ≤ rowR v q := by
  unfold rowR
  split_ifs <;> norm_num

/-- The start row is nonnegative. -/
theorem rowS_nonneg (a b : Fin 2) : 0 ≤ rowS a b := by
  unfold rowS
  split_ifs <;> norm_num

/-- The joint masses are nonnegative. -/
theorem jointMass_nonneg (q : Fin 2 × Fin 2) : 0 ≤ jointMass q := by
  unfold jointMass
  split_ifs <;> norm_num

include hQs hQR in
/-- **The joint law of the two child productions under the forgotten law**: `189/500` at `(0, 0)`
and `(1, 1)`, `61/500` at `(0, 1)` and `(1, 0)`. Here `Q`, on the annotated grammar of `s → ⟨R⟩⟨R⟩`,
`R → a | a'`, has the rows `(.45, .05, .05, .45)` at the start copy and `(.9, .1)`, `(.1, .9)` at
the two copies of `R`. -/
theorem map_pair_eq :
    (Measure.map forgetStart
        (annotated.derivationMeasure Q (isProperLaw Q hQs hQR) ⟨0, 0⟩)).map
        (fun τ => (child 0 τ, child 1 τ)) =
      ∑ q : Fin 2 × Fin 2, ENNReal.ofReal (jointMass q) • Measure.dirac (pt q) := by
  rw [map_pair Q hQs hQR]
  unfold childLaw
  simp_rw [Measure.prod_finsetSum_ofReal_smul_dirac _ _ (rowR_nonneg _) _, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp_rw [← ENNReal.ofReal_mul (rowS_nonneg _ _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ab _ =>
    mul_nonneg (rowS_nonneg _ _) (mul_nonneg (rowR_nonneg _ _) (rowR_nonneg _ _))]
  congr 1
  obtain ⟨q0, q1⟩ := q
  fin_cases q0 <;> fin_cases q1 <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, rowS, rowR, jointMass] <;> norm_num

include hQs hQR in
/-- **Each child production is uniform** under the forgotten law. Here `Q`, on the annotated grammar
of `s → ⟨R⟩⟨R⟩`, `R → a | a'`, has the rows `(.45, .05, .05, .45)` at the start copy and `(.9, .1)`,
`(.1, .9)` at the two copies of `R`. -/
theorem map_child (k : Fin 2) :
    (Measure.map forgetStart
        (annotated.derivationMeasure Q (isProperLaw Q hQs hQR) ⟨0, 0⟩)).map (child k) =
      ∑ q : Fin 2, ENNReal.ofReal (1 / 2) • Measure.dirac ((q : ℕ) : ℝ) := by
  have hJ := map_pair_eq Q hQs hQR
  have hmarg : ∀ f : ℝ × ℝ → ℝ, Measurable f → ∀ r : Fin 2 × Fin 2 → Fin 2,
      (∀ q, f (pt q) = ((r q : ℕ) : ℝ)) → (∀ a, ∑ q with r q = a, jointMass q = 1 / 2) →
      ((Measure.map forgetStart
        (annotated.derivationMeasure Q (isProperLaw Q hQs hQR) ⟨0, 0⟩)).map
        (fun τ => (child 0 τ, child 1 τ))).map f =
      ∑ q : Fin 2, ENNReal.ofReal (1 / 2) • Measure.dirac ((q : ℕ) : ℝ) := by
    intro f hf r hr hsum
    rw [hJ, Measure.map_finsetSum_smul_dirac hf]
    simp_rw [hr]
    rw [← Finset.sum_fiberwise Finset.univ r]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], ← Finset.sum_smul,
      ← ENNReal.ofReal_sum_of_nonneg fun q _ => jointMass_nonneg q, hsum a]
  fin_cases k
  · rw [← hmarg Prod.fst measurable_fst Prod.fst (fun _ => rfl) fun a => by
      fin_cases a <;> simp [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
        jointMass] <;> norm_num,
      Measure.map_map measurable_fst Measurable.of_discrete]
    rfl
  · rw [← hmarg Prod.snd measurable_snd Prod.snd (fun _ => rfl) fun a => by
      fin_cases a <;> simp [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
        jointMass] <;> norm_num,
      Measure.map_map measurable_snd Measurable.of_discrete]
    rfl

/-! ### The sibling mutual information of the forgotten law -/

/-- Every derivation from `s` applies `s → ⟨R⟩⟨R⟩` at its root. -/
theorem selectedApplies_eq_univ :
    skeleton.selectedApplies (skeleton.preorderSelection 0 startProd) startProd = Set.univ := by
  rw [selectedApplies_preorderSelection]
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  cases τ with
  | node q ch =>
    obtain rfl : q = startProd := Subsingleton.elim (α := Fin 1) _ _
    rw [Derivation.uses_node]
    exact Multiset.mem_cons_self _ _

/-- The mutual information of the two child readings under the forgotten law, in nats. -/
noncomputable def miValue : ℝ :=
  189 / 250 * Real.log (189 / 125) + 61 / 250 * Real.log (61 / 125)

include hQs hQR in
/-- **The sibling mutual information of the forgotten law** at the root, between the productions
applied at the two children, is `miValue` nats. Here `Q`, on the annotated grammar of `s → ⟨R⟩⟨R⟩`,
`R → a | a'`, has the rows `(.45, .05, .05, .45)` at the start copy and `(.9, .1)`, `(.1, .9)` at
the two copies of `R`. -/
theorem siblingMutualInfo_forget :
    skeleton.siblingMutualInfo
        (Measure.map forgetStart
          (annotated.derivationMeasure Q (isProperLaw Q hQs hQR) ⟨0, 0⟩))
        (skeleton.preorderSelection 0 startProd) startProd (ref 0) (ref 1) childProd
        childProd = ENNReal.ofReal miValue := by
  have hP := isProperLaw Q hQs hQR
  have hsub := isSubcriticalLaw Q hQs hQR
  have := isProbabilityMeasure_derivationMeasure hP hsub ⟨0, 0⟩
  have : IsProbabilityMeasure (Measure.map forgetStart
      (annotated.derivationMeasure Q hP ⟨0, 0⟩)) :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  rw [siblingMutualInfo_eq, selectedApplies_eq_univ, ProbabilityTheory.cond_univ,
    SiblingInformation.mutualInfo_eq]
  change InformationTheory.klDiv ((Measure.map forgetStart
      (annotated.derivationMeasure Q hP ⟨0, 0⟩)).map fun τ => (child 0 τ, child 1 τ))
    (((Measure.map forgetStart (annotated.derivationMeasure Q hP ⟨0, 0⟩)).map (child 0)).prod
      ((Measure.map forgetStart (annotated.derivationMeasure Q hP ⟨0, 0⟩)).map (child 1))) = _
  rw [map_pair_eq Q hQs hQR, map_child Q hQs hQR, map_child Q hQs hQR,
    Measure.prod_finsetSum_ofReal_smul_dirac _ _ (fun _ => by norm_num) _]
  change InformationTheory.klDiv (∑ q : Fin 2 × Fin 2, ENNReal.ofReal (jointMass q) •
      Measure.dirac (pt q)) (∑ q : Fin 2 × Fin 2, ENNReal.ofReal (1 / 2 * (1 / 2)) •
      Measure.dirac (pt q)) = _
  rw [InformationTheory.klDiv_finsetSum_ofReal_smul_dirac pt_injective jointMass_nonneg
    (fun _ => by norm_num)]
  congr 1
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, jointMass, miValue]
  norm_num
  ring

/-- `0.1374 < MI < 0.1376` for `MI = (189/250)·log(189/125) + (61/250)·log(61/125)`, the number
`miValue`: the logarithms are bracketed by the partial sums of the series of `log (1 - x)` and the
bounds on `log 2`. -/
theorem miValue_bounds : 1374 / 10000 < miValue ∧ miValue < 1376 / 10000 := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hA : Real.log (189 / 125) = Real.log 2 + Real.log (1 - 61 / 250) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hB : Real.log (61 / 125) = Real.log (1 - 3 / 125) - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have eA := Real.abs_log_sub_add_sum_range_le (show |(61 / 250 : ℝ)| < 1 by norm_num) 10
  have eB := Real.abs_log_sub_add_sum_range_le (show |(3 / 125 : ℝ)| < 1 by norm_num) 4
  rw [abs_le] at eA eB
  unfold miValue
  rw [hA, hB]
  generalize Real.log (1 - 61 / 250) = A at eA ⊢
  generalize Real.log (1 - 3 / 125) = B at eB ⊢
  norm_num [Finset.sum_range_succ] at eA eB
  constructor <;> linarith [eA.1, eA.2, eB.1, eB.2]

/-- The two references of the root are different. -/
theorem ref_ne : ref 0 ≠ ref 1 := by
  decide

/-- **Annotation buys sibling dependence.** On `s → ⟨R⟩⟨R⟩`, `R → a | a'` with `R` annotated by
two values, the rows `(.45, .05, .05, .45)` at the start copy and `(.9, .1)`, `(.1, .9)` at the
two copies of `R` are the pricing of exactly one share vector at every positive charge; forgetting
the values gives a law on the derivations of the skeleton whose two child productions agree with
probability `.378` each way, have marginals `1/2`, and carry sibling mutual information between
`0.1374` and `0.1376` nats; every pricing of the skeleton has zero sibling mutual information; and
the forgotten law is the derivation law of no proper rows of the skeleton, so of no pricing. -/
theorem annotated_sibling_witness (Q : annotated.ProdFun)
    (hQs : ∀ (j : values 0) (e : annotated.Production ⟨0, j⟩),
      Q ⟨0, j⟩ e =
        if ∃ v : values 1, annotated.mult ⟨0, j⟩ e ⟨1, v⟩ = 2
        then 9 / 20 else 1 / 20)
    (hQR : ∀ (v : values 1) (e : annotated.Production ⟨1, v⟩),
      Q ⟨1, v⟩ e = if ((show Fin 2 from e.1) : ℕ) = (v : ℕ) then 9 / 10 else 1 / 10) :
    annotated.n ⟨0, 0⟩ = 4 ∧
    (∀ v : values 1, annotated.n ⟨1, v⟩ = 2) ∧
    (∀ j k : values 1, ∃ e : annotated.Production ⟨0, 0⟩,
      ∀ S, annotated.mult ⟨0, 0⟩ e S =
        (if S = ⟨1, j⟩ then 1 else 0) + (if S = ⟨1, k⟩ then 1 else 0)) ∧
    annotated.IsPositiveLaw Q ∧
    (∀ γ' : annotated.ProdFun, annotated.IsPositiveCharge γ' →
      ∃! m' : annotated.ProdFun,
        annotated.IsShareVector m' ∧ annotated.chart γ' m' = Q) ∧
    ∃ hQp : annotated.IsProperLaw Q,
      (Measure.map ((ReplicatingAnnotation.eraseCoarsening skeleton
            values).forget ⟨0, 0⟩)
          (annotated.derivationMeasure Q hQp ⟨0, 0⟩)).map
          (fun τ => (child 0 τ, child 1 τ)) {(0, 0)} = 189 / 500 ∧
      (Measure.map ((ReplicatingAnnotation.eraseCoarsening skeleton
            values).forget ⟨0, 0⟩)
          (annotated.derivationMeasure Q hQp ⟨0, 0⟩)).map
          (fun τ => (child 0 τ, child 1 τ)) {(1, 1)} = 189 / 500 ∧
      (∀ k : Fin 2, (Measure.map ((ReplicatingAnnotation.eraseCoarsening skeleton
            values).forget ⟨0, 0⟩)
          (annotated.derivationMeasure Q hQp ⟨0, 0⟩)).map
          (child k) {0} = 1 / 2) ∧
      (1374 / 10000 : ℝ≥0∞) < skeleton.siblingMutualInfo
          (Measure.map ((ReplicatingAnnotation.eraseCoarsening skeleton
            values).forget ⟨0, 0⟩)
            (annotated.derivationMeasure Q hQp ⟨0, 0⟩))
          (skeleton.preorderSelection 0 startProd) startProd
          (ref 0) (ref 1) childProd
          childProd ∧
      skeleton.siblingMutualInfo
          (Measure.map ((ReplicatingAnnotation.eraseCoarsening skeleton
            values).forget ⟨0, 0⟩)
            (annotated.derivationMeasure Q hQp ⟨0, 0⟩))
          (skeleton.preorderSelection 0 startProd) startProd
          (ref 0) (ref 1) childProd
          childProd < 1376 / 10000 ∧
      (∀ γ m : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
        skeleton.IsShareVector m →
        ∃ hP : skeleton.IsProperLaw (skeleton.chart γ m),
          skeleton.siblingMutualInfo
            (skeleton.derivationMeasure (skeleton.chart γ m) hP 0)
            (skeleton.preorderSelection 0 startProd) startProd
            (ref 0) (ref 1) childProd
            childProd = 0) ∧
      ∀ (P : skeleton.ProdFun) (hP : skeleton.IsProperLaw P),
        skeleton.derivationMeasure P hP 0 ≠
          Measure.map ((ReplicatingAnnotation.eraseCoarsening skeleton
            values).forget ⟨0, 0⟩)
            (annotated.derivationMeasure Q hQp ⟨0, 0⟩) := by
  have ofReal_ratio : ∀ a b : ℕ, 0 < b → ENNReal.ofReal ((a : ℝ) / b) = (a : ℝ≥0∞) / b :=
    fun a b hb => by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
  have hP := isProperLaw Q hQs hQR
  have hpos := isPositiveLaw Q hQs hQR
  have hsub := isSubcriticalLaw Q hQs hQR
  have hJ := map_pair_eq Q hQs hQR
  have hMI := siblingMutualInfo_forget Q hQs hQR
  obtain ⟨hlo, hhi⟩ := miValue_bounds
  have hMIpos : 0 < skeleton.siblingMutualInfo
      (Measure.map forgetStart (annotated.derivationMeasure Q hP ⟨0, 0⟩))
      (skeleton.preorderSelection 0 startProd) startProd (ref 0) (ref 1) childProd
      childProd := by
    rw [hMI]
    exact ENNReal.ofReal_pos.mpr (lt_trans (by norm_num) hlo)
  refine ⟨by decide, fun v => by rw [replicateGraph_n]; rfl, exists_production_mult, hpos,
    fun γ' hγ' => existsUnique_chart_eq_of_isSubcriticalLaw
      (ReplicatingDerivationCount.productive_replicate skeleton values skeleton_productive)
      hP hpos hsub hγ', hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((Measure.map forgetStart (annotated.derivationMeasure Q hP ⟨0, 0⟩)).map
      fun τ => (child 0 τ, child 1 τ)) {(0, 0)} = _
    have hpt : (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) = pt (0, 0) := by simp [pt]
    rw [hJ, hpt, Measure.finsetSum_smul_dirac_apply_singleton pt_injective]
    have h := ofReal_ratio 189 500 (by norm_num)
    push_cast at h
    simpa [jointMass] using h
  · change ((Measure.map forgetStart (annotated.derivationMeasure Q hP ⟨0, 0⟩)).map
      fun τ => (child 0 τ, child 1 τ)) {(1, 1)} = _
    have hpt : (((1 : ℝ), (1 : ℝ)) : ℝ × ℝ) = pt (1, 1) := by simp [pt]
    rw [hJ, hpt, Measure.finsetSum_smul_dirac_apply_singleton pt_injective]
    have h := ofReal_ratio 189 500 (by norm_num)
    push_cast at h
    simpa [jointMass] using h
  · intro k
    change ((Measure.map forgetStart (annotated.derivationMeasure Q hP ⟨0, 0⟩)).map
      (child k)) {0} = _
    have hpt : (0 : ℝ) = (((0 : Fin 2) : ℕ) : ℝ) := by simp
    rw [map_child Q hQs hQR k, hpt, Measure.finsetSum_smul_dirac_apply_singleton
      (x := fun q : Fin 2 => ((q : ℕ) : ℝ)) (fun a b h => Fin.ext (Nat.cast_injective h))]
    have h := ofReal_ratio 1 2 (by norm_num)
    push_cast at h
    exact h
  · change _ < skeleton.siblingMutualInfo
      (Measure.map forgetStart (annotated.derivationMeasure Q hP ⟨0, 0⟩))
      (skeleton.preorderSelection 0 startProd) startProd (ref 0) (ref 1) childProd childProd
    rw [hMI]
    have h := ofReal_ratio 1374 10000 (by norm_num)
    push_cast at h
    rw [← h]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) hlo)).mpr hlo
  · change skeleton.siblingMutualInfo
      (Measure.map forgetStart (annotated.derivationMeasure Q hP ⟨0, 0⟩))
      (skeleton.preorderSelection 0 startProd) startProd (ref 0) (ref 1) childProd
      childProd < _
    rw [hMI]
    have h := ofReal_ratio 1376 10000 (by norm_num)
    push_cast at h
    rw [← h]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hhi
  · intro γ m hγ hm
    exact ⟨(ChargedChartBijection.chart_mem skeleton_productive hγ hm).1,
      siblingMutualInfo_derivationMeasure _ _ _ _ ref_ne _ _⟩
  · intro P hPm
    exact (ne_derivationMeasure_of_siblingMutualInfo_pos _
      ⟨_, _, startProd, ref 0, ref 1, childProd, childProd, ref_ne, hMIpos⟩ _ hPm).symm

end AnnotatedSiblingWitness

end PricedGrammars

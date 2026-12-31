/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.FiniteSkeletonDerivations
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.Visitation
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Pricing.ConditionedKeptLaw
import PricedGrammars.Countable.FiniteSkeletonMasses
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingGenerations
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann

/-!
# A finite skeleton as a countable skeleton: the statistics of a derivation and tree-law visitation

For a finite skeleton, the statistics of a derivation — the uses of a production, the visits of a
rule, the accumulated subtree charge at a rule — are those of its passage to the countable skeleton
(`Skeleton.toCountableSkeleton`). The finishing probability of nonnegative real rows is the
countable tree total of the rows read in `[0, ∞]`, and at a proper law whose derivation from the
start finishes, the finite visits and uses are the tree-law visitation and expected uses.

## Main results

* `Skeleton.nodeSum_toCountable` — a countable node sum read on the passage is any finite
  statistic with the same one-node recursion.
* `Skeleton.useCount_toCountable`, `Skeleton.visitCount_toCountable`,
  `Skeleton.subtreeCharge_toCountable` — the countable use count, visit count and accumulated
  subtree charge of the passage are the finite `DerivationLaw.derivProductionCount`,
  `DerivationLaw.derivVisits` and the fringe total of the accumulated charge; any real charge.
* `Skeleton.useCount_toCountable_eq_cast`, `Skeleton.visitCount_toCountable_eq_cast` — the same
  counts against the natural-number counts `Skeleton.Derivation.useCount`,
  `Skeleton.Derivation.visitCount`.
* `Skeleton.finishProb_toCountableSkeleton` — at rows `Q ≥ 0`, the countable tree total of
  the rows read in `[0, ∞]` is `LawVisitation.finishProb`.
* `Skeleton.visits_eq_tsum_derivMass_toCountable`, `Skeleton.uses_eq_tsum_derivMass_toCountable`
  — at rows `Q ≥ 0`, the finite visits and uses are the sums over the countable finished
  derivations of the mass times the count; no finishing hypothesis.
* `Skeleton.treeLawVisitation_toCountableSkeleton` — at rows `Q ≥ 0`, the tree-law visitation is
  the Neumann series `Σ_k (M_Q^k)(s, R)` of the finite mean matrix, read in `[0, ∞]`;
  `Skeleton.treeLawVisitation_toCountableSkeleton_of_isSubcriticalLaw` — where the mean matrix has
  spectral radius below one it is the finite `Skeleton.treeLawVisitation`.
* `Skeleton.treeLawVisitation_toCountableSkeleton_eq_visits`,
  `Skeleton.treeLawExpectedUses_toCountableSkeleton_eq_uses` — at a proper law whose derivation from
  `s` finishes (`LawVisitation.finishProb Q s = 1`), the tree-law visitation and expected uses
  are the finite visits and uses.
* `Skeleton.heightMass_toCountableSkeleton` — at rows `Q ≥ 0`, the masses of the derivations of
  height at most `n` agree.

## Modeling decisions

* **Rows read in `[0, ∞]`.** Real rows enter by `ENNReal.ofReal`; counts are compared in
  `[0, ∞]`, where both theories keep them.
* **Negative charge.** Both accumulated charges read a negative charge as `0`, so the subtree
  charge bridge holds at every real charge.

## Scope

* The bridge from the tree-law visitation to the visits is stated where the derivation from the
  start finishes; off finishing nothing is stated: the finite visits sum over the finished
  derivations only, while the tree-law visitation reads the whole branching process.
* Both the finite and the countable theories of these statistics stand on their own proofs; this
  module joins them and replaces neither.

## Tags

countable skeleton, finite skeleton, tree-law visitation, expected uses, use count, visit count,
subtree charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Node sums -/

/-- **A node sum is carried**: a countable node sum of a statistic `r` read on the passage of a
derivation is any finite statistic `f` that has the same one-node recursion, `r` at the node plus
`f` over the children. -/
theorem nodeSum_toCountable
    (r : ∀ T, (G.toCountableSkeleton).Derivation T → ℝ≥0∞) (f : ∀ T, G.Derivation T → ℝ≥0∞)
    (hf : ∀ {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S),
      f R (.node p ch) = r R ((Derivation.node p ch).toCountable) +
        ∑ c : Σ S, Fin (G.mult R p S), f c.1 (ch c.1 c.2))
    {R : V} (τ : G.Derivation R) :
    (τ.toCountable).nodeSum r = f R τ := by
  induction τ with
  | node p ch ih =>
    rw [hf, Fintype.sum_sigma, Derivation.toCountable_node,
      CountableSkeleton.Derivation.nodeSum]
    congr 1
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).trans
      (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)
    have : IsEmpty (Fin ((G.toCountableSkeleton).mult _ p S)) := by
      rw [Finsupp.notMem_support_iff.mp hS]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty]

/-! ### The statistics of a derivation -/

/-- **The uses of a production are carried**: the countable use count of a production in the
passage of a derivation is the finite production count. -/
theorem useCount_toCountable [DecidableEq V] {T : V} (q : G.Production T) {R : V}
    (τ : G.Derivation R) :
    (τ.toCountable).useCount q = DerivationLaw.derivProductionCount G q τ := by
  rw [CountableSkeleton.Derivation.useCount_eq_nodeSum]
  refine nodeSum_toCountable _ (fun _ σ => DerivationLaw.derivProductionCount G q σ)
    (fun p ch => ?_) τ
  rw [CountFlow.derivProductionCount_node, DerivationLaw.productionIndicator]
  congr 1
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

/-- **The visits of a rule are carried**: the countable visit count of a rule in the passage of
a derivation is the finite visit count. -/
theorem visitCount_toCountable [DecidableEq V] (S : V) {R : V}
    (τ : G.Derivation R) :
    (τ.toCountable).visitCount S = DerivationLaw.derivVisits G τ S := by
  rw [CountableSkeleton.Derivation.visitCount_eq_nodeSum]
  refine nodeSum_toCountable _ (fun _ σ => DerivationLaw.derivVisits G σ S)
    (fun {R} p ch => ?_) τ
  rw [CountFlow.derivVisits_node]
  congr 1
  by_cases h : R = S
  · simp [h]
  · simp [h, Ne.symm h]

/-- **The accumulated subtree charge is carried**: at any real charge `γ`, the countable
accumulated subtree charge at `S` of the passage of a derivation, at the countable charge, is the
finite fringe total of the accumulated charge at `S`. -/
theorem subtreeCharge_toCountable [DecidableEq V] (γ : G.ProdFun) (S : V)
    {R : V} (τ : G.Derivation R) :
    (τ.toCountable).subtreeCharge (G.toCountableCharge γ) S =
      DerivationLaw.derivFringeTotal (G.accumulatedCharge γ) S τ := by
  refine nodeSum_toCountable _ (fun _ σ => DerivationLaw.derivFringeTotal
    (G.accumulatedCharge γ) S σ) (fun {R} p ch => ?_) τ
  rw [DerivationLaw.derivFringeTotal_node, accumulatedCharge_toCountable]
  congr 1
  by_cases h : R = S
  · simp [h]
  · simp [h]

/-- The countable use count of the passage is the natural-number use count. -/
theorem useCount_toCountable_eq_cast {T : V}
    (q : G.Production T) {R : V} (τ : G.Derivation R) :
    (τ.toCountable).useCount q = (τ.useCount ⟨T, q⟩ : ℝ≥0∞) := by
  classical
  rw [useCount_toCountable, VisitationNeumann.useCount_cast]

/-- The countable visit count of the passage is the natural-number visit count. -/
theorem visitCount_toCountable_eq_cast [DecidableEq V] (S : V) {R : V}
    (τ : G.Derivation R) :
    (τ.toCountable).visitCount S = (τ.visitCount S : ℝ≥0∞) := by
  rw [visitCount_toCountable, VisitationNeumann.visitCount_cast]

/-! ### Finishing, visits and uses -/

/-- **The finishing probability is the countable tree total**: at rows `Q ≥ 0`, the
countable tree total of the rows read in `[0, ∞]` is the total probability of the finite
derivations. -/
theorem finishProb_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (s : V) :
    (G.toCountableSkeleton).extinctionVector (fun R p => ENNReal.ofReal (Q R p)) s =
      LawVisitation.finishProb Q s := by
  rw [← CountableSkeleton.tsum_derivMass, ← tsum_toCountable, LawVisitation.finishProb]
  exact tsum_congr fun τ => derivMass_toCountable hQ τ

/-- **The finite visits are a countable finished sum**: at rows `Q ≥ 0`, the finite visits of
`R` from `s` are the sum over the countable finished derivations from `s` of the mass under the
rows read in `[0, ∞]` times the visit count. -/
theorem visits_eq_tsum_derivMass_toCountable [DecidableEq V] {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (s R : V) :
    LawVisitation.visits Q s R = ∑' τ : (G.toCountableSkeleton).Derivation s,
      (G.toCountableSkeleton).derivMass (fun R p => ENNReal.ofReal (Q R p)) τ *
        τ.visitCount R := by
  rw [LawVisitation.visits, ← tsum_toCountable]
  exact tsum_congr fun τ => by
    rw [derivMass_toCountable hQ, visitCount_toCountable_eq_cast]

/-- **The finite uses are a countable finished sum**: at rows `Q ≥ 0`, the finite uses of a
production `p` of `R` from `s` are the sum over the countable finished derivations from `s` of the
mass under the rows read in `[0, ∞]` times the use count. -/
theorem uses_eq_tsum_derivMass_toCountable {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (s : V) {R : V} (p : G.Production R) :
    LawVisitation.uses Q s p = ∑' τ : (G.toCountableSkeleton).Derivation s,
      (G.toCountableSkeleton).derivMass (fun R p => ENNReal.ofReal (Q R p)) τ *
        τ.useCount p := by
  rw [LawVisitation.uses, ← tsum_toCountable]
  exact tsum_congr fun τ => by
    rw [derivMass_toCountable hQ, useCount_toCountable_eq_cast]

/-- **The tree-law visitation is the Neumann series of the mean matrix**: at rows `Q ≥ 0`, the
tree-law visitation of the rows read in `[0, ∞]` from `s` at `R` is `Σ_k (M_Q^k)(s, R)`, read
in `[0, ∞]`. -/
theorem treeLawVisitation_toCountableSkeleton [DecidableEq V] {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (s R : V) :
    (G.toCountableSkeleton).treeLawVisitation (fun R p => ENNReal.ofReal (Q R p)) s R =
      ∑' k : ℕ, ENNReal.ofReal ((G.meanMatrix Q ^ k) s R) := by
  rw [CountableSkeleton.treeLawVisitation_apply, meanMatrix_toCountableSkeleton hQ,
    NonnegKernel.green_apply]
  refine tsum_congr fun k => ?_
  rw [NonnegKernel.ofMatrix_pow (G.meanMatrix_nonneg hQ), NonnegKernel.ofMatrix_apply]

/-- **The two tree-law visitations agree at a subcritical row function**: at rows `Q ≥ 0` whose
mean matrix has spectral radius below one, the countable tree-law visitation of the rows read in
`[0, ∞]` is the finite one (`Skeleton.treeLawVisitation`). -/
theorem treeLawVisitation_toCountableSkeleton_of_isSubcriticalLaw [DecidableEq V]
    {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    (G.toCountableSkeleton).treeLawVisitation (fun R p => ENNReal.ofReal (Q R p)) s R =
      ENNReal.ofReal (G.treeLawVisitation Q s R) := by
  have hsum := Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub
  have hT : G.treeLawVisitation Q s R = ∑' k : ℕ, (G.meanMatrix Q ^ k) s R := by
    change ∑' k : ℕ, (((G.meanMatrix Q)ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ)) R = _
    exact tsum_congr fun k => by rw [← Matrix.transpose_pow, Matrix.mulVec_single_one]; rfl
  rw [treeLawVisitation_toCountableSkeleton hQ, hT]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun k => Matrix.pow_apply_nonneg (G.meanMatrix_nonneg hQ) k s R) (hsum s R)).symm

/-- **The tree-law visitation is the finite visits where the derivation finishes**: at a proper law
`Q` whose derivation from `s` finishes, the tree-law visitation of the rows read in `[0, ∞]` is the
finite visits. -/
theorem treeLawVisitation_toCountableSkeleton_eq_visits [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V} (hfin : LawVisitation.finishProb Q s = 1)
    (R : V) :
    (G.toCountableSkeleton).treeLawVisitation (fun R p => ENNReal.ofReal (Q R p)) s R =
      LawVisitation.visits Q s R := by
  rw [treeLawVisitation_toCountableSkeleton hQ.1, LawVisitation.visits_eq_tsum_pow hQ hfin]
  exact tsum_congr fun k => (lawMeanMatrix_rowsLaw_pow_apply hQ k s R).symm

/-- **The expected uses are the finite uses where the derivation finishes**: at a proper law `Q`
whose derivation from `s` finishes, the countable expected uses of a production `p` of `R` are
the finite uses. -/
theorem treeLawExpectedUses_toCountableSkeleton_eq_uses
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V} (hfin : LawVisitation.finishProb Q s = 1)
    {R : V} (p : G.Production R) :
    (G.toCountableSkeleton).treeLawExpectedUses (fun R p => ENNReal.ofReal (Q R p)) s R p =
      LawVisitation.uses Q s p := by
  classical
  rw [CountableSkeleton.treeLawExpectedUses_apply, treeLawVisitation_toCountableSkeleton_eq_visits
      hQ
      hfin,
    LawVisitation.uses_eq_visits_mul hQ hfin]

/-! ### The mass within a height -/

/-- **The height-bounded masses agree**: at rows `Q ≥ 0`, the countable mass of the derivations of
height at most `n` is the finite height-bounded mass read in `[0, ∞]`. -/
theorem heightMass_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (n : ℕ) (R : V) :
    (G.toCountableSkeleton).heightMass (fun R p => ENNReal.ofReal (Q R p)) n R =
      ENNReal.ofReal (G.heightMass Q n R) := by
  rw [CountableSkeleton.heightMass_eq_iterate]
  induction n generalizing R with
  | zero => simp [heightMass_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', funext ih,
      generatingMap_toCountableSkeleton hQ (heightMass_nonneg hQ n)]
    rfl

end Skeleton

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput

/-!
# Charge inference: the candidate charge of a state

Let `Q` be rows on a skeleton (in use, a proper, strictly positive, subcritical law: an external
law or a pricing output). At equal shares the pricing output is `P(p|R) = Γ̄(R)/(n_R·Γ̄(p))`, so a
charge `γ` makes `Q` its equal-share pricing exactly when the solved charges through the
productions are `Γ̄(p) = Γ̄(R)/(n_R·Q(p|R))`; the charge they imply is `Γ̄(p) − Σ_S c_p(S)·Γ̄(S)`.
This file names, for an arbitrary state `E`, the charge read off this way, the
set of positive vectors whose charge is positive, its image, and the matrices and the operator of
the selection problem that decides whether that set is empty. It also names the candidate charge
read off at a share vector `m` in place of equal shares.

## Main definitions

* `Skeleton.candidateCharge` — `γ^cand_E(p) = E(R)/(n_R·Q(p|R)) − Σ_S c_p(S)·E(S)`, the
  implied charge `Skeleton.impliedCharge` of `ImpliedCharge` at the production
  charges `E(R)/(n_R·Q(p|R))`.
* `Skeleton.candidateChargeMap` — `E ↦ γ^cand_E` as an `ℝ`-linear map `ℝ^V → ProdFun`.
* `Skeleton.inferenceRegion` — `{E : E > 0, γ^cand_E(p) > 0 for every production p}`.
* `Skeleton.inferredCharges` — the image of the inference region under `E ↦ γ^cand_E`.
* `Skeleton.selectionMatrix` — for a choice `σ` of one production at every rule,
  `A_σ(R,S) = n_R·Q(σ(R)|R)·c_{σ(R)}(S)`.
* `Skeleton.selectionBellman` — the Bellman operator of the selection problem,
  `T(E)(R) = max_p n_R·Q(p|R)·Σ_S c_p(S)·E(S)`.
* `Skeleton.shareCandidateCharge`, `Skeleton.shareCandidateChargeMap` — the candidate
  charge at shares `m`, and the same as a linear map `ℝ^V → ProdFun`.

## Main results

Unfolding lemmas, the readings that certify the objects, and the first facts about the region:

* `Skeleton.candidateChargeMap_apply` — the linear map is the candidate charge, so
  `E ↦ γ^cand_E` is linear on all of `ℝ^V`.
* `Skeleton.sum_mul_candidateCharge` — at a rule whose row has no zero entry,
  `Σ_p Q(p|R)·γ^cand_E(p) = E(R) − (M_Q·E)(R)`.
* `Skeleton.mulVec_selectionMatrix_le_selectionBellman`,
  `Skeleton.exists_mulVec_selectionMatrix_eq_selectionBellman` — the Bellman operator is the
  largest row of `A_σ·E` over the selections, attained by one selection at every `E`.
* `Skeleton.candidateCharge_add_smul`, `Skeleton.continuous_candidateCharge` —
  linearity and continuity of `E ↦ γ^cand_E`.
* `Skeleton.sum_mul_candidateCharge_eq_mulVec` — the row identity in the form
  `Σ_p Q(p|R)·γ^cand_E(p) = ((1 − M_Q)·E)(R)`, at every rule, for strictly positive rows.
* `Skeleton.smul_mem_inferenceRegion`, `Skeleton.smul_mem_inferredCharges` — the
  region and the inferred charges are cones.
* `Skeleton.mulVec_selectionMatrix_lt_of_mem_inferenceRegion` — at strictly positive rows, a vector
  of the region is strictly subinvariant for every selection matrix.

## Modeling decisions

* **Inference reads the law.** Every object takes the rows `Q` and a vector `E` and returns
  numbers; nothing is priced, installed or edited. A charge in the image is a candidate at which
  `Q` would be the equal-share pricing; that it is, is a theorem about the chart, not part of the
  definition.
* **Reuse.** The candidate charge is `Skeleton.impliedCharge` (of `ImpliedCharge`) at the
  production charges `E(R)/(n_R·Q(p|R))`; the mean matrix `M_Q` is
  `Skeleton.meanMatrix` of `Moments`.
* **Division convention.** Where `n_R·Q(p|R) = 0` the first term of `γ^cand_E(p)` is `0` (Lean's
  `a / 0 = 0`): a JUNK VALUE, excluded by strictly positive rows.
* **Selections.** A selection is `σ : (R : V) → G.Production R`, the choice of one production
  at every rule.
* **The Bellman operator** is the real `iSup` over the productions of a rule, a maximum over a
  finite type.
* **Every vector.** `E` ranges over all of `ℝ^V` (so linearity and injectivity can be stated on
  the whole space); positivity is the membership condition of the inference region, not a
  restriction of the domain.

## Scope

Objects, unfolding lemmas, linearity and continuity, the row identities above, the cone property,
the strict subinvariance of a vector of the region under every selection matrix, and the reading
of the Bellman operator as the best selection. Nothing here proves that a charge in the image
makes `Q` the equal-share pricing or that every such charge is in the image, that the region is
open or convex, that `E ↦ γ^cand_E` is injective, that the region is nonempty exactly when every
selection matrix has spectral radius below one, that the Bellman equation `E = 𝟙 + T(E)` has a
positive solution, or anything about policy improvement.

## Tags

charge inference, implied charge, inverse problem, selection, policy, Bellman operator, cone
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The candidate charge -/

/-- **The candidate charge** of a state `E` for rows `Q`:
`γ^cand_E(p) = E(R)/(n_R·Q(p|R)) − Σ_S c_p(S)·E(S)` for a production `p` of `R` — the
implied charge at `E` of the production charges `E(R)/(n_R·Q(p|R))`. JUNK VALUE: where
`n_R·Q(p|R) = 0` the first term is `0` (Lean's `a / 0 = 0`). -/
noncomputable def candidateCharge (Q : G.ProdFun) (E : V → ℝ) : G.ProdFun :=
  G.impliedCharge E fun R p => E R / ((G.n R : ℝ) * Q R p)

/-- Unfolding the candidate charge. -/
lemma candidateCharge_apply (Q : G.ProdFun) (E : V → ℝ) (R : V) (p : G.Production R) :
    G.candidateCharge Q E R p = E R / ((G.n R : ℝ) * Q R p) - ∑ S, (G.mult R p S : ℝ) * E S :=
  rfl

/-- The production charges at `E` of the candidate charge are `E(R)/(n_R·Q(p|R))`. -/
lemma prodChargeFun_candidateCharge (Q : G.ProdFun) (E : V → ℝ) (R : V) (p : G.Production R) :
    G.prodChargeFun (G.candidateCharge Q E) E R p = E R / ((G.n R : ℝ) * Q R p) :=
  G.prodCharge_impliedCharge E _ p

/-- **The candidate charge as a linear map** `ℝ^V → ProdFun`, `E ↦ γ^cand_E`. -/
noncomputable def candidateChargeMap (Q : G.ProdFun) : (V → ℝ) →ₗ[ℝ] G.ProdFun where
  toFun := G.candidateCharge Q
  map_add' E F := by
    funext R p
    simp only [candidateCharge_apply, Pi.add_apply, add_div, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c E := by
    funext R p
    simp only [candidateCharge_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_div_assoc, mul_sub, Finset.mul_sum, mul_left_comm c]

/-- The linear map is the candidate charge. -/
@[simp]
lemma candidateChargeMap_apply (Q : G.ProdFun) (E : V → ℝ) :
    G.candidateChargeMap Q E = G.candidateCharge Q E := rfl

/-- **The row identity.** At a rule whose row has no zero entry,
`Σ_p Q(p|R)·γ^cand_E(p) = E(R) − (M_Q·E)(R)`, `γ^cand_E` the candidate charge and `M_Q` the mean
matrix. -/
theorem sum_mul_candidateCharge {Q : G.ProdFun} (E : V → ℝ) {R : V}
    (hQ : ∀ p : G.Production R, Q R p ≠ 0) :
    ∑ p : G.Production R, Q R p * G.candidateCharge Q E R p = E R - (G.meanMatrix Q *ᵥ E) R := by
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hsum := G.sum_mul_prodCharge Q (G.candidateCharge Q E) E R
  have hw : ∀ p : G.Production R, Q R p * G.prodCharge (G.candidateCharge Q E) E p = E R / (G.n R :
      ℝ)
      :=
    fun p => by
      rw [show G.prodCharge (G.candidateCharge Q E) E p = E R / ((G.n R : ℝ) * Q R p) from
        G.prodCharge_impliedCharge E _ p]
      field_simp [hQ p]
  have hleft : ∑ p : G.Production R, Q R p * G.prodCharge (G.candidateCharge Q E) E p = E R := by
    rw [Finset.sum_congr rfl fun p _ => hw p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (G.n R : ℝ) * (E R / (G.n R : ℝ)) = E R
    field_simp
  have hcost : G.chargePerNode (G.candidateCharge Q E) Q R
      = ∑ p : G.Production R, Q R p * G.candidateCharge Q E R p := rfl
  rw [← hcost]
  linarith

/-! ### The inference region and the inferred charges -/

/-- **The inference region** of rows `Q`: the vectors `E` positive at every rule whose candidate
charge is positive on every production. -/
def inferenceRegion (Q : G.ProdFun) : Set (V → ℝ) :=
  {E | (∀ R, 0 < E R) ∧ ∀ R (p : G.Production R), 0 < G.candidateCharge Q E R p}

/-- The candidate charge of a vector of the inference region is a positive charge. -/
lemma isPositiveCharge_candidateCharge {Q : G.ProdFun} {E : V → ℝ}
    (hE : E ∈ G.inferenceRegion Q) : G.IsPositiveCharge (G.candidateCharge Q E) :=
  hE.2

/-- **The inferred charges** of rows `Q`: the image of the inference region under `E ↦ γ^cand_E`. -/
def inferredCharges (Q : G.ProdFun) : Set G.ProdFun :=
  G.candidateCharge Q '' G.inferenceRegion Q

/-! ### Selections -/

/-- **The selection matrix** of rows `Q` at a selection `σ` of one production at every rule:
`A_σ(R,S) = n_R·Q(σ(R)|R)·c_{σ(R)}(S)`. -/
noncomputable def selectionMatrix (Q : G.ProdFun)
    (σ : (R : V) → G.Production R) : Matrix V V ℝ :=
  Matrix.of fun R S => (G.n R : ℝ) * Q R (σ R) * (G.mult R (σ R) S : ℝ)

/-- The entries of the selection matrix. -/
lemma selectionMatrix_apply (Q : G.ProdFun)
    (σ : (R : V) → G.Production R) {R : V} (S : V) :
    G.selectionMatrix Q σ R S = (G.n R : ℝ) * Q R (σ R) * (G.mult R (σ R) S : ℝ) := by
  simp only [selectionMatrix, of_apply]

/-- **The Bellman operator of the selection problem** of rows `Q`:
`T(E)(R) = max_p n_R·Q(p|R)·Σ_S c_p(S)·E(S)`, the real supremum over the finitely many productions
of `R`. -/
noncomputable def selectionBellman (Q : G.ProdFun) (E : V → ℝ) : V → ℝ :=
  fun R => ⨆ p : G.Production R, (G.n R : ℝ) * Q R p * ∑ S, (G.mult R p S : ℝ) * E S

/-- Unfolding the Bellman operator. -/
lemma selectionBellman_apply (Q : G.ProdFun) (E : V → ℝ) (R : V) :
    G.selectionBellman Q E R
      = ⨆ p : G.Production R, (G.n R : ℝ) * Q R p * ∑ S, (G.mult R p S : ℝ) * E S :=
  rfl

/-- The entry of `A_σ·E` at a rule `R`, `A_σ` the selection matrix, is the value
`n_R·Q(σ(R)|R)·Σ_S c_{σ(R)}(S)·E(S)` of the selected production. -/
lemma mulVec_selectionMatrix (Q : G.ProdFun)
    (σ : (R : V) → G.Production R) (E : V → ℝ) {R : V} :
    (G.selectionMatrix Q σ *ᵥ E) R
      = (G.n R : ℝ) * Q R (σ R) * ∑ S, (G.mult R (σ R) S : ℝ) * E S := by
  simp only [mulVec, dotProduct, selectionMatrix_apply G Q σ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- **Every selection is dominated by the Bellman operator**: `(A_σ·E)(R) ≤ T(E)(R)`, `A_σ` the
selection matrix and `T` the Bellman operator. -/
theorem mulVec_selectionMatrix_le_selectionBellman (Q : G.ProdFun)
    (σ : (R : V) → G.Production R) (E : V → ℝ) (R : V) :
    (G.selectionMatrix Q σ *ᵥ E) R ≤ G.selectionBellman Q E R := by
  rw [mulVec_selectionMatrix G Q σ E, selectionBellman_apply]
  exact le_ciSup (f := fun p : G.Production R =>
    (G.n R : ℝ) * Q R p * ∑ S, (G.mult R p S : ℝ) * E S) (Set.finite_range _).bddAbove _

/-- **The Bellman operator is attained by a selection**: at every `E` some selection `σ` has
`A_σ·E = T(E)`, `A_σ` its matrix and `T` the Bellman operator. -/
theorem exists_mulVec_selectionMatrix_eq_selectionBellman (Q : G.ProdFun) (E : V → ℝ) :
    ∃ σ : (R : V) → G.Production R,
      G.selectionMatrix Q σ *ᵥ E = G.selectionBellman Q E := by
  have hmax : ∀ R : V, ∃ p : G.Production R,
      (G.n R : ℝ) * Q R p * ∑ S, (G.mult R p S : ℝ) * E S = G.selectionBellman Q E R :=
    fun R => exists_eq_ciSup_of_finite
  choose σ hσ using hmax
  refine ⟨σ, funext fun R => ?_⟩
  rw [mulVec_selectionMatrix G Q σ E]
  exact hσ R

/-- **Every rule has a maximising production** of the Bellman operator. -/
theorem exists_eq_selectionBellman {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (E : V → ℝ) {R : V}
    : ∃ p, (↑(G.n R) : ℝ) * Q R p * ∑ S, (↑(G.mult R p S) : ℝ) * E S =
    G.selectionBellman Q E R := by
  have : Nonempty (G.Production R) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
  exact exists_eq_ciSup_of_finite

/-- **The row identity at every rule**: on a skeleton, at a strictly positive `Q`,
`Σ_p Q(p|R)·γ^cand_E(p) = ((1 − M_Q)·E)(R)`, `γ^cand_E` the candidate charge and `M_Q` the mean
matrix. -/
theorem sum_mul_candidateCharge_eq_mulVec {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q) (E : V → ℝ) (R : V) : ∑ p, Q R p * G.candidateCharge
    Q E R p = ((1 : Matrix V V ℝ) - G.meanMatrix Q).mulVec E R := by
  rw [G.sum_mul_candidateCharge E fun p => (hQpos R p).ne', sub_mulVec, one_mulVec]
  rfl

open Filter Set in
open scoped Topology in
/-- **The candidate charge at shares `m`** of a state `E` for rows `Q`:
`γ^{cand,m}_E(p) = m_p·E(R)/(n_R·Q(p|R)) − Σ_S c_p(S)·E(S)` for a production `p` of `R` — the
implied charge at `E` of the production charges `m_p·E(R)/(n_R·Q(p|R))`. At `m ≡ 1` it is
`candidateCharge`. JUNK VALUE: where `n_R·Q(p|R) = 0` the first term is `0` (Lean's `a / 0 = 0`). -/
noncomputable def shareCandidateCharge {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (Q m : G.ProdFun) (E : V → ℝ) : G.ProdFun :=
  G.impliedCharge E fun R p => m R p * E R / ((G.n R : ℝ) * Q R p)

open Filter Set in
open scoped Topology in
/-- Unfolding the candidate charge at shares `m`. -/
lemma shareCandidateCharge_apply {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (Q m : G.ProdFun) (E : V → ℝ) (R : V)
    (p : G.Production R) : G.shareCandidateCharge Q m E R p = m R p * E R / ((↑(G.n R) : ℝ) * Q R p)
        -
    ∑ S,
    (↑(G.mult R p S) : ℝ) * E S := rfl

open Filter Set in
open scoped Topology in
/-- **The candidate charge at shares `m` as a linear map** `ℝ^V → ProdFun`, `E ↦ γ^{cand,m}_E`. -/
noncomputable def shareCandidateChargeMap {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (Q m : G.ProdFun) : (V → ℝ) →ₗ[ℝ] G.ProdFun where
  toFun := G.shareCandidateCharge Q m
  map_add' E F := by
    funext R p
    simp only [shareCandidateCharge_apply, Pi.add_apply, mul_add, add_div, Finset.sum_add_distrib]
    ring
  map_smul' c E := by
    funext R p
    simp only [shareCandidateCharge_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun S _ => by ring

open Filter Set in
open scoped Topology in
/-- The linear map is the candidate charge at shares `m`. -/
@[simp]
lemma shareCandidateChargeMap_apply {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (Q m : G.ProdFun) (E : V → ℝ) :
    (G.shareCandidateChargeMap Q m : (V → ℝ) → G.ProdFun) E = G.shareCandidateCharge Q m E := rfl

end Skeleton

/-- **The inference region is a cone**: `c•E ∈ 𝓔(Q)` for `E ∈ 𝓔(Q)` and `c > 0`, `𝓔(Q)` the
inference region of the rows `Q`. -/
theorem Skeleton.smul_mem_inferenceRegion {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {c : ℝ} (hc : (0 : ℝ) < c)
    {E : V → ℝ} (hE : E ∈ G.inferenceRegion Q) : c • E ∈ G.inferenceRegion Q := by
  refine ⟨fun R => mul_pos hc (hE.1 R), fun R p => ?_⟩
  rw [← candidateChargeMap_apply, map_smul, candidateChargeMap_apply]
  exact mul_pos hc (hE.2 R p)

/-- **The inferred charges are a cone**: `c•γ ∈ 𝒢(Q)` for `γ ∈ 𝒢(Q)` and `c > 0`, `𝒢(Q)` the
inferred charges of the rows `Q`. -/
theorem Skeleton.smul_mem_inferredCharges {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {c : ℝ} (hc : (0 : ℝ) < c)
    {γ : G.ProdFun} (hγ : γ ∈ G.inferredCharges Q) : c • γ ∈ G.inferredCharges Q := by
  obtain ⟨E, hE, rfl⟩ := hγ
  refine ⟨c • E, smul_mem_inferenceRegion hc hE, ?_⟩
  rw [← candidateChargeMap_apply, map_smul, candidateChargeMap_apply]

/-- **Selection matrices are nonnegative** at nonnegative rows. -/
theorem Skeleton.selectionMatrix_nonneg {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p)
    (σ : (R : V) → G.Production R) (R S : V) : (0 : ℝ) ≤ G.selectionMatrix
        Q σ R
    S := by
  rw [selectionMatrix_apply G Q σ]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hQ _ _)) (Nat.cast_nonneg _)

/-- **`E ↦ γ^cand_E` is linear on all of `ℝ^V`**:
`γ^cand_{a•E + b•F} = a•γ^cand_E + b•γ^cand_F`. -/
theorem Skeleton.candidateCharge_add_smul {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (a b : ℝ) (E F : V → ℝ) :
    G.candidateCharge Q (a • E + b • F) = a • G.candidateCharge Q E + b • G.candidateCharge Q F :=
    by
  have h := (G.candidateChargeMap Q).map_add (a • E) (b • F)
  rw [(G.candidateChargeMap Q).map_smul, (G.candidateChargeMap Q).map_smul] at h
  simpa only [candidateChargeMap_apply] using h

/-- **The Bellman operator `T` dominates every production**: `n_R·Q(p|R)·Σ_S c_p(S)·E(S) ≤ T(E)(R)`
at every production `p` of `R`. -/
theorem Skeleton.le_selectionBellman {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) (E : V → ℝ) {R : V}
    (p : G.Production R) : (↑(G.n R) : ℝ) * Q R p * ∑ S, (↑(G.mult R p S) : ℝ) * E S
        ≤ G.selectionBellman
    Q E R := by
  rw [selectionBellman_apply]
  exact le_ciSup (f := fun p : G.Production R =>
    (G.n R : ℝ) * Q R p * ∑ S, (G.mult R p S : ℝ) * E S) (Set.finite_range _).bddAbove p

/-- **A vector of the inference region is strictly subinvariant for every selection matrix** `A_σ`:
`(A_σ·E)(R) < E(R)` at every rule, at a strictly positive `Q` (the positivity of the candidate
charge at the selected production). -/
theorem Skeleton.mulVec_selectionMatrix_lt_of_mem_inferenceRegion {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) {E : V → ℝ} (hE : E ∈ G.inferenceRegion Q)
    (σ : (R : V) → G.Production R) (R : V) : (G.selectionMatrix Q
        σ).mulVec E R
    < E R := by
  have hnQ : 0 < (G.n R : ℝ) * Q R (σ R) :=
    mul_pos (Nat.cast_pos.2 (G.n_pos R)) (hQpos _ _)
  have hγ := hE.2 R (σ R)
  rw [candidateCharge_apply, sub_pos, lt_div_iff₀ hnQ] at hγ
  rw [mulVec_selectionMatrix G Q σ E]
  linarith

/-- **`E ↦ γ^cand_E` is continuous** (a linear map on a finite-dimensional space). -/
theorem Skeleton.continuous_candidateCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) : Continuous (G.candidateCharge
    Q) :=
  (G.candidateChargeMap Q).continuous_of_finiteDimensional

end PricedGrammars

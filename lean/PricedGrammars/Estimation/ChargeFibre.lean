/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Estimation.ChargeInference
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Estimation.ChargeInferenceSelection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.EmphasisSensitivity

/-!
# The charge fibre of a law at every share vector

Fix a productive skeleton, a strictly positive proper law `Q` and positive (unnormalised) shares
`m`. The fibre `{γ > 0 : P_{γ,m} = Q}` of the chart over `Q` is described by the cone `𝒞` of
vectors `y > 0` whose share candidate charge
`γ_y(p) = m_p·y(R)/(n_R·Q(p|R)) − Σ_S c_p(S)·y(S)` is positive on every production, and `𝒞`
is nonempty exactly when every selection matrix
`A_σ(R,S) = n_R·(Q/m)(σ_R|R)·c_{σ_R}(S)` has spectral radius below one.

## Main definitions

* `Skeleton.chargeFibreCone` — the cone `𝒞` of `y > 0` with positive share candidate charge.

## Main results

* `Skeleton.exists_chart_eq_iff_nonempty_chargeFibreCone` — a positive charge prices `Q` at the
  shares `m` exactly when the cone is nonempty.
* `Skeleton.chargeFibreCone_nonempty_iff_realRadius_selectionMatrix_lt_one` — the cone is
  nonempty exactly when every selection matrix of `Q/m` has radius below one.
* `Skeleton.chargeFibre_eq_image` — the fibre is the image of the cone under the linear map
  `y ↦ γ_y`, the map is injective on the cone, and the solved charge of `γ_y` is `y`.
* `Skeleton.mem_chargeFibreCone_iff` — at strictly positive shares and a strictly positive law, `y`
  lies in the cone iff `y > 0` and `Σ_S (n_R·Q(p|R)·c_p(S)/m_p)·y(S) < y(R)` at every production.
* `Skeleton.isOpen_chargeFibreCone`, `Skeleton.convex_chargeFibreCone` — the cone is open and
  convex.
* `Skeleton.chart_eq_iff_selection` — on a productive skeleton, at positive shares and a strictly
  positive proper law: a positive charge prices `Q`, the cone is nonempty, and every selection
  matrix has radius below one are equivalent.

## Modeling decisions

* Shares are positive reals `m` with no normalisation (`Skeleton.IsUnnormalizedShares`); at
  `m = 1` this is the equal-shares fibre, and normalised shares are `m_p / n_R`.
* The matrix of a selection is read through `Skeleton.selectionMatrix` at the law `Q/m`
  (`Q R p / m R p`), whose entries `n_R·Q/m·c` are those of the stated matrix.
* The fibre is a set of charges positive on every production.

## Scope

* The law `Q` is strictly positive and proper; the skeleton is productive. Zero shares or zero
  probabilities are not treated.
* The dimension of the fibre is not stated here; the module gives an injective linear
  parametrisation by an open cone in `ℝ^V`.

## Tags

charge inference, pricing, fibre of the chart, selection, spectral radius
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The **charge-fibre cone** over `Q` at shares `m`: the vectors `y > 0` at every rule whose
share candidate charge `γ_y(p) = m_p·y(R)/(n_R·Q(p|R)) − Σ_S c_p(S)·y(S)` is positive at every
production. -/
def chargeFibreCone (G : Skeleton V) (Q m : G.ProdFun) : Set (V → ℝ) :=
  {y | (∀ R, 0 < y R) ∧ ∀ R (p : G.Production R), 0 < G.shareCandidateCharge Q m y R p}

/-- The share candidate charge at `m` is the candidate charge of the rows `Q/m`. Here the rows `Q`
and the shares `m` are strictly positive. -/
lemma shareCandidateCharge_eq_candidateCharge_div {Q m : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hm : ∀ R (p : G.Production R), 0 < m R p) (y : V → ℝ) :
    G.shareCandidateCharge Q m y = G.candidateCharge (fun R p => Q R p / m R p) y := by
  funext R p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have := hQ R p
  have := hm R p
  simp only [shareCandidateCharge_apply, candidateCharge_apply]
  congr 1
  field_simp

/-- **A positive charge prices `Q` at the shares `m` exactly when the cone is nonempty.** Here `G`
is productive, `Q` proper and strictly positive and `m` a vector of unnormalised shares. -/
theorem exists_chart_eq_iff_nonempty_chargeFibreCone (hpr : G.Productive) {m Q : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    (∃ γ, G.IsPositiveCharge γ ∧ G.chart γ m = Q) ↔ (G.chargeFibreCone Q m).Nonempty := by
  constructor
  · rintro ⟨γ, hγ, hch⟩
    refine ⟨G.chargedLfp γ m, UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hpr), ?_⟩
    have := EmphasisSensitivity.eq_shareCandidateCharge_of_chart_eq hpr hγ hm hch
    intro R p
    rw [← this]
    exact hγ R p
  · rintro ⟨y, hy, hγy⟩
    exact ⟨_, hγy, (EmphasisSensitivity.chart_shareCandidateCharge hm hQpos hQp.2 hy hγy).2⟩

/-- **The charge-fibre cone is open**, for all rows `Q` and shares `m`. -/
theorem isOpen_chargeFibreCone (Q m : G.ProdFun) : IsOpen (G.chargeFibreCone Q m) := by
  have h1 : IsOpen {y : V → ℝ | ∀ R, 0 < y R} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun R => isOpen_lt continuous_const (continuous_apply R)
  exact h1.inter ((ChargedSolveAnalytic.isOpen_setOf_pos (G := G)).preimage
    (G.shareCandidateChargeMap Q m).continuous_of_finiteDimensional)

/-- **The charge-fibre cone is convex**, for all rows `Q` and shares `m`. -/
theorem convex_chargeFibreCone (Q m : G.ProdFun) : Convex ℝ (G.chargeFibreCone Q m) := by
  intro y hy z hz a b ha hb hab
  refine ⟨fun R => ?_, fun R p => ?_⟩
  · simpa using convex_Ioi (0 : ℝ) (hy.1 R) (hz.1 R) ha hb hab
  · have h := map_add (G.shareCandidateChargeMap Q m) (a • y) (b • z)
    have hl : G.shareCandidateCharge Q m (a • y + b • z) =
        a • G.shareCandidateCharge Q m y + b • G.shareCandidateCharge Q m z := by
      simpa using h
    rw [hl]
    simpa using convex_Ioi (0 : ℝ) (hy.2 R p) (hz.2 R p) ha hb hab

/-- **The charge fibre is an injective linear image of the cone.** On a productive skeleton, at
positive shares and a strictly positive proper law `Q`: for `y` in the charge-fibre cone, the share
candidate charge `γ_y` is a positive charge with solved charge `y` pricing `Q`; every positive
charge pricing `Q` is `γ_y` for the `y` its solved charge, which lies in the cone; hence the fibre
is the image of the cone, and `y ↦ γ_y` is injective on the cone. -/
theorem chargeFibre_eq_image (hpr : G.Productive) {m Q : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    (∀ y ∈ G.chargeFibreCone Q m, G.IsPositiveCharge (G.shareCandidateCharge Q m y) ∧
        G.chargedLfp (G.shareCandidateCharge Q m y) m = y ∧
        G.chart (G.shareCandidateCharge Q m y) m = Q) ∧
      {γ | G.IsPositiveCharge γ ∧ G.chart γ m = Q} =
        G.shareCandidateCharge Q m '' G.chargeFibreCone Q m ∧
      Set.InjOn (G.shareCandidateCharge Q m) (G.chargeFibreCone Q m) := by
  have hfwd : ∀ y ∈ G.chargeFibreCone Q m, G.IsPositiveCharge (G.shareCandidateCharge Q m y) ∧
      G.chargedLfp (G.shareCandidateCharge Q m y) m = y ∧
      G.chart (G.shareCandidateCharge Q m y) m = Q := fun y hy =>
    ⟨hy.2, EmphasisSensitivity.chart_shareCandidateCharge hm hQpos hQp.2 hy.1 hy.2⟩
  refine ⟨hfwd, ?_, ?_⟩
  · ext γ
    constructor
    · rintro ⟨hγ, hch⟩
      have hy : G.chargedLfp γ m ∈ G.chargeFibreCone Q m := by
        refine ⟨UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hpr), ?_⟩
        intro R p
        rw [← EmphasisSensitivity.eq_shareCandidateCharge_of_chart_eq hpr hγ hm hch]
        exact hγ R p
      exact ⟨_, hy, (EmphasisSensitivity.eq_shareCandidateCharge_of_chart_eq hpr hγ hm hch).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfwd y hy).1, (hfwd y hy).2.2⟩
  · intro y hy z hz h
    rw [← (hfwd y hy).2.1, ← (hfwd z hz).2.1, h]

/-- **The cone, written out.** At strictly positive shares and a strictly positive law,
`y` lies in the charge-fibre cone iff `y > 0` and `Σ_S (n_R·Q(p|R)·c_p(S)/m_p)·y(S) < y(R)` at
every production `p` of every rule `R`. -/
theorem mem_chargeFibreCone_iff {m Q : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    (hQpos : G.IsPositiveLaw Q) (y : V → ℝ) :
    y ∈ G.chargeFibreCone Q m ↔ (∀ R, 0 < y R) ∧ ∀ R (p : G.Production R),
      ∑ S, ((G.n R : ℝ) * Q R p * (G.mult R p S : ℝ) / m R p) * y S < y R := by
  refine and_congr_right fun _ => forall_congr' fun R => forall_congr' fun p => ?_
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have hq := hQpos R p
  have hmp := hm R p
  have hc : 0 < (G.n R : ℝ) * Q R p / m R p := by positivity
  have hs : ∑ S, ((G.n R : ℝ) * Q R p * (G.mult R p S : ℝ) / m R p) * y S =
      (G.n R : ℝ) * Q R p / m R p * ∑ S, (G.mult R p S : ℝ) * y S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hs, shareCandidateCharge_apply]
  have he : m R p * y R / ((G.n R : ℝ) * Q R p) =
      y R / ((G.n R : ℝ) * Q R p / m R p) := by
    field_simp
  rw [he, sub_pos, lt_div_iff₀ hc, mul_comm]

variable [DecidableEq V]

/-- **The selection criterion.** The cone is nonempty exactly when every selection matrix of the
rows `Q/m` has spectral radius below one. Here `Q` is strictly positive and `m` is a vector of
unnormalised shares. -/
theorem chargeFibreCone_nonempty_iff_realRadius_selectionMatrix_lt_one {m Q : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (hQpos : G.IsPositiveLaw Q) :
    (G.chargeFibreCone Q m).Nonempty ↔
      ∀ σ : (R : V) → G.Production R,
        Matrix.realRadius (G.selectionMatrix (fun R p => Q R p / m R p) σ) < 1 := by
  have hQ'pos : G.IsPositiveLaw (fun R p => Q R p / m R p) := fun R p =>
    div_pos (hQpos R p) (hm R p)
  have hQ'nn : ∀ R (p : G.Production R), 0 ≤ (fun R p => Q R p / m R p) R p :=
    fun R p => (hQ'pos R p).le
  have hcone : ∀ y, y ∈ G.chargeFibreCone Q m ↔
      y ∈ G.inferenceRegion (fun R p => Q R p / m R p) := fun y => by
    simp only [chargeFibreCone, inferenceRegion, Set.mem_ofPred_eq,
      shareCandidateCharge_eq_candidateCharge_div hQpos hm]
  constructor
  · rintro ⟨y, hy⟩ σ
    have hE := (hcone y).1 hy
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [Matrix.realRadius_eq_zero_of_isEmpty]
      exact zero_lt_one
    · rw [Matrix.realRadius_lt_one_iff]
      refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (selectionMatrix_nonneg hQ'nn σ)
        hE.1 one_pos fun i => ?_
      rw [pow_one]
      exact mulVec_selectionMatrix_lt_of_mem_inferenceRegion hQ'pos hE σ i
  · intro hρ
    obtain ⟨E, hpos, hE⟩ := exists_bellman_pos hQ'nn hρ
    exact ⟨E, (hcone E).2 (mem_inferenceRegion_of_bellman hQ'pos hpos hE)⟩

/-- **The criterion in three forms.** For a strictly positive proper law and positive shares on a
productive skeleton, the following are equivalent: a positive charge prices `Q` at `m`; the cone
is nonempty; every selection matrix of `Q/m` has radius below one. -/
theorem chart_eq_iff_selection (hpr : G.Productive) {m Q : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    List.TFAE [∃ γ, G.IsPositiveCharge γ ∧ G.chart γ m = Q,
      (G.chargeFibreCone Q m).Nonempty,
      ∀ σ : (R : V) → G.Production R,
        Matrix.realRadius (G.selectionMatrix (fun R p => Q R p / m R p) σ) < 1] := by
  tfae_have 1 ↔ 2 := exists_chart_eq_iff_nonempty_chargeFibreCone hpr hm hQp hQpos
  tfae_have 2 ↔ 3 := chargeFibreCone_nonempty_iff_realRadius_selectionMatrix_lt_one hm hQpos
  tfae_finish

end Skeleton

end PricedGrammars

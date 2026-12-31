/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
public import PricedGrammars.Pricing.ChargeCeiling
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.HarmonicPolicyJacobian
import PricedGrammars.ChargedOperator.ShareCeilingFence
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.Classical.NonnegMatrix.SubstochasticLeak

/-!
# The charge ceiling at fixed shares

At a share vector `m` the pricing output at a positive charge `γ` has the mean matrix
`M_{γ,m}[R,S] = Σ_p P_{γ,m}(p|R)·c_p(S)` (`Skeleton.ceilingMeanMatrix`, read at the
from-zero solve `Γ̄_{γ,m}`). This file proves that no charge brings that matrix near
criticality at fixed shares:

    `ρ(M_{γ,m}) ≤ κ(G, m) ≤ ρ_sel(G, m) < 1`

at every positive charge, on every productive skeleton, where `κ(G, m)` is the
supremum over positive charges (`Skeleton.ceilingConst`) and `ρ_sel(G, m)` the maximum over
reference selections of the radius of the share-weighted selection matrix
`E_{σ,m}[R,S] = Σ_{p : σ(p) = S} m_p/n_R` (`Skeleton.selectionBound`).

## Main results

* `ChargeCeilingBound.exists_isSel_mulVec_le` — the exchange at shares: the diagonal conjugate of
  the mean matrix at any positive state is dominated against a nonnegative test vector by one
  share-weighted selection matrix.
* `ChargeCeilingBound.realRadius_ceilingMeanMatrix_le_selectionBound` — `ρ(M_{γ,m}) ≤ ρ_sel(G, m)`.
* `ChargeCeilingBound.selectionBound_lt_one` — `ρ_sel(G, m) < 1` at a share vector.
* `ChargeCeilingBound.chargeCeiling` — the chain `ρ(M_{γ,m}) ≤ κ(G, m) ≤ ρ_sel(G, m) < 1` at a
  share vector; `ChargeCeilingBound.chargeCeiling_equalShares` — the same at equal shares.

## Modeling decisions

* **The exchange is read at any positive state.** The domination of the conjugated mean matrix by
  a selection matrix uses only that the state is positive, the charge positive and the shares
  nonnegative; the fixed-point property of `Γ̄_{γ,m}` enters only through its positivity
  (`UnnormalizedSharePricing.nonnegFixedPoint_pos` with
  `ChargedLfp.isNonnegFixedPoint_chargedLfp`).
* **The selection is frozen by perturbation.** For `ε > 0` the conjugate plus `ε` in every entry
  is irreducible, so it has a positive Perron vector, at which the exchange picks a selection;
  finitely many selections cover `(0, ∞)` by closed sets, so one of them covers `ε = 0`.
* **The leak is share-weighted.** A selection row sums to at most `Σ_p m_p/n_R = 1`, and, on a
  productive skeleton, every nonempty set of rules has a rule with a production leaving the set,
  which loses its share `m_p/n_R`; the least such share over all productions is the uniform gap.
* **Suprema.** `ceilingConst` is bounded through the per-charge bound (its junk value is never
  read), and `selectionBound` is a maximum over a finite nonempty index.

## Scope

The freezing lemma is skeleton-free. The strict bound `ρ_sel(G, m) < 1` is stated at a share
vector (shares summing to the out-degree); the bound `ρ(M_{γ,m}) ≤ ρ_sel(G, m)` is stated at
positive unnormalised shares. No explicit value of the ceiling is given and no probability row is
formed or modified: the shares, the charge and the solved charges are the only inputs.
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace PricedGrammars

namespace ChargeCeilingBound

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The exchange at shares -/

/-- **The exchange at shares.** On a skeleton, at a positive charge `γ`,
nonnegative shares `m` and a positive state `x`, the diagonal conjugate by `x` of the mean matrix
of the output `P_{γ,m}` at `x` is dominated, against any nonnegative test vector, by one
share-weighted selection matrix: each production is sent to a reference on which the test
vector is largest. -/
theorem exists_isSel_mulVec_le {G : Skeleton V}
    {γ m : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ) (hm : ∀ R (p : G.Production R), 0
        ≤ m R p)
    {x : V → ℝ} (hx : ∀ S, 0 < x S) {v : V → ℝ} (hv : ∀ S, 0 ≤ v S) :
    ∃ σ : (R : V) → G.Production R → V, ReferenceSelection.IsSel G σ ∧ ∀ R,
      ((G.meanMatrix fun _ p => G.chargedPAtShares γ m x p).diagConj x *ᵥ v) R ≤
        (G.selMatrixAt σ m *ᵥ v) R := by
  classical
  have key : ∀ (R : V) (p : G.Production R), ∃ T : V,
      (∀ S, G.mult R p S ≠ 0 → G.n S ≠ 0 → v S ≤ v T) ∧
      ((∃ S, G.mult R p S ≠ 0 ∧ G.n S ≠ 0) → G.mult R p T ≠ 0 ∧ G.n T ≠ 0) := by
    intro R p
    by_cases hex : ∃ S, G.mult R p S ≠ 0 ∧ G.n S ≠ 0
    · obtain ⟨S₀, hS₀⟩ := hex
      have hDne : (Finset.univ.filter fun S => G.mult R p S ≠ 0 ∧ G.n S ≠ 0).Nonempty :=
        ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
      obtain ⟨T, hTD, hTmax⟩ := Finset.exists_max_image _ v hDne
      exact ⟨T, fun S h1 h2 => hTmax S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩),
        fun _ => (Finset.mem_filter.mp hTD).2⟩
    · exact ⟨R, fun S h1 h2 => absurd ⟨S, h1, h2⟩ hex, fun h => absurd h hex⟩
  choose σ hmax hsel using key
  refine ⟨σ, fun R p ⟨S, hS⟩ => (hsel R p ⟨S, hS, Fintype.card_ne_zero⟩).1, fun R => ?_⟩
  have hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p :=
    fun p => ChargedSolveDynamics.prodCharge_pos hγ (fun S => (hx S).le) p
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  have hlhs : ((G.meanMatrix fun _ p => G.chargedPAtShares γ m x p).diagConj x *ᵥ v) R
      = ∑ p : G.Production R, m R p / (G.n R : ℝ) *
          ((∑ S, (G.mult R p S : ℝ) * x S * v S) / G.prodCharge γ x p) := by
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [diagConj_apply, meanMatrix_apply, chargedPAtShares, Finset.sum_mul, Finset.sum_div,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => ?_
    have hxR := (hx R).ne'
    have hwp := (hw p).ne'
    field_simp
  rw [hlhs, Matrix.mulVec_apply_eq_sum, sum_selMatrixAt_mul]
  refine Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left ?_ (div_nonneg (hm R p) (Nat.cast_nonneg _))
  rw [div_le_iff₀ (hw p)]
  by_cases hgood : G.mult R p (σ R p) ≠ 0
  · rw [if_pos hgood]
    calc ∑ S, (G.mult R p S : ℝ) * x S * v S
        ≤ ∑ S, (G.mult R p S : ℝ) * x S * v (σ R p) := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hmS : G.mult R p S = 0
          · simp [hmS]
          · exact mul_le_mul_of_nonneg_left (hmax R p S hmS (G.n_ne_zero S))
              (mul_nonneg (Nat.cast_nonneg _) (hx S).le)
      _ = v (σ R p) * ∑ S, (G.mult R p S : ℝ) * x S := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ ≤ v (σ R p) * G.prodCharge γ x p := by
          refine mul_le_mul_of_nonneg_left ?_ (hv _)
          rw [prodCharge]
          linarith [hγ R p]
  · rw [if_neg hgood, zero_mul]
    have hnone : ¬ ∃ S, G.mult R p S ≠ 0 ∧ G.n S ≠ 0 := fun h => hgood (hsel R p h).1
    refine le_of_eq (Finset.sum_eq_zero fun S _ => ?_)
    by_cases hmS : G.mult R p S = 0
    · simp [hmS]
    · exact absurd ⟨S, hmS, G.n_ne_zero S⟩ hnone

/-! ### The mean matrix under the selection bound -/

/-- **One selection dominates the radius.** On a skeleton, at a positive charge
`γ`, nonnegative shares `m` and a positive state `x`, some selection `σ` has `ρ(M) ≤ ρ(E_{σ,m})`
for the mean matrix `M` of the output `P_{γ,m}` at `x`. -/
theorem exists_isSel_spectralRadius_le {G : Skeleton V}
    {γ m : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ) (hm : ∀ R (p : G.Production R), 0
        ≤ m R p)
    {x : V → ℝ} (hx : ∀ S, 0 < x S) :
    ∃ σ : (R : V) → G.Production R → V, ReferenceSelection.IsSel G σ ∧
      spectralRadius ℂ ((G.meanMatrix fun _ p => G.chargedPAtShares γ m x p).map Complex.ofReal) ≤
        spectralRadius ℂ ((G.selMatrixAt σ m).map Complex.ofReal) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨fun R => isEmptyElim R, fun R => isEmptyElim R, le_of_eq ?_⟩
    rw [spectrum.SpectralRadius.of_subsingleton, spectrum.SpectralRadius.of_subsingleton]
  · have hMnn : ∀ i j, 0 ≤ (G.meanMatrix fun _ p => G.chargedPAtShares γ m x p) i j :=
      fun i j => Finset.sum_nonneg fun p _ => mul_nonneg
        (chargedPAtShares_nonneg hm (fun S => (hx S).le)
          (fun _ q => (ChargedSolveDynamics.prodCharge_pos hγ (fun S => (hx S).le) q).le) p)
        (Nat.cast_nonneg _)
    obtain ⟨⟨σ, hσ⟩, hle⟩ := exists_spectralRadius_le_of_exchange
      (ι := {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ})
      (A := (G.meanMatrix fun _ p => G.chargedPAtShares γ m x p).diagConj x)
      (E := fun σ => G.selMatrixAt σ.1 m) (diagConj_nonneg hMnn hx)
      (fun σ i j => selMatrixAt_nonneg G σ.1 hm i j)
      (fun v hv => by
        obtain ⟨σ, hσ, h⟩ := exists_isSel_mulVec_le hγ hm hx fun S => (hv S).le
        exact ⟨⟨σ, hσ⟩, h⟩)
    rw [spectralRadius_diagConj _ hx] at hle
    exact ⟨σ, hσ, hle⟩

/-- **The mean matrix at the from-zero solve is under the selection bound.** On a productive
skeleton, at a positive charge and positive unnormalised shares,
`ρ(M_{γ,m}) ≤ ρ_sel(G, m)`. -/
theorem realRadius_ceilingMeanMatrix_le_selectionBound {G : Skeleton V}
    (hG : G.Productive) {γ m : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) :
    realRadius (G.ceilingMeanMatrix γ m) ≤ G.selectionBound m := by
  have hW : ∀ S, 0 < G.chargedLfp γ m S := UnnormalizedSharePricing.nonnegFixedPoint_pos
      hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)
  obtain ⟨σ, hσ, hle⟩ := exists_isSel_spectralRadius_le hγ (fun R p => (hm R p).le) hW
  have hne : spectralRadius ℂ ((G.selMatrixAt σ m).map Complex.ofReal) ≠ ⊤ := by
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [spectrum.SpectralRadius.of_subsingleton]
      exact ENNReal.zero_ne_top
    · exact ne_of_lt (lt_of_le_of_lt (spectrum.spectralRadius_le_nnnorm _) ENNReal.coe_lt_top)
  calc realRadius (G.ceilingMeanMatrix γ m)
      ≤ realRadius (G.selMatrixAt σ m) := ENNReal.toReal_mono hne hle
    _ ≤ G.selectionBound m :=
        le_ciSup (f := fun σ : {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ} =>
          realRadius (G.selMatrixAt σ.1 m)) (Finite.bddAbove_range _) ⟨σ, hσ⟩

/-! ### The selection bound is below one -/

/-- **A leaking row in every set of rules, at shares.** On a productive skeleton,
at nonnegative shares summing to the out-degree, every nonempty set `C` of rules contains a rule
`R` with a production `p` such that `Σ_{S ∈ C} E_{σ,m}[R,S] ≤ 1 − m_p/n_R`: the production leaves
`C`, so its share is counted in no column of `C`. -/
theorem exists_deficient_row_selMatrixAt {G : Skeleton V}
    (hG : G.Productive) (σ : (R : V) → G.Production R → V) {m : ∀ R, G.Production R → ℝ}
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (hsum : G.IsShareNormalized m) {C : Finset V}
    (hC : C.Nonempty) :
    ∃ R ∈ C, ∃ p : G.Production R, ∑ S ∈ C, G.selMatrixAt σ m R S ≤ 1 - m R p / (G.n R : ℝ) := by
  classical
  obtain ⟨R, hRC, p, hp⟩ := G.exists_production_avoiding_subset hG hC
  refine ⟨R, hRC, p, ?_⟩
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hind : ∑ S ∈ C, G.selMatrixAt σ m R S =
      ∑ S, G.selMatrixAt σ m R S * (if S ∈ C then 1 else 0) := by
    simp [mul_ite, Finset.sum_ite_mem]
  rw [hind, sum_selMatrixAt_mul]
  set f : G.Production R → ℝ := fun q => m R q / (G.n R : ℝ) *
    (if G.mult R q (σ R q) ≠ 0 then (if σ R q ∈ C then (1 : ℝ) else 0) else 0)
    with hf
  have hfp : f p = 0 := by
    simp only [hf]
    by_cases hgood : G.mult R p (σ R p) ≠ 0
    · rw [if_pos hgood, if_neg (hp _ hgood), mul_zero]
    · rw [if_neg hgood, mul_zero]
  have hfle : ∀ q, f q ≤ m R q / (G.n R : ℝ) := by
    intro q
    have hq : 0 ≤ m R q / (G.n R : ℝ) := div_nonneg (hm R q) hn.le
    simp only [hf]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact hq
    · rw [mul_zero]; exact hq
  calc ∑ q, f q = f p + ∑ q ∈ Finset.univ.erase p, f q :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
    _ ≤ 0 + ∑ q ∈ Finset.univ.erase p, m R q / (G.n R : ℝ) := by
        rw [hfp]
        exact add_le_add le_rfl (Finset.sum_le_sum fun q _ => hfle q)
    _ = 1 - m R p / (G.n R : ℝ) := by
        have htot : ∑ q, m R q / (G.n R : ℝ) = 1 := by
          rw [← Finset.sum_div, hsum R, div_self hn.ne']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at htot
        linarith

/-- **Every share-weighted selection is subcritical.** On a productive skeleton, at a
share vector `m`, `ρ(E_{σ,m}) < 1` for every selection `σ`. The uniform leak is the least share
`m_p/n_R` over all productions. -/
theorem spectralRadius_selMatrixAt_lt_one [Nonempty V] {G : Skeleton V}
    (hG : G.Productive) (σ : (R : V) → G.Production R → V) {m : ∀ R, G.Production R → ℝ}
    (hm : G.IsShareVector m) :
    spectralRadius ℂ ((G.selMatrixAt σ m).map Complex.ofReal) < 1 := by
  classical
  have hpos : ∀ R, (0 : ℝ) < G.n R := fun R => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hne : Nonempty ((R : V) × G.Production R) := by
    obtain ⟨R⟩ := ‹Nonempty V›
    obtain ⟨p⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
    exact ⟨⟨R, p⟩⟩
  obtain ⟨⟨R₀, p₀⟩, hmin⟩ :=
    Finite.exists_min fun x : (R : V) × G.Production R => m x.1 x.2 / (G.n x.1 : ℝ)
  have hδ0 : 0 < m R₀ p₀ / (G.n R₀ : ℝ) := div_pos (hm.1 R₀ p₀) (hpos R₀)
  have hδ1 : m R₀ p₀ / (G.n R₀ : ℝ) ≤ 1 := by
    rw [div_le_one (hpos R₀), ← hm.2 R₀]
    exact Finset.single_le_sum (fun q _ => (hm.1 R₀ q).le) (Finset.mem_univ p₀)
  refine Matrix.spectralRadius_lt_one_of_deficient
    (selMatrixAt_nonneg G σ fun R p => (hm.1 R p).le)
    (ShareCeilingFence.rowSum_selMatrixAt_le_one G σ (fun R p => (hm.1 R p).le) hm.2) hδ0 hδ1
    fun C hC => ?_
  obtain ⟨R, hRC, p, h⟩ :=
    exists_deficient_row_selMatrixAt hG σ (fun R p => (hm.1 R p).le) hm.2 hC
  exact ⟨R, hRC, h.trans (by linarith [hmin ⟨R, p⟩])⟩

/-- **The selection bound is below one.** On a productive skeleton, at a share
vector `m`, `ρ_sel(G, m) < 1`. -/
theorem selectionBound_lt_one {G : Skeleton V} (hG : G.Productive)
    {m : ∀ R, G.Production R → ℝ} (hm : G.IsShareVector m) :
    G.selectionBound m < 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : G.selectionBound m ≤ 0 := by
      refine Real.iSup_le (fun σ => ?_) le_rfl
      rw [realRadius, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact h0.trans_lt zero_lt_one
  · obtain ⟨σ₀, hσ₀⟩ := ReferenceSelection.exists_isSel G
    have hne : Nonempty {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ} := ⟨⟨σ₀,
        hσ₀⟩⟩
    obtain ⟨σ, hσ⟩ := Finite.exists_max
      fun σ : {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ} =>
        realRadius (G.selMatrixAt σ.1 m)
    calc G.selectionBound m ≤ realRadius (G.selMatrixAt σ.1 m) := ciSup_le hσ
      _ < 1 := ENNReal.toReal_lt_of_lt_ofReal (by
          rw [ENNReal.ofReal_one]
          exact spectralRadius_selMatrixAt_lt_one hG σ.1 hm)

/-! ### The charge ceiling -/

/-- **The charge ceiling at fixed shares.** On a productive skeleton, at a share
vector `m`: every positive charge `γ` has `ρ(M_{γ,m}) ≤ κ(G, m)`, and
`κ(G, m) ≤ ρ_sel(G, m) < 1`. Charges alone cannot bring the pricing near criticality at fixed
shares. -/
theorem chargeCeiling (G : Skeleton V) (hG : G.Productive)
    (m : G.ProdFun) (hm : G.IsShareVector m) :
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      realRadius (G.ceilingMeanMatrix γ m) ≤ G.ceilingConst m) ∧
    G.ceilingConst m ≤ G.selectionBound m ∧
    G.selectionBound m < 1 := by
  have hbound : ∀ γ : {γ : ∀ R, G.Production R → ℝ // G.IsPositiveCharge γ},
      realRadius (G.ceilingMeanMatrix γ.1 m) ≤ G.selectionBound m :=
    fun γ => realRadius_ceilingMeanMatrix_le_selectionBound hG γ.2 hm.1
  refine ⟨fun γ hγ => ?_, ?_, selectionBound_lt_one hG hm⟩
  · refine le_ciSup (f := fun γ : {γ : ∀ R, G.Production R → ℝ // G.IsPositiveCharge γ} =>
      realRadius (G.ceilingMeanMatrix γ.1 m)) ⟨G.selectionBound m, ?_⟩ ⟨γ, hγ⟩
    rintro _ ⟨γ', rfl⟩
    exact hbound γ'
  · exact Real.iSup_le hbound (Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg)

/-- **The charge ceiling at equal shares.** On a productive skeleton, at the equal
shares `m ≡ 1`: every positive charge has `ρ(M_{γ,𝟙}) ≤ κ(G)`, and `κ(G) ≤ ρ_sel(G) < 1`. -/
theorem chargeCeiling_equalShares (G : Skeleton V) (hG : G.Productive) :
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      realRadius (G.ceilingMeanMatrix γ G.equalShares) ≤ G.ceilingConst G.equalShares) ∧
    G.ceilingConst G.equalShares ≤ G.selectionBound G.equalShares ∧
    G.selectionBound G.equalShares < 1 :=
  chargeCeiling G hG G.equalShares ⟨fun _ _ => one_pos, G.isShareNormalized_one⟩

end ChargeCeilingBound

end PricedGrammars

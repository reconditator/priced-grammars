/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd

/-!
# Brackets on the pricing output and the tail's part of a row

A bracket `ℓ ≤ x ≤ u` on a vector brackets the pricing output at `x` production by production:
`m_p ℓ(R)/γ_u(p) ≤ P_x(p|R) ≤ m_p u(R)/γ_ℓ(p)`; with `x = Γ̄_m` and the lower end and the rule cut
at the kept shares as `ℓ` and `u`, the rows of the pricing output are bracketed by computations. The
productions outside a kept set `A(R)` together carry probability at most `t_A(R)·x(R)/g(R)` where
`g(R)` lies below their charges, and at least one minus the upper ends of the kept productions
where the row sums to one; their part of the mean matrix entry `M_x(R, S)` is at most
`t_A(R)·x(R)/x(S)` and of the charge per node at most `t_A(R)·x(R)`.

## Main results

* `CountableSkeleton.pricingOutput_mem_bracket` — the row bracket from vectors `ℓ ≤ x ≤ u`; no
  other hypothesis.
* `CountableSkeleton.tsum_pricingOutput_compl_le` — the tail's probability is at most
  `t_A(R)·x(R)/g(R)` where `g(R)` is at most the charge of every production outside `A(R)`.
* `CountableSkeleton.one_sub_le_tsum_pricingOutput_compl` — at a vector finite, positive and fixed
  by the charged operator at `R`, for `ℓ ≤ x ≤ u`, the tail's probability is at least
  `1 − Σ_{p ∈ A(R)} m_p u(R)/γ_ℓ(p)`.
* `CountableSkeleton.tail_meanMatrix_chargePerNode_le` — the tail's part of the mean matrix entry
  `M_x(R, S)` is at most `t_A(R)·x(R)/x(S)` and of the charge per node at most `t_A(R)·x(R)`; no
  hypothesis.

## Modeling decisions

* **Statements at every vector.** Each bound is stated for the pricing output at any vector `x` of
  `[0, ∞]^V`; at `x = Γ̄_m` it is the pricing output of the least fixed point. Only the lower bound
  on the tail's probability asks for the row to sum to one, through `x(R)` finite, positive and
  fixed by the charged operator at `R`.
* **The tail is the complement of the kept set**, and its part of a series is the series of the
  indicator of the complement; the tail share is `CountableSkeleton.tailShare`.
* **Conventions of `[0, ∞]`.** Division by `0` gives `⊤` at a nonzero numerator and the bounds then
  hold trivially; the bounds are one-sided and use truncated subtraction.

## Scope

The bounds are one-sided and are not claimed sharp. The brackets come from any brackets of the
vector; which computable brackets of `Γ̄_m` to feed in, and their convergence, are proved elsewhere
(`CountableSkeleton.monotone_tendsto_ruleCutLowerEnd`,
`CountableSkeleton.tendsto_chargedLfp_keptShares_of_hasChargeFloor`). No total-variation bound
between the row and the rescaled rule cut's row is given here.

## Tags

countable skeleton, rule cut, tail share, pricing output, row bracket, mean matrix, charge per node
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The row bracket**: for vectors `ℓ ≤ x ≤ u`, at every production `p` of every rule `R`,
`m_p ℓ(R)/γ_u(p) ≤ P_x(p|R) ≤ m_p u(R)/γ_ℓ(p)`; no other hypothesis. -/
theorem pricingOutput_mem_bracket (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {ℓ x u : V → ℝ≥0∞} (hℓ : ℓ ≤ x) (hu : x ≤ u) (R : V)
    (p : G.Production R) :
    G.pricingOutput γ m x R p ∈
      Set.Icc (m R p * ℓ R / G.prodCharge γ u p) (m R p * u R / G.prodCharge γ ℓ p) := by
  rw [pricingOutput_apply]
  exact ⟨ENNReal.div_le_div (by gcongr; exact hℓ R) (prodCharge_mono γ hu p),
    ENNReal.div_le_div (by gcongr; exact hu R) (prodCharge_mono γ hℓ p)⟩

/-- **The tail's probability is paid by its share**: at every vector `x`, with `g(R)` at most the
charge of every production of `R` outside `A(R)`, `Σ_{p ∉ A(R)} P_x(p|R) ≤ t_A(R)·x(R)/g(R)`. -/
theorem tsum_pricingOutput_compl_le (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (x : V → ℝ≥0∞)
    {g : V → ℝ≥0} {R : V} (hg : ∀ p, p ∉ A R → g R ≤ γ R p) :
    ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p ≤ G.tailShare m A R * x R / g R := by
  rw [tailShare, div_eq_mul_inv, mul_assoc, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p ∈ A R
  · simp [hp]
  · rw [Set.indicator_of_mem (show p ∈ (A R)ᶜ from hp),
      Set.indicator_of_mem (show p ∈ (A R)ᶜ from hp), pricingOutput_apply, ← div_eq_mul_inv,
      ← mul_div_assoc]
    exact ENNReal.div_le_div_left ((ENNReal.coe_le_coe.mpr (hg p hp)).trans
      (le_prodCharge γ x p)) _

/-- **The tail's probability is at least one minus the kept upper ends**: at a vector `x` finite,
positive and fixed by the charged operator at the rule `R` (so that the row sums to one), for
vectors `ℓ ≤ x ≤ u`, `1 − Σ_{p ∈ A(R)} m_p u(R)/γ_ℓ(p) ≤ Σ_{p ∉ A(R)} P_x(p|R)`. -/
theorem one_sub_le_tsum_pricingOutput_compl {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (A : ∀ R, Set (G.Production R)) {ℓ x u : V → ℝ≥0∞}
    (hℓ : ℓ ≤ x) (hu : x ≤ u) {R : V} (hpos : 0 < x R) (hfin : x R ≠ ⊤)
    (hfix : G.chargedPhiAtShares γ m x R = x R) :
    1 - ∑' p, (A R).indicator (fun p => m R p * u R / G.prodCharge γ ℓ p) p ≤
      ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p := by
  have hsum : ∑' p, (A R).indicator (G.pricingOutput γ m x R) p +
      ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p = 1 := by
    rw [← ENNReal.tsum_add, ← tsum_pricingOutput hpos hfin hfix]
    exact tsum_congr fun p => congrFun (Set.indicator_self_add_compl (A R) _) p
  have hkept : ∑' p, (A R).indicator (G.pricingOutput γ m x R) p ≤
      ∑' p, (A R).indicator (fun p => m R p * u R / G.prodCharge γ ℓ p) p :=
    ENNReal.tsum_le_tsum fun p =>
      Set.indicator_le_indicator (pricingOutput_mem_bracket γ m hℓ hu R p).2
  rw [tsub_le_iff_right, ← hsum, add_comm]
  gcongr

/-- **The tail's part of the mean matrix and of the charge per node**: at every vector `x`, the
productions outside `A(R)` contribute at most `t_A(R)·x(R)/x(S)` to the mean matrix entry
`M_x(R, S)` of the pricing output at `x`, and at most `t_A(R)·x(R)` to its charge per node at
`R`; no other hypothesis. -/
theorem tail_meanMatrix_chargePerNode_le (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (x : V → ℝ≥0∞)
    (R S : V) :
    ∑' p, (A R)ᶜ.indicator (fun p => G.pricingOutput γ m x R p * G.mult R p S) p ≤
        G.tailShare m A R * x R / x S ∧
      ∑' p, (A R)ᶜ.indicator (fun p => G.pricingOutput γ m x R p * γ R p) p ≤
        G.tailShare m A R * x R := by
  constructor
  · rw [tailShare, div_eq_mul_inv, mul_assoc, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ A R
    · simp [hp]
    rw [Set.indicator_of_mem (show p ∈ (A R)ᶜ from hp),
      Set.indicator_of_mem (show p ∈ (A R)ᶜ from hp), pricingOutput_apply, ← div_eq_mul_inv,
      ← mul_div_assoc]
    set a := m R p * x R
    set n : ℝ≥0∞ := (G.mult R p S : ℝ≥0∞)
    set c := G.prodCharge γ x p with hc
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn]
    have hnt : n ≠ ⊤ := ENNReal.natCast_ne_top _
    have hnc : n * x S ≤ c := by
      rw [hc, prodCharge_eq_tsum]
      exact le_add_left (ENNReal.le_tsum S)
    calc a / c * n = n * a / c := (mul_comm _ _).trans (mul_div_assoc _ _ _).symm
      _ ≤ n * a / (n * x S) := ENNReal.div_le_div_left hnc _
      _ = a / x S := ENNReal.mul_div_mul_left a (x S) hn hnt
  · rw [tailShare, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ A R
    · simp [hp]
    rw [Set.indicator_of_mem (show p ∈ (A R)ᶜ from hp),
      Set.indicator_of_mem (show p ∈ (A R)ᶜ from hp), pricingOutput_apply]
    set c := G.prodCharge γ x p
    have hγc : (γ R p : ℝ≥0∞) ≤ c := le_prodCharge γ x p
    calc m R p * x R / c * γ R p ≤ m R p * x R / c * c := by gcongr
      _ ≤ m R p * x R := by
          rcases eq_or_ne c 0 with h0 | h0
          · simp [h0]
          rcases eq_or_ne c ⊤ with ht | ht
          · simp [ht]
          rw [ENNReal.div_mul_cancel h0 ht]

end CountableSkeleton

end PricedGrammars

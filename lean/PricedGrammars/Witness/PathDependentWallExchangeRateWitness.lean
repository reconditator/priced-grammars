/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.Witness.PathDependentWallWitness

/-!
# Witness: the limit of the exchange rate at a wall depends on the approach

On `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` (`PathDependentWallWitness.skeleton`) the
rows `law r 0 0`, `0 < r < 1/2`, have two critical components, `{A}` and `{B}`, that do not lead to
each other. Let the stay of `A` be `ε` and that of `B` be `κε` below `1/2`, and let `ε` tend to
zero. The expected charges from `S` of a positive charge leave every bound
(`PathDependentWallWitness.expectedCharge_law_of_charge`), and the exchange rate between two charges
has a limit that depends on `κ` and lies between the exchange rates at the two components. Every
value strictly between these two is a limit, for some `κ`.

## Main results

* `PathDependentWallWitness.tendsto_exchangeRate_law_ratio` — for a positive charge `γ` and any
  charge `δ`, the exchange rate at `S` along `law r ε (κε)`, `0 < r < 1/2`, `κ > 0`, tends to
  `(κδ_A + δ_B)/(κγ_A + γ_B)`, where the subscript sums a charge over the productions of the rule.
* `PathDependentWallWitness.exists_tendsto_exchangeRate_of_between` — every value strictly between
  `δ_A/γ_A` and `δ_B/γ_B` is such a limit, along subcritical laws.

## Modeling decisions

* The exchange rate is `Skeleton.exchangeRate`, the quotient of the expected charges from `S`.
* The approaching laws are `PathDependentWallWitness.law r ε (κε)` with `ε ↓ 0`; they are given, and
  nothing here forms a row from shares.

## Scope

* One grammar, with the row of `S` held at `(r, r, 1 − 2r)`; approaches along which the two stays
  tend to `1/2` at different orders are not treated here.

## Tags

witness, wall, critical component, exchange rate, path dependence
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace PricedGrammars

namespace PathDependentWallWitness

open Skeleton

/-- **Two critical classes: the limit follows the approach.** On the path witness skeleton
`S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, along the laws `law r ε (κε)`,
`0 < r < 1/2`, `κ > 0`, with `ε ↓ 0`, the exchange rate at `S` from a positive charge `γ` to a
charge `δ` tends to `(κδ_A + δ_B)/(κγ_A + γ_B)`, where the subscript sums a charge over the
productions of the rule. -/
theorem tendsto_exchangeRate_law_ratio {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    (δ : skeleton.ProdFun) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun ε => skeleton.exchangeRate (law r ε (κ * ε)) γ δ 0) (𝓝[>] 0)
      (𝓝 ((κ * ∑ q, δ 1 q + ∑ q, δ 2 q) / (κ * ∑ q, γ 1 q + ∑ q, γ 2 q))) := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (min (1 / 4) (1 / (4 * κ))) :=
    Ioo_mem_nhdsGT (by positivity)
  let D : skeleton.ProdFun → ℝ → ℝ := fun η ε =>
    ε * (r * η 0 pA + r * η 0 pB + (1 - 2 * r) * η 0 ps) +
      r * (((1 / 2 - ε) * η 1 stayA + (1 / 2 + ε) * η 1 exitA) / 2) +
      r * (((1 / 2 - κ * ε) * η 2 stayB + (1 / 2 + κ * ε) * η 2 exitB) / (2 * κ))
  have hD0 : ∀ η, D η 0 = r / (4 * κ) * (κ * ∑ q, η 1 q + ∑ q, η 2 q) := fun η => by
    rw [sum_production_one, sum_production_two]
    simp only [D]
    field_simp
    ring
  have hcont : ∀ η, Tendsto (D η) (𝓝[>] 0) (𝓝 (D η 0)) := fun η =>
    ((by simp only [D]; fun_prop : Continuous (D η)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : 0 < κ * ∑ q, γ 1 q + ∑ q, γ 2 q := by
    rw [sum_production_one, sum_production_two]
    have h1 := hγ 1 stayA
    have h2 := hγ 1 exitA
    have h3 := hγ 2 stayB
    have h4 := hγ 2 exitB
    positivity
  have hc : r / (4 * κ) ≠ 0 := by positivity
  have hlim := (hcont δ).div (hcont γ) (by rw [hD0]; exact mul_ne_zero hc hpos.ne')
  rw [hD0, hD0, mul_div_mul_left _ _ hc] at hlim
  refine hlim.congr' ?_
  filter_upwards [hsmall] with ε ⟨h0, h1⟩
  have hk : κ * ε ≤ 1 / 2 := by
    have := (h1.trans_le (min_le_right _ _)).le
    calc κ * ε ≤ κ * (1 / (4 * κ)) := mul_le_mul_of_nonneg_left this hκ.le
      _ = 1 / 4 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  have hform : ∀ η, skeleton.expectedCharge η (law r ε (κ * ε)) 0 = ε⁻¹ * D η ε := fun η => by
    rw [expectedCharge_law_of_charge η hr0.le hr h0
      ((h1.trans_le (min_le_left _ _)).le.trans (by norm_num)) (mul_pos hκ h0) hk]
    simp only [Matrix.cons_val_zero, D]
    field_simp
  rw [exchangeRate_eq, hform, hform, mul_div_mul_left _ _ (inv_ne_zero h0.ne')]
  rfl

/-- **Every value strictly between the two classes' rates is a limit.** On the path witness skeleton
`S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, for `0 < r < 1/2`, a positive charge `γ`
and a charge `δ`, let `c` lie strictly between `δ_A/γ_A` and `δ_B/γ_B`, the exchange rates at the
two critical classes (the subscript sums a charge over the productions of the rule). There is
`κ > 0` such that the laws `law r ε (κε)` are subcritical for small `ε > 0` and along them, as
`ε ↓ 0`, the exchange rate at `S` tends to `c`. -/
theorem exists_tendsto_exchangeRate_of_between {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) (δ : skeleton.ProdFun) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1 / 2) {c : ℝ}
    (hc : ((∑ q, δ 1 q) / ∑ q, γ 1 q < c ∧ c < (∑ q, δ 2 q) / ∑ q, γ 2 q) ∨
      ((∑ q, δ 2 q) / ∑ q, γ 2 q < c ∧ c < (∑ q, δ 1 q) / ∑ q, γ 1 q)) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), skeleton.IsSubcriticalLaw (law r ε (κ * ε))) ∧
      Tendsto (fun ε => skeleton.exchangeRate (law r ε (κ * ε)) γ δ 0) (𝓝[>] 0) (𝓝 c) := by
  have hγA : 0 < ∑ q, γ 1 q := by
    rw [sum_production_one]; exact add_pos (hγ _ _) (hγ _ _)
  have hγB : 0 < ∑ q, γ 2 q := by
    rw [sum_production_two]; exact add_pos (hγ _ _) (hγ _ _)
  set a := ∑ q, γ 1 q
  set b := ∑ q, γ 2 q
  set a' := ∑ q, δ 1 q
  set b' := ∑ q, δ 2 q
  have key : (b' - c * b) / (c * a - a') > 0 ∧ c * a - a' ≠ 0 := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_lt_iff₀ hγA] at h1
      rw [lt_div_iff₀ hγB] at h2
      exact ⟨div_pos (by linarith) (by linarith), (show 0 < c * a - a' by linarith).ne'⟩
    · rw [div_lt_iff₀ hγB] at h1
      rw [lt_div_iff₀ hγA] at h2
      have h3 : c * a - a' < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg (by linarith) h3, h3.ne⟩
  obtain ⟨hκ, hne⟩ := key
  refine ⟨_, hκ, ?_, ?_⟩
  · set κ := (b' - c * b) / (c * a - a')
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (1 / (2 * κ)) by positivity)]
      with ε ⟨h0, h1⟩
    refine isSubcriticalLaw_law hr0.le hr h0 (h1.trans_le (min_le_left _ _)).le (mul_pos hκ h0) ?_
    calc κ * ε ≤ κ * (1 / (2 * κ)) :=
          mul_le_mul_of_nonneg_left (h1.trans_le (min_le_right _ _)).le hκ.le
      _ = 1 / 2 := by field_simp
  · have h := tendsto_exchangeRate_law_ratio hγ δ hr0 hr hκ
    have hval : ((b' - c * b) / (c * a - a') * a' + b') / ((b' - c * b) / (c * a - a') * a + b) =
        c := by
      rw [div_eq_iff (by positivity)]
      field_simp
      ring
    rwa [hval] at h

end PathDependentWallWitness

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.ComparisonAtInfinity
import PricedGrammars.Countable.PricingMap

/-!
# The bracket test gives at most one solved charge at a positive charge and unnormalised shares

On a countable skeleton, at a positive charge and unnormalised shares, suppose that for some
`k` and some finite `c` the `k`-th iterates of the charged operator from `∞` and from `0` satisfy
`Φ^k(∞)(R) ≤ c·Φ^k(0)(R)` at every rule outside a finite set (the bracket). Then there is at
most one solved charge. Nothing is asked of the least fixed point: it need not be a solved
charge, and a solved charge need not exist.

## Main results

* `PricedGrammars.CountableSkeleton.iterate_chargedPhiAtShares_smul_concave` — at unnormalised
  shares, every iterate of the charged operator is concave through `0`:
  `a·Φ^k(z) + (1 − a)·Φ^k(0) ≤ Φ^k(a·z)` for `a ≤ 1`, at any charge and any vector.
* `PricedGrammars.CountableSkeleton.IsSolvedCharge.le_of_eventually_iterate_top_le_mul` —
  positive charge, unnormalised shares, the bracket: any solved charge lies below any other.
* `PricedGrammars.CountableSkeleton.IsSolvedCharge.eq_of_eventually_iterate_top_le_mul` — under
  the same hypotheses two solved charges are equal.

## Modeling decisions

* The bracket is the hypothesis of
  `PricedGrammars.CountableSkeleton.isSolvedCharge_iff_eq_chargedLfp_of_iterate_top_le`, read
  along the cofinite filter. That theorem also asks that the least fixed point be a solved
  charge and concludes that every solved charge is the least fixed point; the uniqueness here
  is its conclusion's other half, without that hypothesis.
* The route: a solved charge `y` lies below `c·x` outside a finite set for any other solved
  charge `x`; concavity of the iterates through `0` raises any factor `a ≤ 1` with `a·y ≤ x` to
  `a + (1 − a)/c` outside the finite set, and comparison at infinity
  (`PricedGrammars.CountableSkeleton.mul_le_of_eventually_mul_le`) carries it to every rule.
* On finitely many rules the bracket holds for every `k` and `c`, and the result is
  `PricedGrammars.CountableSkeleton.IsSolvedCharge.le_of_finite_of_isUnnormalizedShares`.

## Scope

* Uniqueness only: the bracket does not give a solved charge, and when the least fixed point is
  not one, the unique solved charge is not the least fixed point
  (`CountableSkeleton.LeastFixedPointNotSolvedWitness.existsUnique_isSolvedCharge`,
  `CountableSkeleton.LeastFixedPointNotSolvedWitness.not_isSolvedCharge_chargedLfp`).
* The charge is positive on every production; the form at a charge positive on the active
  productions only is not treated here.

## Tags

solved charge, uniqueness, bracket, concavity, comparison at infinity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Every iterate of the charged operator is concave through `0`**: at unnormalised shares,
`a·Φ^k(z) + (1 − a)·Φ^k(0) ≤ Φ^k(a·z)` for `a ≤ 1`, at any charge, any vector and any `k`. -/
theorem iterate_chargedPhiAtShares_smul_concave (γ : ∀ R, G.Production R → ℝ≥0)
    (hm : G.IsUnnormalizedShares m) {a : ℝ≥0∞} (ha : a ≤ 1) (k : ℕ) (z : V → ℝ≥0∞) :
    a • (⇑(G.chargedPhiAtShares γ m))^[k] z + (1 - a) • (⇑(G.chargedPhiAtShares γ m))^[k] 0 ≤
      (⇑(G.chargedPhiAtShares γ m))^[k] (a • z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (mul_chargedPhiAtShares_add_mul_le γ hm (add_tsub_cancel_of_le ha) _ _).trans
      ((G.chargedPhiAtShares γ m).monotone ih)

/-- **The bracket test, without the least fixed point**: at a positive charge and unnormalised
shares, if `Φ^k(∞)(R) ≤ c·Φ^k(0)(R)` outside a finite set of rules for some `k` and some finite
`c`, any solved charge lies below any other. -/
theorem IsSolvedCharge.le_of_eventually_iterate_top_le_mul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x y : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) {k : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᶠ R in cofinite, (⇑(G.chargedPhiAtShares γ m))^[k] ⊤ R ≤
      c * (⇑(G.chargedPhiAtShares γ m))^[k] 0 R) : y ≤ x := by
  set Φ := G.chargedPhiAtShares γ m with hΦ
  set C := max c 1 with hC
  have hC0 : C ≠ 0 := (zero_lt_one.trans_le (le_max_right c 1)).ne'
  have hCt : C ≠ ⊤ := max_ne_top hc ENNReal.one_ne_top
  set ε := C⁻¹ with hε
  have hε0 : ε ≠ 0 := ENNReal.inv_ne_zero.mpr hCt
  have hε1 : ε ≤ 1 := ENNReal.inv_le_one.mpr (le_max_right c 1)
  have hyk : (⇑Φ)^[k] y = y := Function.iterate_fixed hy.fixed k
  have hxk : (⇑Φ)^[k] x = x := Function.iterate_fixed hx.fixed k
  -- outside a finite set, `ε·y ≤ Φ^k(0)`
  have hlow : ∀ᶠ R in cofinite, ε * y R ≤ (⇑Φ)^[k] 0 R := h.mono fun R hR ↦ by
    have hup : y R ≤ (⇑Φ)^[k] ⊤ R := by
      have := (Φ.monotone.iterate k) (le_top : y ≤ ⊤)
      rw [hyk] at this
      exact this R
    have h1 : y R ≤ C * (⇑Φ)^[k] 0 R :=
      hup.trans (hR.trans (by gcongr; exact le_max_left c 1))
    calc ε * y R ≤ C⁻¹ * (C * (⇑Φ)^[k] 0 R) := by gcongr
      _ = (⇑Φ)^[k] 0 R := ENNReal.inv_mul_cancel_left hC0 hCt
  -- the step `a ↦ a + (1 − a)·ε`
  have step : ∀ a : ℝ≥0∞, a ≤ 1 → (∀ R, a * y R ≤ x R) →
      ∀ R, (a + (1 - a) * ε) * y R ≤ x R := fun a ha hay ↦ by
    have hconc : a • (⇑Φ)^[k] y + (1 - a) • (⇑Φ)^[k] 0 ≤ (⇑Φ)^[k] (a • y) :=
      iterate_chargedPhiAtShares_smul_concave γ hm ha k y
    have hle : (⇑Φ)^[k] (a • y) ≤ x := by
      have := (Φ.monotone.iterate k) (show a • y ≤ x from fun R ↦ hay R)
      rwa [hxk] at this
    have hall : ∀ R, a * y R + (1 - a) * (⇑Φ)^[k] 0 R ≤ x R := fun R ↦ by
      have := (hconc.trans hle) R
      simpa [hyk] using this
    have hev : ∀ᶠ R in cofinite, (a + (1 - a) * ε) * y R ≤ x R := hlow.mono fun R hR ↦ by
      calc (a + (1 - a) * ε) * y R = a * y R + (1 - a) * (ε * y R) := by ring
        _ ≤ a * y R + (1 - a) * (⇑Φ)^[k] 0 R := by gcongr
        _ ≤ x R := hall R
    have ha' : a + (1 - a) * ε ≤ 1 :=
      calc a + (1 - a) * ε ≤ a + (1 - a) * 1 := by gcongr
        _ = 1 := by rw [mul_one, add_tsub_cancel_of_le ha]
    exact mul_le_of_eventually_mul_le (exists_pos_of_isPositiveCharge hγ) hm hy.fixed.ge
      hy.ne_top hx.fixed.le (fun R ↦ (hx.pos R).ne') ha' hev
  -- the largest admissible factor is one
  set S : Set ℝ≥0∞ := {a | a ≤ 1 ∧ ∀ R, a * y R ≤ x R} with hS
  set A := sSup S with hA
  have hA1 : A ≤ 1 := sSup_le fun a ha ↦ ha.1
  have hAy : ∀ R, A * y R ≤ x R := fun R ↦ by
    rw [hA, sSup_eq_iSup', ENNReal.iSup_mul]
    exact iSup_le fun a ↦ a.2.2 R
  have hmem : A + (1 - A) * ε ∈ S :=
    ⟨(calc A + (1 - A) * ε ≤ A + (1 - A) * 1 := by gcongr
        _ = 1 := by rw [mul_one, add_tsub_cancel_of_le hA1]), step A hA1 hAy⟩
  have hAt : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA1
  have hzero : (1 - A) * ε = 0 := by
    have h2 : A + (1 - A) * ε ≤ A + 0 := by rw [add_zero]; exact le_sSup hmem
    exact le_antisymm ((ENNReal.add_le_add_iff_left hAt).mp h2) bot_le
  have h1A : 1 ≤ A := by
    rcases mul_eq_zero.mp hzero with h0 | h0
    · exact tsub_eq_zero_iff_le.mp h0
    · exact absurd h0 hε0
  intro R
  calc y R = 1 * y R := (one_mul _).symm
    _ ≤ A * y R := by gcongr
    _ ≤ x R := hAy R

/-- **The bracket test gives at most one solved charge**: at a positive charge and unnormalised
shares, under `Φ^k(∞) ≤ c·Φ^k(0)` outside a finite set with `c` finite, two solved charges are
equal; the least fixed point is not asked to be a solved charge. -/
theorem IsSolvedCharge.eq_of_eventually_iterate_top_le_mul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x y : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) {k : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᶠ R in cofinite, (⇑(G.chargedPhiAtShares γ m))^[k] ⊤ R ≤
      c * (⇑(G.chargedPhiAtShares γ m))^[k] 0 R) : x = y :=
  le_antisymm (hy.le_of_eventually_iterate_top_le_mul hγ hm hx hc h)
    (hx.le_of_eventually_iterate_top_le_mul hγ hm hy hc h)

end CountableSkeleton

end PricedGrammars

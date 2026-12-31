/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SecantWalk
import PricedGrammars.Classical.NonnegKernel.PowerBounds
import PricedGrammars.Countable.ComparisonAtInfinity
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestFixedPointAgreement

/-!
# The least and the greatest solved charge, read through the secant walk

On a countable skeleton, at a positive charge `γ` and unnormalised shares `m`, let the least fixed
point `Γ̄` of the charged operator `Φ` be a solved charge. Then `Γ̄` is alone: a solved charge
within a bounded factor of `Γ̄`, at every rule or only outside a finite set of rules, is `Γ̄`.
Under the positive rule floor on a productive skeleton the greatest fixed point `Γ̂` is a solved
charge too, every solved charge lies between `Γ̄` and `Γ̂`, and so: the ratio `Γ̂/Γ̄` is identically
one or unbounded along the rules; the solved charge is unique exactly when `Γ̂` is within a bounded
factor of `Γ̄` outside a finite set; and at a rule `R` every solved charge takes one value exactly
when the secant walk of `(Γ̄, Γ̂)` stops almost surely from `R`, the probability that it never
stops being `1 − Γ̄(R)/Γ̂(R)`.

Two tests read off the charges and the shares. The bracket test: if for some `k` and finite `c` the
`k`-th iterate of `Φ` from the top is at most `c` times the `k`-th iterate from zero outside a
finite set of rules, `Γ̄` is the only solved charge. And the kernel of the secant walk of any pair
`(x, x')`, `x'` positive and finite at every rule, is at most the mean matrix of the pricing output
at `x`, entry by entry; so where the generations of that output vanish from a rule and `x'` is a
solved charge, the harmonic part of `x'` under the secant map of the pair vanishes there; if `x` is
a solved charge too, `x'` is at most `x` at that rule.

## Main results

* `PricedGrammars.CountableSkeleton.eq_chargedLfp_of_le_smul` — positive charge, unnormalised
  shares, `Γ̄` a solved charge: a solved charge `x' ≤ c·Γ̄` with `c` finite is `Γ̄`.
* `PricedGrammars.CountableSkeleton.eq_chargedLfp_of_eventually_le_mul` — the same when
  `x' ≤ c·Γ̄` holds only outside a finite set of rules.
* `PricedGrammars.CountableSkeleton.gfp_eq_chargedLfp_or_frequently_lt` — productive, positive
  charge, unnormalised shares, the positive rule floor: `Γ̂ = Γ̄`, or for every finite `c` the rules
  with `c·Γ̄ < Γ̂` form an infinite set.
* `PricedGrammars.CountableSkeleton.existsUnique_isSolvedCharge_iff_eventually_gfp_le_mul` — under
  the same hypotheses, the solved charge is unique iff `Γ̂ ≤ c·Γ̄` outside a finite set for some
  finite `c`.
* `PricedGrammars.CountableSkeleton.isSolvedCharge_iff_eq_chargedLfp_of_iterate_top_le` — the
  bracket test: positive charge, unnormalised shares, `Γ̄` a solved charge, and
  `Φ^k(⊤) ≤ c·Φ^k(0)` outside a finite set with `c` finite: every solved charge is `Γ̄`.
* `PricedGrammars.CountableSkeleton.secantWalkLaw_chargedLfp_gfp_neverStops_eq`,
  `PricedGrammars.CountableSkeleton.forall_isSolvedCharge_apply_eq_iff_secantWalkLaw_gfp`,
  `PricedGrammars.CountableSkeleton.existsUnique_isSolvedCharge_iff_secantWalkLaw_gfp` — under
  `[Countable V]`, productive, positive charge, unnormalised shares, the positive rule floor: the
  secant walk of `(Γ̄, Γ̂)` never stops from `R` with probability `1 − Γ̄(R)/Γ̂(R)`; all solved
  charges agree at `R` iff that walk stops almost surely from `R`; the solved charge is unique iff
  it stops almost surely from every rule.
* `PricedGrammars.CountableSkeleton.secantWalkKernel_le_meanMatrix_pricingOutput` — for `x'`
  positive and finite at every rule and ANY `x`, the kernel of the secant walk of `(x, x')` is at
  most the mean matrix of the pricing output at `x`, entry by entry.
* `PricedGrammars.CountableSkeleton.harmonicPart_secantMap_eq_zero_of_tendsto` — `x'` a solved
  charge: where `(M_x^n 𝟙)(R) → 0` (`M_x` the mean matrix of the pricing output at `x`), the
  harmonic part of `x'` under the secant map of `(x, x')` vanishes at `R`.
* `PricedGrammars.CountableSkeleton.IsSolvedCharge.apply_le_of_tendsto_meanMatrix_pow_smul` —
  positive charge, `x`, `x'` solved charges, `(M_x^n 𝟙)(R) → 0` at the one rule `R`:
  `x'(R) ≤ x(R)`.
* `PricedGrammars.CountableSkeleton.eq_chargedLfp_apply_of_tendsto_meanMatrix_pow_smul` — positive
  charge, `Γ̄` a solved charge, the generations of its output vanishing from `R`: every solved
  charge equals `Γ̄` at `R`.

## Modeling decisions

* Vectors are in `[0, ∞]`; a solved charge is `CountableSkeleton.IsSolvedCharge` (positive, finite
  and fixed at every rule); the least fixed point is the order-theoretic
  `CountableSkeleton.chargedLfp` and the greatest is `OrderHom.gfp` of
  `CountableSkeleton.chargedPhiAtShares`.
* "Outside a finite set of rules" is `∀ᶠ R in Filter.cofinite`; "for every finite `c` the rules with
  `c·Γ̄ < Γ̂` form an infinite set" is `∃ᶠ R in Filter.cofinite`.
* "Every solved charge takes one value at `R`" is stated as: any two solved charges agree at `R`.
* The secant walk and its kernel are `CountableSkeleton.secantWalkLaw` and
  `CountableSkeleton.secantWalkKernel`; "never stops" is `∀ n, ω n ≠ none`. The path-law statements
  assume `[Countable V]`, as the secant walk's path-law theorems do.
* "The generations of the output vanish from `R`" is `(M_x^n 𝟙)(R) → 0`, `M_x` the mean matrix of
  `CountableSkeleton.pricingOutput` at `x`.
* The comparison with the mean matrix re-derives the vanishing-generations uniqueness
  (`CountableSkeleton.isSolvedCharge_iff_eq_chargedLfp_of_tendsto`), at a positive charge, as an
  `example` at the end of the file; that theorem holds without a
  positive charge.

## Scope

* Where a positive charge is assumed it is positive on every production; the form at a charge
  positive on the active productions only is not treated here.
* Where the least fixed point is not a solved charge nothing is said of it: the bracket test and the
  comparisons with `Γ̄` assume it is one. Without the positive rule floor nothing is said about the
  greatest fixed point.
* The bracket test is a sufficient condition only; so is the vanishing of generations. Neither is
  claimed to decide uniqueness.
* The local comparison `IsSolvedCharge.apply_le_of_tendsto_meanMatrix_pow_smul` assumes a positive
  charge; the global form `IsSolvedCharge.le_of_tendsto_meanMatrix_pow_smul` does not.

## Tags

least fixed point, greatest fixed point, solved charge, uniqueness, secant walk, secant map,
comparison at infinity, bracket test, mean matrix, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-! ### The least is alone -/

/-- **The least is alone**: positive charge, unnormalised shares, the least fixed point `Γ̄` a
solved charge; a solved charge `x'` with `x' ≤ c·Γ̄` for a finite `c` is `Γ̄`. -/
theorem eq_chargedLfp_of_le_smul (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedCharge γ m x') {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : x' ≤ c • G.chargedLfp γ m) : x' = G.chargedLfp γ m := by
  set Γ := G.chargedLfp γ m with hΓdef
  set K := G.secantMap γ m Γ x' with hK
  have hzero : K.harmonicPart x' = 0 := by
    funext R
    have hle : ∀ n : ℕ, K.harmonicPart x' R ≤ c * (K ^ n • Γ) R := fun n ↦
      calc K.harmonicPart x' R ≤ (K ^ n • x') R := NonnegKernel.harmonicPart_le_pow_smul K x' n R
        _ ≤ (K ^ n • (c • Γ)) R := NonnegKernel.smul_mono_right (K ^ n) h R
        _ = c * (K ^ n • Γ) R := by rw [smul_comm, Pi.smul_apply, smul_eq_mul]
    have hlim : Tendsto (fun n : ℕ ↦ c * (K ^ n • Γ) R) atTop (𝓝 (c * 0)) :=
      ENNReal.Tendsto.const_mul (tendsto_secantMap_pow_smul_chargedLfp hγ hm hΓ hx' R) (Or.inr hc)
    rw [mul_zero] at hlim
    exact le_antisymm (ge_of_tendsto' hlim hle) bot_le
  have hsum := (chargedLfp_add_harmonicPart_secantMap hγ hm hΓ hx').2
  rw [← hΓdef, ← hK, hzero, add_zero] at hsum
  exact hsum.symm

/-- **The least is alone, read at infinity**: positive charge, unnormalised shares, the least fixed
point `Γ̄` a solved charge; a solved charge `x'` with `x'(R) ≤ c·Γ̄(R)` for a finite `c` at every
rule outside a finite set is `Γ̄`. By comparison at infinity. -/
theorem eq_chargedLfp_of_eventually_le_mul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᶠ R in cofinite, x' R ≤ c * G.chargedLfp γ m R) : x' = G.chargedLfp γ m := by
  set c' := max c 1 with hc'
  have hc'0 : c' ≠ 0 := (zero_lt_one.trans_le (le_max_right c 1)).ne'
  have hc't : c' ≠ ⊤ := max_ne_top hc ENNReal.one_ne_top
  have ha : c'⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (le_max_right c 1)
  have hev : ∀ᶠ R in cofinite, c'⁻¹ * x' R ≤ G.chargedLfp γ m R := h.mono fun R hR ↦ by
    rw [mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul
      (hR.trans (by rw [mul_comm]; gcongr; exact le_max_left c 1))
  have hall := mul_le_of_eventually_mul_le (exists_pos_of_isPositiveCharge hγ) hm hx'.fixed.ge
    hx'.ne_top hΓ.fixed.le (fun R ↦ (hΓ.pos R).ne') ha hev
  refine eq_chargedLfp_of_le_smul hγ hm hΓ hx' hc't fun R ↦ ?_
  have h1 := hall R
  rw [mul_comm, ← div_eq_mul_inv] at h1
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact (ENNReal.div_le_iff hc'0 hc't).mp h1

/-! ### The greatest over the least -/

/-- Under the positive rule floor on a productive skeleton, at unnormalised shares, the solved
charge is unique exactly when the greatest fixed point is the least. -/
theorem existsUnique_isSolvedCharge_iff_gfp_eq_chargedLfp (hP : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) :
    (∃! x, G.IsSolvedCharge γ m x) ↔
      OrderHom.gfp (G.chargedPhiAtShares γ m) = G.chargedLfp γ m := by
  constructor
  · rintro ⟨x, -, hu⟩
    exact (hu _ (isSolvedCharge_gfp hP hm hRF)).trans
      (hu _ (isSolvedCharge_chargedLfp hP hm hRF)).symm
  · intro he
    refine ⟨G.chargedLfp γ m, isSolvedCharge_chargedLfp hP hm hRF, fun y hy ↦ ?_⟩
    have hb := chargedLfp_le_and_le_gfp hy.fixed
    exact le_antisymm (he ▸ hb.2) hb.1

/-- **Unique iff bounded**: productive, positive charge, unnormalised shares, the positive rule
floor; the solved charge is unique exactly when the greatest fixed point `Γ̂` is within a finite
factor of the least `Γ̄` at every rule outside a finite set. -/
theorem existsUnique_isSolvedCharge_iff_eventually_gfp_le_mul (hP : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) :
    (∃! x, G.IsSolvedCharge γ m x) ↔ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ∀ᶠ R in cofinite, OrderHom.gfp (G.chargedPhiAtShares γ m) R ≤ c * G.chargedLfp γ m R := by
  rw [existsUnique_isSolvedCharge_iff_gfp_eq_chargedLfp hP hm hRF]
  constructor
  · intro he
    exact ⟨1, ENNReal.one_ne_top, Eventually.of_forall fun R ↦ by rw [he, one_mul]⟩
  · rintro ⟨c, hc, h⟩
    exact eq_chargedLfp_of_eventually_le_mul hγ hm (isSolvedCharge_chargedLfp hP hm hRF)
      (isSolvedCharge_gfp hP hm hRF) hc h

/-- **The greatest over the least is identically one or unbounded**: productive, positive charge,
unnormalised shares, the positive rule floor; either the greatest fixed point `Γ̂` is the least
`Γ̄`, or for every finite `c` the rules where `c·Γ̄ < Γ̂` form an infinite set. -/
theorem gfp_eq_chargedLfp_or_frequently_lt (hP : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) :
    OrderHom.gfp (G.chargedPhiAtShares γ m) = G.chargedLfp γ m ∨
      ∀ c : ℝ≥0∞, c ≠ ⊤ →
        ∃ᶠ R in cofinite, c * G.chargedLfp γ m R < OrderHom.gfp (G.chargedPhiAtShares γ m) R := by
  rw [← existsUnique_isSolvedCharge_iff_gfp_eq_chargedLfp hP hm hRF,
    existsUnique_isSolvedCharge_iff_eventually_gfp_le_mul hP hγ hm hRF]
  by_cases h : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ∀ᶠ R in cofinite, OrderHom.gfp (G.chargedPhiAtShares γ m) R ≤ c * G.chargedLfp γ m R
  · exact Or.inl h
  · refine Or.inr fun c hc ↦ ?_
    rw [Filter.Frequently]
    intro hev
    exact h ⟨c, hc, hev.mono fun R hR ↦ not_lt.mp hR⟩

/-! ### The bracket test -/

/-- **The bracket test**: positive charge, unnormalised shares, the least fixed point `Γ̄` a solved
charge; if for some `k` and finite `c` the `k`-th iterate of the charged operator from the top is
at most `c` times its `k`-th iterate from zero at every rule outside a finite set, then `Γ̄` is the
only solved charge. -/
theorem isSolvedCharge_iff_eq_chargedLfp_of_iterate_top_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {k : ℕ}
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᶠ R in cofinite, (⇑(G.chargedPhiAtShares γ m))^[k] ⊤ R ≤
      c * (⇑(G.chargedPhiAtShares γ m))^[k] 0 R)
    (y : V → ℝ≥0∞) : G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hΓ⟩
  have hmono : Monotone (⇑(G.chargedPhiAtShares γ m))^[k] :=
    (G.chargedPhiAtShares γ m).monotone.iterate k
  have hup : y ≤ (⇑(G.chargedPhiAtShares γ m))^[k] ⊤ := by
    have := hmono (le_top : y ≤ ⊤)
    rwa [Function.iterate_fixed hy.fixed] at this
  have hlo : (⇑(G.chargedPhiAtShares γ m))^[k] 0 ≤ G.chargedLfp γ m := by
    have := hmono (bot_le : (0 : V → ℝ≥0∞) ≤ G.chargedLfp γ m)
    rwa [Function.iterate_fixed hΓ.fixed] at this
  exact eq_chargedLfp_of_eventually_le_mul hγ hm hΓ hy hc
    (h.mono fun R hR ↦ (hup R).trans (hR.trans (by gcongr; exact hlo R)))

/-! ### Unique at a rule exactly when the secant walk against the greatest stops -/

/-- **The gap to the greatest as the secant walk's survival**: productive, positive charge,
unnormalised shares, the positive rule floor; from every rule `R` the secant walk of the least and
the greatest fixed point `(Γ̄, Γ̂)` never stops with probability `1 − Γ̄(R)/Γ̂(R)`. -/
theorem secantWalkLaw_chargedLfp_gfp_neverStops_eq [Countable V] (hP : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (R : V) :
    G.secantWalkLaw γ m (G.chargedLfp γ m) (OrderHom.gfp (G.chargedPhiAtShares γ m)) R
        {ω | ∀ n, ω n ≠ none} =
      1 - G.chargedLfp γ m R / OrderHom.gfp (G.chargedPhiAtShares γ m) R :=
  secantWalkLaw_chargedLfp_neverStops_eq hγ hm (isSolvedCharge_chargedLfp hP hm hRF)
    (isSolvedCharge_gfp hP hm hRF) R

/-- **Unique at a rule exactly when the secant walk against the greatest stops**: productive,
positive charge, unnormalised shares, the positive rule floor; any two solved charges agree at the
rule `R` exactly when the secant walk of `(Γ̄, Γ̂)` stops almost surely from `R`. -/
theorem forall_isSolvedCharge_apply_eq_iff_secantWalkLaw_gfp [Countable V] (hP : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (R : V) :
    (∀ x y, G.IsSolvedCharge γ m x → G.IsSolvedCharge γ m y → x R = y R) ↔
      G.secantWalkLaw γ m (G.chargedLfp γ m) (OrderHom.gfp (G.chargedPhiAtShares γ m)) R
        {ω | ∀ n, ω n ≠ none} = 0 := by
  have hΓ := isSolvedCharge_chargedLfp hP hm hRF
  have hT := isSolvedCharge_gfp hP hm hRF
  rw [← eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero hγ hm hΓ hT R]
  refine ⟨fun h ↦ h _ _ hT hΓ, fun he x y hx hy ↦ ?_⟩
  have key : ∀ z, G.IsSolvedCharge γ m z → z R = G.chargedLfp γ m R := fun z hz ↦ by
    have hb := chargedLfp_le_and_le_gfp hz.fixed
    exact le_antisymm (he ▸ hb.2 R) (hb.1 R)
  rw [key x hx, key y hy]

/-- **Unique exactly when the secant walk against the greatest stops from every rule**:
productive, positive charge, unnormalised shares, the positive rule floor. -/
theorem existsUnique_isSolvedCharge_iff_secantWalkLaw_gfp [Countable V] (hP : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) :
    (∃! x, G.IsSolvedCharge γ m x) ↔
      ∀ R, G.secantWalkLaw γ m (G.chargedLfp γ m) (OrderHom.gfp (G.chargedPhiAtShares γ m)) R
        {ω | ∀ n, ω n ≠ none} = 0 := by
  have hΓ := isSolvedCharge_chargedLfp hP hm hRF
  have hT := isSolvedCharge_gfp hP hm hRF
  rw [existsUnique_isSolvedCharge_iff_gfp_eq_chargedLfp hP hm hRF, funext_iff]
  exact forall_congr' fun R ↦ eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero hγ hm hΓ hT R

/-! ### The secant walk against the mean matrix of the output -/

/-- **The secant walk's kernel is at most the mean matrix of the output**: for `x'` positive and
finite at every rule and any `x`, entry by entry, the kernel of the secant walk of `(x, x')` is at
most the mean matrix of the pricing output at `x`. -/
theorem secantWalkKernel_le_meanMatrix_pricingOutput (x : V → ℝ≥0∞) {x' : V → ℝ≥0∞}
    (h0 : ∀ R, x' R ≠ 0) (ht : ∀ R, x' R ≠ ⊤) :
    G.secantWalkKernel γ m x x' ≤ G.meanMatrix (G.pricingOutput γ m x) := by
  intro R S
  rw [secantWalkKernel_eq_tsum x x' (h0 R) (ht R), meanMatrix_apply]
  refine ENNReal.tsum_le_tsum fun p ↦ mul_le_mul' le_rfl ?_
  rcases Nat.eq_zero_or_pos (G.mult R p S) with hc | hc
  · simp [hc]
  · have hle : (G.mult R p S : ℝ≥0∞) * x' S ≤ G.prodCharge γ x' p := by
      rw [prodCharge_eq_tsum]
      exact le_add_left (ENNReal.le_tsum (f := fun S ↦ (G.mult R p S : ℝ≥0∞) * x' S) S)
    calc (G.mult R p S : ℝ≥0∞) * x' S / G.prodCharge γ x' p ≤ 1 :=
          ENNReal.div_le_of_le_mul (by rwa [one_mul])
      _ ≤ G.mult R p S := by exact_mod_cast hc

/-- **Vanishing generations of the output kill the harmonic part**: `x'` a solved charge and `x`
any vector; if the generations of the pricing output at `x` vanish from `R`,
`(M_x^n 𝟙)(R) → 0`, the harmonic part of `x'` under the secant map of `(x, x')` is zero at `R`. -/
theorem harmonicPart_secantMap_eq_zero_of_tendsto (x : V → ℝ≥0∞) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedCharge γ m x') {R : V}
    (h : Tendsto (fun n : ℕ ↦ (G.meanMatrix (G.pricingOutput γ m x) ^ n • (1 : V → ℝ≥0∞)) R)
      atTop (𝓝 0)) :
    (G.secantMap γ m x x').harmonicPart x' R = 0 := by
  have h0 : ∀ S, x' S ≠ 0 := fun S ↦ (hx'.pos S).ne'
  have hle : ∀ n : ℕ, (G.secantMap γ m x x').harmonicPart x' R ≤
      x' R * (G.meanMatrix (G.pricingOutput γ m x) ^ n • (1 : V → ℝ≥0∞)) R := fun n ↦ by
    have hK : (G.secantMap γ m x x' ^ n • x') R =
        x' R * (G.secantWalkKernel γ m x x' ^ n • (1 : V → ℝ≥0∞)) R := by
      rw [NonnegKernel.smul_apply (G.secantWalkKernel γ m x x' ^ n)]
      simp only [Pi.one_apply, mul_one]
      rw [tsum_secantWalkKernel_pow x h0 hx'.ne_top n R,
        ENNReal.mul_div_cancel (h0 R) (hx'.ne_top R)]
    calc (G.secantMap γ m x x').harmonicPart x' R ≤ (G.secantMap γ m x x' ^ n • x') R :=
          NonnegKernel.harmonicPart_le_pow_smul _ x' n R
      _ = x' R * (G.secantWalkKernel γ m x x' ^ n • (1 : V → ℝ≥0∞)) R := hK
      _ ≤ x' R * (G.meanMatrix (G.pricingOutput γ m x) ^ n • (1 : V → ℝ≥0∞)) R := by
          gcongr
          exact NonnegKernel.pow_smul_le_pow_smul_of_le
            (secantWalkKernel_le_meanMatrix_pricingOutput x h0 hx'.ne_top) n 1 R
  have hlim : Tendsto (fun n : ℕ ↦
      x' R * (G.meanMatrix (G.pricingOutput γ m x) ^ n • (1 : V → ℝ≥0∞)) R) atTop (𝓝 (x' R * 0)) :=
    ENNReal.Tendsto.const_mul h (Or.inr (hx'.ne_top R))
  rw [mul_zero] at hlim
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

/-- **Vanishing generations from one rule, read at that rule**: positive charge, `x` and `x'`
solved charges; if the generations of the pricing output at `x` vanish from `R`, then
`x'(R) ≤ x(R)`. -/
theorem IsSolvedCharge.apply_le_of_tendsto_meanMatrix_pow_smul (hγ : G.IsPositiveCharge γ)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') {R : V}
    (h : Tendsto (fun n : ℕ ↦ (G.meanMatrix (G.pricingOutput γ m x) ^ n • (1 : V → ℝ≥0∞)) R)
      atTop (𝓝 0)) :
    x' R ≤ x R := by
  obtain ⟨h1, h2⟩ := potential_add_harmonicPart_secantMap_pair hγ hx hx'
  have e1 := congrFun h1 R
  have e2 := congrFun h2 R
  rw [Pi.add_apply] at e1 e2
  rw [harmonicPart_secantMap_eq_zero_of_tendsto x hx' h, add_zero] at e2
  rw [← e1, ← e2]
  exact le_self_add

/-- **The least is the value at every rule where the generations of its output vanish**: positive
charge, the least fixed point `Γ̄` a solved charge; if the generations of the pricing output at `Γ̄`
vanish from `R`, every solved charge equals `Γ̄` at `R`. -/
theorem eq_chargedLfp_apply_of_tendsto_meanMatrix_pow_smul (hγ : G.IsPositiveCharge γ)
    (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedCharge γ m x') {R : V}
    (h : Tendsto (fun n : ℕ ↦
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ n • (1 : V → ℝ≥0∞)) R)
      atTop (𝓝 0)) :
    x' R = G.chargedLfp γ m R :=
  le_antisymm (IsSolvedCharge.apply_le_of_tendsto_meanMatrix_pow_smul hγ hΓ hx' h)
    (OrderHom.lfp_le_fixed _ hx'.fixed R)

/-- The vanishing-generations uniqueness, at a positive charge, from the secant walk's kernel. -/
example (hγ : G.IsPositiveCharge γ) (hpos : ∀ R, 0 < G.chargedLfp γ m R)
    (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤)
    (h : ∀ R, Tendsto (fun n : ℕ ↦
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ n • (1 : V → ℝ≥0∞)) R)
      atTop (𝓝 0))
    (y : V → ℝ≥0∞) : G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m := by
  have hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m) :=
    ⟨hpos, hfin, chargedPhiAtShares_chargedLfp γ m⟩
  exact ⟨fun hy ↦ funext fun R ↦ eq_chargedLfp_apply_of_tendsto_meanMatrix_pow_smul hγ hΓ hy (h R),
    fun hy ↦ hy ▸ hΓ⟩

end CountableSkeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Witness.CountableNonGenericRuleWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.KarlinOccupancy

/-!
# A safe law with branching rows whose discovery exponent is one

On the one-rule skeleton `R → ε | ⟨R⟩^k` (`k ≥ 1`) at the cubic-tail law
`Q(⟨R⟩^k) = (k+1)^{−3}`, `Q(ε) = 2 − ζ(3)`
(`PricedGrammars.CountableSkeleton.NonGenericRuleWitness.cubeTailLaw`, safe, of mean
`ζ(2) − ζ(3) < 1/2`), every order `β < 1` has an infinite powered sum `Y_β`, so the discovery
exponent and the critical order are one at a safe law with branching rows.

The reason is not the inequality `Σ_p Q(p)^β > 1` alone: the powered sum is the least solution
in `[0, ∞]` of `Y = f_β(Y)`, `f_β(y) = Σ_k Q(⟨R⟩^k)^β y^k`, and a row with `Σ_p Q(p)^β > 1` can
still have a finite least solution. Here no finite `y` solves it. Below one,
`f_β(y) ≥ f_1(y) ≥ 1 − m(1 − y) ≥ y` with `m = ζ(2) − ζ(3) < 1` the mean, and the first inequality
is strict at the term `k = 0`; above one, `f_β(y) ≥ f_1(y) = ∞`, the series having radius one.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.NonGenericRuleWitness`.

* `poweredSum_cubeTailLaw_eq_generatingMap` — the powered sum solves `Y = Σ_k Q_k^β Y^k` at every
  order `β ≥ 0`.
* `le_tsum_cubeTailRow_mul_pow` — `f_1(t) ≥ t` on `[0, 1]`.
* `poweredSum_cubeTailLaw_eq_top` — `Y_β = ∞` for every `β < 1`.
* `discoveryExponent_cubeTailLaw`, `criticalOrder_cubeTailLaw` — both are one.

## Modeling decisions

* The powered sums are `CountableSkeleton.poweredSum` of the law's rows, the series over finite
  derivations; their fixed-point equation is that of their tree total.

## Scope

A witness: one rule, one law. The argument uses the mean below one and the radius one of the row's
generating series; it is not a general criterion.

## Tags

witness, countable skeleton, rule with infinitely many productions, discovery exponent, powered sum,
safe law
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace NonGenericRuleWitness

open FamilyOfALawWitness

/-- **The powered sum solves its fixed-point equation**: `Y_β = Σ_k Q_k^β Y_β^k` at every order
`β ≥ 0`. -/
theorem poweredSum_cubeTailLaw_eq_generatingMap {β : ℝ} (hβ : 0 ≤ β) :
    powerSkeleton.poweredSum cubeTailLaw.rows β () =
      ∑' k : ℕ, cubeTailLaw.rows () k ^ β * powerSkeleton.poweredSum cubeTailLaw.rows β () ^ k := by
  rw [poweredSum_eq_extinctionVector _ hβ]
  conv_lhs => rw [← generatingMap_extinctionVector]
  rw [generatingMap_apply]
  refine tsum_congr fun (k : ℕ) => ?_
  change _ * (Finsupp.single () k).prod _ = _
  rw [Finsupp.prod_single_index (by simp)]

/-- **The cubic-tail row's generating series lies above the diagonal on `[0, 1]`**:
`Σ_k Q_k t^k ≥ t`, since `1 − Σ_k Q_k t^k ≤ m(1 − t)` with the mean `m < 1`. -/
theorem le_tsum_cubeTailRow_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ ∑' k : ℕ, cubeTailRow k * t ^ k := by
  have hc := hasSum_cubeTailRow
  have hpos := fun k => (cubeTailRow_pos k).le
  have hS : Summable fun k : ℕ => cubeTailRow k * t ^ k :=
    hc.summable.of_nonneg_of_le (fun k => mul_nonneg (hpos k) (pow_nonneg ht0 k))
      fun k => mul_le_of_le_one_right (hpos k) (pow_le_one₀ ht0 ht1)
  have h1 : HasSum (fun k : ℕ => cubeTailRow k * (1 - t ^ k))
      (1 - ∑' k : ℕ, cubeTailRow k * t ^ k) := by
    have := hc.sub hS.hasSum
    refine this.congr_fun fun k => ?_
    ring
  have h2 : HasSum (fun k : ℕ => cubeTailRow k * k * (1 - t))
      ((Real.pi ^ 2 / 6 - zetaThree) * (1 - t)) := hasSum_mul_cubeTailRow.mul_right _
  have hle := hasSum_le (fun k => ?_) h1 h2
  · have hm := meanValue_lt_half
    nlinarith
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hpos k)
    have := ProbabilityTheory.Occupancy.one_sub_pow_le (q := 1 - t) (by linarith) k
    rwa [sub_sub_cancel] at this

/-- **Every order below one has an infinite powered sum** at the cubic-tail law: `Y_β = ∞` for
`β < 1`. -/
theorem poweredSum_cubeTailLaw_eq_top {β : ℝ} (hβ : β < 1) :
    powerSkeleton.poweredSum cubeTailLaw.rows β () = ⊤ := by
  have hmain : ∀ β : ℝ, 0 ≤ β → β < 1 → powerSkeleton.poweredSum cubeTailLaw.rows β () = ⊤ := by
    intro β hβ0 hβ1
    by_contra hne
    set Y := powerSkeleton.poweredSum cubeTailLaw.rows β ()
    have hfix := poweredSum_cubeTailLaw_eq_generatingMap hβ0
    have hQ1 : ∀ k, cubeTailLaw.rows () k ≤ 1 := fun k =>
      (ENNReal.le_tsum k).trans (cubeTailLaw.tsum_rows ()).le
    have hQβ : ∀ k, cubeTailLaw.rows () k ≤ cubeTailLaw.rows () k ^ β := fun k => by
      conv_lhs => rw [← ENNReal.rpow_one (cubeTailLaw.rows () k)]
      exact ENNReal.rpow_le_rpow_of_exponent_ge (hQ1 k) hβ1.le
    rcases le_or_gt Y 1 with hY | hY
    · -- below one: `Y < f_1(Y) ≤ f_β(Y) = Y`
      set t := Y.toReal
      have hYt : Y = ENNReal.ofReal t := (ENNReal.ofReal_toReal hne).symm
      have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
      have ht1 : t ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top hY; rwa [ENNReal.toReal_one] at this
      have hlow : Y ≤ ∑' k : ℕ, cubeTailLaw.rows () k * Y ^ k := by
        have hS : Summable fun k : ℕ => cubeTailRow k * t ^ k :=
          hasSum_cubeTailRow.summable.of_nonneg_of_le
            (fun k => mul_nonneg (cubeTailRow_pos k).le (pow_nonneg ht0 k))
            fun k => mul_le_of_le_one_right (cubeTailRow_pos k).le (pow_le_one₀ ht0 ht1)
        have heq : ∑' k : ℕ, cubeTailLaw.rows () k * Y ^ k =
            ENNReal.ofReal (∑' k : ℕ, cubeTailRow k * t ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (cubeTailRow_pos k).le (pow_nonneg ht0 k)) hS]
          refine tsum_congr fun k => ?_
          rw [cubeTailLaw_rows, hYt, ← ENNReal.ofReal_pow ht0,
            ← ENNReal.ofReal_mul (cubeTailRow_pos k).le]
        rw [heq, hYt]
        exact ENNReal.ofReal_le_ofReal (le_tsum_cubeTailRow_mul_pow ht0 ht1)
      have hfin : ∑' k : ℕ, cubeTailLaw.rows () k * Y ^ k ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun k =>
          mul_le_of_le_one_right' (pow_le_one₀ zero_le hY)).trans (cubeTailLaw.tsum_rows ()).le)
      have h0 : cubeTailLaw.rows () 0 < cubeTailLaw.rows () 0 ^ β := by
        conv_lhs => rw [← ENNReal.rpow_one (cubeTailLaw.rows () 0)]
        refine ENNReal.rpow_lt_rpow_of_exponent_gt (isPositiveLaw_cubeTailLaw () 0)
          (ENNReal.ofReal_lt_one.2 ?_) hβ1
        simp only [cubeTailRow, if_true]
        linarith [le_zetaThree]
      have hlt : ∑' k : ℕ, cubeTailLaw.rows () k * Y ^ k <
          ∑' k : ℕ, cubeTailLaw.rows () k ^ β * Y ^ k :=
        ENNReal.tsum_lt_tsum (i := 0) hfin (fun k => mul_le_mul' (hQβ k) le_rfl)
          (by simpa using h0)
      exact absurd (hfix ▸ hlow.trans_lt hlt) (lt_irrefl _)
    · -- above one: `f_β(Y) ≥ f_1(Y) = ∞`
      set y := Y.toReal
      have hy : 1 < y := by
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hne).2 hY
        rwa [ENNReal.toReal_one] at this
      have hYy : Y = ENNReal.ofReal y := (ENNReal.ofReal_toReal hne).symm
      refine hne (hfix.trans (top_unique ?_))
      rw [tsum_eq_zero_add' ENNReal.summable]
      refine le_add_left ((tsum_ofReal_pow_div_cube_eq_top hy).symm.le.trans
        (ENNReal.tsum_le_tsum fun k => ?_))
      calc ENNReal.ofReal (y ^ (k + 1) / ((k : ℝ) + 2) ^ 3)
          = cubeTailLaw.rows () (k + 1) * Y ^ (k + 1) := by
            rw [cubeTailLaw_rows, hYy, ← ENNReal.ofReal_pow (by linarith),
              ← ENNReal.ofReal_mul (cubeTailRow_pos _).le, cubeTailRow,
              if_neg (Nat.succ_ne_zero k)]
            push_cast
            ring_nf
        _ ≤ cubeTailLaw.rows () (k + 1) ^ β * Y ^ (k + 1) := mul_le_mul' (hQβ _) le_rfl
  rcases le_or_gt 0 β with hb | hb
  · exact hmain β hb hβ
  · exact top_unique ((hmain 0 le_rfl one_pos).symm.le.trans
      (poweredSum_le_poweredSum cubeTailLaw hb.le ()))

/-- **The discovery exponent of the cubic-tail law is one**, at a safe law with branching rows. -/
theorem discoveryExponent_cubeTailLaw : powerSkeleton.discoveryExponent cubeTailLaw.rows () = 1 :=
  le_antisymm (discoveryExponent_le_one cubeTailLaw ())
    (le_discoveryExponent cubeTailLaw fun _ _ hγ => poweredSum_cubeTailLaw_eq_top hγ)

/-- **The critical order of the cubic-tail law is one.** -/
theorem criticalOrder_cubeTailLaw : powerSkeleton.criticalOrder cubeTailLaw.rows () = 1 := by
  refine le_antisymm ?_ (le_criticalOrder cubeTailLaw.rows fun k hk =>
    poweredSum_cubeTailLaw_eq_top (by exact_mod_cast hk))
  have := criticalOrder_le cubeTailLaw.rows (s := ()) (k := 1)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (poweredSum_le_one cubeTailLaw le_rfl ()))
  exact_mod_cast this

/-- **The discovery exponent is one at a safe law with branching rows**: the cubic-tail law is
safe, every order below one inflates the row (`Σ_p Q(p)^β > 1`) and has an infinite powered sum,
and the discovery exponent and the critical order are one. -/
theorem discovery_cubeTailLaw :
    powerSkeleton.IsSafeLaw cubeTailLaw ∧
    (∀ β : ℝ, β < 1 → 1 < ∑' k : ℕ, cubeTailLaw.rows () k ^ β ∧
      powerSkeleton.poweredSum cubeTailLaw.rows β () = ⊤) ∧
    powerSkeleton.discoveryExponent cubeTailLaw.rows () = 1 ∧
    powerSkeleton.criticalOrder cubeTailLaw.rows () = 1 :=
  ⟨isSafeLaw_cubeTailLaw, fun _ hβ => ⟨one_lt_tsum_rpow_cubeTailLaw hβ (),
    poweredSum_cubeTailLaw_eq_top hβ⟩, discoveryExponent_cubeTailLaw, criticalOrder_cubeTailLaw⟩

end NonGenericRuleWitness

end CountableSkeleton

end PricedGrammars

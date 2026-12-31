/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CertificateFloor
public import PricedGrammars.Witness.OneSizeStageWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Witness: a certificate at a finite horizon can exceed the discovery exponent

At priced rows and a horizon `x > 1` at which some tuple of the grid qualifies
(`CertificateFloor.rpow_flooredCertExponent_le_countingFunction`), the certificate of a widening
grid bounds the exponent of the counting function at its own horizon `x`: at least `x` to the
certificate derivations have mass at least `1/x`. It is not a lower bound on the discovery exponent.
On `S → a | b` at equal masses the discovery exponent is `0`, and at every widening grid the
certificate is positive at every large horizon.

## Main results

* `FiniteHorizonCertificateWitness.discoveryExponent_lt_flooredCertExponent`: the comparison.

## Modeling decisions

* **Every grid.** The certificate is read for an arbitrary `WideningGrid`; the reading that
  qualifies is taken at size one, order one, and a window of half-width `10`.

## Scope

One skeleton and one law; the size of the certificate is not computed.

## Tags

census, discovery exponent, certificate, widening grid, counting function, witness
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace PricedGrammars

namespace FiniteHorizonCertificateWitness

open Skeleton DerivationLaw RampBaseUniformWitness OneRuleTwoTerminalsWitness OneSizeStageWitness

/-- At size one the stratum of order `b` of the even law on `S → a | b` is `2^(1 - b)`. -/
theorem strataSum_evenLaw (b : ℝ) :
    twoWordSkeleton.strataSum evenLaw () 1 b =
      ENNReal.ofReal (Real.exp ((1 - b) * Real.log 2)) := by
  have h : ∀ τ : twoWordSkeleton.Derivation (), (if nodeCount τ = 1 then
      ENNReal.ofReal (τ.prob evenLaw) ^ b else 0) = ENNReal.ofReal (τ.prob evenLaw) ^ b :=
    fun τ => if_pos (nodeCount_eq_one τ)
  have h2 : ENNReal.ofReal (1 / 2) ^ b = ENNReal.ofReal (Real.exp (-b * Real.log 2)) := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num), one_div,
      Real.log_inv]
    ring_nf
  rw [strataSum]
  simp_rw [h]
  rw [tsum_derivation, prob_word, prob_word]
  change ENNReal.ofReal (1 / 2) ^ b + ENNReal.ofReal (1 / 2) ^ b = _
  rw [h2, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]
  congr 1
  rw [show (1 - b) * Real.log 2 = Real.log 2 + -b * Real.log 2 by ring, Real.exp_add,
    Real.exp_log two_pos]

/-- The real value of the stratum of size one and order `b` of the even law on `S → a | b` is
`2^(1 - b)`. -/
theorem toReal_strataSum_evenLaw (b : ℝ) :
    (twoWordSkeleton.strataSum evenLaw () 1 b).toReal = Real.exp ((1 - b) * Real.log 2) := by
  rw [strataSum_evenLaw, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **A certificate at a finite horizon is no lower bound on the discovery exponent.** At the even
law on `S → a | b` (equal masses) the discovery exponent is `0`, and at every widening grid the
certificate is positive at every large horizon. At a horizon `x > 1` where some tuple of the grid
qualifies, the certificate bounds the exponent of the counting function at that horizon
(`CertificateFloor.rpow_flooredCertExponent_le_countingFunction`). -/
theorem discoveryExponent_lt_flooredCertExponent (g : WideningGrid) :
    twoWordSkeleton.discoveryExponent evenLaw () = 0 ∧
      ∀ᶠ x in atTop, twoWordSkeleton.discoveryExponent evenLaw () <
        g.flooredCertExponent (twoWordSkeleton.strataSum evenLaw ()) x := by
  have h0 : twoWordSkeleton.discoveryExponent evenLaw () = 0 := by
    refine le_antisymm (csInf_le ⟨0, fun β hβ => hβ.1⟩ ⟨le_rfl, ?_⟩)
      (Real.sInf_nonneg fun β hβ => hβ.1)
    rw [poweredSum_eq]
    simp
  refine ⟨h0, ?_⟩
  rw [h0]
  filter_upwards [eventually_ge_atTop (Real.exp 21), g.K_tendsto.eventually_ge_atTop 32,
    g.aMin_tendsto.eventually_lt_const one_pos, g.aMax_tendsto.eventually_ge_atTop 11]
    with x hx hK hmin hmax
  have hx1 : 1 < x := (Real.one_lt_exp_iff.2 (by norm_num)).trans_le hx
  have hlog : 21 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).2 hx
  set k := g.K x with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set c : ℝ := ((k / 2 : ℕ) : ℝ) / k with hc
  have hc1 : c ≤ 1 / 2 := by
    rw [hc, div_le_iff₀ hk0]
    have : ((k / 2 : ℕ) : ℝ) * 2 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 2
    linarith
  have hc2 : 1 / 4 ≤ c := by
    rw [hc, le_div_iff₀ hk0]
    have : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 4 * (k / 2))
    linarith
  have hint : ∀ j : ℤ, WideningGrid.OnLattice k (j : ℝ) := fun j =>
    ⟨j * k, by push_cast; field_simp⟩
  have hcl : WideningGrid.OnLattice k c := ⟨((k / 2 : ℕ) : ℤ), by rw [hc]; push_cast; rfl⟩
  let p : WideningGrid.Tuple := ⟨1, 1, c, 32, 10 + c, 10⟩
  have hmem : p ∈ g.gridTuples x := by
    refine WideningGrid.mem_gridTuples_iff.2 ⟨hx1, ⟨le_rfl, ?_⟩, ⟨?_, ?_⟩, ⟨one_pos, le_rfl⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, hcl, ?_, ?_⟩
    · change ((1 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_one, le_div_iff₀ (g.aMin_pos x hx1)]
      linarith
    · change g.aMin x ≤ 10 + c
      linarith
    · change 10 + c ≤ g.aMax x
      linarith
    · change 0 < c
      linarith
    · change c < 1
      linarith
    · change (0 : ℝ) < 32
      norm_num
    · change (32 : ℝ) ≤ k
      exact_mod_cast hK
    · change (0 : ℝ) < 10
      norm_num
    · change (10 : ℝ) ≤ k
      exact_mod_cast (by omega : 10 ≤ k)
    · refine ⟨10 * k + ((k / 2 : ℕ) : ℤ), ?_⟩
      change 10 + c = ((10 * k + ((k / 2 : ℕ) : ℤ) : ℤ) : ℝ) / (k : ℝ)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, add_div,
        mul_div_cancel_right₀ _ hk0.ne', hc]
      norm_num
    · exact_mod_cast hint 1
    · exact_mod_cast hint 32
    · exact_mod_cast hint 10
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have h16 : Real.exp (-4) ≤ 1 / 16 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (16 : ℝ) ≤ Real.exp 4 := by
      have := pow_le_pow_left₀ (by norm_num) h1 4
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      exact this
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  have hS1 : (twoWordSkeleton.strataSum evenLaw () p.n p.β).toReal = 1 := by
    change (twoWordSkeleton.strataSum evenLaw () 1 1).toReal = 1
    rw [toReal_strataSum_evenLaw]
    simp
  have hplus : WideningGrid.epsPlus (twoWordSkeleton.strataSum evenLaw ()) p ≤ 1 / 16 := by
    rw [WideningGrid.epsPlus, hS1, div_one]
    change Real.exp (-(c * (10 + c + 10) * ((1 : ℕ) : ℝ))) *
      (twoWordSkeleton.strataSum evenLaw () 1 (1 - c)).toReal ≤ _
    rw [toReal_strataSum_evenLaw, ← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans h16
    push_cast
    nlinarith
  have hminus : WideningGrid.epsMinus (twoWordSkeleton.strataSum evenLaw ()) p ≤ 1 / 16 := by
    rw [WideningGrid.epsMinus, hS1, div_one]
    change Real.exp (32 * (10 + c - 10) * ((1 : ℕ) : ℝ)) *
      (twoWordSkeleton.strataSum evenLaw () 1 (1 + 32)).toReal ≤ _
    rw [toReal_strataSum_evenLaw, ← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans h16
    push_cast
    linarith
  have hq : WideningGrid.Qualifies (twoWordSkeleton.strataSum evenLaw ()) x p := by
    refine ⟨?_, ?_, ?_, ?_, by linarith⟩
    · change twoWordSkeleton.strataSum evenLaw () 1 _ ≠ ⊤
      rw [strataSum_evenLaw]
      exact ENNReal.ofReal_ne_top
    · change twoWordSkeleton.strataSum evenLaw () 1 _ ≠ ⊤
      rw [strataSum_evenLaw]
      exact ENNReal.ofReal_ne_top
    · rw [hS1]
      exact one_pos
    · refine (Real.exp_le_exp.2 ?_).trans hx
      change (10 + c + 10) * ((1 : ℕ) : ℝ) ≤ 21
      push_cast
      linarith
  have hval : 0 < WideningGrid.value (twoWordSkeleton.strataSum evenLaw ()) x p := by
    rw [WideningGrid.value, hS1, mul_one]
    refine div_pos (Real.log_pos ?_) (by linarith)
    have he : 5 / 4 ≤ Real.exp (p.β * (p.a - p.δ) * p.n) := by
      change 5 / 4 ≤ Real.exp (1 * (10 + c - 10) * ((1 : ℕ) : ℝ))
      have := Real.add_one_le_exp (1 * (10 + c - 10) * ((1 : ℕ) : ℝ))
      push_cast at this ⊢
      linarith
    calc (1 : ℝ) < 7 / 8 * (5 / 4) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) he (by norm_num) (by linarith)
  exact hval.trans_le ((WideningGrid.value_le_certExponent hmem hq).trans
    (WideningGrid.certExponent_le_flooredCertExponent _ _ _))

end FiniteHorizonCertificateWitness

end PricedGrammars

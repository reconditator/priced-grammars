/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.OutputLowerBound

/-!
# A power-of-two lower bound on the output probabilities of a productive priced grammar

On a finite, productive skeleton with `r` rules, if every charge lies between `2^{-L}`
and `2^L`, every share is at least `2^{-L}`, every rule has at most `2^L` productions and every
production fewer than `2^L` references, then every probability of the pricing output is at least
`2^{-6·L·(r + 1)}`. The exponent is linear in `L` and in `r`: no output probability is doubly
exponentially small in the size of the data.

## Main results

* `Skeleton.depthMax_le_card` — on a productive finite skeleton the largest productive depth is
  at most the number of rules.
* `Skeleton.PricedGrammar.inv_two_pow_le_output` — the bound
  `P(p|R) ≥ 2^{-6·L·(r + 1)}`, for `L ≥ 1`, on a productive skeleton,
  at a priced grammar (a positive charge and a share vector).

## Modeling decisions

* The bound is a real inequality in the data; no bit size of a rational is formalised. A datum
  `a/b` of a code with numerator and denominator below `2^L` lies in `[2^{-L}, 2^L]`, which is how
  the hypotheses read in a bit model.
* The structural quantities enter through `Skeleton.maxDeg` (the most productions of a rule) and
  `Skeleton.maxMult` (the most references of a production). The route is
  `Skeleton.PricedGrammar.shares_mul_leastCharge_div_le_output_of_depth`, with the productive
  depth at most the number of rules.
* The shares are a share vector of the finite layer (`Skeleton.IsShareVector`); no upper bound
  on a share is assumed.

## Scope

* A lower bound only, not claimed sharp; the constant `6` is not optimised.
* Finite, productive skeletons at a share vector of the finite layer.
* Beside it: the exact solved charge may need exponentially many digits. On an acyclic grammar with
  `2n + 2` productions, charges in `{1, 2}` and equal shares, the solved charge at the top rule is a
  rational of reduced denominator at least `3^{2^n}`
  (`PricedGrammars.LongDenominatorChainWitness.exists_den_ge_three_pow_two_pow`); and on the
  one-rule loop with exit share `2^{-L}`, at the unit charge, the solved charge is `√(2^{L+1})`
  (`PricedGrammars.LoopExitWallWitness.chargedLfp_two_pow`). The bound here holds at such data all
  the same; it says nothing about the number of digits of a solved charge.

## Tags

pricing output, lower bound, productive depth, size of the data
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The productive depth is at most the number of rules**: on a productive finite skeleton,
`depth_max ≤ |V|`. -/
theorem depthMax_le_card (hG : G.Productive) : G.depthMax ≤ Fintype.card V :=
  Finset.sup_le fun R _ ↦ G.depth_le_card (hG R)

namespace PricedGrammar

/-- **No output probability is doubly exponentially small**: on a productive skeleton
with `r` rules, at a priced grammar whose charges lie in `[2^{-L}, 2^L]` and whose shares are at
least `2^{-L}`, with at most `2^L` productions at a rule and fewer than `2^L` references in a
production, every probability of the pricing output is at least `2^{-6·L·(r + 1)}`. -/
theorem inv_two_pow_le_output (hG : G.Productive) (P : G.PricedGrammar)
    {L : ℕ} (hL : 0 < L) (hγlo : ∀ R p, ((2 : ℝ) ^ L)⁻¹ ≤ P.charge R p)
    (hγhi : ∀ R p, P.charge R p ≤ 2 ^ L) (hm : ∀ R p, ((2 : ℝ) ^ L)⁻¹ ≤ P.shares R p)
    (hn : G.maxDeg ≤ 2 ^ L) (hc : G.maxMult < 2 ^ L) (R : V) (p : G.Production R) :
    ((2 : ℝ) ^ (6 * L * (Fintype.card V + 1)))⁻¹ ≤ P.output R p := by
  have : Nonempty ((R : V) × G.Production R) := ⟨⟨R, p⟩⟩
  set a : ℝ := 2 ^ L with ha_def
  set r := Fintype.card V
  have ha2 : 2 ≤ a := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hmpos : ∀ R p, 0 < P.shares R p := fun R p ↦ P.isShareVector.1 R p
  have hγmin : a⁻¹ ≤ G.leastCharge P.charge := (le_leastCharge_iff _).2 hγlo
  have hγmax : G.maxCharge P.charge ≤ a := by
    unfold maxCharge
    rw [dif_pos ‹_›]
    exact Finset.sup'_le _ _ fun q _ ↦ hγhi q.1 q.2
  have hmmin : a⁻¹ ≤ G.minMult P.shares := by
    unfold minMult
    rw [dif_pos Finset.univ_nonempty]
    exact Finset.le_inf' _ _ fun q _ ↦ hm q.1 q.2
  have hmmin0 : 0 < G.minMult P.shares := G.minMult_pos _ hmpos
  have hnR : (G.n R : ℝ) ≤ a := by
    have : G.n R ≤ 2 ^ L := (G.n_le_maxDeg R).trans hn
    rw [ha_def]; exact_mod_cast this
  have hdeg : (G.maxDeg : ℝ) ≤ a := by rw [ha_def]; exact_mod_cast hn
  have hmult : 1 + (G.maxMult : ℝ) ≤ a := by
    have : G.maxMult + 1 ≤ 2 ^ L := hc
    rw [ha_def]; exact_mod_cast (by omega : 1 + G.maxMult ≤ 2 ^ L)
  have hmult' : (G.maxMult : ℝ) ≤ a := by linarith
  set K : ℝ := (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult P.shares with hK
  have hK0 : 0 ≤ K := by positivity
  have hK : K ≤ a ^ 3 := by
    rw [hK, div_le_iff₀ hmmin0]
    calc (G.maxDeg : ℝ) * (1 + G.maxMult) ≤ a * a := by gcongr
      _ = a ^ 3 * a⁻¹ := by field_simp
      _ ≤ a ^ 3 * G.minMult P.shares := by gcongr
  have hKd : K ^ G.depthMax ≤ (a ^ 3) ^ r :=
    (pow_le_pow_left₀ hK0 hK _).trans (pow_le_pow_right₀ (one_le_pow₀ ha1) (depthMax_le_card hG))
  have hA1 : 1 ≤ (a ^ 3) ^ r := one_le_pow₀ (one_le_pow₀ ha1)
  have hX : G.maxCharge P.charge * (1 + (G.maxMult : ℝ) * K ^ G.depthMax) ≤
      a ^ 3 * (a ^ 3) ^ r := by
    have h1 : 1 + (G.maxMult : ℝ) * K ^ G.depthMax ≤ 2 * a * (a ^ 3) ^ r := by
      have : (G.maxMult : ℝ) * K ^ G.depthMax ≤ a * (a ^ 3) ^ r :=
        mul_le_mul hmult' hKd (by positivity) ha0.le
      nlinarith
    calc G.maxCharge P.charge * (1 + (G.maxMult : ℝ) * K ^ G.depthMax)
        ≤ a * (2 * a * (a ^ 3) ^ r) :=
          mul_le_mul hγmax h1 (by positivity) ha0.le
      _ ≤ a * (a * a * (a ^ 3) ^ r) := by gcongr
      _ = a ^ 3 * (a ^ 3) ^ r := by ring
  have hD0 : 0 < (G.n R : ℝ) * (G.maxCharge P.charge * (1 + (G.maxMult : ℝ) * K ^ G.depthMax)) := by
    have hn0 : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
    have hmax : 0 < G.maxCharge P.charge :=
      (P.charge_pos R p).trans_le (G.le_maxCharge _ R p)
    positivity
  have hD : (G.n R : ℝ) * (G.maxCharge P.charge * (1 + (G.maxMult : ℝ) * K ^ G.depthMax)) ≤
      a * (a ^ 3 * (a ^ 3) ^ r) := mul_le_mul hnR hX
        (mul_nonneg ((P.charge_pos R p).trans_le (G.le_maxCharge _ R p)).le
          (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hK0 _)))) ha0.le
  have hN : a⁻¹ * a⁻¹ ≤ P.shares R p * G.leastCharge P.charge :=
    mul_le_mul (hm R p) hγmin (inv_pos.2 ha0).le (hmpos R p).le
  refine le_trans ?_ (P.shares_mul_leastCharge_div_le_output_of_depth hG R p)
  refine le_trans ?_
    (div_le_div₀ (mul_pos (hmpos R p) ((inv_pos.2 ha0).trans_le hγmin)).le hN hD0 hD)
  have hexp : (2 : ℝ) ^ (6 * L * (r + 1)) = a ^ (6 * (r + 1)) := by
    rw [ha_def, ← pow_mul]; ring_nf
  rw [hexp, ← mul_inv, div_eq_mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc a * a * (a * (a ^ 3 * (a ^ 3) ^ r)) = a ^ (6 + 3 * r) := by ring
    _ ≤ a ^ (6 * (r + 1)) := pow_le_pow_right₀ ha1 (by omega)

end PricedGrammar

end Skeleton

end PricedGrammars

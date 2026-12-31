/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GenerationMeans

/-!
# The pass/stop chains have global rate one

On the chain `R_n → ⟨R_{n+1}⟩ | a` (`CountableSkeleton.passStop`), the
generation means from `R_n` are the products of the pass probabilities along the chain
(`CountableSkeleton.chain_meanMatrix_pow_smul_apply`). For the two laws of
`PricedGrammars.CountableSkeleton.PassStopChainsWitness` they lie in `[c/(j + a + 1)², 1]`:
the exact law
(pass probability `(n + 1)/(n + 3)`, products `2/((j + 1)(j + 2))` from `R_0`) and the surviving
law (pass probability `1 − 4^{-(n+1)}`, products at least `2/3`). Hence the global rate is `1` at
every rule for both.

## Main results

* `CountableSkeleton.PassStopChainsWitness.globalRate_passStop_eq_one` — any law on the chain
  whose pass means are at most `1` and whose products from `R_0` lie above an inverse square:
  global rate `1` at every rule.
* `CountableSkeleton.PassStopChainsWitness.globalRate_exactLaw`,
  `CountableSkeleton.PassStopChainsWitness.globalRate_survivingLaw` — global rate `1` at every
  rule.

## Modeling decisions

* The global rate is `CountableSkeleton.globalRate`; the products are
  `CountableSkeleton.PassStopChainsWitness.prod_chainMean_exactLaw` and
  `CountableSkeleton.PassStopChainsWitness.two_thirds_le_prod`.

## Scope

* Only the global rate is treated.

## Tags

witness, countable skeleton, chain, global rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter

namespace PricedGrammars

namespace CountableSkeleton

namespace PassStopChainsWitness

/-- **Global rate one on the pass/stop chain**: pass means at most `1` and products from `R_0` above
`c/(N + a + 1)²`, for a constant `c > 0`, give global rate `1` at every rule. -/
theorem globalRate_passStop_eq_one (Q : passStop.ProperLaw)
    (h1 : ∀ i, chainMean (fun _ b => b.toNat) Q.rows i ≤ 1) {c : ℝ} (hc : 0 < c) (a : ℕ)
    (hlow : ∀ N : ℕ, ENNReal.ofReal (c / ((N : ℝ) + a + 1) ^ 2) ≤
      ∏ i ∈ Finset.range N, chainMean (fun _ b => b.toNat) Q.rows i) (n : ℕ) :
    passStop.globalRate Q.rows n = 1 := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate]
  simp_rw [chain_meanMatrix_pow_smul_apply, mul_one]
  refine le_antisymm (ENNReal.limsup_rpow_one_div_le_one fun j =>
    Finset.prod_le_one (fun _ _ => zero_le) fun i _ => h1 _) ?_
  refine ENNReal.one_le_limsup_rpow_one_div hc (a + n) fun j => ?_
  calc ENNReal.ofReal (c / ((j : ℝ) + ((a + n : ℕ) : ℝ) + 1) ^ 2)
      = ENNReal.ofReal (c / (((n + j : ℕ) : ℝ) + a + 1) ^ 2) := by push_cast; ring_nf
    _ ≤ ∏ i ∈ Finset.range (n + j), chainMean (fun _ b => b.toNat) Q.rows i := hlow (n + j)
    _ = (∏ i ∈ Finset.range n, chainMean (fun _ b => b.toNat) Q.rows i) *
          ∏ i ∈ Finset.range j, chainMean (fun _ b => b.toNat) Q.rows (n + i) :=
        Finset.prod_range_add _ n j
    _ ≤ 1 * ∏ i ∈ Finset.range j, chainMean (fun _ b => b.toNat) Q.rows (n + i) := by
        gcongr
        exact Finset.prod_le_one (fun _ _ => zero_le) fun i _ => h1 _
    _ = _ := one_mul _

/-- **The exact law has global rate one at every rule.** -/
theorem globalRate_exactLaw : ∀ n, passStop.globalRate exactLaw.rows n = 1 := by
  refine globalRate_passStop_eq_one exactLaw (fun i => ?_) (c := 2) two_pos 1 fun N => ?_
  · rw [exactLaw, chainMean_passLaw]
    exact ENNReal.ofReal_le_one.2 ((div_le_one (by positivity)).2 (by linarith))
  · rw [prod_chainMean_exactLaw]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left zero_le_two (by positivity) ?_)
    push_cast
    nlinarith

/-- **The surviving law has global rate one at every rule.** -/
theorem globalRate_survivingLaw : ∀ n, passStop.globalRate survivingLaw.rows n = 1 := by
  refine globalRate_passStop_eq_one survivingLaw (fun i => ?_) (c := 2 / 3) (by norm_num) 0
    fun N => le_trans (ENNReal.ofReal_le_ofReal ?_) (two_thirds_le_prod N)
  · rw [survivingLaw, chainMean_passLaw]
    exact ENNReal.ofReal_le_one.2 (sub_le_self _ (by positivity))
  · refine div_le_self (by norm_num) ?_
    push_cast
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]

end PassStopChainsWitness

end CountableSkeleton

end PricedGrammars

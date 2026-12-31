/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.FixedPointExactFiniteRules

/-!
# One terminal production of share at least `c` at every rule makes the profile exact

If every rule has a terminal production of share at least one constant `c > 0`, at shares of share
scale at most one at every rule, the profile is exact at every charge. A node stops at that
production with a charge that takes at least the part `c` of the least fixed point, so the mean
matrix shrinks the least fixed point by the factor `1 − c` at every step. No floor and no bound of
the charge is used.

## Main results

* `CountableSkeleton.mul_chargedLfp_add_meanMatrix_smul_le` — the step: `c·Γ̄ + M•Γ̄ ≤ Γ̄` at a rule
  with such a production.
* `CountableSkeleton.isExactProfile_of_terminal_share` — the profile is exact.

## Modeling decisions

* The shares have share scale at most one at every rule; zero shares and zero charges are allowed.
  Exactness is `CountableSkeleton.IsExactProfile`, at the least fixed point.

## Scope

* The spectral radius of the mean matrix on bounded vectors is not bounded by `1 − c` when the
  charge has no floor: `CountableSkeleton.GroundedMarginWitness.linftySpectralRadius_eq_one`.

## Tags

exact profile, terminal production, least fixed point, charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A terminal production of share at least `c` takes the part `c` of the least fixed point**: at
shares of share scale at most one at every rule and `c > 0`, at such a rule
`c·Γ̄(R) + (M•Γ̄)(R) ≤ Γ̄(R)`, `M` the mean matrix of the pricing output at the least fixed point
`Γ̄`. -/
theorem mul_chargedLfp_add_meanMatrix_smul_le {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≤ 1) {R : V}
    {e : G.Production R} (he : G.IsTerminal e) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≤ m R e)
    :
    c * G.chargedLfp γ m R +
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) • G.chargedLfp γ m) R ≤
        G.chargedLfp γ m R := by
  set x := G.chargedLfp γ m with hx
  have hm0 : m R e ≠ 0 := (pos_iff_ne_zero.2 hc0 |>.trans_le hc).ne'
  have hpc : G.prodCharge γ x e = γ R e := prodCharge_of_isTerminal γ x he
  have hd : c * x R ≤ G.chargePerNode γ (G.pricingOutput γ m x) R := by
    rw [chargePerNode_apply]
    refine le_trans ?_ (ENNReal.le_tsum e)
    rcases eq_or_ne (γ R e) 0 with h0 | h0
    · have hx0 : x R = 0 := by
        have h := congrFun (chargedPhiAtShares_chargedLfp (G := G) γ m) R
        rw [chargedPhiAtShares_apply] at h
        rw [← hx] at h
        rw [← h, ENNReal.inv_eq_zero]
        refine top_unique (le_trans ?_ (ENNReal.le_tsum e))
        rw [hpc, h0, ENNReal.coe_zero, ENNReal.div_zero hm0]
      rw [hx0, mul_zero]; exact zero_le
    · rw [pricingOutput_apply, hpc, ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.2 h0)
        ENNReal.coe_ne_top]
      gcongr
  calc c * x R + (G.meanMatrix (G.pricingOutput γ m x) • x) R
      ≤ G.chargePerNode γ (G.pricingOutput γ m x) R +
          (G.meanMatrix (G.pricingOutput γ m x) • x) R := by gcongr
    _ ≤ G.shareScale m R * x R := by
        rw [add_comm]; rw [mul_comm]; exact meanMatrix_smul_add_chargePerNode_le γ m x R
    _ ≤ x R := mul_le_of_le_one_left zero_le (hms R)

/-- **One terminal production of share at least `c > 0` at every rule makes the profile exact**, at
every charge, with share scale at most one. -/
theorem isExactProfile_of_terminal_share {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≤ 1)
    {e : ∀ R, G.Production R} (he : ∀ R, G.IsTerminal (e R)) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ R, c ≤ m R (e R)) : G.IsExactProfile γ m := by
  have hle1 : ∀ R p, m R p ≤ 1 := fun R p =>
    (ENNReal.le_tsum p).trans ((shareScale_apply m R).symm.le.trans (hms R))
  set x := G.chargedLfp γ m with hx
  set K := G.meanMatrix (G.pricingOutput γ m x)
  have hxt : ∀ R, x R ≠ ⊤ := fun R => by
    have h := congrFun (chargedPhiAtShares_chargedLfp (G := G) γ m) R
    rw [← hx, chargedPhiAtShares_apply] at h
    rw [← h]
    refine ENNReal.inv_ne_top.2 (ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum (e R))))
    rw [prodCharge_of_isTerminal γ x (he R)]
    exact ENNReal.div_pos (pos_iff_ne_zero.2 hc0 |>.trans_le (hc R)).ne' ENNReal.coe_ne_top
  have hstep : ∀ R, (K • x) R ≤ (1 - c) * x R := fun R => by
    have h := mul_chargedLfp_add_meanMatrix_smul_le (γ := γ) hms (he R) hc0 (hc R)
    rw [ENNReal.sub_mul (fun _ _ => hxt R), one_mul]
    refine ENNReal.le_sub_of_add_le_left (ENNReal.mul_ne_top ?_ (hxt R)) h
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((hc R).trans (hle1 R _))
  have hpow : ∀ n R, (K ^ n • x) R ≤ (1 - c) ^ n * x R := fun n => by
    induction n with
    | zero => intro R; simp
    | succ n ih =>
      intro R
      rw [(NonnegKernel.pow_succ_smul _ _ _).2]
      calc (K • (K ^ n • x)) R ≤ (K • ((1 - c) ^ n • x)) R := NonnegKernel.smul_mono_right K ih R
        _ = (1 - c) ^ n * (K • x) R := by rw [smul_comm K]; rfl
        _ ≤ (1 - c) ^ n * ((1 - c) * x R) := by gcongr; exact hstep R
        _ = _ := by rw [pow_succ]; ring
  refine (isExactProfile_iff _ _).2 (funext fun R => ?_)
  rw [harmonicPart_apply, Pi.zero_apply, ← nonpos_iff_eq_zero]
  have hlt : (1 - c : ℝ≥0∞) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc0
  have hlim : Tendsto (fun n => (1 - c) ^ n * x R) atTop (𝓝 (0 * x R)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      (Or.inr (hxt R))
  rw [zero_mul] at hlim
  exact ge_of_tendsto' hlim fun n => (iInf_le _ n).trans (hpow n R)

end CountableSkeleton

end PricedGrammars

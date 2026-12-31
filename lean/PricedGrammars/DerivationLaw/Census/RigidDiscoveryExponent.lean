/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# On a rigid reach the powered sum converges at every order in `(0, 1]`

The discovery exponent of a start is the smallest order at which the powered sum of the likelihoods
of its derivations is finite. On a productive skeleton, on a reach whose cyclic components are all
rigid, the derivations of a given size are polynomially many, so the census does not grow
exponentially, while at a proper subcritical law the likelihood of a derivation of size `n` is
exponentially small in the mean: the size carries a finite exponential moment. Splitting each
derivation according to whether its likelihood is above or below `e^{-tn}` bounds the order-`β` term
by a purely geometric one plus the exponential moment, and both are finite. So every order in
`(0, 1]` converges and the discovery exponent is zero: discovery on a rigid reach is not a power law
at all.

## Main results

* `RigidDiscoveryExponent.tsum_pow_ne_top` — the census against a geometric weight of ratio below
  one totals finitely once the census does not grow exponentially.
* `RigidDiscoveryExponent.poweredSum_ne_top` — **the convergence**: at a proper subcritical law,
  once the census does not grow exponentially, as on a rigid reach, the powered sum is finite at
  every order in `(0, 1]`.
* `RigidDiscoveryExponent.discoveryExponent_eq_zero` — **the exponent**: hence it is zero.

## Modeling decisions

* **The split is pointwise, not a case analysis on the sum.** Each derivation's order-`β` term is
  bounded by the sum of two terms, one geometric in the size and one the likelihood times a
  geometric factor; the two totals are then estimated separately, so no partition of the
  derivations is formed.
* **The census enters only through its growth rate.** The polynomial bound is used solely to see
  that the exponential growth rate of the census is at most zero, which is what makes the
  geometric total converge. Two sum identities come from other modules: the regrouping of a
  size-only quantity over the derivations as a sum over sizes of the exact count
  (`RigidDiscoveryExponent.tsum_of_nodeCount` of `DerivationSizeCount`), and the exponential
  moment of the size as a sum over derivations (`RigidDiscoveryExponent.lintegral_exp_eq_tsum` of
  `SizeExponentialMoment`).
* **Orders above one are not treated.** The exponent is an infimum over a set of orders that
  contains every order in `(0, 1]`, which already fixes it at zero.

## Scope

* Nothing is claimed at order zero: the powered sum there counts the derivations.
* No rate of convergence, and no behaviour of the powered sum as the order tends to zero, is
  claimed.
* The statement is at one start rule at a time; no uniformity in the start is claimed.

## Tags

skeleton, discovery exponent, powered sum, rigid component, exponential moment, census
-/

@[expose] public section

open scoped BigOperators ENNReal

open Filter ExpGrowth MeasureTheory

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace RigidDiscoveryExponent

open Condensation DerivationSizeCount RigidCensusPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **A census that does not grow exponentially totals finitely against a geometric weight of ratio
`0 < r < 1`.** -/
theorem tsum_pow_ne_top {R : V} (h : expGrowthSup (fun n => (exactCount G R n : ℝ≥0∞)) ≤ 0)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr1 : r < 1) :
    ∑' n : ℕ, (exactCount G R n : ℝ≥0∞) * r ^ n ≠ ⊤ := by
  refine ExpGrowth.tsum_ne_top_of_expGrowthSup_neg (fun n => ?_) ?_
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (lt_of_lt_of_le hr1 le_top).ne)
  · have hlog : ENNReal.log r < 0 := ENNReal.log_lt_zero_iff.mpr hr1
    have hbot : ENNReal.log r ≠ ⊥ := by
      simpa using hr0
    have hmul : expGrowthSup ((fun n => (exactCount G R n : ℝ≥0∞)) * fun n => r ^ n)
        ≤ expGrowthSup (fun n => (exactCount G R n : ℝ≥0∞)) + expGrowthSup (fun n => r ^ n) := by
      refine expGrowthSup_mul_le (Or.inr ?_) (Or.inr ?_)
      · rw [expGrowthSup_pow]
        exact hlog.ne_top
      · rw [expGrowthSup_pow]
        exact hbot
    rw [expGrowthSup_pow] at hmul
    refine lt_of_le_of_lt hmul ?_
    calc expGrowthSup (fun n => (exactCount G R n : ℝ≥0∞)) + ENNReal.log r
        ≤ 0 + ENNReal.log r := add_le_add h le_rfl
      _ = ENNReal.log r := zero_add _
      _ < 0 := hlog

/-- **The pointwise split of an order-`β` likelihood**: `p^β ≤ e^{−tβn} + p·e^{tn}`, for `t > 0`,
`0 < β ≤ 1` and `p ≥ 0`. -/
theorem rpow_le_exp_add {t β : ℝ} (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (n : ℕ) {p : ℝ}
    (hp : 0 ≤ p) :
    p ^ β ≤ Real.exp (-(t * β) * n) + p * Real.exp (t * n) := by
  have hexp : (0 : ℝ) < Real.exp (-(t * n)) := Real.exp_pos _
  rcases le_or_gt p (Real.exp (-(t * n))) with hle | hgt
  · have h1 : p ^ β ≤ Real.exp (-(t * n)) ^ β := Real.rpow_le_rpow hp hle hβ0.le
    have h2 : Real.exp (-(t * n)) ^ β = Real.exp (-(t * β) * n) := by
      rw [← Real.exp_mul]
      ring_nf
    have h3 : (0 : ℝ) ≤ p * Real.exp (t * n) := mul_nonneg hp (Real.exp_pos _).le
    linarith [h1, h2 ▸ h1]
  · have hppos : 0 < p := lt_trans hexp hgt
    have hsum : (1 : ℝ) + (β - 1) = β := by ring
    have h1 : p ^ β = p * p ^ (β - 1) := by
      have hadd := Real.rpow_add hppos 1 (β - 1)
      rw [Real.rpow_one, hsum] at hadd
      exact hadd
    have h2 : p ^ (β - 1) ≤ Real.exp (-(t * n)) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hexp hgt.le (by linarith)
    have h3 : Real.exp (-(t * n)) ^ (β - 1) ≤ Real.exp (t * n) := by
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.mpr ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have htn : (0 : ℝ) ≤ t * (n : ℝ) := mul_nonneg ht.le hn
      calc -(t * (n : ℝ)) * (β - 1) = (t * (n : ℝ)) * (1 - β) := by ring
        _ ≤ (t * (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by linarith) htn
        _ = t * (n : ℝ) := by ring
    have h4 : (0 : ℝ) ≤ Real.exp (-(t * β) * n) := (Real.exp_pos _).le
    nlinarith [h1, h2, h3, hppos.le, (Real.exp_pos (t * n)).le]

/-- **The powered sum converges at every order in `(0, 1]`** once the census does not grow
exponentially. Here `Q` is proper and subcritical. -/
theorem poweredSum_ne_top {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    {s : V} (hgrow : expGrowthSup (fun n => (exactCount G s n : ℝ≥0∞)) ≤ 0)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : G.poweredSum Q β s ≠ ⊤ := by
  classical
  obtain ⟨t, ht, hmom⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQp hsub
  have hnn : ∀ τ : G.Derivation s, 0 ≤ Skeleton.Derivation.prob Q τ := fun τ =>
    Skeleton.Derivation.prob_nonneg (fun T q => hQp.1 T q) τ
  -- the pointwise bound, in the extended reals
  have hpt : ∀ τ : G.Derivation s,
      ENNReal.ofReal (Skeleton.Derivation.prob Q τ) ^ β
        ≤ (ENNReal.ofReal (Real.exp (-(t * β)))) ^ (nodeCount τ)
          + ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ))) *
            ENNReal.ofReal (Skeleton.Derivation.prob Q τ) := by
    intro τ
    have hreal := rpow_le_exp_add ht hβ0 hβ1 (nodeCount τ) (hnn τ)
    have heq1 : ENNReal.ofReal (Real.exp (-(t * β) * (nodeCount τ : ℝ)))
        = (ENNReal.ofReal (Real.exp (-(t * β)))) ^ (nodeCount τ) := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      ring_nf
    calc ENNReal.ofReal (Skeleton.Derivation.prob Q τ) ^ β
        = ENNReal.ofReal (Skeleton.Derivation.prob Q τ ^ β) :=
          ENNReal.ofReal_rpow_of_nonneg (hnn τ) hβ0.le
      _ ≤ ENNReal.ofReal (Real.exp (-(t * β) * (nodeCount τ : ℝ))
            + Skeleton.Derivation.prob Q τ * Real.exp (t * (nodeCount τ : ℝ))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (Real.exp (-(t * β) * (nodeCount τ : ℝ)))
            + ENNReal.ofReal (Skeleton.Derivation.prob Q τ
              * Real.exp (t * (nodeCount τ : ℝ))) :=
          ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (hnn τ) (Real.exp_pos _).le)
      _ = (ENNReal.ofReal (Real.exp (-(t * β)))) ^ (nodeCount τ)
            + ENNReal.ofReal (Real.exp (t * (nodeCount τ : ℝ))) *
              ENNReal.ofReal (Skeleton.Derivation.prob Q τ) := by
          rw [heq1, ENNReal.ofReal_mul (hnn τ)]
          ring
  refine ne_top_of_le_ne_top ?_ (le_trans (le_of_eq (G.poweredSum_eq Q β s))
    (le_trans (ENNReal.tsum_le_tsum hpt) (le_of_eq (ENNReal.tsum_add))))
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · rw [tsum_of_nodeCount G s (fun n => (ENNReal.ofReal (Real.exp (-(t * β)))) ^ n)]
    refine tsum_pow_ne_top hgrow ?_ ?_
    · simp [Real.exp_pos]
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le |>.mpr
        (Real.exp_lt_one_iff.mpr (by nlinarith))
  · rw [← lintegral_exp_eq_tsum hQp hsub s t]
    exact hmom s

/-- **The discovery exponent is zero where the number of derivations of each size does not grow
exponentially**, counted from the start `s`. Here `Q` is proper and subcritical. -/
theorem discoveryExponent_eq_zero {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V}
    (hgrow : expGrowthSup (fun n => (exactCount G s n : ℝ≥0∞)) ≤ 0) :
    G.discoveryExponent Q s = 0 := by
  rw [G.discoveryExponent_eq Q s]
  have hmem : ∀ β : ℝ, 0 < β → β ≤ 1 → β ∈ {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} :=
    fun β h0 h1 => ⟨h0.le, poweredSum_ne_top hQp hsub hgrow h0 h1⟩
  have hne : {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤}.Nonempty := ⟨1, hmem 1 one_pos le_rfl⟩
  have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} := ⟨0, fun b hb => hb.1⟩
  have hge : 0 ≤ sInf {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} :=
    le_csInf hne (fun b hb => hb.1)
  have hle : sInf {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} ≤ 0 := by
    by_contra hc
    push Not at hc
    have hhalf := csInf_le hbdd (hmem (min (sInf {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} / 2) 1)
      (lt_min (by linarith) one_pos) (min_le_right _ _))
    have : min (sInf {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} / 2) 1
        ≤ sInf {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} / 2 := min_le_left _ _
    linarith
  linarith

end RigidDiscoveryExponent

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.FixedPointExactFiniteRules
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# The share softmax on a countable skeleton

At real logits `η`, the share softmax read on profiles gives the production `p` of `R` the share
`σ^{sp}(η)_p = e^{η_p} / Σ_{q ∈ out(R)} e^{η_q}` (the finite share softmax with the production count
divided out, so that each row sums to one). On a row with infinitely many productions the sum
need not be finite (`CountableSkeleton.not_isShareProfile_softmaxShare_const`). This module
proves that the share softmax is a share profile exactly when the exponentials have a finite sum
on every row, that every share profile is the share softmax of its logarithms, that two logit
vectors give the same profile exactly when they differ by a constant on each row, and what the
pricing gives at a share softmax under a floor.

## Main definitions

* `CountableSkeleton.softmaxShare` — the share softmax read on profiles, in `[0, ∞]`.

## Main results

* `CountableSkeleton.isShareProfile_softmaxShare_iff` — `σ^{sp}(η)` is a share profile iff
  `Σ_{q ∈ out(R)} e^{η_q}` is finite at every rule; no other hypothesis.
* `CountableSkeleton.isShareProfile_softmaxShare` — the direction used to price.
* `CountableSkeleton.not_isShareProfile_softmaxShare_const` — the sum is needed: on a skeleton
  with a rule with infinitely many productions, constant logits give no share profile.
* `CountableSkeleton.softmaxShare_log_eq`, `CountableSkeleton.exists_softmaxShare_eq_iff` — every
  share profile `sp` is `σ(ln sp)`; the share profiles are exactly the share softmaxes of logits
  with a finite exponential sum on every row.
* `CountableSkeleton.softmaxShare_eq_iff_exists_const` — the gauge: at logits `η` with a finite
  exponential sum on every row and any logits `η′`, `σ^{sp}(η′) = σ^{sp}(η)` iff `η′ − η` is
  constant on each row.
* `CountableSkeleton.softmaxShare_safe_pricing_of_hasPerRuleChargeFloor` — on a productive
  skeleton with finitely many rules, at a per-rule charge floor and summable exponentials: the
  only solved charge is `Γ̄`, the profile is exact, and `ρ(M) < 1`.
* `CountableSkeleton.softmaxShare_safe_pricing_of_hasChargeFloor` — on a productive skeleton at a
  charge floor and summable exponentials: the priced law is proper, strictly positive, of expected
  size at most `Γ̄(R)/γ_min` from `R`, of finite expected size, and finishing.

## Modeling decisions

* **Read on profiles.** The finite share softmax `PricedGrammars.Skeleton.softmaxShare` scales a
  row to sum to the production count; a share profile sums to one on every row, so the count is
  divided out here, and a rule with infinitely many productions has no count to multiply by.
* **Values in `[0, ∞]`.** Shares of a countable skeleton are `[0, ∞]`-valued; the real quotient is
  read through `ENNReal.ofReal`. Where the exponentials have no finite sum the real series is read
  as `0` and the row is `0` (`CountableSkeleton.softmaxShare_eq_zero_of_not_summable`): the junk
  value is never a share profile.
* **Logarithms.** The logits of a share profile are `ln` of the real value of each share; every
  share of a profile is positive and finite, so these are real numbers.
* The pricing results compose the share softmax with the safety statements at a per-rule charge
  floor (`CountableSkeleton.isExactProfile_of_finite_of_isPositiveCharge`,
  `CountableSkeleton.realRadius_chargedLfp_lt_one`) and at a charge floor
  (`CountableSkeleton.safe_pricing_finishing_of_hasChargeFloor`).

## Scope

* The floor, not the softmax, carries the safety: at a positive charge with no per-rule floor a
  share softmax can price the zero row (a witness is
  `CountableSkeleton.LeastFixedPointWitness.softmaxShare_quarterCharge_witness`, outside this
  module).
* Nothing is said about smoothness of the pricing in the logits, nor about a map from logits onto
  laws on countable skeletons.
* At a charge floor on infinitely many rules no margin and no exactness is claimed.

## Tags

countable skeleton, share softmax, logits, share profile, gauge, per-rule charge floor, charge
floor, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The share softmax, read on profiles**: at real logits `η`, the share of a production `p` of
`R` is `e^{η_p} / Σ_{q ∈ out(R)} e^{η_q}`, in `[0, ∞]`. JUNK VALUE: on a row whose exponentials
have no finite sum the series is read as `0` and every share of the row is `0`. -/
def softmaxShare (η : ∀ R, G.Production R → ℝ) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => ENNReal.ofReal (Real.exp (η R p) / ∑' q, Real.exp (η R q))

variable {G}

/-- Unfolding the share softmax. -/
theorem softmaxShare_apply (η : ∀ R, G.Production R → ℝ) (R : V) (p : G.Production R) :
    G.softmaxShare η R p = ENNReal.ofReal (Real.exp (η R p) / ∑' q, Real.exp (η R q)) := rfl

/-- **Logits with a finite exponential sum on every row give a share profile.** -/
theorem isShareProfile_softmaxShare {η : ∀ R, G.Production R → ℝ}
    (hη : ∀ R, Summable fun p => Real.exp (η R p)) : G.IsShareProfile (G.softmaxShare η) := by
  refine ⟨fun R p => ⟨?_, ENNReal.ofReal_ne_top⟩, fun R => ?_⟩
  · exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _)
      ((hη R).tsum_pos (fun _ => (Real.exp_pos _).le) p (Real.exp_pos _)))
  · obtain ⟨p⟩ := G.nonempty R
    have hS : 0 < ∑' q, Real.exp (η R q) :=
      (hη R).tsum_pos (fun _ => (Real.exp_pos _).le) p (Real.exp_pos _)
    rw [shareScale_apply]
    simp only [softmaxShare_apply]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => div_nonneg (Real.exp_pos _).le hS.le)
      ((hη R).div_const _), tsum_div_const, div_self hS.ne', ENNReal.ofReal_one]

/-- Without a finite exponential sum on a row, the share softmax is `0` on that row. -/
theorem softmaxShare_eq_zero_of_not_summable {η : ∀ R, G.Production R → ℝ} {R : V}
    (h : ¬ Summable fun p => Real.exp (η R p)) (p : G.Production R) :
    G.softmaxShare η R p = 0 := by
  rw [softmaxShare_apply, tsum_eq_zero_of_not_summable h, div_zero, ENNReal.ofReal_zero]

/-- **The share softmax is a share profile exactly when the exponentials have a finite sum on
every row.** -/
theorem isShareProfile_softmaxShare_iff (η : ∀ R, G.Production R → ℝ) :
    G.IsShareProfile (G.softmaxShare η) ↔ ∀ R, Summable fun p => Real.exp (η R p) := by
  refine ⟨fun h R => ?_, isShareProfile_softmaxShare⟩
  by_contra hs
  obtain ⟨p⟩ := G.nonempty R
  exact (h.1 R p).1.ne' (softmaxShare_eq_zero_of_not_summable hs p)

/-- **The sum is needed**: on a rule with infinitely many productions, constant logits give no share
profile (their exponentials have no finite sum). -/
theorem not_isShareProfile_softmaxShare_const (R : V) [Infinite (G.Production R)] (c : ℝ) :
    ¬ G.IsShareProfile (G.softmaxShare fun _ _ => c) := by
  rw [isShareProfile_softmaxShare_iff]
  intro h
  exact (Real.exp_pos c).ne' (summable_const_iff _ |>.mp (h R))

/-- At a share profile the logarithms of the shares have a finite exponential sum on every
row. -/
theorem summable_exp_log_toReal {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m)
    (R : V) : Summable fun p => Real.exp (Real.log (m R p).toReal) := by
  have h : (fun p => Real.exp (Real.log (m R p).toReal)) = fun p => (m R p).toReal := by
    funext p
    exact Real.exp_log (ENNReal.toReal_pos (hm.1 R p).1.ne' (hm.1 R p).2)
  rw [h]
  exact ENNReal.summable_toReal (by rw [← shareScale_apply, hm.2 R]; exact ENNReal.one_ne_top)

/-- **Every share profile is a share softmax**: at the logits `η_p = ln sp_p`,
`σ^{sp}(η) = sp`. -/
theorem softmaxShare_log_eq {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) :
    G.softmaxShare (fun R p => Real.log (m R p).toReal) = m := by
  funext R p
  have he : ∀ q : G.Production R, Real.exp (Real.log (m R q).toReal) = (m R q).toReal := fun q =>
    Real.exp_log (ENNReal.toReal_pos (hm.1 R q).1.ne' (hm.1 R q).2)
  have hS : ∑' q, (m R q).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun q => (hm.1 R q).2, ← shareScale_apply, hm.2 R,
      ENNReal.toReal_one]
  rw [softmaxShare_apply]
  simp only [he, hS, div_one]
  exact ENNReal.ofReal_toReal (hm.1 R p).2

/-- **The share profiles are exactly the share softmaxes of logits with a finite exponential sum
on every row.** -/
theorem exists_softmaxShare_eq_iff (m : ∀ R, G.Production R → ℝ≥0∞) :
    (∃ η : ∀ R, G.Production R → ℝ,
      (∀ R, Summable fun p => Real.exp (η R p)) ∧ G.softmaxShare η = m) ↔
      G.IsShareProfile m := by
  refine ⟨?_, fun hm => ⟨_, summable_exp_log_toReal hm, softmaxShare_log_eq hm⟩⟩
  rintro ⟨η, hη, rfl⟩
  exact isShareProfile_softmaxShare hη

/-- **The gauge**: at logits `η` with a finite exponential sum on every row, a logit vector `η′`
gives the same share softmax exactly when `η′ − η` is constant on each row. -/
theorem softmaxShare_eq_iff_exists_const {η : ∀ R, G.Production R → ℝ}
    (hη : ∀ R, Summable fun p => Real.exp (η R p)) (η' : ∀ R, G.Production R → ℝ) :
    G.softmaxShare η' = G.softmaxShare η ↔
      ∃ c : V → ℝ, ∀ R (p : G.Production R), η' R p = η R p + c R := by
  have hpos : ∀ (θ : ∀ R, G.Production R → ℝ), (∀ R, Summable fun p => Real.exp (θ R p)) →
      ∀ R, 0 < ∑' q, Real.exp (θ R q) := fun θ hθ R => by
    obtain ⟨p⟩ := G.nonempty R
    exact (hθ R).tsum_pos (fun _ => (Real.exp_pos _).le) p (Real.exp_pos _)
  constructor
  · intro h
    have hη' := (isShareProfile_softmaxShare_iff η').mp (h ▸ isShareProfile_softmaxShare hη)
    refine ⟨fun R => Real.log ((∑' q, Real.exp (η' R q)) / ∑' q, Real.exp (η R q)), fun R p => ?_⟩
    have hS := hpos η hη R
    have hS' := hpos η' hη' R
    have hp := congrFun (congrFun h R) p
    rw [softmaxShare_apply, softmaxShare_apply, ENNReal.ofReal_eq_ofReal_iff
      (div_nonneg (Real.exp_pos _).le hS'.le) (div_nonneg (Real.exp_pos _).le hS.le),
      div_eq_div_iff hS'.ne' hS.ne'] at hp
    have he : Real.exp (η' R p) =
        Real.exp (η R p) * ((∑' q, Real.exp (η' R q)) / ∑' q, Real.exp (η R q)) := by
      field_simp
      linarith
    rw [← Real.log_exp (η' R p), he, Real.log_mul (Real.exp_pos _).ne'
      (div_pos hS' hS).ne', Real.log_exp]
  · rintro ⟨c, hc⟩
    funext R p
    simp only [softmaxShare_apply, hc, Real.exp_add, tsum_mul_right]
    rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-! ### The pricing at a share softmax -/

/-- **A share softmax prices as on a finite grammar**: on a productive skeleton with finitely many
rules, at a per-rule charge floor and logits with a finite exponential sum on every row, the share
softmax is a share profile whose only solved charge is its least fixed point `Γ̄`; it is exact, and
its pricing output at `Γ̄` is subcritical, `ρ(M) < 1`. -/
theorem softmaxShare_safe_pricing_of_hasPerRuleChargeFloor [Fintype V] [DecidableEq V]
    (hP : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasPerRuleChargeFloor γ)
    {η : ∀ R, G.Production R → ℝ} (hη : ∀ R, Summable fun p => Real.exp (η R p)) :
    G.IsShareProfile (G.softmaxShare η) ∧
    (∀ y : V → ℝ≥0∞, G.IsSolvedCharge γ (G.softmaxShare η) y ↔
      y = G.chargedLfp γ (G.softmaxShare η)) ∧
    G.IsExactProfile γ (G.softmaxShare η) ∧
    (G.meanMatrix (G.pricingOutput γ (G.softmaxShare η)
      (G.chargedLfp γ (G.softmaxShare η)))).toMatrix.realRadius < 1 := by
  have hm := isShareProfile_softmaxShare hη
  have hγ := hfl.isPositiveCharge
  have hrf := hfl.hasPositiveRuleFloor_of_isShareProfile hm
  exact ⟨hm, fun _ => isSolvedCharge_iff_eq_chargedLfp_of_finite hP hγ hm hrf,
    isExactProfile_of_finite_of_isPositiveCharge hγ hm.1 (fun R => (hm.2 R).le),
    realRadius_chargedLfp_lt_one hP hγ hm hrf⟩

/-- **A share softmax prices a law that finishes**: on a productive skeleton at a charge floor,
at logits with a finite exponential sum on every row, the share softmax is a share profile, and
its law `P` priced at the least fixed point `Γ̄` is a strictly positive probability row at every
rule, has expected size from `R` at most `Γ̄(R)/γ_min`, has finite expected size, and finishes. -/
theorem softmaxShare_safe_pricing_of_hasChargeFloor (hP : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) {η : ∀ R, G.Production R → ℝ}
    (hη : ∀ R, Summable fun p => Real.exp (η R p)) :
    G.IsShareProfile (G.softmaxShare η) ∧
    (∀ R, ∑' p, G.pricingOutput γ (G.softmaxShare η)
      (G.chargedLfp γ (G.softmaxShare η)) R p = 1) ∧
    (∀ R p, 0 < G.pricingOutput γ (G.softmaxShare η)
      (G.chargedLfp γ (G.softmaxShare η)) R p) ∧
    (∀ R, G.expectedSize (G.pricingOutput γ (G.softmaxShare η)
        (G.chargedLfp γ (G.softmaxShare η))) R ≤
      G.chargedLfp γ (G.softmaxShare η) R / G.leastCharge γ) ∧
    G.HasFiniteExpectedSize (G.pricingOutput γ (G.softmaxShare η)
      (G.chargedLfp γ (G.softmaxShare η))) ∧
    G.IsFinishing (G.pricingOutput γ (G.softmaxShare η)
      (G.chargedLfp γ (G.softmaxShare η))) := by
  have hm := isShareProfile_softmaxShare hη
  have h1 := safe_pricing_proper_of_hasChargeFloor hP hm hfl
  have h2 := safe_pricing_finishing_of_hasChargeFloor hP hm hfl
  exact ⟨hm, h1.1, h1.2.1, h2.2.2.1, h2.2.2.2⟩

end CountableSkeleton

end PricedGrammars

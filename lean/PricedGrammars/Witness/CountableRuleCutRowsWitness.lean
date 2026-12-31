/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.RuleTruncationRescaled
public import PricedGrammars.Witness.CountableRuleCutFloorWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The rows of the rule cut and the lower end's charge condition: three witnesses

Each witness bounds one statement about the rule cut, proves the hypotheses of that statement
that hold on a hand-built skeleton, and proves its conclusion false.

* The comparison of the lower end with the rescaled rule cut,
  `CountableSkeleton.ruleCutLowerEnd_le_chargedLfp_rescaled`, asks for the tail stop's charge at
  most the charge of every KEPT production, and the lower end's own bound,
  `CountableSkeleton.ruleCutLowerEnd_le_chargedLfp`, asks it of the dropped ones.
  `CountableSkeleton.exists_rescaled_lt_ruleCutLowerEnd_of_lt_tailStopCharge` gives one rule with
  two terminal productions at the shares `1/2` each: the kept one charged `1/2`, the dropped one
  charged `1`, and the tail stop charged `1`. The skeleton is productive, under a charge floor at a
  share profile of share scale one, and the tail stop's charge equals the dropped charge and lies
  above the kept one. The lower end is `2/3` and the rescaled rule cut `1/2`, so the comparison
  fails.
* The rows of the rescaled rule cut converge to the rows at the solved charge,
  `CountableSkeleton.tendsto_pricingOutput_rescaled_of_hasChargeFloor` and
  `CountableSkeleton.tendsto_tsum_pricingOutput_rescaled_of_hasChargeFloor`, under a charge floor.
  On the pass/stop chain `CountableSkeleton.SolvedChargeContinuumWitness.passChain` at `c > 2`
  with the front kept sets, every other hypothesis holds
  (`CountableSkeleton.SolvedChargeContinuumWitness.tendsto_gfp_ne_chargedLfp_frontKept`: a
  productive skeleton, a share profile, kept sets that increase and exhaust every row, a floor at
  every rule, no charge floor), and the least fixed point is finite at `R_0`. The pricing output
  of the terminal production of `R_0` tends to its value at the greatest fixed point, which
  differs from its value at the least one; so the row does not converge to the row at the solved
  charge, production by production or in total variation.
* The rescaled rule truncation converges to the solved charge,
  `CountableSkeleton.tendsto_chargedLfp_truncationRestriction`, under a charge floor. On the same
  chain indexed by level, the least fixed point of the truncation restriction at `R_0` does not
  tend to the least fixed point at `R_0`.

## Main results

* `CountableSkeleton.exists_rescaled_lt_ruleCutLowerEnd_of_lt_tailStopCharge` — the tail stop's
  charge above a kept production's charge: the lower end `2/3` exceeds the rescaled cut `1/2`.
* `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_pricingOutput_rescaled_frontKept` — at
  every `c > 0`, the row of the rescaled cut at `R_0` tends, at the terminal production, to the row
  at the greatest fixed point.
* `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_pricingOutput_rescaled_frontKept_apply` —
  at every `c > 0`, the rows of the rescaled cut tend to the rows at the greatest fixed point, at
  every rule and production.
* `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_pricingOutput_rescaled_frontKept`,
  `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_tsum_pricingOutput_rescaled_frontKept`
  — at `c > 2`, with the least fixed point finite at `R_0`, the row of the rescaled cut at `R_0`
  does not tend to the row at the solved charge, at the terminal production nor in total
  variation.
* `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargedLfp_truncationRestriction` —
  at `c > 2`, the least fixed point of the truncation restriction at `R_0` does not tend to the
  solved charge at `R_0`.

## Modeling decisions

* **Existence form.** The one-rule witness is an existence statement whose grammar is built in the
  proof, with every hypothesis that holds proved in the statement; its operator does not depend on
  its argument, so each least fixed point is a harmonic mean of explicit numbers.
* **The chain witnesses** reuse the pass/stop chain
  `CountableSkeleton.SolvedChargeContinuumWitness.passChain` at one reference, its charge
  `CountableSkeleton.SolvedChargeContinuumWitness.passCharge` and its equal shares, with the front
  kept sets `CountableSkeleton.SolvedChargeContinuumWitness.frontKept`; the hypotheses that hold
  there are proved in
  `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_gfp_ne_chargedLfp_frontKept`.
* **The truncation restriction** is indexed by `N` in the subtype of levels at which `R_0` is
  productive within the first `N` rules, as in its convergence statement; here that is every `N`.

## Scope

This module is a witness. Every grammar in it is hand-built, and nothing here is a result about
every admissible grammar. It shows that the charge condition on the kept productions cannot be
dropped from the comparison of the lower end with the rescaled rule cut, and that the charge floor
cannot be dropped from the convergence of the rows of the rescaled rule cut or of the rescaled rule
truncation when only a floor at every rule holds. It does not show which weaker hypothesis would
suffice. The failure is at `c > 2`: at `c ≤ 2` the greatest fixed point is the least one
(`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_eq_gfp_iff`).

## Tags

witness, countable skeleton, rule cut, lower end, tail stop, rescaled shares, pricing output,
rule truncation, charge floor, greatest fixed point
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **The lower end is at most the rescaled rule cut only with the tail stop's charge at most the
kept charges.** One rule with two terminal productions at the shares `1/2` each (share scale one):
the kept production charged `1/2`, the dropped one charged `1`, and the tail stop charged `1`, the
dropped production's charge and above the kept one's. The lower end is `2/3` and the rescaled rule
cut is `1/2`. -/
theorem exists_rescaled_lt_ruleCutLowerEnd_of_lt_tailStopCharge :
    ∃ (G : CountableSkeleton.{0, 0} Unit) (γ : ∀ R, G.Production R → ℝ≥0)
      (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (g : Unit → ℝ≥0),
      G.Productive ∧ G.HasChargeFloor γ ∧ G.IsShareProfile m ∧ (∀ R, G.shareScale m R = 1) ∧
      (∀ R p, p ∉ A R → g R ≤ γ R p) ∧ ¬ (∀ R p, p ∈ A R → g R ≤ γ R p) ∧
      G.ruleCutLowerEnd γ m A g () = 2 / 3 ∧
      G.chargedLfp γ
        (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R) () = 2⁻¹ := by
  let H : CountableSkeleton Unit :=
    { Production := fun _ => Bool
      countable := fun _ => inferInstance
      nonempty := fun _ => inferInstance
      mult := fun _ _ => 0 }
  have hconst : ∀ (K : CountableSkeleton Unit) (γ : ∀ R, K.Production R → ℝ≥0)
      (m : ∀ R, K.Production R → ℝ≥0∞),
      (∀ x, K.chargedPhiAtShares γ m x = K.chargedPhiAtShares γ m 0) →
        K.chargedLfp γ m = K.chargedPhiAtShares γ m 0 := fun K γ m h =>
    le_antisymm (chargedLfp_le_of_isSupersolution (h _).le)
      (chargedPhiAtShares_zero_le_chargedLfp γ m)
  have hpc : ∀ (γ : ∀ R, H.Production R → ℝ≥0) (x : Unit → ℝ≥0∞) (p : H.Production ()),
      H.prodCharge γ x p = γ () p := fun γ x p => by simp [prodCharge, H]
  have hb : ∀ f : H.Production () → ℝ≥0∞, ∑ p, f p = f true + f false := fun f =>
    Fintype.sum_bool f
  have hs : ∀ R, H.shareScale (fun _ _ => 2⁻¹) R = 1 := fun R => by
    rw [shareScale_apply, tsum_fintype, hb]
    exact ENNReal.inv_two_add_inv_two
  refine ⟨H, fun _ (p : Bool) => cond p 2⁻¹ 1, fun _ _ => 2⁻¹, fun _ => {true}, fun _ => 1,
    fun R => .step (R := R) false fun S h => by simp [H] at h,
    ⟨2⁻¹, by norm_num, fun _ p => by cases p <;> simp⟩,
    ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, hs⟩, hs, fun _ p hp => ?_, fun h => ?_, ?_, ?_⟩
  · cases p
    · simp
    · simp at hp
  · have h1 : (1 : ℝ≥0) ≤ 2⁻¹ := h () true rfl
    exact absurd h1 (not_le.mpr (inv_lt_one_of_one_lt₀ (by norm_num)))
  · have hL := hconst H.withTailStop (H.tailStopCharge (fun _ (p : Bool) => cond p 2⁻¹ 1)
      fun _ => 1) (H.tailStopShares (fun _ _ => 2⁻¹) fun _ => {true}) fun x => by
        funext R
        simp only [withTailStop_chargedPhiAtShares_apply, hpc]
    rw [ruleCutLowerEnd, hL, withTailStop_chargedPhiAtShares_apply]
    simp only [hpc, tailShare, keptShares_apply, tsum_fintype]
    simp only [hb, Set.indicator_apply]
    simp only [Set.mem_singleton_iff, ↓reduceIte, cond_true, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat, reduceCtorEq, cond_false,
      ENNReal.coe_one, div_one, add_zero, Set.mem_compl_iff, not_true_eq_false, zero_add]
    have h1 : (1 + 2⁻¹ : ℝ≥0∞) = ((1 + 2⁻¹ : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    have h2 : (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num)]; rfl
    rw [ENNReal.div_self (by simp) (by simp), h1, ← ENNReal.coe_inv (by positivity), h2,
      ENNReal.coe_inj]
    norm_num
  · have hk : H.shareScale (H.keptShares (fun _ _ => 2⁻¹) fun _ => {true}) () = 2⁻¹ := by
      rw [shareScale_apply, tsum_fintype]
      simp [keptShares_apply, Set.indicator_apply]
    rw [hconst H _ _ fun x => by funext R; simp only [chargedPhiAtShares_apply, hpc],
      chargedPhiAtShares_apply, hk]
    simp only [hpc, tsum_fintype]
    simp only [hb, keptShares_apply, Set.indicator_apply]
    simp only [Set.mem_singleton_iff, ↓reduceIte, cond_true, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat, reduceCtorEq, ENNReal.zero_div,
      cond_false, ENNReal.coe_one, div_one, add_zero, inv_inj]
    rw [ENNReal.div_self (by simp) (by simp), one_div, inv_inv]

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-- **The rescaled rule truncation misses the solved charge at `R_0` without a charge floor**
(`c > 2`): on the pass/stop chain indexed by level, `R_0` is productive within the first `N` rules
at every `N`, and along those `N` the least fixed point of the truncation restriction at the
rescaled kept shares does not tend to the least fixed point at `R_0`. -/
theorem not_tendsto_chargedLfp_truncationRestriction (hc : 2 < c) :
    ¬ Tendsto (fun N : {N : ℕ // (passChain 1).IsProductiveWithin id N 0} =>
        ((passChain 1).truncationRestriction id N.1).chargedLfp (fun R p ↦ passCharge c R.1 p.1)
          (fun R p ↦ halfShares R.1 p.1 / (passChain 1).shareScale
            ((passChain 1).keptShares halfShares ((passChain 1).truncationKept id N.1)) R.1)
          ⟨0, N.2⟩) atTop (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares 0)) := by
  intro h
  have hN : ∀ N : ℕ, (passChain 1).IsProductiveWithin id N 0 := fun N =>
    isProductiveWithin_passChain_iff.mpr (Nat.zero_le N)
  have hmap : Tendsto (fun N : ℕ =>
      (⟨N, hN N⟩ : {N : ℕ // (passChain 1).IsProductiveWithin id N 0})) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b.1, fun a ha => ha⟩
  have key := fun N : ℕ => chargedLfp_truncationRestriction (G := passChain 1) (e := id) (N := N)
    (passCharge c) halfShares ⟨0, hN N⟩
  exact not_tendsto_chargedLfp_rescaled_truncationKept hc (Tendsto.congr key (h.comp hmap))

/-- The pricing output of the terminal production `a` of `R_0` at shares `m` and a vector `x` is
`m_a·x(R_0)`: the production's charge is one. -/
theorem pricingOutput_passChain_zero_false (m : ∀ n, (passChain 1).Production n → ℝ≥0∞)
    (x : ℕ → ℝ≥0∞) : (passChain 1).pricingOutput (passCharge c) m x 0 false = m 0 false * x 0 := by
  rw [pricingOutput_apply, prodCharge_eq_tsum]
  simp [passCharge]

/-- **The row of the rescaled cut at `R_0` tends to the row at the greatest fixed point**: at every
`c > 0`, the pricing output of the terminal production of `R_0` at the rescaled front kept shares
and their least fixed point tends to the pricing output at the shares `1/2` and the greatest fixed
point. -/
theorem tendsto_pricingOutput_rescaled_frontKept (hc : c ≠ 0) :
    Tendsto (fun N => (passChain 1).pricingOutput (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
        ((passChain 1).chargedLfp (passCharge c)
          (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
            (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R))
        0 false) atTop
      (𝓝 ((passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0 false)) := by
  have hmi := tendsto_rescaled_keptShares (isShareProfile_halfShares (bs := 1)).1 frontKept_mono
    frontKept_exhaust 0 false
  rw [(isShareProfile_halfShares (bs := 1)).2 0, div_one] at hmi
  exact tendsto_pricingOutput_of_ne_top (G := passChain 1)
    (mi := fun N R p => (passChain 1).keptShares halfShares (frontKept N) R p /
      (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
    (passCharge_pos hc 0 false) hmi (halfShares_pos_ne_top 0 false).2
    (fun S => tendsto_chargedLfp_rescaled_frontKept hc S)
    ((isSolvedCharge_greatest (bs := 1) hc).ne_top 0)

/-- **The rows of the rescaled cut tend to the rows at the greatest fixed point**: at every
`c > 0`, at every rule and production, the pricing output at the rescaled front kept shares and
their least fixed point tends to the pricing output at the shares `1/2` and the greatest fixed
point. -/
theorem tendsto_pricingOutput_rescaled_frontKept_apply (hc : c ≠ 0) (n : ℕ) (p : Bool) :
    Tendsto (fun N => (passChain 1).pricingOutput (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
        ((passChain 1).chargedLfp (passCharge c)
          (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
            (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R))
        n p) atTop
      (𝓝 ((passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n p)) := by
  have hmi := tendsto_rescaled_keptShares (isShareProfile_halfShares (bs := 1)).1 frontKept_mono
    frontKept_exhaust n p
  rw [(isShareProfile_halfShares (bs := 1)).2 n, div_one] at hmi
  exact tendsto_pricingOutput_of_ne_top (G := passChain 1)
    (mi := fun N R p => (passChain 1).keptShares halfShares (frontKept N) R p /
      (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
    (passCharge_pos hc n p) hmi (halfShares_pos_ne_top n p).2
    (fun S => tendsto_chargedLfp_rescaled_frontKept hc S)
    ((isSolvedCharge_greatest (bs := 1) hc).ne_top n)

/-- At `c > 2`, at the charge `passCharge c` and the shares `halfShares`, the pricing output of the
terminal production of `R_0` at the greatest fixed point differs from the one at the least fixed
point. -/
theorem pricingOutput_gfp_ne_chargedLfp (hc : 2 < c) :
    (passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0 false ≠
      (passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedLfp (passCharge c) halfShares) 0 false := by
  rw [pricingOutput_passChain_zero_false, pricingOutput_passChain_zero_false]
  intro h
  have := (ENNReal.mul_right_inj (by simp [halfShares]) (by simp [halfShares])).1 h
  exact (chargedLfp_zero_lt_gfp_zero (bs := 1) (by simpa using hc) one_ne_zero).ne this.symm

/-- **The rows of the rescaled cut need the charge floor** (`c > 2`): the least fixed point is
finite at `R_0`, and the pricing output of the terminal production of `R_0` at the rescaled front
kept shares and their least fixed point does not tend to the pricing output at the solved
charge. -/
theorem not_tendsto_pricingOutput_rescaled_frontKept (hc : 2 < c) :
    (passChain 1).chargedLfp (passCharge c) halfShares 0 ≠ ⊤ ∧
    ¬ Tendsto (fun N => (passChain 1).pricingOutput (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
        ((passChain 1).chargedLfp (passCharge c)
          (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
            (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R))
        0 false) atTop
      (𝓝 ((passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedLfp (passCharge c) halfShares) 0 false)) := by
  have hc0 : c ≠ 0 := by positivity
  exact ⟨(isSolvedCharge_least hc0).ne_top 0, fun h => pricingOutput_gfp_ne_chargedLfp hc
    (tendsto_nhds_unique (tendsto_pricingOutput_rescaled_frontKept hc0) h)⟩

/-- **The rows of the rescaled cut need the charge floor, in total variation** (`c > 2`): at
`R_0`, `Σ_p |P^N(p|R_0) − P(p|R_0)|`, the absolute difference written `(a − b) + (b − a)`, does not
tend to `0`. -/
theorem not_tendsto_tsum_pricingOutput_rescaled_frontKept (hc : 2 < c) :
    ¬ Tendsto (fun N => ∑' p : (passChain 1).Production 0,
        (((passChain 1).pricingOutput (passCharge c)
          (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
            (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
          ((passChain 1).chargedLfp (passCharge c)
            (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
              (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R))
          0 p -
          (passChain 1).pricingOutput (passCharge c) halfShares
            ((passChain 1).chargedLfp (passCharge c) halfShares) 0 p) +
        ((passChain 1).pricingOutput (passCharge c) halfShares
            ((passChain 1).chargedLfp (passCharge c) halfShares) 0 p -
          (passChain 1).pricingOutput (passCharge c)
            (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
              (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R)
            ((passChain 1).chargedLfp (passCharge c)
              (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
                (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R))
            0 p))) atTop (𝓝 0) := by
  intro h
  have hc0 : c ≠ 0 := by positivity
  set a := (passChain 1).pricingOutput (passCharge c) halfShares
    ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0 false with ha
  set b := (passChain 1).pricingOutput (passCharge c) halfShares
    ((passChain 1).chargedLfp (passCharge c) halfShares) 0 false with hb
  have hbt : b ≠ ⊤ := by
    rw [hb, pricingOutput_passChain_zero_false]
    exact ENNReal.mul_ne_top (by simp [halfShares]) ((isSolvedCharge_least hc0).ne_top 0)
  have hlim := tendsto_pricingOutput_rescaled_frontKept hc0
  have hterm := ((ENNReal.Tendsto.sub hlim tendsto_const_nhds (Or.inr hbt)).add
    (ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl hbt)))
  have hzero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun N => ENNReal.le_tsum (f := fun p : (passChain 1).Production 0 => _) false
  have h0 := tendsto_nhds_unique hterm hzero
  rw [add_eq_zero, tsub_eq_zero_iff_le, tsub_eq_zero_iff_le] at h0
  exact pricingOutput_gfp_ne_chargedLfp hc (le_antisymm h0.1 h0.2)

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars

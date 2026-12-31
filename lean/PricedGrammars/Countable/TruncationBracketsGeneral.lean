/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Countable.Moments
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Countable.TruncationBrackets

/-!
# Truncation brackets under a charge floor on every countable skeleton

On a countable skeleton at a charge `γ` and shares `m`, under a charge floor at unnormalised
shares of share scale at most one at every rule, the greatest fixed point of the charged operator
`Φ_m` is its least fixed point `Γ̄_m` on every skeleton, productive or not. Every limit of an
iteration that is a fixed point therefore lies between `Γ̄_m` and `Γ̄_m`. This module reads that
fact off three iterations: from zero, from `∞` and from the structural bound. At a rule that is not
productive, `Γ̄_m` is `∞` and the statements say the iterates tend to `∞` there.

The first-step recursion of the iterates from zero holds on every skeleton at a closed share profile
and a positive charge, because there every iterate from zero is finite at every rule.

## Main results

* `CountableSkeleton.tendsto_iterate_of_isSupersolution_of_hasChargeFloor` — under a charge floor at
  unnormalised shares of share scale at most one, the iteration from any supersolution converges to
  `Γ̄_m` at every rule, in `[0, ∞]`; neither the supersolution nor `Γ̄_m` need be finite.
* `CountableSkeleton.iSup_iterate_zero_eq_iInf_iterate_top_of_hasChargeFloor` — under the same
  hypotheses, at every rule `⨆_n Φ_m^n(0) = ⨅_n Φ_m^n(∞)`, on every countable skeleton.
* `CountableSkeleton.truncation_brackets_of_hasChargeFloor` — under the same hypotheses, on every
  countable skeleton: the iterates from zero increase and the iterates from the structural bound
  decrease, `Φ_m^n(0) ≤ Γ̄_m ≤ Φ_m^n(bnd_m)` at every `n`, and both converge to `Γ̄_m` at every
  rule.
* `CountableSkeleton.iterate_succ_zero_recursion` — at a charge positive on every production and a
  closed share profile, on every countable skeleton, at every `n`: `Φ_m^{n+1}(0)` is the charge per
  node plus the mean matrix acting on `Φ_m^n(0)` of the row `m_p·Φ_m^{n+1}(0)(R)/γ_{Φ_m^n(0)}(p)`,
  and that row sums to one at every rule where `Φ_m^{n+1}(0)` is positive.

## Modeling decisions

* **The limit closed from above.** A limit of a decreasing iteration of `Φ_m` is a fixed point, so
  it lies below the greatest fixed point, which is `Γ̄_m` by
  `CountableSkeleton.gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one`. The unnormalised
  shares (positive and finite at every production) enter there and in the supersolution property
  of the structural bound; no finiteness of the starting point is asked.
* **The limit from below.** A charge floor at finite share scale gives the positive rule floor (RF),
  under which the iterates from zero converge to `Γ̄_m`
  (`CountableSkeleton.tendsto_iterate_zero_chargedLfp`).
* **Finite iterates without productivity.** At a closed share profile every rule has a production of
  positive finite share, and the charged operator at a finite vector is at most that production's
  charge divided by its share; so every iterate from zero is finite at every rule by induction.
  Zero shares are allowed there, and the charge need only be positive.
* The recursion on a productive skeleton
  (`CountableSkeleton.iterate_succ_zero_recursion_of_hasChargeFloor`) is the case of the one here
  with that hypothesis added.

## Scope

* The brackets and the agreement of the two limits are stated at share scale at most one under a
  charge floor. Without a floor a solved charge above `Γ̄_m` can exist
  (`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_ne_gfp`), and so it can under a floor
  above share scale one
  (`CountableSkeleton.SolvedChargeContinuumWitness.setOf_apply_zero_floor_eq_Icc`). The brackets at
  shares with a zero are `CountableSkeleton.iterate_brackets_of_hasChargeFloor`.
* The recursion is stated at a positive charge; nothing is claimed at a charge with zeros.
* No rate of convergence is stated.

## Tags

countable skeleton, charged operator, truncation, bracket, iterate from zero, greatest fixed point,
charge floor, first-step recursion
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The iteration from any supersolution converges to the least fixed point under a charge
floor**: at unnormalised shares of share scale at most one at every rule, the iterates `Φ_m^n(y)`
from a supersolution `y` converge to `Γ̄_m` at every rule, in `[0, ∞]`; `y` need not be finite and
the skeleton need not be productive. -/
theorem tendsto_iterate_of_isSupersolution_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y) (R : V) :
    Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] y R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  have heq : ⨅ n, (G.chargedPhiAtShares γ m)^[n] y = G.chargedLfp γ m :=
    le_antisymm (((G.chargedPhiAtShares γ m).le_gfp
        (chargedPhiAtShares_iInf_iterate_of_isSupersolution hy).ge).trans
      (gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one hm hfl hms).le)
      (le_iInf fun n => chargedLfp_le_iterate_of_isSupersolution hy n)
  rw [← heq, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ hnk => antitone_iterate_of_isSupersolution hy hnk R

/-- **The iterates from zero and from `∞` have the same limit under a charge floor**: at
unnormalised shares of share scale at most one at every rule, `⨆_n Φ_m^n(0) = ⨅_n Φ_m^n(∞)` at
every rule, on every countable skeleton; both are `Γ̄_m`. -/
theorem iSup_iterate_zero_eq_iInf_iterate_top_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    ⨆ n, (G.chargedPhiAtShares γ m)^[n] 0 R = ⨅ n, (G.chargedPhiAtShares γ m)^[n] ⊤ R := by
  have hRF : G.HasPositiveRuleFloor γ m := hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor
    fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
  rw [← iSup_apply, ← chargedLfp_eq_iSup_iterate hRF, ← iInf_apply, ← gfp_eq_iInf_iterate_top,
    gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one hm hfl hms]

/-- **The truncation brackets on every countable skeleton**: under a charge floor, at unnormalised
shares of share scale at most one at every rule, the iterates from zero increase and the iterates
from the structural bound decrease, `Φ_m^n(0) ≤ Γ̄_m ≤ Φ_m^n(bnd_m)` at every `n`, and both
converge to `Γ̄_m` at every rule, in `[0, ∞]`; the skeleton need not be productive. -/
theorem truncation_brackets_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    Monotone (fun n => (G.chargedPhiAtShares γ m)^[n] 0) ∧
      Antitone (fun n => (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m)) ∧
      (∀ n, (G.chargedPhiAtShares γ m)^[n] 0 ≤ G.chargedLfp γ m ∧
        G.chargedLfp γ m ≤ (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m)) ∧
      ∀ R, Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] 0 R) atTop
          (𝓝 (G.chargedLfp γ m R)) ∧
        Tendsto (fun n => (G.chargedPhiAtShares γ m)^[n] (G.structuralBound γ m) R) atTop
          (𝓝 (G.chargedLfp γ m R)) := by
  have hRF : G.HasPositiveRuleFloor γ m := hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor
    fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)
  have hsup := isSupersolution_structuralBound γ hm
  exact ⟨monotone_iterate_zero γ m, antitone_iterate_of_isSupersolution hsup,
    fun n => ⟨(iterate_zero_le_and_le_iterate_top γ m (chargedPhiAtShares_chargedLfp γ m)
      n).1, chargedLfp_le_iterate_of_isSupersolution hsup n⟩,
    fun R => ⟨tendsto_iterate_zero_chargedLfp hRF R,
      tendsto_iterate_of_isSupersolution_of_hasChargeFloor hm hfl hms hsup R⟩⟩

/-- **The first-step recursion of the iterates from zero on every countable skeleton**: at a charge
positive on every production and a closed share profile, at every `n` the iterate `Φ_m^{n+1}(0)` is
the charge per node plus the mean matrix acting on `Φ_m^n(0)` of the row
`m_p·Φ_m^{n+1}(0)(R)/γ_{Φ_m^n(0)}(p)`, and that row sums to one at every rule where `Φ_m^{n+1}(0)`
is positive; the skeleton need not be productive. -/
theorem iterate_succ_zero_recursion {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m)
    (n : ℕ) :
    (G.chargedPhiAtShares γ m)^[n + 1] 0 =
        G.chargePerNode γ (fun R p => m R p * (G.chargedPhiAtShares γ m)^[n + 1] 0 R /
            G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p) +
          G.meanMatrix (fun R p => m R p * (G.chargedPhiAtShares γ m)^[n + 1] 0 R /
            G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p) •
            (G.chargedPhiAtShares γ m)^[n] 0 ∧
      ∀ R, 0 < (G.chargedPhiAtShares γ m)^[n + 1] 0 R →
        ∑' p, m R p * (G.chargedPhiAtShares γ m)^[n + 1] 0 R /
          G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p = 1 := by
  have hfin : ∀ k S, (G.chargedPhiAtShares γ m)^[k] 0 S ≠ ⊤ := by
    intro k
    induction k with
    | zero => exact fun _ => ENNReal.zero_ne_top
    | succ k ih =>
      intro S
      obtain ⟨p, hp⟩ := hm.exists_ne_zero S
      have hpt : m S p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.le_tsum p).trans (hm S).le)
      rw [Function.iterate_succ_apply']
      exact ne_top_of_le_ne_top (ENNReal.div_ne_top (prodCharge_ne_top γ ih p) hp)
        (chargedPhiAtShares_apply_le_prodCharge_div γ _ hp hpt)
  exact ⟨iterate_succ_zero_eq_chargePerNode_add_meanMatrix_smul hγ hm (hfin n),
    fun R hpos => tsum_stepRow_iterate hpos (hfin (n + 1) R)⟩

end CountableSkeleton

end PricedGrammars

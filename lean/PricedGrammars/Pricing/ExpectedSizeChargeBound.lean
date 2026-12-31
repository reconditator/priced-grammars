/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances

/-!
# The expected size of a derivation is at most the solved charge over the least charge

At a positive charge `γ`, a share vector `m` and the fixed point `Γ̄` of the operator at shares (a
`PricedGrammar`), a derivation drawn from rule `s` under the pricing output has expected number of
nodes at most `Γ̄(s) / γ_min`: every node pays at least the least charge, and `Γ̄(s)` is the solved
charge, the expected charge of a derivation from `s`. The bound is read through the expected visits:
the expected number of nodes is the expected charge at the unit charge, and both accumulated values
are sums of the visits times the row averages, the row average of `γ` being at least `c` times that
of `1` when `c ≤ γ` on every production. In the other direction, at a charge nowhere above `c` the
solved charge `Γ̄(s)` is at most `c` times the expected number of nodes.

## Main results

* `Skeleton.mul_expectedCharge_unitCharge_le_expectedCharge` — a proper subcritical law,
  any `γ` and `c` with `c ≤ γ` on every production: `c` times the expected charge at the unit
  charge is at most the expected `γ`-charge.
* `Skeleton.PricedGrammar.mul_toReal_lintegral_nodeCount_le_solvedCharge` — a priced grammar
  (positive charge, share vector, fixed point), `c ≤ γ` on every production: `c` times the
  expected number of nodes from `s` is at most `Γ̄(s)`.
* `Skeleton.PricedGrammar.solvedCharge_le_mul_toReal_lintegral_nodeCount` — a priced grammar,
  `γ ≤ c` on every production: `Γ̄(s)` is at most `c` times the expected number of nodes from `s`.
* `Skeleton.PricedGrammar.toReal_lintegral_nodeCount_le_solvedCharge_div_leastCharge` — the
  first with `c = γ_min`, divided out: the expected number of nodes is at most `Γ̄(s) / γ_min`.
* `Skeleton.PricedGrammar.lintegral_nodeCount_ne_top` — a priced grammar: the expected number of
  nodes of a derivation from `s` under the pricing output, as an extended nonnegative number, is
  not `⊤`; with the bounds above, the expected size is a finite number at most `Γ̄(s) / c` for
  every `c > 0` below the charge.

## Modeling decisions

* The expected size is the library's: the expected number of nodes (`DerivationLaw.nodeCount`)
  under the derivation measure of the pricing output, as in `Skeleton.HasFiniteMeanSize`; it is
  finite for a priced grammar (`Skeleton.PricedGrammar.lintegral_nodeCount_ne_top`), and the
  bounds read it as a real number.
* The statement on the priced grammar is at a POSITIVE charge (`PricedGrammar.charge_pos`); the
  law-level statement `Skeleton.mul_expectedCharge_unitCharge_le_expectedCharge` takes
  any `γ` and any lower bound `c` of it. The upper bound of the solved charge takes any upper bound
  `c` of the charge.

## Scope

* At a positive charge. On `A → a⟨A⟩ | b` with a nonnegative function in place of the charge,
  `0` on the stay and `1` on the exit, the fixed point is `1` at every share vector and no
  constant multiple of it bounds the expected number of nodes from `A` at every share vector
  (`NonnegFunWitness.not_exists_lintegral_nodeCount_le_stayFree`), while at a positive charge
  the constant `1 / γ_min` does; that witness is on one skeleton.
* Bounds up to the least and the greatest charge; the expected size itself is not computed.
* Finite skeletons; the countable form is
  `CountableSkeleton.IsSolvedCharge.tsum_derivMass_mul_nodeCount_le_div`.

## Tags

expected size, node count, visits, solved charge, least charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars
namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The node count against the accumulated value.** Under a proper subcritical law, if `c ≤ γ`
on every production then `c` times the expected charge at the unit charge from `s` (the
expected number of nodes) is at most the expected `γ`-charge from `s`. -/
theorem mul_expectedCharge_unitCharge_le_expectedCharge {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {γ : G.ProdFun} {c : ℝ}
    (hc : ∀ R (p : G.Production R), c ≤ γ R p) (s : V) :
    c * G.expectedCharge G.unitCharge Q s ≤ G.expectedCharge γ Q s := by
  rw [LawVisitation.expectedCharge_eq_sum_visits_pricedAvg hQ hsub,
    LawVisitation.expectedCharge_eq_sum_visits_pricedAvg hQ hsub, Finset.mul_sum]
  refine Finset.sum_le_sum fun R _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [pricedAvg_apply, pricedAvg_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by
    simpa only [unitCharge, mul_one, mul_comm c] using mul_le_mul_of_nonneg_left (hc R p) (hQ.1 R p)

/-- **The size bound at a positive charge.** For a priced grammar, if `c ≤ γ` on every production
then `c` times the expected number of nodes of a derivation from `s` under the pricing output is
at most the solved charge `Γ̄(s)`. -/
theorem PricedGrammar.mul_toReal_lintegral_nodeCount_le_solvedCharge (P : G.PricedGrammar)
    {c : ℝ} (hc : ∀ R (p : G.Production R), c ≤ P.charge R p) (s : V) :
    c * (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂G.derivationMeasure P.output P.output_isProperLaw s).toReal ≤ P.solvedCharge s := by
  have hsub := P.isSubcriticalLaw_output
  rw [← G.expectedCharge_unitCharge_eq_toReal_lintegral_nodeCount P.output_isProperLaw hsub,
    P.isChargedCoherent_output.eq_expectedCharge hsub]
  exact mul_expectedCharge_unitCharge_le_expectedCharge P.output_isProperLaw hsub hc s

/-- For a priced grammar, if `γ ≤ c` on every production then the solved charge `Γ̄(s)` is at most
`c` times the expected number of nodes of a derivation from `s` under the pricing output. -/
lemma PricedGrammar.solvedCharge_le_mul_toReal_lintegral_nodeCount
    (P : G.PricedGrammar) {c : ℝ} (hc : ∀ R (p : G.Production R), P.charge R p ≤ c) (s : V) :
    P.solvedCharge s ≤ c * (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂G.derivationMeasure P.output P.output_isProperLaw s).toReal := by
  have hsub := P.isSubcriticalLaw_output
  rw [← G.expectedCharge_unitCharge_eq_toReal_lintegral_nodeCount P.output_isProperLaw hsub,
    P.isChargedCoherent_output.eq_expectedCharge hsub]
  rw [LawVisitation.expectedCharge_eq_sum_visits_pricedAvg P.output_isProperLaw hsub,
    LawVisitation.expectedCharge_eq_sum_visits_pricedAvg P.output_isProperLaw hsub, Finset.mul_sum]
  refine Finset.sum_le_sum fun R _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [pricedAvg_apply, pricedAvg_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by
    simpa only [unitCharge, mul_one, mul_comm c] using
      mul_le_mul_of_nonneg_left (hc R p) (P.output_isProperLaw.1 R p)

/-- **The size bound by the least charge.** For a priced grammar the expected number of nodes of a
derivation from `s` is at most `Γ̄(s) / γ_min`. -/
theorem PricedGrammar.toReal_lintegral_nodeCount_le_solvedCharge_div_leastCharge
    [Nonempty ((R : V) × G.Production R)] (P : G.PricedGrammar) (s : V) :
    (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂G.derivationMeasure P.output P.output_isProperLaw s).toReal
      ≤ P.solvedCharge s / G.leastCharge P.charge := by
  rw [le_div_iff₀ ((leastCharge_pos_iff P.charge).mpr P.charge_pos), mul_comm]
  exact P.mul_toReal_lintegral_nodeCount_le_solvedCharge (leastCharge_le P.charge) s

/-- **The expected size is finite.** For a priced grammar, the expected number of nodes of a
derivation from `s` under the pricing output is finite. -/
theorem PricedGrammar.lintegral_nodeCount_ne_top (P : G.PricedGrammar) (s : V) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(P.derivationMeasure s) ≠ ⊤ :=
  (G.lintegral_nodeCount_eq_expectedCharge_unitCharge P.output_isProperLaw
    P.isSubcriticalLaw_output s).trans_ne ENNReal.ofReal_ne_top

end Skeleton
end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableHubFloorChainWitness

/-!
# A hub floor whose hub does not reach back: the visits to the hub as events

On the chain `R_n → ⟨R_{n+1}⟩⟨o⟩ | a` at `(1 − 2^{−(n+2)}, 2^{−(n+2)})` with the dead hub `o → a`
(`PricedGrammars.CountableSkeleton.HubFloorChainWitness`), read on the law of the derivation tree:
from every `R_n` the derivation survives with positive probability, and almost surely on survival
the hub `o` appears at infinitely many depths (local survival at `o` started from `R_n`), although
the derivation from `o` itself finishes with probability one.

## Main results

* `CountableSkeleton.HubFloorChainWitness.productionArrayLaw_locallyExtinct_diff_extinct_succ` —
  the event "survives, yet from some generation on no `o`-node" has probability zero from `R_n`.
* `CountableSkeleton.HubFloorChainWitness.ae_infinite_hubGenerations` — almost surely, on
  survival from `R_n`, the generations holding an `o`-node form an infinite set.
* `CountableSkeleton.HubFloorChainWitness.productionArrayLaw_compl_extinct_succ_pos` — survival
  from `R_n` has positive probability.

## Modeling decisions

* The derivation from a rule is the tree read from the production array under
  `CountableSkeleton.ProperLaw.productionArrayLaw`; survival is the complement of
  `MarkedGaltonWatson.Extinct`, and "from some generation on no `o`-node" is
  `MarkedGaltonWatson.LocallyExtinct` at `{o}`.
* The event statements come from the agreement of the local extinction probability with that
  event (`CountableSkeleton.productionArrayLaw_locallyExtinct_diff_extinct_add`) and the equality
  of the local extinction probability at `{o}` with the finishing probabilities along the chain.

## Scope

A witness at one law; the statements are almost-sure statements of its tree law. That every
surviving derivation (not only almost every one) visits `o` at every generation from the first
on is not stated.

## Tags

witness, countable skeleton, hub floor, local survival, derivation tree, almost surely
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson Filter

open scoped ENNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

namespace HubFloorChainWitness

/-- **Survival without visits to the hub from some generation on is a null event** from `R_n`. Here
the law is that of the chain with a dead hub. -/
theorem productionArrayLaw_locallyExtinct_diff_extinct_succ (n : ℕ) :
    hubFloorLaw.productionArrayLaw
      (LocallyExtinct hubFloorChain.mult {0} (n + 1) \ Extinct hubFloorChain.mult (n + 1)) = 0 := by
  have h := productionArrayLaw_locallyExtinct_diff_extinct_add hubFloorLaw {0} (n + 1)
  rw [localExtinctionProb_succ] at h
  have hne : hubFloorChain.extinctionVector hubFloorLaw.rows (n + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one hubFloorLaw _)
  have h' := h.trans (zero_add _).symm
  exact (ENNReal.add_left_inj hne).1 h'

/-- **On survival the hub is visited at infinitely many depths**, almost surely, from `R_n`: the
generations of the derivation holding an `o`-node form an infinite set. Here the law is that of the
chain with a dead hub. -/
theorem ae_infinite_hubGenerations (n : ℕ) :
    ∀ᵐ ω ∂hubFloorLaw.productionArrayLaw, ω ∉ Extinct hubFloorChain.mult (n + 1) →
      {m | ∃ u ∈ generation hubFloorChain.mult m (n + 1) ω, typeAt (n + 1) u = 0}.Infinite := by
  have h := measure_eq_zero_iff_ae_notMem.1 (productionArrayLaw_locallyExtinct_diff_extinct_succ n)
  filter_upwards [h] with ω hω hsurv
  have hle : ω ∉ LocallyExtinct hubFloorChain.mult {0} (n + 1) := fun hle => hω ⟨hle, hsurv⟩
  rw [← Nat.frequently_atTop_iff_infinite, frequently_atTop]
  intro a
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  exact hle ⟨a, fun m hm u hu hu0 => hcon m hm u hu hu0⟩

/-- **Survival from `R_n` has positive probability in the chain with a dead hub.** -/
theorem productionArrayLaw_compl_extinct_succ_pos (n : ℕ) :
    0 < hubFloorLaw.productionArrayLaw (Extinct hubFloorChain.mult (n + 1))ᶜ := by
  have : IsProbabilityMeasure hubFloorLaw.productionArrayLaw :=
    @isProbabilityMeasure_markArrayLaw _ _
      (fun R => ProductionSpace.instMeasurableSpaceProduction hubFloorChain R) _
      (fun R => ProperLaw.isProbabilityMeasure_productionMeasure hubFloorLaw R)
  rw [prob_compl_eq_one_sub (measurableSet_extinct measurableChildren_mult _),
    productionArrayLaw_extinct, tsub_pos_iff_lt, extinctionVector_succ, ENNReal.ofReal_lt_one]
  have hk : ∀ k, (1 / 2 : ℝ) ≤ passProduct n k := fun k => by
    refine (le_add_of_nonneg_right (by positivity)).trans
      ((half_add_le_passProduct_zero k).trans ?_)
    refine Finset.prod_le_prod (fun j _ => by linarith [stopMass_le (0 + j)]) fun j _ => ?_
    have : stopMass (n + j) ≤ stopMass (0 + j) := by
      unfold stopMass
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  linarith [le_ciInf hk]

end HubFloorChainWitness

end CountableSkeleton

end PricedGrammars

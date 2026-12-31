/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Countable.Merge
public import PricedGrammars.Countable.UntruncatedCounter
public import PricedGrammars.Witness.CountableCappedCounterWitness
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableEmptyCoreWitness
import PricedGrammars.Countable.GrowGrammarLaw
import PricedGrammars.Countable.GrowGrammarLimit
import PricedGrammars.Countable.PassStopHarmonicRay

/-!
# Three witnesses of the limit of inlining: a stuck skeleton, the pass/stop chain's two limits,
and the capped counter is no merge

The skeleton `R → ⟨T⟩`, `T → ⟨T⟩` is not productive. On the pass/stop chain
`R_n → ⟨R_{n+1}⟩ | a` at the unit charge and its share profile, the grow values at `R_0` tend to
the solved charge `3` there, and the expected charge of the priced law conditioned on height at
most `K` tends to `2`. On `R → a | ⟨R⟩⟨R⟩` at `(1/2, 1/2)`, no bisimulation merge of the uncapped
node counter onto the node counter capped at `3` exists: the uncapped start has one production for
each size a derivation can have, infinitely many, every rule of the capped counter has finitely many
productions, and a merge matches productions one to one.

## Main results

* `PricedGrammars.CountableSkeleton.EmptyCoreWitness.not_productive` — the stuck skeleton is
  not productive.
* `PricedGrammars.CountableSkeleton.InexactChainWitness.growAndExact_limits` — the grow values at
  `R_0` tend to `3`; the exact depth limits' expected charges at `R_0` tend to `2`.
* `PricedGrammars.CountableSkeleton.CappedCounterWitness.finite_production_cappedCounter`,
  `PricedGrammars.CountableSkeleton.CappedCounterWitness.infinite_production_counterStart` — every
  rule of the capped counter has finitely many productions, the start of the uncapped one infinitely
  many.
* `PricedGrammars.CountableSkeleton.CappedCounterWitness.not_isBisimulationMerge_cappedCounter` —
  there is no bisimulation merge of the uncapped counter onto the capped one, whatever the rule map.

## Modeling decisions

* The counters are the constrained grammars of `LabeledCopy.sizeStep` and of
  `LabeledCopy.cappedSizeStep 3` at the start weight `1`, their rules the live copies.
* The exact depth limit's expected charge is the priced law's expected charge conditioned on
  height at most `K`, the sum over the finished derivations from `R_0` of height at most `K`.

## Scope

* Witness facts only; each is about one hand-built skeleton.

## Tags

witness, inlining, grow grammar, exact depth limit, node counter, merge
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EmptyCoreWitness

/-- **The stuck skeleton is not productive**: `T → ⟨T⟩` has no finite derivation. -/
theorem not_productive : ¬ stuckSkeleton.Productive := fun h =>
  (isEmpty_block true).false (Classical.choice (nonempty_block_of_isProductive {true} (h true)))

end EmptyCoreWitness

namespace InexactChainWitness

/-- **The grow values and the exact depth limits on the pass/stop chain**: at the unit charge and
the share profile `shares`, the grow values at `R_0` tend to `3`, and the expected charge of the
priced law conditioned on height at most `K` tends to `2`. -/
theorem growAndExact_limits :
    Tendsto (fun n => passStop.growValue passStop.unitCharge shares n 0) atTop (𝓝 3) ∧
      Tendsto (fun K => ∑' τ : passStop.Derivation 0,
          (if τ.height ≤ K then passStop.derivMass (passStop.pricingOutput passStop.unitCharge
            shares (passStop.chargedLfp passStop.unitCharge shares)) τ else 0) /
            passStop.heightMass (passStop.pricingOutput passStop.unitCharge shares
              (passStop.chargedLfp passStop.unitCharge shares)) K 0 *
            τ.accumulatedCharge passStop.unitCharge) atTop (𝓝 2) := by
  have h3 : passStop.chargedLfp passStop.unitCharge shares 0 = 3 := by
    rw [chargedLfp_eq]
    change (2 : ℝ≥0∞) + 2 ^ 0 = 3
    norm_num
  refine ⟨?_, ?_⟩
  · have h := tendsto_growValue passStop_productive hasChargeFloor_unitCharge
      isShareProfile_shares 0
    rwa [h3] at h
  · have h := (growGrammar_limit_law passStop_productive hasChargeFloor_unitCharge
      isShareProfile_shares 0).2.2.2.2.2
    rwa [expectedCharge_pricingOutput] at h

end InexactChainWitness

namespace CappedCounterWitness

open LabeledCopy

/-- A binary node over two given derivations. -/
def binaryNode (t₁ t₂ : binaryLoop.Derivation ()) : binaryLoop.Derivation () :=
  .node true fun _ i => if i.1 = 0 then t₁ else t₂

theorem nodeCount_binaryNode (t₁ t₂ : binaryLoop.Derivation ()) :
    (binaryNode t₁ t₂).nodeCount = 1 + t₁.nodeCount + t₂.nodeCount := by
  rw [binaryNode, Derivation.nodeCount_node]
  have hs : (binaryLoop.mult () true).support = {()} := by
    simp
  rw [hs, Finset.sum_singleton]
  have h2 : binaryLoop.mult () true () = 2 := by simp
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i = 0 then t₁ else t₂).nodeCount)
    (binaryLoop.mult () true ()), h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  omega

theorem nodeCount_leaf : leaf.nodeCount = 1 := by simp [leaf, Derivation.nodeCount_node]

theorem evalProb_ne_zero_of_nodeCount {n : ℕ} (t : binaryLoop.Derivation ())
    (ht : t.nodeCount = n) : evalProb halfLaw.rows (sizeStep binaryLoop) () n ≠ 0 := by
  intro h0
  have hle : (if evalState (sizeStep binaryLoop) t = n then binaryLoop.derivMass halfLaw.rows t
      else 0) ≤ evalProb halfLaw.rows (sizeStep binaryLoop) () n := by
    unfold evalProb
    convert ENNReal.le_tsum (f := fun τ : binaryLoop.Derivation () =>
      if evalState (sizeStep binaryLoop) τ = n then binaryLoop.derivMass halfLaw.rows τ else 0) t
  rw [evalState_sizeStep, if_pos ht, h0] at hle
  refine derivMass_ne_zero (fun R b => ?_) t (le_antisymm hle zero_le)
  rw [halfLaw_rows]
  simp

/-- The productive size table of the uncapped counter at the law `(1/2, 1/2)` and the start weight
`1`. -/
abbrev liveTable : ∀ x, counterCopy.Production x → ℝ≥0∞ :=
  counterCopy.productiveTable (sizeTable binaryLoop halfLaw.rows () fun _ => 1)

/-- The derivations of `R` with `2k + 1` nodes: a leaf on the left at every binary node. -/
def comb : ℕ → binaryLoop.Derivation ()
  | 0 => leaf
  | k + 1 => binaryNode leaf (comb k)

theorem nodeCount_comb (k : ℕ) : (comb k).nodeCount = 2 * k + 1 := by
  induction k with
  | zero => exact nodeCount_leaf
  | succ k ih => rw [comb, nodeCount_binaryNode, nodeCount_leaf, ih]; ring

/-- The productive size table of the counter capped at `3`, at the law `(1/2, 1/2)` and the start
weight `1`. -/
abbrev cappedLiveTable : ∀ x, counterCopy.Production x → ℝ≥0∞ :=
  counterCopy.productiveTable
    (maskedTable binaryLoop (fun _ => ℕ) halfLaw.rows (cappedSizeStep binaryLoop 3) () fun _ => 1)

/-- A production kept by the capped counter references copies of size at most `3` only. -/
theorem le_three_of_cappedLiveTable_ne_zero {a : Copy} {p : counterCopy.Production a}
    (hp : cappedLiveTable a p ≠ 0) {v : ℕ} (hv : counterCopy.mult a p (some ⟨(), v⟩) ≠ 0) :
    v ≤ 3 := by
  classical
  by_contra hlt
  refine hp ?_
  unfold cappedLiveTable productiveTable
  refine if_pos (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hv) ?_)
  change counterCopy.extinctionVector _ (some ⟨(), v⟩) ^ _ = 0
  have h0 : evalProb halfLaw.rows (cappedSizeStep binaryLoop 3) () v = 0 :=
    ENNReal.tsum_eq_zero.2 fun τ => if_neg fun he => hlt (by
      rw [evalState_cappedSizeStep] at he
      exact he ▸ min_le_right _ _)
  rw [extinctionVector_maskedTable_some, h0]
  simp [hv]

/-- **Every rule of the capped counter has finitely many productions**: a production is a production
of `R` with a size at most `3` at each of its references. -/
theorem finite_production_cappedCounter
    (hs' : counterCopy.extinctionVector
      (maskedTable binaryLoop (fun _ => ℕ) halfLaw.rows (cappedSizeStep binaryLoop 3) ()
        fun _ => 1) none ≠ 0)
    (y : {x // counterCopy.IsLive cappedLiveTable none x}) :
    Finite ((constrainedGrammar halfLaw.rows (cappedSizeStep binaryLoop 3) () (fun _ => 1)
      hs').Production y) := by
  classical
  obtain ⟨_ | ⟨⟨⟩, n⟩, hy⟩ := y
  · change Finite {p : counterCopy.Production none // cappedLiveTable none p ≠ 0}
    refine Finite.of_injective (β := Fin 4) (fun p => ⟨p.1.down, Nat.lt_succ_of_le
      (le_three_of_cappedLiveTable_ne_zero p.2 (by
        rw [rootedCopy_mult_none, Finsupp.single_eq_same]; exact one_ne_zero))⟩) ?_
    rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩ h
    obtain rfl : a = b := congrArg Fin.val h
    rfl
  · change Finite {p : counterCopy.Production (some ⟨(), n⟩) // cappedLiveTable _ p ≠ 0}
    have hle : ∀ (p : {p : counterCopy.Production (some ⟨(), n⟩) // cappedLiveTable _ p ≠ 0}) z,
        p.1.2 z ≤ 3 := fun p z => le_three_of_cappedLiveTable_ne_zero p.2 (by
      change copyMult binaryLoop (fun _ => ℕ) p.1 _ ≠ 0
      rw [copyMult, Finsupp.finsetSum_apply]
      intro h0
      have hz := Finset.sum_eq_zero_iff.1 h0 z (Finset.mem_univ z)
      rw [show refTarget binaryLoop (fun _ => ℕ) p.1 z = some ⟨(), p.1.2 z⟩ from rfl,
        Finsupp.single_eq_same] at hz
      exact one_ne_zero hz)
    refine Finite.of_injective (β := Σ p : Bool,
      ((z : Σ S : (binaryLoop.mult () p).support, Fin (binaryLoop.mult () p S)) → Fin 4))
      (fun p => ⟨p.1.1, fun z => ⟨p.1.2 z, Nat.lt_succ_of_le (hle p z)⟩⟩) ?_
    rintro ⟨⟨a, f⟩, ha⟩ ⟨⟨b, g⟩, hb⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    change a = b at h1
    subst h1
    obtain rfl : f = g := funext fun z => congrArg Fin.val (congrFun (eq_of_heq h2) z)
    rfl

/-- **The start of the uncapped counter has infinitely many productions**, one at least for each odd
size. -/
theorem infinite_production_counterStart
    (hs : counterCopy.extinctionVector (sizeTable binaryLoop halfLaw.rows () fun _ => 1) none ≠ 0) :
    Infinite ((constrainedGrammar halfLaw.rows (sizeStep binaryLoop) () (fun _ => 1) hs).Production
      (counterCopy.liveStart _ none)) := by
  classical
  have hne : ∀ k : ℕ, liveTable none (ULift.up (2 * k + 1)) ≠ 0 := fun k => by
    change (if (counterCopy.mult none (ULift.up (2 * k + 1))).prod
      (fun S k => counterCopy.extinctionVector (sizeTable binaryLoop halfLaw.rows () fun _ => 1)
        S ^ k) = 0 then 0 else (1 : ℝ≥0∞)) ≠ 0
    rw [rootedCopy_mult_none, Finsupp.prod_single_index (by simp), pow_one,
      extinctionVector_maskedTable_some,
      if_neg (evalProb_ne_zero_of_nodeCount (comb k) (nodeCount_comb k))]
    exact one_ne_zero
  change Infinite {p : counterCopy.Production none // liveTable none p ≠ 0}
  refine Infinite.of_injective (fun k : ℕ => ⟨ULift.up (2 * k + 1), hne k⟩) fun a b hab => ?_
  have h : 2 * a + 1 = 2 * b + 1 := congrArg (fun p => ULift.down p.1) hab
  omega

/-- **Capping the counter is no merge**: on `R → a | ⟨R⟩⟨R⟩` at the law `(1/2, 1/2)`, there is no
bisimulation merge of the uncapped node counter onto the node counter capped at `3`, with any rule
map and any production maps. The start of the uncapped counter has infinitely many productions,
every rule of the capped one finitely many. -/
theorem not_isBisimulationMerge_cappedCounter
    (hs : counterCopy.extinctionVector (sizeTable binaryLoop halfLaw.rows () fun _ => 1) none ≠ 0)
    (hs' : counterCopy.extinctionVector
      (maskedTable binaryLoop (fun _ => ℕ) halfLaw.rows (cappedSizeStep binaryLoop 3) ()
        fun _ => 1) none ≠ 0) (π : _ → _) (g : _) :
    ¬ (constrainedGrammar halfLaw.rows (sizeStep binaryLoop) () (fun _ => 1) hs).IsBisimulationMerge
        (constrainedGrammar halfLaw.rows (cappedSizeStep binaryLoop 3) () (fun _ => 1) hs')
        (counterCopy.liveStart _ none) π g := fun h => by
  have := infinite_production_counterStart hs
  have := finite_production_cappedCounter hs' (π (counterCopy.liveStart _ none))
  exact not_injective_infinite_finite _ (h.bijective (counterCopy.liveStart _ none)).1

end CappedCounterWitness

end CountableSkeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.Law
import Mathlib.Algebra.Order.Ring.Star

/-!
# A chain indexed by an event sequence: productivity

The chain has two productions at each rule. At an event `t` they are `R_t → ⟨R_{t+1}⟩ | a`, at every
other stage both pass on, `R_t → ⟨R_{t+1}⟩ | ⟨R_{t+1}⟩`. So `R_0` reaches every rule whatever the
events are. Every rule is productive exactly when there are infinitely many events.

## Main definitions

* `CountableSkeleton.EventChainWitness.gateChain` — the chain.
* `CountableSkeleton.EventChainWitness.gateChainPresentation` — its computable presentation.
* `CountableSkeleton.EventChainWitness.fairLaw` — the law `1/2, 1/2` on it.

## Main results

* `EventChainWitness.reach_gateChain` — the start reaches every rule.
* `EventChainWitness.productive_gateChain_iff` — every rule is productive exactly when there are
  infinitely many events.
* `EventChainWitness.isPositiveLaw_fairLaw`, `EventChainWitness.isComputableRow_fairLaw` — the fair
  law is strictly positive with computable rows.

## Modeling decisions

* **Two productions at every rule.** The second production keeps the next rule in reach at an event;
  with one production per rule an event would cut the chain.

## Scope

* The law is there to show that the family carries strictly positive laws; nothing is said of its
  finishing.

## Tags

witness, countable skeleton, event sequence, productivity, computable presentation
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness

variable {α : Type*} [Primcodable α]

/-- The chain `R_t → ⟨R_{t+1}⟩ | a` at an event and `R_t → ⟨R_{t+1}⟩ | ⟨R_{t+1}⟩` elsewhere. -/
noncomputable abbrev gateChain (ev : ℕ → Bool) : CountableSkeleton ℕ :=
  chain (fun _ ↦ Bool) fun n b ↦ bif b && ev n then 0 else 1

/-- The start `R_0` reaches every rule. -/
theorem reach_gateChain (ev : ℕ → Bool) (n : ℕ) : (gateChain ev).Reach 0 n := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨false, by simp⟩

/-- **Every rule is productive exactly when there are infinitely many events.** -/
theorem productive_gateChain_iff (ev : ℕ → Bool) :
    (gateChain ev).Productive ↔ {t | ev t = true}.Infinite := by
  have h : ∀ n, (gateChain ev).IsProductive n ↔ ∃ j, n ≤ j ∧ ev j = true := fun n ↦ by
    rw [chain_isProductive_iff]
    refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
    cases ev j <;> simp
  constructor
  · intro hp
    refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ ↦ ?_
    obtain ⟨j, hj, he⟩ := (h (b + 1)).1 (hp _)
    exact absurd (hb he) (by omega)
  · intro hi n
    obtain ⟨j, hj, hn⟩ := hi.exists_gt n
    exact (h n).2 ⟨j, hn.le, hj⟩

/-- The computable presentation of the family, for a computable family of event sequences. -/
noncomputable def gateChainPresentation {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    ComputablePresentation fun a ↦ gateChain (ev a) where
  refLists a n := [[n + 1], bif ev a n then [] else [n + 1]]
  computable_rows := by
    have h1 : Computable fun x : α × ℕ ↦ [x.2 + 1] :=
      Computable.list_cons.comp (Computable.succ.comp Computable.snd) (Computable.const [])
    exact (Computable.list_cons.comp h1 (Computable.list_cons.comp
      (Computable.cond hev (Computable.const []) h1) (Computable.const []))).to₂
  prodEquiv _ _ := finTwoEquiv.symm
  mult_eq a n b := by
    cases b
    · change Finsupp.single (n + 1) (bif false && ev a n then 0 else 1) =
        ([n + 1].map fun S ↦ Finsupp.single S 1).sum
      simp
    · change Finsupp.single (n + 1) (bif true && ev a n then 0 else 1) =
        ((bif ev a n then [] else [n + 1]).map fun S ↦ Finsupp.single S 1).sum
      cases ev a n <;> simp

/-- The fair law on the two productions. -/
noncomputable def fairLaw (ev : ℕ → Bool) : (gateChain ev).ProperLaw where
  productionLaw _ := (⟨fun _ : Bool ↦ 2⁻¹, ENNReal.summable.hasSum_iff.2 (by
    rw [tsum_bool, ENNReal.inv_two_add_inv_two])⟩ : PMF Bool)

/-- The fair law is strictly positive. -/
theorem isPositiveLaw_fairLaw (ev : ℕ → Bool) : IsPositiveLaw (fairLaw ev) := fun _ _ ↦ by
  change (0 : ℝ≥0∞) < 2⁻¹
  simp

/-- The rows of the fair law are computable, for a computable family of event sequences. -/
theorem isComputableRow_fairLaw {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (gateChainPresentation hev).IsComputableRow fun a ↦ (fairLaw (ev a)).rows :=
  ⟨fun _ _ ↦ some (1, 1), (Computable.const _).to₂, fun _ _ _ ↦ by
    change (2⁻¹ : ℝ≥0∞) = _
    simp [one_add_one_eq_two]⟩

end EventChainWitness

end CountableSkeleton

end PricedGrammars

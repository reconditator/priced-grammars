/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastDerivationSize

/-!
# Level functions: a lower bound on the least derivation size

A level function `h : V → ℕ` such that every production of a rule of positive level references a
rule at most one level lower forces every derivation from `R` to have at least `h(R) + 1` nodes.
Under a charge floor, levels unbounded over the rules then leave no bounded-charge profile: the
least derivation size is unbounded, and a bounded-charge profile would bound it.

## Main results

* `CountableSkeleton.le_leastDerivationSize_of_forall_exists_mult` — under the level condition,
  `h(R) + 1 ≤ |R|_min` at every rule.
* `CountableSkeleton.boundedChargeProfiles_eq_empty_of_forall_exists_mult` — under a charge floor,
  the level condition with levels unbounded over the rules gives no bounded-charge profile.

## Modeling decisions

* **Levels, not productive depth.** The condition is on a level function chosen by the user (for a
  chain or a walk, the index); it reads "unbounded productive depth" through any function whose
  drop along a reference is at most one. No relation to `CountableSkeleton.depth` is claimed.

## Scope

* Only the lower bound on the least derivation size is given; no upper bound, and no bound on the
  least fixed point beyond what `CountableSkeleton.leastCharge_mul_leastDerivationSize_le` gives.

## Tags

countable skeleton, least derivation size, level function, bounded-charge profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A level function bounds every derivation below**: if every production of a rule of positive
level `h(R)` references some rule of level at least `h(R) − 1`, every derivation from `R` has at
least `h(R) + 1` nodes. -/
theorem add_one_le_nodeCount_of_forall_exists_mult {h : V → ℕ}
    (hstep : ∀ R (p : G.Production R), 0 < h R → ∃ S, G.mult R p S ≠ 0 ∧ h R ≤ h S + 1) :
    ∀ {R : V} (D : G.Derivation R), h R + 1 ≤ D.nodeCount := by
  intro R D
  induction D with
  | node p ch ih =>
    rw [Derivation.nodeCount_node]
    rename_i R
    rcases Nat.eq_zero_or_pos (h R) with h0 | hpos
    · rw [h0]
      exact Nat.le_add_right 1 _
    · obtain ⟨S, hS, hle⟩ := hstep R p hpos
      have hmem : S ∈ (G.mult R p).support := Finsupp.mem_support_iff.mpr hS
      have i0 : Fin (G.mult R p S) := ⟨0, Nat.pos_of_ne_zero hS⟩
      have h1 : (ch S i0).nodeCount ≤ ∑ i, (ch S i).nodeCount :=
        Finset.single_le_sum (f := fun i => (ch S i).nodeCount) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ i0)
      have h2 : ∑ i, (ch S i).nodeCount ≤
          ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).nodeCount :=
        Finset.single_le_sum (f := fun S => ∑ i, (ch S i).nodeCount)
          (fun _ _ => Nat.zero_le _) hmem
      have h3 := ih S i0
      omega

/-- **A level function bounds the least derivation size below**: under the level condition,
`h(R) + 1 ≤ |R|_min` at every rule. -/
theorem le_leastDerivationSize_of_forall_exists_mult {h : V → ℕ}
    (hstep : ∀ R (p : G.Production R), 0 < h R → ∃ S, G.mult R p S ≠ 0 ∧ h R ≤ h S + 1)
    (R : V) : ((h R + 1 : ℕ) : ℕ∞) ≤ G.leastDerivationSize R :=
  le_iInf fun D => Nat.cast_le.mpr (add_one_le_nodeCount_of_forall_exists_mult hstep D)

/-- **Unbounded levels leave no bounded-charge profile** under a charge floor: if the level
condition holds and the levels are unbounded over the rules, no share profile has
`sup_R Γ̄_sp(R) < ∞`. -/
theorem boundedChargeProfiles_eq_empty_of_forall_exists_mult {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {h : V → ℕ}
    (hstep : ∀ R (p : G.Production R), 0 < h R → ∃ S, G.mult R p S ≠ 0 ∧ h R ≤ h S + 1)
    (hunb : ∀ N : ℕ, ∃ R, N ≤ h R) : G.boundedChargeProfiles γ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun m hm => ?_
  obtain ⟨L, hL⟩ := exists_leastDerivationSize_le_of_mem_boundedChargeProfiles hfl hm
  obtain ⟨R, hR⟩ := hunb L
  have h1 := (le_leastDerivationSize_of_forall_exists_mult hstep R).trans (hL R)
  have h2 : h R + 1 ≤ L := Nat.cast_le.mp h1
  omega

end CountableSkeleton

end PricedGrammars

end

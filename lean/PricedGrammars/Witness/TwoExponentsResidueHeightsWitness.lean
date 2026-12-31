/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.TwoExponentsHeightsWitness
import Mathlib.Algebra.BigOperators.ModEq

/-!
# A witness, second part: the parity of the sizes and the critical heights at the residues

On the skeleton `S → A | W`, `W → C`, `A → AA | BB`, `B → BB | b`, `C → CC | c`, at the uniform law,
the sizes from `W` are even and those from `A`, `B` and `C` are odd. A derivation from `S` of even
size passes through `A` and `B` and one of odd size through `W` and `C`, so the critical height of
`S` is `2` on the even sizes and `1` on the odd ones: the critical height of a rule alone does not
give its critical height at a residue.

## Main results

* `PricedGrammars.TwoExponentsWitness.nodeCount_mod_two` — the parity of the size at every rule but
  `S`.
* `PricedGrammars.TwoExponentsWitness.isSizePeriodMultiple_two` — `2` is a common multiple of the
  size periods of the critical classes.
* `PricedGrammars.TwoExponentsWitness.criticalHeightAt_start_zero`,
  `PricedGrammars.TwoExponentsWitness.criticalHeightAt_start_one` — the critical heights of `S` at
  the residues `0` and `1` modulo `2` are `2` and `1`.
* `PricedGrammars.TwoExponentsWitness.criticalHeightAt_one_zero` — the critical height of `W` on the
  even sizes is `1`.

## Modeling decisions

* The rules `S, W, A, B, C` are `0, 1, 2, 3, 4`, as in
  `PricedGrammars.Witness.TwoExponentsHeightsWitness`.

## Scope

* This module is a witness: one hand-built skeleton with one law read on it. The size constants and
  the two size laws are in `PricedGrammars.Witness.TwoExponentsWitness`. Nothing here is a result
  about every grammar.

## Tags

witness, critical class, critical height, residue class, size period
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.TwoExponentsWitness

open Skeleton

/-! ### The parity of the sizes -/

/-- The references of `fork`, production by production. -/
theorem of_mult_pos {R S : Fin 5} {p : fork.Production R} (h : 0 < fork.mult R p S) :
    (R = 0 ∧ p.val = 0 ∧ S = 2) ∨ (R = 0 ∧ p.val = 1 ∧ S = 1) ∨ (R = 1 ∧ S = 4) ∨
      (R = 2 ∧ (S = 2 ∨ S = 3)) ∨ (R = 3 ∧ S = 3) ∨ (R = 4 ∧ S = 4) := by
  have key : ∀ n : ℕ, (0 < if R = 0 ∧ n = 0 ∧ S = 2 then 1 else if R = 0 ∧ n = 1 ∧ S = 1 then 1
      else if R = 1 ∧ S = 4 then 1
      else if R = 2 ∧ n = 0 ∧ S = 2 then 2 else if R = 2 ∧ n = 1 ∧ S = 3 then 2
      else if R = 3 ∧ n = 0 ∧ S = 3 then 2
      else if R = 4 ∧ n = 0 ∧ S = 4 then 2 else 0) →
      (R = 0 ∧ n = 0 ∧ S = 2) ∨ (R = 0 ∧ n = 1 ∧ S = 1) ∨ (R = 1 ∧ S = 4) ∨
        (R = 2 ∧ (S = 2 ∨ S = 3)) ∨ (R = 3 ∧ S = 3) ∨ (R = 4 ∧ S = 4) := fun n => by
    rcases n with _ | _ | n <;> fin_cases R <;> fin_cases S <;> simp
  exact key p.val h

/-- The parity of the size of a derivation of `fork` is read off the production at its root. Here
every child at `W` has even size and every child at `A`, `B` or `C` odd size. -/
theorem nodeCount_node_mod_two {R : Fin 5} (p : fork.Production R)
    (ch : ∀ S, Fin (fork.mult R p S) → fork.Derivation S)
    (h : ∀ S j, S ≠ 0 → DerivationLaw.nodeCount (ch S j) % 2 = if S = 1 then 0 else 1) :
    DerivationLaw.nodeCount (Derivation.node p ch) % 2 =
      (1 + ∑ S, fork.mult R p S * if S = 1 then 0 else 1) % 2 := by
  have h0 : ∀ (R : Fin 5) (p : Fin (if R = 1 then 1 else 2)), fork.mult R p 0 = 0 := by decide
  rw [DerivationLaw.nodeCount_node, Fintype.sum_sigma]
  refine Nat.ModEq.add_left 1 (Nat.ModEq.sum fun S _ => ?_)
  have h1 : ∑ _j : Fin (fork.mult R p S), (if S = 1 then 0 else 1) =
      fork.mult R p S * if S = 1 then 0 else 1 := by simp
  rw [← h1]
  refine Nat.ModEq.sum fun j _ => ?_
  have hS : S ≠ 0 := by
    rintro rfl
    exact absurd j.pos (by rw [h0 R p]; exact lt_irrefl 0)
  change _ % 2 = _ % 2
  rw [h S j hS]
  split_ifs <;> rfl

/-- In `fork` the sizes from `W` are even, those from `A`, `B` and `C` are odd. -/
theorem nodeCount_mod_two {R : Fin 5} (τ : fork.Derivation R) (hR : R ≠ 0) :
    DerivationLaw.nodeCount τ % 2 = if R = 1 then 0 else 1 := by
  have h : ∀ (R : Fin 5) (p : Fin (if R = 1 then 1 else 2)), R ≠ 0 →
      (1 + ∑ S, fork.mult R p S * if S = 1 then 0 else 1) % 2 = if R = 1 then 0 else 1 := by
    decide
  induction τ with
  | @node R p ch ih => exact (nodeCount_node_mod_two p ch fun S j hS => ih S j hS).trans (h R p hR)

/-- A property of rules of `fork` that passes from a rule to its references passes from the root of
a derivation to every node. -/
theorem rule_of_forall_mult_pos {P : Fin 5 → Prop}
    (hP : ∀ (R : Fin 5) (p : fork.Production R) (S : Fin 5), P R → 0 < fork.mult R p S → P S)
    {R : Fin 5} {τ : fork.Derivation R} (ν : DerivationNodes.Node τ) (hR : P R) : P ν.rule := by
  induction ν with
  | root τ => exact hR
  | child S j ν ih => exact ih (hP _ _ _ hR j.pos)

/-- Let `n` be a size from `S` through a set of rules in `fork` at the uniform law. If `n` is even
the set holds one of the rules `S`, `A`, `B`; if `n` is odd it holds one of `S`, `W`, `C`. -/
theorem of_mem_sizesThrough_start {C : Set (Fin 5)} {n : ℕ}
    (h : n ∈ fork.sizesThrough uniformLaw 0 C) :
    (n % 2 = 0 ∧ (0 ∈ C ∨ 2 ∈ C ∨ 3 ∈ C)) ∨ (n % 2 = 1 ∧ (0 ∈ C ∨ 1 ∈ C ∨ 4 ∈ C)) := by
  obtain ⟨τ, rfl, -, ν, hν⟩ := h
  have h0 : ∀ p : Fin 2, (1 + ∑ S, fork.mult 0 p S * if S = 1 then 0 else 1) % 2 = p.val := by
    decide
  have h1 : ∀ (p : fork.Production 0) (S : Fin 5), 0 < fork.mult 0 p S →
      (p.val = 0 ∧ S = 2) ∨ (p.val = 1 ∧ S = 1) := fun p S h => by simpa using of_mult_pos h
  have hA : ∀ (R : Fin 5) (p : fork.Production R) (S : Fin 5), (R = 2 ∨ R = 3) →
      0 < fork.mult R p S → (S = 2 ∨ S = 3) := by
    rintro R p S (rfl | rfl) h
    · simpa using of_mult_pos h
    · exact Or.inr (by simpa using of_mult_pos h)
  have hW : ∀ (R : Fin 5) (p : fork.Production R) (S : Fin 5), (R = 1 ∨ R = 4) →
      0 < fork.mult R p S → (S = 1 ∨ S = 4) := by
    rintro R p S (rfl | rfl) h <;> exact Or.inr (by simpa using of_mult_pos h)
  cases ν with
  | root =>
    exact (Nat.mod_two_eq_zero_or_one _).imp (fun h => ⟨h, Or.inl hν⟩) fun h => ⟨h, Or.inl hν⟩
  | @child _ p ch S j ν =>
    have h2 := nodeCount_node_mod_two p ch fun S j hS => nodeCount_mod_two (ch S j) hS
    rw [h2, h0 p]
    rcases h1 p S j.pos with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · refine Or.inl ⟨h3, Or.inr ?_⟩
      rcases rule_of_forall_mult_pos hA ν (Or.inl rfl) with h4 | h4
      exacts [Or.inl (h4 ▸ hν), Or.inr (h4 ▸ hν)]
    · refine Or.inr ⟨h3, Or.inr ?_⟩
      rcases rule_of_forall_mult_pos hW ν (Or.inl rfl) with h4 | h4
      exacts [Or.inl (h4 ▸ hν), Or.inr (h4 ▸ hν)]

/-- `1` and `3` are sizes from `B` and from `C` in `fork` at the uniform law. -/
theorem one_mem_and_three_mem_sizeSupport {R : Fin 5} (hR : R = 3 ∨ R = 4) :
    1 ∈ fork.sizeSupport uniformLaw R ∧ 3 ∈ fork.sizeSupport uniformLaw R := by
  rcases hR with rfl | rfl
  · have h1 : 1 ∈ fork.sizeSupport uniformLaw 3 := one_add_sum_mem_sizeSupport
      (G := fork) (Q := uniformLaw) (R := 3) (p := (1 : Fin 2)) (isPositiveLaw_uniformLaw _ _)
      (fun _ _ => 0) fun S j => absurd j.pos (by revert S; decide)
    refine ⟨h1, one_add_sum_mem_sizeSupport
      (G := fork) (Q := uniformLaw) (R := 3) (p := (0 : Fin 2)) (isPositiveLaw_uniformLaw _ _)
      (fun _ _ => 1) fun S j => ?_⟩
    obtain rfl : S = 3 := by
      have := j.pos
      clear j
      revert S
      decide
    exact h1
  · have h1 : 1 ∈ fork.sizeSupport uniformLaw 4 := one_add_sum_mem_sizeSupport
      (G := fork) (Q := uniformLaw) (R := 4) (p := (1 : Fin 2)) (isPositiveLaw_uniformLaw _ _)
      (fun _ _ => 0) fun S j => absurd j.pos (by revert S; decide)
    refine ⟨h1, one_add_sum_mem_sizeSupport
      (G := fork) (Q := uniformLaw) (R := 4) (p := (0 : Fin 2)) (isPositiveLaw_uniformLaw _ _)
      (fun _ _ => 1) fun S j => ?_⟩
    obtain rfl : S = 4 := by
      have := j.pos
      clear j
      revert S
      decide
    exact h1

/-- `3` and `5` are sizes from `A` in `fork` at the uniform law. -/
theorem three_mem_and_five_mem_sizeSupport :
    3 ∈ fork.sizeSupport uniformLaw 2 ∧ 5 ∈ fork.sizeSupport uniformLaw 2 := by
  obtain ⟨h1, h3⟩ := one_mem_and_three_mem_sizeSupport (R := 3) (Or.inl rfl)
  have hS : ∀ S : Fin 5, 0 < fork.mult 2 (1 : Fin 2) S → S = 3 := by decide
  refine ⟨one_add_sum_mem_sizeSupport
      (G := fork) (Q := uniformLaw) (R := 2) (p := (1 : Fin 2)) (isPositiveLaw_uniformLaw _ _)
      (fun _ _ => 1) fun S j => ?_,
    one_add_sum_mem_sizeSupport
      (G := fork) (Q := uniformLaw) (R := 2) (p := (1 : Fin 2)) (isPositiveLaw_uniformLaw _ _)
      (fun _ j => if j.val = 0 then 3 else 1)
      fun S j => ?_⟩
  · obtain rfl := hS S j.pos
    exact h1
  · obtain rfl := hS S j.pos
    split_ifs
    exacts [h3, h1]

/-- `2` is a common multiple of the size periods of the critical classes of `fork` at the uniform
law. -/
theorem isSizePeriodMultiple_two : fork.IsSizePeriodMultiple uniformLaw 2 := by
  intro C hC R hR
  rcases (isFinishingCriticalClass_uniformLaw_iff C).1 hC with rfl | rfl | rfl <;>
    obtain rfl := Set.mem_singleton_iff.1 hR
  · have h := three_mem_and_five_mem_sizeSupport
    exact sizePeriod_dvd_of_mem_of_add_mem h.1 h.2
  · have h := one_mem_and_three_mem_sizeSupport (R := 3) (Or.inl rfl)
    exact sizePeriod_dvd_of_mem_of_add_mem h.1 h.2
  · have h := one_mem_and_three_mem_sizeSupport (R := 4) (Or.inr rfl)
    exact sizePeriod_dvd_of_mem_of_add_mem h.1 h.2

/-! ### The critical heights at the residues -/

/-- The two residues modulo `2`. -/
theorem eq_zero_or_eq_one_of_zmod_two : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by
  decide

/-- The critical height of a rule of `fork` at the uniform law is the greater of its critical
heights at the two residues modulo `2`. -/
theorem criticalHeight_eq_max (R : Fin 5) : fork.criticalHeight uniformLaw R =
    max (fork.criticalHeightAt uniformLaw 2 R 0) (fork.criticalHeightAt uniformLaw 2 R 1) := by
  rw [criticalHeight_eq_sup uniformLaw 2 R]
  exact (show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl) ▸ by simp

/-- In `fork` at the uniform law no size from `W` is odd and no size from `A`, `B`, `C` is even. -/
theorem cast_ne_of_mem_sizeSupport {R : Fin 5} (hR : R ≠ 0) {n : ℕ}
    (hn : n ∈ fork.sizeSupport uniformLaw R) : (n : ZMod 2) ≠ if R = 1 then 1 else 0 := by
  obtain ⟨τ, rfl, -⟩ := mem_sizeSupport_iff.1 hn
  have h := nodeCount_mod_two τ hR
  split_ifs at h ⊢
  · rw [(ZMod.natCast_eq_zero_iff_even).2 (Nat.even_iff.2 h)]
    decide
  · rw [(ZMod.natCast_eq_one_iff_odd).2 (Nat.odd_iff.2 h)]
    decide

/-- At every rule of `fork` but `S`, at the uniform law, the critical height at the residue without
sizes is zero. -/
theorem criticalHeightAt_eq_zero {R : Fin 5} (hR : R ≠ 0) :
    fork.criticalHeightAt uniformLaw 2 R (if R = 1 then 1 else 0) = 0 :=
  criticalHeightAt_eq_zero_of_forall_notMem fun _ hn => cast_ne_of_mem_sizeSupport hR hn

/-- In `fork` at the uniform law the critical height of `S` on the odd sizes is `1`. -/
theorem criticalHeightAt_start_one : fork.criticalHeightAt uniformLaw 2 0 1 = 1 := by
  classical
  have hC := (isFinishingCriticalClass_uniformLaw_iff {4}).2 (Or.inr (Or.inr rfl))
  refine le_antisymm (Finset.sup_le fun C hC => ?_) ?_
  · obtain ⟨-, hC, n, hn, hp⟩ := Finset.mem_filter.1 hC
    have h1 := Nat.odd_iff.1 ((ZMod.natCast_eq_one_iff_odd).1 hn)
    have h2 := of_mem_sizesThrough_start hp
    rcases (isFinishingCriticalClass_uniformLaw_iff C).1 hC with rfl | rfl | rfl
    · simp [h1] at h2
    · exact (classHeight_of_eq_three_or_eq_four (Or.inl rfl)).le
    · exact (classHeight_of_eq_three_or_eq_four (Or.inr rfl)).le
  · have h04 : Reachable (fork.meanMatrix uniformLaw) 0 4 :=
      (reachable_of_apply_pos (j := 1) (by rw [meanMatrix_uniformLaw]; simp)).trans
        meanMatrix_uniformLaw_nonneg (reachable_of_apply_pos (by rw [meanMatrix_uniformLaw]; simp))
    obtain ⟨n, hn⟩ := (reachesClass_conditionedSystem_iff isProperLaw_uniformLaw hC 0 0).1
      (Or.inr ⟨(4, 0), rfl, (reachable_conditionedSystem_iff isProperLaw_uniformLaw
        (extinctionVector_uniformLaw 0) 0 0).2 h04⟩)
    have h1 : n % 2 = 1 := by simpa using of_mem_sizesThrough_start hn
    rw [← classHeight_of_eq_three_or_eq_four (Or.inr rfl)]
    exact Finset.le_sup (f := classHeight (fork.meanMatrix uniformLaw)) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hC, n, (ZMod.natCast_eq_one_iff_odd).2 (Nat.odd_iff.2 h1), hn⟩)

/-- The critical height of `S` in `fork` at the uniform law is `2`. -/
theorem criticalHeight_start : fork.criticalHeight uniformLaw 0 = 2 := by
  rw [criticalHeight_uniformLaw, if_pos (Or.inl rfl)]

/-- In `fork` at the uniform law the critical height of `S` on the even sizes is `2`. -/
theorem criticalHeightAt_start_zero : fork.criticalHeightAt uniformLaw 2 0 0 = 2 := by
  have h := criticalHeight_eq_max 0
  rw [criticalHeight_start, criticalHeightAt_start_one] at h
  omega

/-- In `fork` at the uniform law the critical height of `W` on the even sizes is `1`. -/
theorem criticalHeightAt_one_zero : fork.criticalHeightAt uniformLaw 2 1 0 = 1 := by
  have h1 : fork.criticalHeightAt uniformLaw 2 1 1 = 0 :=
    criticalHeightAt_eq_zero (R := 1) one_ne_zero
  have h := criticalHeight_eq_max 1
  rw [criticalHeight_uniformLaw, if_neg (by decide), h1] at h
  omega

end PricedGrammars.TwoExponentsWitness

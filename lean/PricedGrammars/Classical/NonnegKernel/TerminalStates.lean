/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ChainPathLaw

/-!
# Hitting terminal states of a killed chain

A state `b` of a substochastic nonnegative kernel `K` is *terminal* when its row is zero: from `b`
the chain is killed at the next step. A path visits a set of terminal states at most once in all,
so the probability of ever visiting the set is an expected number of visits, a sum of entries of
the Green kernel.

## Main results

* `NonnegKernel.pathLaw_dirac_exists_mem_of_row_eq_zero` — at countable `ι`, for a substochastic `K`
  and a set `D` of states with zero rows, the chain from `a` visits `D` with probability
  `∑' b : D, green K a b`.

## Modeling decisions

* The chain and its path law are those of `PricedGrammars.Classical.NonnegKernel.ChainPathLaw`: the
  states are `Option ι`, `none` the absorbing cemetery.

## Scope

* Only sets of states with zero rows are treated. At a state with a nonzero row the Green kernel
  counts repeated visits, and no statement is made here.

## Tags

nonnegative kernel, Green kernel, hitting probability, absorbing state, killed chain
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι} (hK : IsSubstochastic K)

/-- **The probability of hitting a set of terminal states**: from `a` the chain of a substochastic
kernel visits a set `D` of states with zero rows with probability the sum of the Green kernel over
`D`. -/
theorem pathLaw_dirac_exists_mem_of_row_eq_zero [Countable ι] (D : Set ι)
    (hD : ∀ b ∈ D, ∀ j, K b j = 0) (a : ι) :
    pathLaw K hK (Measure.dirac (some a)) {ω | ∃ n, ∃ b ∈ D, ω n = some b} =
      ∑' b : D, green K a b := by
  set P := pathLaw K hK (Measure.dirac (some a)) with hP
  have hm : ∀ (n : ℕ) (o : Option ι), MeasurableSet {ω : ℕ → Option ι | ω n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have hnext : ∀ᵐ ω ∂P, ∀ (n : ℕ) (b : D), ω n = some b.1 → ω (n + 1) = none := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro b
    have h0 : ∀ j : ι, P ({ω | ω n = some b.1} ∩ {ω | ω (n + 1) = some j}) = 0 := by
      intro j
      have := pathLaw_eval_eq_inter_shift hK (Measure.dirac (some a)) n (some b.1)
        (B := {ω | ω 1 = some j}) (hm 1 _)
      refine (this.trans ?_)
      rw [pathLaw_dirac_some_eval_eq_some hK 1 b.1 j]
      refine mul_eq_zero_of_right _ ?_
      have h1 : (K ^ 1) = K := pow_one K
      rw [h1]; exact hD b.1 b.2 j
    have h1 : ∀ᵐ ω ∂P, ∀ j : ι, ¬(ω n = some b.1 ∧ ω (n + 1) = some j) := by
      rw [ae_all_iff]; intro j
      rw [ae_iff]; simpa [Set.ofPred_and] using h0 j
    filter_upwards [h1] with ω hω hb
    cases h : ω (n + 1) with
    | none => rfl
    | some j => exact absurd ⟨hb, h⟩ (hω j)
  have hset : {ω : ℕ → Option ι | ∃ n, ∃ b ∈ D, ω n = some b} =
      ⋃ q : ℕ × D, {ω | ω q.1 = some q.2.1} := by
    ext ω; simp
  have hlt : ∀ (n m : ℕ) (b c : D), n < m →
      P ({ω | ω n = some b.1} ∩ {ω | ω m = some c.1}) = 0 := by
    intro n m b c h
    refine measure_mono_null (t := {ω | ¬((∀ (n : ℕ) (b : D), ω n = some b.1 → ω (n + 1) = none) ∧
      ∀ n, ω n = none → ω (n + 1) = none)}) ?_
      (ae_iff.1 (hnext.and (ae_pathLaw_eval_succ_eq_none hK (Measure.dirac (some a)))))
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    have : ∀ k, ω (n + 1 + k) = none := by
      intro k
      induction k with
      | zero => exact h3 n b h1
      | succ k ih => exact h4 _ ih
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have h5 := this k
    simp only [Set.mem_ofPred_eq] at h2
    rw [Nat.succ_eq_add_one, h5] at h2
    exact absurd h2 (by simp)
  rw [hset, measure_iUnion₀ ?_ fun q => (hm _ _).nullMeasurableSet, ENNReal.tsum_prod',
    ENNReal.tsum_comm]
  · refine tsum_congr fun b => ?_
    rw [green_apply]
    exact tsum_congr fun n => pathLaw_dirac_some_eval_eq_some hK n a b.1
  · rintro ⟨n, b⟩ ⟨m, c⟩ hne
    rcases lt_trichotomy n m with h | h | h
    · exact hlt n m b c h
    · subst h
      refine Disjoint.aedisjoint (Set.disjoint_left.2 fun ω h1 h2 => hne ?_)
      simp only [Set.mem_ofPred_eq] at h1 h2
      rw [h1] at h2
      exact Prod.ext rfl (Subtype.ext (Option.some.inj h2))
    · exact (Set.inter_comm _ _ ▸ hlt m n c b h :)

end NonnegKernel

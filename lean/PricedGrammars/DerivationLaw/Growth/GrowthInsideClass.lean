/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import PricedGrammars.Classical.NonnegMatrix.Cyclic
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps

/-!
# Walks from a rule of a critical class that keep the critical height

This module shows that two walks from a rule `R` of a critical class that end at rules of critical
height at least that of `R`, and have the same length modulo `H`, end in the same class of
`A ^ H`. The mechanism is that such an end lies in the class of `R`, so the walks can be closed up
to a length divisible by `H`.

## Main results

* `IsCriticalClass.mem_of_pow_pos` — a rule reached from a rule of a critical class, of critical
  height at least as large, lies in the class.
* `eq_cyclicClass_of_mod_eq` — the two ends lie in the same class of `A ^ H`.

## Modeling decisions

* A walk of length `k` from `R` to `c` is a positive entry `(A ^ k) R c`.

## Scope

* The matrix is nonnegative and `H` is positive. The start is a rule of a critical class.

## Tags

nonnegative matrix, critical class, cyclic class
-/

@[expose] public section

open Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A rule `c` that a rule `R` of a critical class reaches, with critical height at least that of
`R`, lies in the class. Here `A` is a nonnegative matrix. -/
theorem IsCriticalClass.mem_of_pow_pos {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {D : Set V}
    (hD : DepthTail.IsCriticalClass A D) {R c : V} (hR : R ∈ D) {k : ℕ}
    (hp : 0 < (A ^ k) R c) (hdc : ruleHeight A R ≤ ruleHeight A c) : c ∈ D := by
  by_contra hcD
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, Matrix.one_apply] at hp
    split_ifs at hp with e
    · exact hcD (by rw [← e]; exact hR)
    · exact lt_irrefl _ hp
  · have hreach : A.Reachable R c := show ∃ k, 0 < k ∧ 0 < (A ^ k) R c from ⟨k, hk, hp⟩
    have := ruleHeight_lt_of_exit hA hD hR hcD hreach
    omega

/-- **Two walks of the same length modulo `H` from a rule `R` of a critical class end in the same
class of `A ^ H`**, if their ends have critical height at least that of `R`. Here the matrix `A` is
nonnegative and `H ≥ 1`. -/
theorem eq_cyclicClass_of_mod_eq {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {H : ℕ} (hH : 0 < H)
    {D : Set V} (hD : DepthTail.IsCriticalClass A D) {R : V} (hR : R ∈ D)
    {C C' : Set V} (hC : (A ^ H).IsClass C) (hC' : (A ^ H).IsClass C') {c c' : V}
    (hc : c ∈ C) (hc' : c' ∈ C') (hdc : ruleHeight A R ≤ ruleHeight A c)
    (hdc' : ruleHeight A R ≤ ruleHeight A c') {k k' : ℕ} (hkk : k % H = k' % H)
    (hp : 0 < (A ^ k) R c) (hp' : 0 < (A ^ k') R c') : C = C' := by
  have hcD := IsCriticalClass.mem_of_pow_pos hA hD hR hp hdc
  have hcD' := IsCriticalClass.mem_of_pow_pos hA hD hR hp' hdc'
  obtain ⟨a, ha, hq⟩ := hD.1.connected c hcD R hR
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  have hkk' : k ≡ k' [MOD h + 1] := hkk
  have hcl : 0 < (A ^ (a + k)) c c := Matrix.pow_add_apply_pos hA hq hp
  have hrep := pow_mul_apply_self_pos hA hcl h
  have hgo : 0 < (A ^ (a + k')) c c' := Matrix.pow_add_apply_pos hA hq hp'
  have htot := Matrix.pow_add_apply_pos hA hrep hgo
  have h1 : (a + k) * h + (a + k') ≡ (a + k) * h + (a + k) [MOD h + 1] :=
    Nat.ModEq.add_left _ (Nat.ModEq.add_left _ hkk'.symm)
  have h2 : (a + k) * h + (a + k) = (a + k) * (h + 1) := by ring
  have hdvd : (h + 1) ∣ (a + k) * h + (a + k') := by
    refine (Nat.modEq_zero_iff_dvd).1 (h1.trans ?_)
    rw [h2]
    exact (Nat.modEq_zero_iff_dvd).2 (dvd_mul_left _ _)
  obtain ⟨q, hq'⟩ := hdvd
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h0
    · rw [Nat.mul_zero] at hq'
      have h3 := (Nat.add_eq_zero_iff.1 hq').2
      omega
    · exact h0
  rw [hq', pow_mul] at htot
  have hcc' : (A ^ (h + 1)).Reachable c c' :=
    show ∃ k, 0 < k ∧ 0 < ((A ^ (h + 1)) ^ k) c c' from ⟨q, hq0, htot⟩
  have hc'c : (A ^ (h + 1)).Reachable c' c :=
    reachable_pow_symm hA hH hcc' (hD.1.connected c' hcD' c hcD)
  have hc'C : c' ∈ C := hC.maximal c' ⟨c, hc, hc'c⟩ ⟨c, hc, hcc'⟩
  exact IsClass.eq_of_mem hC hC' hc'C hc'

end PricedGrammars.DepthTail

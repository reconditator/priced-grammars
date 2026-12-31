/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight

/-!
# The steps of the critical height along references

The critical height of a rule of a nonnegative matrix is at least one exactly when the rule reaches
a critical class. It does not grow along a reference, falls when a critical class is left, and never
exceeds the number of rules reached.

## Main results

* `PricedGrammars.DepthTail.one_le_ruleHeight_iff` — the critical height is at least one exactly at
  the rules that reach a critical class.
* `PricedGrammars.DepthTail.ruleHeight_lt_of_exit` — it falls when a critical class is left.
* `PricedGrammars.DepthTail.ruleHeight_lt_of_apply_ne_zero` — the rules of critical height below `k`
  refer only to such rules.
* `PricedGrammars.DepthTail.ruleHeight_le_card` — the critical height is at most the number of
  rules reached.
* `PricedGrammars.DepthTail.exists_exit_edge_ruleHeight` — a critical class with a rule of critical
  height at least `j + 2` has an edge leaving it to a rule of critical height at least `j + 1`.

## Modeling decisions

* The critical height of a rule is `ruleHeight`; a chain of critical classes goes down along
  reachability.

## Scope

* Finite nonnegative matrices.
-/

@[expose] public section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- A rule of a nonnegative matrix has critical height at least one exactly when it reaches a
critical class. -/
theorem one_le_ruleHeight_iff (hM : ∀ i j, 0 ≤ M i j) {R : V} : 1 ≤ ruleHeight M R ↔
    ∃ C, DepthTail.IsCriticalClass M C ∧ ∃ c ∈ C, M.Reachable R c := by
  constructor
  · intro h
    obtain ⟨C, hC, hR, -⟩ := exists_classHeight_eq_ruleHeight h
    rcases hR with hR | hR
    · exact ⟨C, hC, R, hR, hC.1.connected R hR R hR⟩
    · exact ⟨C, hC, hR⟩
  · rintro ⟨C, hC, c, hc, h⟩
    exact (one_le_classHeight hM hC).trans (classHeight_le_ruleHeight hC (Or.inr ⟨c, hc, h⟩))

/-- A rule `c` of a critical class of a nonnegative matrix that reaches a rule `S` outside the class
has critical height greater than that of `S`. -/
theorem ruleHeight_lt_of_exit (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (hC : DepthTail.IsCriticalClass M C) {c S : V} (hc : c ∈ C)
    (hS : S ∉ C) (hcS : M.Reachable c S) : ruleHeight M S + 1 ≤ ruleHeight M c := by
  rcases Nat.eq_zero_or_pos (ruleHeight M S) with h0 | h0
  · rw [h0]
    exact (one_le_ruleHeight_iff hM).2 ⟨C, hC, c, hc, hC.1.connected c hc c hc⟩
  · obtain ⟨C', hC', hSC', hht⟩ := exists_classHeight_eq_ruleHeight h0
    have hne : C ≠ C' := by
      rintro rfl
      rcases hSC' with h | ⟨x, hx, hSx⟩
      · exact hS h
      · exact hS (hC.1.maximal S ⟨x, hx, hSx⟩ ⟨c, hc, hcS⟩)
    have hab : ClassAbove M C C' := by
      rcases hSC' with h | ⟨x, hx, hSx⟩
      · exact ⟨hne, c, hc, S, h, hcS⟩
      · exact ⟨hne, c, hc, x, hx, hcS.trans hM hSx⟩
    have := classHeight_lt_of_classAbove hM hC hC' hab
    rw [ruleHeight_eq_classHeight hM hC hc]
    omega

/-- The rules of critical height below `k` for a nonnegative matrix reference only such rules. -/
theorem ruleHeight_lt_of_apply_ne_zero {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} {R T : V}
    (hR : ruleHeight A R < k) (hT : A R T ≠ 0) : ruleHeight A T < k :=
  (ruleHeight_le_of_reachable hA (Matrix.reachable_of_apply_pos
    (lt_of_le_of_ne (hA R T) (Ne.symm hT)))).trans_lt hR

/-- The critical height of a rule of a nonnegative matrix is at most the number of rules it reaches.
-/
theorem ruleHeight_le_card (hM : ∀ i j, 0 ≤ M i j) {k : ℕ} :
    ∀ {R : V}, k ≤ ruleHeight M R → k ≤ (M.reachFinset R).card := by
  induction k with
  | zero => intro R _; exact Nat.zero_le _
  | succ k ih =>
    intro R h
    obtain ⟨C, hC, c, hc, hRc, h'⟩ := (add_one_le_ruleHeight_iff hM).1 h
    rcases h' with h0 | ⟨S, hS, hcS, hD⟩
    · subst h0
      exact Finset.card_pos.2 ⟨R, Matrix.self_mem_reachFinset M R⟩
    · have h1 := ih hD
      have hsub : M.reachFinset S ⊆ M.reachFinset R :=
        Matrix.reachFinset_subset_of_reachable hM (hRc.trans hM hcS)
      have hc1 : c ∈ M.reachFinset R := Matrix.mem_reachFinset.2 (Or.inr hRc)
      have hc2 : c ∉ M.reachFinset S := fun hmem => by
        rcases Matrix.mem_reachFinset.1 hmem with heq | hSc
        · exact hS (heq ▸ hc)
        · exact hS (hC.1.maximal S ⟨c, hc, hSc⟩ ⟨c, hc, hcS⟩)
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hsub, fun heq => hc2 (heq ▸ hc1)⟩)
      omega

/-- A critical class of a nonnegative matrix with a rule of critical height at least `j + 2` has a
rule with a positive entry into a rule outside the class of critical height at least `j + 1`. -/
theorem exists_exit_edge_ruleHeight (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (hC : DepthTail.IsCriticalClass M C)
    {c : V} (hc : c ∈ C) {j : ℕ} (hd : j + 2 ≤ ruleHeight M c) :
    ∃ a ∈ C, ∃ b, b ∉ C ∧ 0 < M a b ∧ j + 1 ≤ ruleHeight M b := by
  rw [ruleHeight_eq_classHeight hM hC hc] at hd
  obtain ⟨a, ha, b, hb, hab, h⟩ := exists_exit_ruleHeight hM hC (by omega)
  exact ⟨a, ha, b, hb, hab, by omega⟩

end PricedGrammars.DepthTail

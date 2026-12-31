/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.TwoExitRuleConcentrationWitness
import PricedGrammars.Classical.Probability.Collision

/-!
# On a cycle with two exit rules the width alone does not spread the exit-rule passes

On the two-rule cycle `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y` (`CoarsestMergeWitness.start`), both rules
are exit rules. At the setting with minimum `0` and width `W = 3` on the cycle, the forced law from
`A` draws the count `0`, `1` or `2`; as `P(a B | A) → 0` and `P(b A | B) → 1` the number of
exit-rule passes is `0` (count `0`, then `x`) with probability tending to `1/3` and `2` (count `1`:
a forced stay at `A`, then the spent `B` goes on to `A`; count `2`: forced stays at `A` and `B`)
with probability tending to `2/3`, so its collision probability tends to `5/9 > 1/3 = 1/W`: with
two exit rules the collision probability of the exit-rule passes is not bounded by `1/W`.

## Main definitions

* `Laps.TwoExitRuleWitness.chain` — the derivation applying `k` references alternately at
  `A` and `B`, closed by the terminal production.
* `Laps.TwoExitRuleWitness.occ` — the one child occurrence of a reference production.
* `Laps.TwoExitRuleWitness.countLabel` — the label with a given count (capped) and bit
  `false`.
* `Laps.TwoExitRuleWitness.IsPassNode`, `Laps.TwoExitRuleWitness.chainTwoB` — a node
  applying a stay; the copy of `B` in `a B b A x`.

## Main results

* `Laps.TwoExitRuleWitness.rows_ref_of_ne_zero`, `rows_ref_of_eq_zero`,
  `prob_chain_succ` — the decorated skeleton's rows of the witness along a chain.
* `Laps.TwoExitRuleWitness.exitRuleCount_start`, `exitRulePassCount_chain_zero`,
  `exitRulePassCount_chain_two` — two exit rules; the exit-rule passes of `x` and of `a B b A x`.
* `Laps.TwoExitRuleWitness.collision_witness` — along strictly positive proper laws with
  `P(a B | A) → 0` and `P(b A | B) → 1`, at minimum `0`, width `3`, switch off: the collision
  probability of the exit-rule passes under the forced law from `A` tends to `5/9`.

## Modeling decisions

* The forced law is `Laps.DecoratedSkeleton.forcedLaw`, a probability law here because the decorated
  skeleton's rows of the witness are subcritical at every setting for a proper law whose reference
  productions have probability below one (`isSubcriticalLaw_rows_start`); the exit-rule passes are
  `Laps.exitRulePassCount` on the component `Finset.univ`.
* The limit is reached through lower bounds only: the masses of `x` and of `a B b A x` are bounded
  below by chosen labellings (`Laps.DecoratedSkeleton.le_forcedLaw_singleton`), and the total mass
  one does the rest (`MeasureTheory.tendsto_tsum_measure_preimage_singleton_sq`).

## Scope

This is a witness on one grammar and one setting. The exact masses of the pass counts at a
fixed law are not computed, only their limits along the stated sequences; nothing is claimed about
other grammars.

## Tags

witness, collision probability, exit-rule passes, forced law, width
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation DerivationNodes

namespace TwoExitRuleWitness

open CoarsestMergeWitness (start)
open MeasureTheory Filter Topology
open scoped ENNReal

/-- The derivation of the two-rule cycle from `R` that applies `k` references and then stops: the
alternating chain `R → ⟨R + 1⟩ → ⋯` of `k` references, closed by the terminal production. -/
def chain : ℕ → (R : Fin 2) → start.Derivation R
  | 0, R => stopDeriv R
  | k + 1, R => .node (refProduction R) fun S _ => chain k S

/-- The one child occurrence of the reference production of `R` in the two-rule cycle. -/
def occ (R : Fin 2) : Σ S : Fin 2, Fin (start.mult R (refProduction R) S) :=
  ⟨R + 1, ⟨0, by
    rw [show start.mult R (refProduction R) (R + 1) = 1 from mult_start_zero R]; exact one_pos⟩⟩

theorem eq_occ {R : Fin 2} (o : Σ S : Fin 2, Fin (start.mult R (refProduction R) S)) : o = occ R
    := by
  rcases o with ⟨S, i⟩
  have hS : S = R + 1 := by
    by_contra h
    have h0 : start.mult R (refProduction R) S = 0 := by
      change (if (0 : Fin 2).val = 0 ∧ S ≠ R then 1 else 0) = 0
      fin_cases R <;> fin_cases S <;> simp_all
    exact (Fin.cast h0 i).elim0
  subst hS
  have hi : (i : ℕ) = 0 := by
    have := i.isLt
    have h1 : start.mult R (refProduction R) (R + 1) = 1 := mult_start_zero R
    omega
  unfold occ
  congr 1
  exact Fin.ext hi

variable (σ : DecoratedSkeleton start)

theorem univ_occ (R : Fin 2) :
    (Finset.univ : Finset (Σ S : Fin 2, Fin (start.mult R (refProduction R) S))) = {occ R} := by
  ext o
  simp [eq_occ o]

/-- At a copy with a positive count in the two-rule cycle the reference production sends the child
to the count one lower, with bit `false`. -/
theorem rows_ref_of_ne_zero (P : start.ProdFun) (R : Fin 2) (j : σ.Label) (hj : (j.1 : ℕ) ≠ 0)
    (c : ValueTuple start (fun _ => σ.Label) (refProduction R)) :
    σ.rows P ⟨R, j⟩ ⟨refProduction R, c⟩ = labelWindow false ((j.1 : ℕ) - 1) 1 (c (occ R)) := by
  classical
  refine (DecoratedSkeleton.rows_apply_of_isCyclicExitRule σ P (isCyclicExitRule_start R) hj
      (refProduction R) c).trans
      ?_
  rw [stayRow_start, one_mul]
  have hdes : σ.IsDesignable R j (occ R) :=
    Or.inr ⟨not_isAcyclicComponent_start R, hj, by rw [component_start]; exact Finset.mem_univ _⟩
  have hdset : σ.designations R j (refProduction R) = {some (occ R)} := by
    unfold DecoratedSkeleton.designations
    have hf : (Finset.univ.filter fun o : Σ S : Fin 2, Fin (start.mult R (refProduction R) S) =>
        σ.IsDesignable R j o) = {occ R} := by
      rw [univ_occ]
      ext o
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hdes⟩⟩
    rw [hf, if_pos (Finset.singleton_nonempty _), Finset.image_singleton]
  unfold DecoratedSkeleton.labelFactor
  rw [hdset, Finset.card_singleton, Finset.sum_singleton, univ_occ, Finset.prod_singleton]
  simp only [Nat.cast_one, inv_one, one_mul]
  unfold DecoratedSkeleton.occFactor DecoratedSkeleton.target
  rw [if_neg (not_isAcyclicComponent_start R), if_pos (by
      rw [component_start]; exact Finset.mem_univ _),
    if_neg hj, if_pos rfl, if_pos (isCyclicExitRule_start R).2]

/-- At a spent copy the reference production is drawn by the law and passes the count `0`. -/
theorem rows_ref_of_eq_zero {P : start.ProdFun} (hPp : start.IsProperLaw P) (R : Fin 2)
    (j : σ.Label) (hj : (j.1 : ℕ) = 0) (c : ValueTuple start (fun _ => σ.Label) (refProduction R)) :
    σ.rows P ⟨R, j⟩ ⟨refProduction R, c⟩ = P R (refProduction R) * labelWindow false 0 1 (c (occ R))
        := by
  classical
  have hc : σ.keptCandidates R j = Finset.univ := by
    unfold DecoratedSkeleton.keptCandidates
    rw [if_neg (fun h => h.2.1 hj), if_neg (fun h => not_isAcyclicComponent_start R h.1)]
  have hk : σ.keptSet R j = Finset.univ := by
    rw [DecoratedSkeleton.keptSet_eq_ite_keptCandidates]
    rw [hc, if_pos ⟨(0 : Fin 2), Finset.mem_univ _⟩]
  have hP1 : ∑ q : start.Production R, P R q = 1 :=
    hPp.2 R
  have hdset : σ.designations R j (refProduction R) = {none} := by
    unfold DecoratedSkeleton.designations
    have hf : (Finset.univ.filter fun o : Σ S : Fin 2, Fin (start.mult R (refProduction R) S) =>
        σ.IsDesignable R j o) = ∅ := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro (h | h)
      · exact not_isAcyclicComponent_start R h.1
      · exact h.2.1 hj
    rw [hf, if_neg Finset.not_nonempty_empty]
  refine (DecoratedSkeleton.rows_apply σ P R j (refProduction R) c).trans ?_
  rw [hk, keepRow_univ hP1]
  congr 1
  unfold DecoratedSkeleton.labelFactor
  rw [hdset, Finset.card_singleton, Finset.sum_singleton, univ_occ, Finset.prod_singleton]
  simp only [Nat.cast_one, inv_one, one_mul]
  unfold DecoratedSkeleton.occFactor
  rw [if_neg (not_isAcyclicComponent_start R), if_pos (by
      rw [component_start]; exact Finset.mem_univ _),
    if_pos hj]

/-- The label with count `m` (capped at the largest count) and bit `false`, for a setting of the
two-rule cycle. -/
def countLabel (m : ℕ) : σ.Label := (⟨min m σ.bound, by omega⟩, false)

theorem countLabel_val {m : ℕ} (hm : m ≤ σ.bound) : ((countLabel σ m).1 : ℕ) = m := by
  simp [countLabel, hm]

theorem labelWindow_countLabel {m : ℕ} (hm : m ≤ σ.bound) :
    labelWindow false m 1 (countLabel σ m) = 1 := by
  unfold labelWindow
  rw [if_pos ⟨rfl, (countLabel_val σ hm).ge, by rw [countLabel_val σ hm]; omega⟩]
  simp

/-- **One step down the chain**: the labelled chain from a copy of `R` with count `ℓ`, every node at
depth `d` labelled `ℓ − d`, weighs the row of the reference production (one at a positive count, the
law's at a spent copy) times the labelled chain one step shorter. Here `P` is a proper law of the
two-rule cycle and `ℓ` is at most the setting's largest count. -/
theorem prob_chain_succ {P : start.ProdFun} (hPp : start.IsProperLaw P) (k : ℕ) (R : Fin 2)
    (ℓ : ℕ) (hℓ : ℓ ≤ σ.bound) :
    (annotateWith (Φ := fun _ => σ.Label) (chain (k + 1) R)
        (fun x => countLabel σ (ℓ - x.depth)) (countLabel σ ℓ)).prob (σ.rows P) =
      (if ℓ = 0 then P R (refProduction R) else 1) *
        (annotateWith (Φ := fun _ => σ.Label) (chain k (R + 1))
          (fun x => countLabel σ (ℓ - 1 - x.depth)) (countLabel σ (ℓ - 1))).prob (σ.rows P) := by
  simp only [chain, annotateWith]
  refine (Derivation.prob_node _ _ _).trans ?_
  have hroot : σ.rows P ⟨R, countLabel σ ℓ⟩ ⟨refProduction R, childValues (Φ := fun _ => σ.Label)
      (ch := fun S _ => chain k S) (fun x => countLabel σ (ℓ - x.depth))⟩ =
      if ℓ = 0 then P R (refProduction R) else 1 := by
    split_ifs with h
    · subst h
      rw [rows_ref_of_eq_zero σ hPp R _ (countLabel_val σ (Nat.zero_le _))]
      rw [show labelWindow false 0 1 (childValues (Φ := fun _ => σ.Label)
          (ch := fun S _ => chain k S) (fun x => countLabel σ (0 - x.depth)) (occ R)) = 1 from
        labelWindow_countLabel σ (Nat.zero_le _), mul_one]
    · rw [rows_ref_of_ne_zero σ P R _ (by rw [countLabel_val σ hℓ]; exact h), countLabel_val σ hℓ]
      exact labelWindow_countLabel σ (m := ℓ - 1) (by omega)
  rw [hroot]
  congr 1
  rw [← Equiv.prod_comp (occEquiv (Φ := fun _ => σ.Label) (countLabel σ ℓ) _),
    Fintype.prod_eq_single (occ R) (fun o h => absurd (eq_occ o) h)]
  have hψ : (fun x : Node (chain k (R + 1)) => countLabel σ (ℓ - (x.depth + 1))) =
      fun x => countLabel σ (ℓ - 1 - x.depth) :=
    funext fun x => by rw [Nat.sub_sub, Nat.add_comm]
  exact congrArg (fun ψ : Node (chain k (R + 1)) → σ.Label =>
    (annotateWith (Φ := fun _ => σ.Label) (chain k (R + 1)) ψ (countLabel σ (ℓ - 1))).prob
      (σ.rows P)) hψ

/-- **The two-rule cycle has two exit rules.** -/
theorem exitRuleCount_start : exitRuleCount start Finset.univ = 2 := by
  classical
  unfold exitRuleCount
  rw [Finset.filter_true_of_mem (fun R _ => isCyclicExitRule_start R)]
  rfl

/-- Every node of the terminal derivation of a rule in the two-rule cycle applies that rule's
terminal production. -/
theorem prod_node_stopDeriv (S : Fin 2) :
    ∀ (t : start.Derivation S) (n : Node t), t = stopDeriv S → n.prod = some ⟨S, stopProduction S⟩
  | _, .root _, h => by subst h; rfl
  | _, @Node.child _ _ _ _ p ch T i _, h => by
      unfold stopDeriv at h
      obtain ⟨rfl, -⟩ := Derivation.node.inj h
      exact (Fin.cast (mult_start_one S T) i).elim0

/-- **The derivation `x` of the two-rule cycle has no exit-rule pass.** -/
theorem exitRulePassCount_chain_zero : exitRulePassCount start Finset.univ (chain 0 0) = 0 := by
  unfold exitRulePassCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨n, _, _, e, he, hst⟩ => ?_⟩
  rw [prod_node_stopDeriv 0 _ n rfl, Option.some.injEq] at he
  subst he
  exact refProduction_ne_stopProduction 0 ((isStay_iff 0 _).1 hst).symm

/-- A node of a derivation of the two-rule cycle passes an exit rule: it applies a stay (every rule
is an exit rule of the one cyclic component). -/
abbrev IsPassNode {R : Fin 2} {t : start.Derivation R} (n : Node t) : Prop :=
  n.rule ∈ (Finset.univ : Finset (Fin 2)) ∧ IsCyclicExitRule start n.rule ∧
    ∃ e, n.prod = some e ∧ IsStay start e.1 e.2

/-- The second node of the chain `a B b A x`: the copy of `B`, in the two-rule cycle. -/
def chainTwoB : Node (chain 2 0) :=
  Node.child (ch := fun S _ => chain 1 S) (occ 0).1 (occ 0).2 (Node.root (chain 1 1))

theorem isPassNode_root_chain (k : ℕ) (R : Fin 2) : IsPassNode (Node.root (chain (k + 1) R)) :=
  ⟨Finset.mem_univ _, isCyclicExitRule_start R, ⟨⟨R, refProduction R⟩, rfl, (isStay_iff R _).2 rfl⟩⟩

theorem isPassNode_chainTwoB : IsPassNode chainTwoB :=
  ⟨Finset.mem_univ _, isCyclicExitRule_start 1, ⟨⟨1, refProduction 1⟩, rfl, (isStay_iff 1 _).2 rfl⟩⟩

theorem eq_of_isPassNode_chain_two (n : Node (chain 2 0)) (hn : IsPassNode n) :
    n = Node.root _ ∨ n = chainTwoB := by
  change Node (Derivation.node (refProduction 0) fun S _ => chain 1 S) at n
  cases n with
  | root => exact Or.inl rfl
  | child S i m =>
    right
    have ho := eq_occ ⟨S, i⟩
    obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp ho
    obtain rfl := eq_of_heq hi
    change Node (Derivation.node (refProduction 1) fun S _ => chain 0 S) at m
    cases m with
    | root => rfl
    | child S' i' m' =>
      exfalso
      obtain ⟨-, -, e, he, hst⟩ := hn
      change m'.prod = some e at he
      rw [prod_node_stopDeriv S' _ m' rfl, Option.some.injEq] at he
      subst he
      exact refProduction_ne_stopProduction S' ((isStay_iff S' _).1 hst).symm

/-- **The derivation `a B b A x` of the two-rule cycle has two exit-rule passes.** -/
theorem exitRulePassCount_chain_two : exitRulePassCount start Finset.univ (chain 2 0) = 2 := by
  unfold exitRulePassCount
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨_, isPassNode_root_chain 1 0⟩, ⟨chainTwoB, isPassNode_chainTwoB⟩, ?_, ?_⟩
  · intro h
    have := congrArg Subtype.val h
    unfold chainTwoB at this
    cases this
  · ext ⟨n, hn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.mk.injEq]
    exact eq_of_isPassNode_chain_two n hn


/-- **With two exit rules the width does not bound the collision probability** (a witness). On the
two-rule cycle `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y` (`CoarsestMergeWitness.start`), whose cycle has two
exit rules, at the setting with minimum `0` and width `3` on the cycle (switch off), along strictly
positive proper laws with `P(a B | A) → 0` and `P(b A | B) → 1`, the collision probability of the
number of exit-rule passes under the forced law from `A` tends to `5/9`, above `1/3 = 1/W`. -/
theorem collision_witness (P : ℕ → start.ProdFun) (hPp : ∀ n, start.IsProperLaw (P n))
    (hPpos : ∀ n, start.IsPositiveLaw (P n))
    (hp : Tendsto (fun n => P n 0 (refProduction 0)) atTop (𝓝 0))
    (hq : Tendsto (fun n => P n 1 (refProduction 1)) atTop (𝓝 1)) :
    exitRuleCount start Finset.univ = 2 ∧
    Tendsto (fun n => ∑' k : ℕ,
      (⟨fun _ => 0, fun _ => 3, fun _ => Nat.succ_pos 2, false⟩ :
          DecoratedSkeleton start).forcedLaw (P n) (hPp n) 0
        ((fun τ : start.Derivation 0 => exitRulePassCount start Finset.univ τ) ⁻¹' {k}) ^ 2)
      atTop (𝓝 (5 / 9)) := by
  refine ⟨exitRuleCount_start, ?_⟩
  set σ : DecoratedSkeleton start := ⟨fun _ => 0, fun _ => 3, fun _ => Nat.succ_pos 2, false⟩ with
      hσ
  have hstop : ∀ n R, P n R (stopProduction R) = 1 - P n R (refProduction R) := fun n R => by
    linarith [sum_P_start (hPp n) R]
  have h0n : ∀ n (R : Fin 2), P n R (refProduction R) < 1 := fun n R => by
    linarith [sum_P_start (hPp n) R, hPpos n R (stopProduction R)]
  have hsub : ∀ n, σ.replicate.IsSubcriticalLaw (σ.rows (P n)) := fun n =>
    isSubcriticalLaw_rows_start σ (hPp n) (h0n n)
  have hprob : ∀ n, IsProbabilityMeasure (σ.forcedLaw (P n) (hPp n) 0) := fun n =>
    DecoratedSkeleton.isProbabilityMeasure_forcedLaw (hPp n) 0 (hsub n)
  have C₀ : start.CycComponent :=
    ⟨Finset.univ, by rw [cycComponents_start]; exact Finset.mem_singleton_self _⟩
  have hb : 2 ≤ σ.bound := by
    have := σ.minimum_add_width_le C₀
    change 0 + 3 ≤ σ.bound + 1 at this
    omega
  have hsw : ∀ ℓ ≤ 2, σ.startLaw 0 (countLabel σ ℓ) = 1 / 3 := by
    intro ℓ hℓ
    rw [startLaw_start σ (m := 0) (W := 3) (fun _ => rfl) (fun _ => rfl)]
    unfold labelWindow
    rw [if_pos ⟨rfl, Nat.zero_le _, by rw [countLabel_val σ (hℓ.trans hb)]; omega⟩]
    norm_num
  have hinj : Set.InjOn (countLabel σ) (({0, 1, 2} : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i ≤ 2 := by simp at hi; omega
    have hj' : j ≤ 2 := by simp at hj; omega
    have : ((countLabel σ i).1 : ℕ) = (countLabel σ j).1 := by rw [hij]
    rwa [countLabel_val σ (hi'.trans hb), countLabel_val σ (hj'.trans hb)] at this
  have hval0 : ∀ n, (annotateWith (Φ := fun _ => σ.Label) (chain 0 0)
      (fun x => countLabel σ (0 - x.depth)) (countLabel σ 0)).prob (σ.rows (P n)) =
      P n 0 (stopProduction 0) := fun n =>
    prob_annotateWith_stopDeriv σ (hPp n) _ _ _ (countLabel_val σ (Nat.zero_le _))
  have hval2 : ∀ n, (annotateWith (Φ := fun _ => σ.Label) (chain 2 0)
      (fun x => countLabel σ (2 - x.depth)) (countLabel σ 2)).prob (σ.rows (P n)) =
      P n 0 (stopProduction 0) := by
    intro n
    refine (prob_chain_succ σ (hPp n) 1 0 2 hb).trans ?_
    rw [if_neg two_ne_zero, one_mul]
    refine (prob_chain_succ σ (hPp n) 0 1 1 (by omega)).trans ?_
    rw [if_neg one_ne_zero, one_mul]
    exact prob_annotateWith_stopDeriv σ (hPp n) _ _ _ (countLabel_val σ (Nat.zero_le _))
  have hval1 : ∀ n, (annotateWith (Φ := fun _ => σ.Label) (chain 2 0)
      (fun x => countLabel σ (1 - x.depth)) (countLabel σ 1)).prob (σ.rows (P n)) =
      P n 1 (refProduction 1) * P n 0 (stopProduction 0) := by
    intro n
    refine (prob_chain_succ σ (hPp n) 1 0 1 (by omega)).trans ?_
    rw [if_neg one_ne_zero, one_mul]
    refine (prob_chain_succ σ (hPp n) 0 1 0 (Nat.zero_le _)).trans ?_
    rw [if_pos rfl]
    congr 1
    exact prob_annotateWith_stopDeriv σ (hPp n) _ _ _ (countLabel_val σ (Nat.zero_le _))
  set f : start.Derivation 0 → ℕ := fun τ => exitRulePassCount start Finset.univ τ with hf
  have h₀ : ∀ n, ENNReal.ofReal (1 / 3 * (1 - P n 0 (refProduction 0))) ≤
      σ.forcedLaw (P n) (hPp n) 0 (f ⁻¹' {0}) := by
    intro n
    refine le_trans ?_ (measure_mono (s := {chain 0 0}) (fun τ hτ => by
      rw [Set.mem_singleton_iff] at hτ
      subst hτ
      exact exitRulePassCount_chain_zero))
    refine le_trans ?_ (DecoratedSkeleton.le_forcedLaw_singleton σ (hPp n) (hsub n) (chain 0 0) {0}
      (countLabel σ)
      (hinj.mono (by simp)) (fun i x => countLabel σ (i - x.depth)))
    rw [Finset.sum_singleton, hsw 0 (by omega), hval0, hstop,
      ENNReal.ofReal_mul (by norm_num)]
  have h₂ : ∀ n, ENNReal.ofReal (1 / 3 * (1 - P n 0 (refProduction 0)) +
      1 / 3 * (P n 1 (refProduction 1) * (1 - P n 0 (refProduction 0)))) ≤
      σ.forcedLaw (P n) (hPp n) 0 (f ⁻¹' {2}) := by
    intro n
    refine le_trans ?_ (measure_mono (s := {chain 2 0}) (fun τ hτ => by
      rw [Set.mem_singleton_iff] at hτ
      subst hτ
      exact exitRulePassCount_chain_two))
    refine le_trans ?_ (DecoratedSkeleton.le_forcedLaw_singleton σ (hPp n) (hsub n) (chain 2 0) {2,
        1}
      (countLabel σ) (hinj.mono (by intro x hx; simp at hx ⊢; omega))
      (fun i x => countLabel σ (i - x.depth)))
    rw [Finset.sum_pair (by norm_num), hsw 2 le_rfl, hsw 1 (by omega), hval2, hval1, hstop]
    have hp0 : 0 ≤ 1 - P n 0 (refProduction 0) := by linarith [h0n n 0]
    rw [ENNReal.ofReal_add (by positivity) (by have := (hPp n).1 1 (refProduction 1); positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  have hL₀ : Tendsto (fun n => 1 / 3 * (1 - P n 0 (refProduction 0))) atTop (𝓝 (1 / 3)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    simpa using this.const_mul (1 / 3 : ℝ)
  have hL₂ : Tendsto (fun n => 1 / 3 * (1 - P n 0 (refProduction 0)) +
      1 / 3 * (P n 1 (refProduction 1) * (1 - P n 0 (refProduction 0)))) atTop (𝓝 (2 / 3)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    have := (h1.const_mul (1 / 3 : ℝ)).add ((hq.mul h1).const_mul (1 / 3 : ℝ))
    convert this using 2
    norm_num
  have key := tendsto_tsum_measure_preimage_singleton_sq
    (fun n => σ.forcedLaw (P n) (hPp n) 0) f h₀ h₂ hL₀ hL₂
    (by norm_num)
  convert key using 2
  rw [show ((1 : ℝ) / 3) ^ 2 + (2 / 3) ^ 2 = 5 / 9 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end TwoExitRuleWitness

end Laps

end PricedGrammars

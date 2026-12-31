/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.WalkDecomposition

/-!
# The height of a critical class and of a rule

Let `M` be a matrix on a finite set `V`, whose elements are called rules; a rule refers to another
when the entry of `M` is positive, and reaches it when the entry of some power `M ^ k`, `k ≥ 1`, is;
for a nonnegative `M` this is a nonempty path of positive entries. A critical class is a
communicating class whose block has spectral radius one. One class is above another when they differ
and a rule of the first reaches a rule of the second. A descending chain of critical classes is a
finite sequence of them, each above the next. The height of a critical class is the greatest length
of a descending chain that starts with it, itself included; the critical height of a rule, its
height for short, is the greatest height of a critical class it lies in or reaches, and `0` if there
is none. A set that is not a critical class has height `0`. For a nonnegative `M` this module shows
how the height descends along the references.

## Main definitions

* `PricedGrammars.DepthTail.ClassAbove` — one class is above another.
* `PricedGrammars.DepthTail.IsClassChain` — a descending chain of critical classes.
* `PricedGrammars.DepthTail.classHeight`, `PricedGrammars.DepthTail.ruleHeight` — the heights.

## Main results

All for a nonnegative matrix, of any spectral radius.

* `PricedGrammars.DepthTail.ruleHeight_eq_classHeight` — on a critical class the two heights agree.
* `PricedGrammars.DepthTail.ruleHeight_add_one_le_classHeight_of_exit` — a rule referenced from a
  critical class and outside it has a smaller critical height than the class.
* `PricedGrammars.DepthTail.exists_exit_ruleHeight` — a critical class of height at least two refers
  to a rule outside it whose critical height is one less than its own height.
* `PricedGrammars.DepthTail.exists_path_ruleHeight` — a rule of positive critical height in no
  critical class has a path, through rules of the same critical height in no critical class, to a
  critical class of that height.
* `PricedGrammars.DepthTail.add_one_le_ruleHeight_iff` — a recursion for the critical height of a
  rule, by the critical classes it reaches and the rules outside them that they reach.
* `PricedGrammars.DepthTail.classHeight_eq_one_of_forall_not_reachable`,
  `PricedGrammars.DepthTail.ruleHeight_le_one_of_forall_not_reachable`,
  `PricedGrammars.DepthTail.ruleHeight_eq_one_iff_of_forall_not_reachable`,
  `PricedGrammars.DepthTail.ruleHeight_eq_zero_of_reachable_of_notMem` — where no critical class
  reaches another: every critical class has height one, every rule has critical height at most one,
  the rules of critical height one are those that lie in or reach a critical class, and a rule
  outside a critical class and reached from it has critical height zero.

## Modeling decisions

* A chain of length `ℓ` is a function on `ℕ` read at the indices below `ℓ`; its value at `0` is the
  class it starts with, also when `ℓ = 0`.
* `classHeight` is a supremum in `ℕ` of the lengths of chains, a set that is bounded for a
  nonnegative matrix (`bddAbove_isClassChain`). JUNK VALUE: `0` at a set that is not a critical
  class.
* `ruleHeight` is over all critical classes of the matrix; a matrix does not say which classes of a
  system finish surely.
* `ReachesClass M R C` holds when `R` lies in `C` or a nonempty path joins it to a rule of `C`; when
  `C` is a class, the first case is part of the second.

## Scope

* No system and no derivation appears; the reading of the height on derivations is not given here.

## Tags

nonnegative matrix, strongly connected class, critical class, chain, height
-/

@[expose] public section

open Matrix

noncomputable section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `C` is **above** `C'`: they differ and some rule of `C` reaches some rule of `C'`. -/
def ClassAbove (M : Matrix V V ℝ) (C C' : Set V) : Prop :=
  C ≠ C' ∧ ∃ c ∈ C, ∃ c' ∈ C', Reachable M c c'

/-- `R` **reaches the class** `C`: it lies in `C` or reaches a rule of `C`. -/
def ReachesClass (M : Matrix V V ℝ) (R : V) (C : Set V) : Prop :=
  R ∈ C ∨ ∃ c ∈ C, Reachable M R c

/-- The rules `R` with `ReachesClass M R C` are those of `PricedGrammars.DepthTail.divergent M C`.
-/
theorem reachesClass_iff_mem_divergent {M : Matrix V V ℝ} {R : V} {C : Set V} :
    ReachesClass M R C ↔ R ∈ divergent M C := Iff.rfl

/-- `c 0, …, c (ℓ - 1)` is a **descending chain of critical classes** of length `ℓ` starting at `C`.
-/
def IsClassChain (M : Matrix V V ℝ) (C : Set V) (ℓ : ℕ) (c : ℕ → Set V) : Prop :=
  c 0 = C ∧ (∀ i < ℓ, IsCriticalClass M (c i)) ∧ ∀ i, i + 1 < ℓ → ClassAbove M (c i) (c (i + 1))

/-- The **height of a critical class**: the greatest length of a descending chain of critical
classes that starts with it. JUNK VALUE: `0` at a set that is not a critical class. -/
def classHeight (M : Matrix V V ℝ) (C : Set V) : ℕ :=
  sSup {ℓ | ∃ c, IsClassChain M C ℓ c}

open scoped Classical in
/-- The **critical height of a rule**, its height for short: the greatest height of a critical class
it lies in or reaches, `0` if there is none. -/
def ruleHeight (M : Matrix V V ℝ) (R : V) : ℕ :=
  (Finset.univ.filter fun C => IsCriticalClass M C ∧ ReachesClass M R C).sup (classHeight M)

variable {M : Matrix V V ℝ}

/-! ### The height of a rule, from its definition -/

/-- A rule is at least as high as every critical class it reaches. -/
theorem classHeight_le_ruleHeight {R : V} {C : Set V} (hC : IsCriticalClass M C)
    (hR : ReachesClass M R C) : classHeight M C ≤ ruleHeight M R := by
  classical
  exact Finset.le_sup (f := classHeight M) (Finset.mem_filter.2 ⟨Finset.mem_univ C, hC, hR⟩)

/-- A rule that reaches no critical class has critical height zero. -/
theorem ruleHeight_eq_zero_of_forall_not_reachesClass {R : V}
    (hR : ∀ C, IsCriticalClass M C → ¬ ReachesClass M R C) : ruleHeight M R = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC =>
    absurd (Finset.mem_filter.1 hC).2.2 (hR C (Finset.mem_filter.1 hC).2.1))

/-- A rule of positive critical height reaches a critical class of that height. -/
theorem exists_classHeight_eq_ruleHeight {R : V} (hR : 1 ≤ ruleHeight M R) :
    ∃ C, IsCriticalClass M C ∧ ReachesClass M R C ∧ classHeight M C = ruleHeight M R := by
  classical
  have hne : (Finset.univ.filter fun C => IsCriticalClass M C ∧ ReachesClass M R C).Nonempty := by
    by_contra h
    have h0 : ruleHeight M R = 0 := ruleHeight_eq_zero_of_forall_not_reachesClass fun C hC hRC =>
      h ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ C, hC, hRC⟩⟩
    omega
  obtain ⟨C, hC, h⟩ := Finset.exists_mem_eq_sup _ hne (classHeight M)
  refine ⟨C, (Finset.mem_filter.1 hC).2.1, (Finset.mem_filter.1 hC).2.2, ?_⟩
  rw [← h, ruleHeight]

/-- A set that is not a critical class has height zero. -/
theorem classHeight_eq_zero_of_not_isCriticalClass {C : Set V} (hC : ¬ IsCriticalClass M C) :
    classHeight M C = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le ⟨0, fun _ => C, rfl, fun _ h => by omega,
    fun _ h => by omega⟩ ?_)
  rintro ℓ ⟨c, h0, hc, -⟩
  by_contra hℓ
  exact hC (h0 ▸ hc 0 (by omega))

section Nonneg

variable (hM : ∀ i j, 0 ≤ M i j)
include hM

/-! ### The order on the critical classes -/

/-- If a class is above another, each of its rules reaches each rule of the other. Here the matrix
is nonnegative. -/
theorem ClassAbove.reachable {C C' : Set V} (h : ClassAbove M C C') (hC : IsClass M C)
    (hC' : IsClass M C') {c c' : V} (hc : c ∈ C) (hc' : c' ∈ C') : Reachable M c c' := by
  obtain ⟨-, x, hx, y, hy, hxy⟩ := h
  exact ((hC.connected c hc x hx).trans hM hxy).trans hM (hC'.connected y hy c' hc')

/-- "Above" is transitive on classes; with its irreflexivity (`ClassAbove` asks `C ≠ C'`) it is a
strict partial order. Here the matrix is nonnegative. -/
theorem ClassAbove.trans {C C' C'' : Set V} (h : ClassAbove M C C') (h' : ClassAbove M C' C'')
    (hC : IsClass M C) (hC' : IsClass M C') (hC'' : IsClass M C'') : ClassAbove M C C'' := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨c, hc⟩ := hC.nonempty
    obtain ⟨c', hc'⟩ := hC'.nonempty
    exact h.1 (IsClass.eq_of_mem hC hC' (hC.maximal c' ⟨c, hc, h'.reachable hM hC' hC hc' hc⟩
      ⟨c, hc, h.reachable hM hC hC' hc hc'⟩) hc')
  · obtain ⟨c, hc⟩ := hC.nonempty
    obtain ⟨c', hc'⟩ := hC'.nonempty
    obtain ⟨c'', hc''⟩ := hC''.nonempty
    exact ⟨c, hc, c'', hc'', (h.reachable hM hC hC' hc hc').trans hM
      (h'.reachable hM hC' hC'' hc' hc'')⟩

/-- In a descending chain every class is above every later one. Here the matrix is nonnegative. -/
theorem IsClassChain.classAbove_of_lt {C : Set V} {ℓ : ℕ} {c : ℕ → Set V}
    (h : IsClassChain M C ℓ c) {i : ℕ} :
    ∀ {j : ℕ}, i < j → j < ℓ → ClassAbove M (c i) (c j) := by
  intro j
  induction j with
  | zero => intro hij; omega
  | succ j ih =>
    intro hij hj
    rcases (Nat.lt_succ_iff.1 hij).eq_or_lt with rfl | hlt
    · exact h.2.2 i hj
    · exact (ih hlt (by omega)).trans hM (h.2.2 j hj) (h.2.1 i (by omega)).1
        (h.2.1 j (by omega)).1 (h.2.1 (j + 1) hj).1

/-- The lengths of the descending chains that start with a set are bounded, by the number of sets of
rules. Here the matrix is nonnegative. -/
theorem bddAbove_isClassChain (C : Set V) : BddAbove {ℓ | ∃ c, IsClassChain M C ℓ c} := by
  classical
  refine ⟨Fintype.card (Set V), ?_⟩
  rintro ℓ ⟨c, h⟩
  have hinj : Function.Injective fun i : Fin ℓ => c i := by
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with hlt | heq | hlt
    · exact absurd hij (h.classAbove_of_lt hM hlt j.2).1
    · exact Fin.ext heq
    · exact absurd hij.symm (h.classAbove_of_lt hM hlt i.2).1
  simpa using Fintype.card_le_of_injective _ hinj

/-- The length of a chain is at most the height of its first class. Here the matrix is nonnegative.
-/
theorem IsClassChain.le_classHeight {C : Set V} {ℓ : ℕ} {c : ℕ → Set V}
    (h : IsClassChain M C ℓ c) : ℓ ≤ classHeight M C := by
  exact le_csSup (bddAbove_isClassChain hM C) ⟨c, h⟩

/-- The height of a class is the length of some chain that starts with it. Here the matrix is
nonnegative. -/
theorem exists_isClassChain (C : Set V) : ∃ c, IsClassChain M C (classHeight M C) c := by
  exact Nat.sSup_mem (s := {ℓ | ∃ c, IsClassChain M C ℓ c})
    ⟨0, fun _ => C, rfl, fun _ h => by omega, fun _ h => by omega⟩ (bddAbove_isClassChain hM C)

/-- A critical class has height at least one. Here the matrix is nonnegative. -/
theorem one_le_classHeight {C : Set V} (hC : IsCriticalClass M C) : 1 ≤ classHeight M C :=
  IsClassChain.le_classHeight hM (c := fun _ => C) ⟨rfl, fun _ _ => hC, fun _ h => by omega⟩

/-- The height drops from a critical class to one below it. Here the matrix is nonnegative. -/
theorem classHeight_lt_of_classAbove {C C' : Set V} (hC : IsCriticalClass M C)
    (hC' : IsCriticalClass M C') (h : ClassAbove M C C') : classHeight M C' < classHeight M C := by
  obtain ⟨c, h0, hc, hab⟩ := exists_isClassChain hM C'
  refine Nat.lt_of_succ_le (IsClassChain.le_classHeight hM
    (c := fun i => Nat.casesOn i C c) ⟨rfl, ?_, ?_⟩)
  · rintro (_ | _ | i) hi
    · exact hC
    · change IsCriticalClass M (c 0)
      rwa [h0]
    · exact hc (i + 1) (by omega)
  · rintro (_ | i) hi
    · change ClassAbove M C (c 0)
      rwa [h0]
    · exact hab i (by omega)

/-- A critical class of height at least two is above a critical class whose height is one less. Here
the matrix is nonnegative. -/
theorem exists_classAbove_of_two_le {C : Set V} (h : 2 ≤ classHeight M C) :
    ∃ C', IsCriticalClass M C' ∧ ClassAbove M C C' ∧ classHeight M C' + 1 = classHeight M C := by
  obtain ⟨c, h0, hc, hab⟩ := exists_isClassChain hM C
  have hC : IsCriticalClass M C := h0 ▸ hc 0 (by omega)
  have h1 : IsCriticalClass M (c 1) := hc 1 (by omega)
  have h01 : ClassAbove M C (c 1) := h0 ▸ hab 0 (by omega)
  have hlt := classHeight_lt_of_classAbove hM hC h1 h01
  have hle : classHeight M C - 1 ≤ classHeight M (c 1) :=
    IsClassChain.le_classHeight hM (c := fun i => c (i + 1))
      ⟨rfl, fun i hi => hc (i + 1) (by omega), fun i hi => hab (i + 1) (by omega)⟩
  exact ⟨c 1, h1, h01, by omega⟩

/-! ### The height along the references -/

/-- What reaches a rule reaches every class the rule reaches. Here the matrix is nonnegative. -/
theorem ReachesClass.of_reachable {R S : V} {C : Set V} (hS : ReachesClass M S C)
    (h : Reachable M R S) : ReachesClass M R C := by
  rcases hS with hS | ⟨c, hc, hSc⟩
  · exact Or.inr ⟨S, hS, h⟩
  · exact Or.inr ⟨c, hc, h.trans hM hSc⟩

/-- The rules of a path of positive entries reach the later ones. Here the matrix is nonnegative. -/
theorem _root_.Matrix.reachable_of_forall_apply_pos {b : ℕ → V} {m : ℕ}
    (hb : ∀ i < m, 0 < M (b i) (b (i + 1))) {l : ℕ} :
    ∀ {k : ℕ}, l < k → k ≤ m → Reachable M (b l) (b k) := by
  intro k
  induction k with
  | zero => intro hlk; omega
  | succ k ih =>
    intro hlk hk
    have hstep : Reachable M (b k) (b (k + 1)) := reachable_of_apply_pos (hb k (by omega))
    rcases (Nat.lt_succ_iff.1 hlk).eq_or_lt with rfl | hlt
    · exact hstep
    · exact (ih hlt (by omega)).trans hM hstep

/-- The rules of a path that ends in a class reach that class. Here the matrix is nonnegative. -/
theorem reachesClass_of_forall_apply_pos {b : ℕ → V} {m : ℕ}
    (hb : ∀ i < m, 0 < M (b i) (b (i + 1))) {C : Set V} (hm : b m ∈ C) {l : ℕ} (hl : l ≤ m) :
    ReachesClass M (b l) C := by
  rcases hl.eq_or_lt with rfl | hlt
  · exact Or.inl hm
  · exact Or.inr ⟨b m, hm, reachable_of_forall_apply_pos hM hb hlt le_rfl⟩

/-- The critical height does not increase along a path; in particular not along a reference
(`Matrix.reachable_of_apply_pos`). Here the matrix is nonnegative. -/
theorem ruleHeight_le_of_reachable {R S : V} (h : Reachable M R S) :
    ruleHeight M S ≤ ruleHeight M R := by
  classical
  refine Finset.sup_le fun C hC => ?_
  obtain ⟨-, hC, hSC⟩ := Finset.mem_filter.1 hC
  exact classHeight_le_ruleHeight hC (hSC.of_reachable hM h)

/-- On a critical class the critical height of a rule is the height of the class. Here the matrix is
nonnegative. -/
theorem ruleHeight_eq_classHeight {C : Set V} (hC : IsCriticalClass M C) {R : V} (hR : R ∈ C) :
    ruleHeight M R = classHeight M C := by
  classical
  refine le_antisymm (Finset.sup_le fun C' hC' => ?_) (classHeight_le_ruleHeight hC (Or.inl hR))
  obtain ⟨-, hC', hRC'⟩ := Finset.mem_filter.1 hC'
  by_cases hne : C = C'
  · rw [hne]
  · rcases hRC' with hRC' | ⟨c, hc, hRc⟩
    · exact absurd (IsClass.eq_of_mem hC.1 hC'.1 hR hRC') hne
    · exact (classHeight_lt_of_classAbove hM hC hC' ⟨hne, R, hR, c, hc, hRc⟩).le

/-- A rule outside a critical class and referenced from it has a smaller critical height than the
class. Here the matrix is nonnegative. -/
theorem ruleHeight_add_one_le_classHeight_of_exit {C : Set V} (hC : IsCriticalClass M C) {R S : V}
    (hR : R ∈ C) (hS : S ∉ C) (hRS : 0 < M R S) : ruleHeight M S + 1 ≤ classHeight M C := by
  rcases Nat.eq_zero_or_pos (ruleHeight M S) with h0 | h0
  · rw [h0]
    exact one_le_classHeight hM hC
  · obtain ⟨C', hC', hSC', hht⟩ := exists_classHeight_eq_ruleHeight h0
    have hr : Reachable M R S := reachable_of_apply_pos hRS
    have hne : C ≠ C' := by
      rintro rfl
      rcases hSC' with h | ⟨c, hc, hSc⟩
      · exact hS h
      · exact hS (hC.1.maximal S ⟨c, hc, hSc⟩ ⟨R, hR, hr⟩)
    have hab : ClassAbove M C C' := by
      rcases hSC' with h | ⟨c, hc, hSc⟩
      · exact ⟨hne, R, hR, S, h, hr⟩
      · exact ⟨hne, R, hR, c, hc, hr.trans hM hSc⟩
    have := classHeight_lt_of_classAbove hM hC hC' hab
    omega

/-- A critical class of height at least two refers to a rule outside it whose height is one less
than that of the class. Here the matrix is nonnegative. -/
theorem exists_exit_ruleHeight {C : Set V} (hC : IsCriticalClass M C) (h : 2 ≤ classHeight M C) :
    ∃ R ∈ C, ∃ S, S ∉ C ∧ 0 < M R S ∧ ruleHeight M S + 1 = classHeight M C := by
  classical
  obtain ⟨C', hC', ⟨hne, c, hc, x, hx, m, -, hm⟩, hht⟩ := exists_classAbove_of_two_le hM h
  obtain ⟨b, hb0, hbm, hb⟩ := exists_walk hM m c x hm
  have hxC : b m ∉ C := fun h' => hne (IsClass.eq_of_mem hC.1 hC'.1 h' (hbm ▸ hx))
  have hex : ∃ i, b i ∉ C := ⟨m, hxC⟩
  have him : Nat.find hex ≤ m := Nat.find_min' hex hxC
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, hb0] at this
    exact this hc
  have hiC : b i ∈ C := not_not.1 (Nat.find_min hex (by omega : i < Nat.find hex))
  have hsC : b (i + 1) ∉ C := hi ▸ Nat.find_spec hex
  have hpos : 0 < M (b i) (b (i + 1)) := hb i (by omega)
  have h1 := ruleHeight_add_one_le_classHeight_of_exit hM hC hiC hsC hpos
  have h2 := classHeight_le_ruleHeight hC'
    (reachesClass_of_forall_apply_pos hM hb (hbm ▸ hx) (by omega : i + 1 ≤ m))
  exact ⟨b i, hiC, b (i + 1), hsC, hpos, by omega⟩

/-- **From a rule in no critical class to a critical class of its height.** A rule `R` of positive
critical height in no critical class has a path `R = b 0, …, b i`, `i ≥ 1`, of references through
rules of the critical height of `R`, of which only the last lies in a critical class. Here the
matrix is nonnegative. -/
theorem exists_path_ruleHeight {R : V} (hR : 1 ≤ ruleHeight M R)
    (hRC : ∀ C, IsCriticalClass M C → R ∉ C) :
    ∃ (b : ℕ → V) (i : ℕ), 1 ≤ i ∧ b 0 = R ∧ (∀ l < i, 0 < M (b l) (b (l + 1))) ∧
      (∀ l ≤ i, ruleHeight M (b l) = ruleHeight M R) ∧
      (∀ l < i, ∀ C, IsCriticalClass M C → b l ∉ C) ∧ ∃ C, IsCriticalClass M C ∧ b i ∈ C := by
  classical
  obtain ⟨C, hC, hRC', hht⟩ := exists_classHeight_eq_ruleHeight hR
  obtain ⟨x, hx, m, -, hm⟩ := hRC'.resolve_left (hRC C hC)
  obtain ⟨b, hb0, hbm, hb⟩ := exists_walk hM m R x hm
  have hex : ∃ i, ∃ C, IsCriticalClass M C ∧ b i ∈ C := ⟨m, C, hC, hbm ▸ hx⟩
  have him : Nat.find hex ≤ m := Nat.find_min' hex ⟨C, hC, hbm ▸ hx⟩
  refine ⟨b, Nat.find hex, ?_, hb0, fun l hl => hb l (by omega), fun l hl => ?_,
    fun l hl C' hC' hl' => Nat.find_min hex hl ⟨C', hC', hl'⟩, Nat.find_spec hex⟩
  · refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨C', hC', h'⟩ := Nat.find_spec hex
    rw [h0, hb0] at h'
    exact hRC C' hC' h'
  · refine le_antisymm ?_ (hht ▸ classHeight_le_ruleHeight hC
      (reachesClass_of_forall_apply_pos hM hb (hbm ▸ hx) (hl.trans him)))
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [hb0]
    · exact hb0 ▸ ruleHeight_le_of_reachable hM
        (reachable_of_forall_apply_pos hM hb hl0 (hl.trans him))

/-- A rule of critical height zero is in no critical class. Here the matrix is nonnegative. -/
theorem notMem_of_ruleHeight_eq_zero {R : V} (hR : ruleHeight M R = 0) {C : Set V}
    (hC : IsCriticalClass M C) : R ∉ C := fun h => by
  have h1 := one_le_classHeight hM hC
  rw [← ruleHeight_eq_classHeight hM hC h, hR] at h1
  omega

/-- The rules of critical height at most `k` are closed under references. Here the matrix is
nonnegative. -/
theorem forwardClosed_ruleHeight_le (k : ℕ) : ForwardClosed M {R | ruleHeight M R ≤ k} :=
  fun _ hR _ hRS => (ruleHeight_le_of_reachable hM (reachable_of_apply_pos hRS)).trans hR

/-- **The critical height of a rule by one step down.** A rule `R` has critical height at least
`k + 1` exactly when it reaches a rule `c` of a critical class `C`, and either `k = 0` or `c`
reaches a rule outside `C` of critical height at least `k`. Here the matrix is nonnegative. -/
theorem add_one_le_ruleHeight_iff {k : ℕ} {R : V} :
    k + 1 ≤ ruleHeight M R ↔ ∃ C, IsCriticalClass M C ∧ ∃ c ∈ C, Reachable M R c ∧
      (k = 0 ∨ ∃ S, S ∉ C ∧ Reachable M c S ∧ k ≤ ruleHeight M S) := by
  constructor
  · intro h
    obtain ⟨C, hC, hRC, hCR⟩ := exists_classHeight_eq_ruleHeight (M := M) (R := R) (by omega)
    obtain ⟨c, hc, hRc⟩ : ∃ c ∈ C, Reachable M R c := by
      rcases hRC with hR | h
      · exact ⟨R, hR, hC.1.connected R hR R hR⟩
      · exact h
    refine ⟨C, hC, c, hc, hRc, ?_⟩
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · exact Or.inl h0
    · obtain ⟨C', hC', hab, hh⟩ := exists_classAbove_of_two_le hM (M := M) (C := C) (by omega)
      obtain ⟨S, hS⟩ := hC'.1.nonempty
      refine Or.inr ⟨S, fun hSC => hab.1 (IsClass.eq_of_mem hC.1 hC'.1 hSC hS),
        hab.reachable hM hC.1 hC'.1 hc hS, ?_⟩
      rw [ruleHeight_eq_classHeight hM hC' hS]
      omega
  · rintro ⟨C, hC, c, hc, hRc, h⟩
    have h1 : classHeight M C ≤ ruleHeight M R :=
      classHeight_le_ruleHeight hC (Or.inr ⟨c, hc, hRc⟩)
    have h2 := one_le_classHeight hM hC
    rcases h with rfl | ⟨S, hS, hcS, hk⟩
    · omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · omega
      obtain ⟨C', hC', hSC', hh⟩ :=
        exists_classHeight_eq_ruleHeight (M := M) (R := S) (by omega)
      have hcC' : ReachesClass M c C' := hSC'.of_reachable hM hcS
      have hne : C ≠ C' := by
        rintro rfl
        rcases hSC' with h | ⟨d, hd, hSd⟩
        · exact hS h
        · exact hS (hC.1.maximal S ⟨d, hd, hSd⟩ ⟨c, hc, hcS⟩)
      have hab : ClassAbove M C C' := by
        rcases hcC' with h | ⟨d, hd, hcd⟩
        · exact absurd (IsClass.eq_of_mem hC.1 hC'.1 hc h) hne
        · exact ⟨hne, c, hc, d, hd, hcd⟩
      have := classHeight_lt_of_classAbove hM hC hC' hab
      omega

end Nonneg

/-! ### No critical class reaches another -/

section Heights

variable {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
  (hnc : ∀ C C', IsCriticalClass M C → IsCriticalClass M C' → C ≠ C' →
    ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable M c c')
include hM hnc

/-- When no critical class reaches another, every critical class has height one. Here the matrix is
nonnegative. -/
theorem classHeight_eq_one_of_forall_not_reachable {C : Set V} (hC : IsCriticalClass M C) :
    classHeight M C = 1 := by
  refine le_antisymm (not_lt.1 fun h => ?_) (one_le_classHeight hM hC)
  obtain ⟨C', hC', ⟨hne, c, hc, c', hc', hr⟩, -⟩ := exists_classAbove_of_two_le hM h
  exact hnc C C' hC hC' hne c hc c' hc' hr

/-- When no critical class reaches another, every rule has critical height at most one. Here the
matrix is nonnegative. -/
theorem ruleHeight_le_one_of_forall_not_reachable (R : V) : ruleHeight M R ≤ 1 := by
  rcases Nat.eq_zero_or_pos (ruleHeight M R) with h | h
  · omega
  · obtain ⟨C, hC, -, hh⟩ := exists_classHeight_eq_ruleHeight h
    exact (hh.symm.trans (classHeight_eq_one_of_forall_not_reachable hM hnc hC)).le

/-- When no critical class reaches another, the rules of critical height one are those that lie in
or reach a critical class. Here the matrix is nonnegative. -/
theorem ruleHeight_eq_one_iff_of_forall_not_reachable (R : V) :
    ruleHeight M R = 1 ↔ ∃ C, IsCriticalClass M C ∧ ReachesClass M R C := by
  constructor
  · intro h
    obtain ⟨C, hC, hR, -⟩ := exists_classHeight_eq_ruleHeight h.ge
    exact ⟨C, hC, hR⟩
  · rintro ⟨C, hC, hR⟩
    exact le_antisymm (ruleHeight_le_one_of_forall_not_reachable hM hnc R)
      ((one_le_classHeight hM hC).trans (classHeight_le_ruleHeight hC hR))

/-- When no critical class reaches another, a rule outside a critical class and reached from it has
critical height zero. Here the matrix is nonnegative. -/
theorem ruleHeight_eq_zero_of_reachable_of_notMem {C : Set V} (hC : IsCriticalClass M C) {c T : V}
    (hc : c ∈ C) (hcT : Matrix.Reachable M c T) (hT : T ∉ C) : ruleHeight M T = 0 := by
  refine ruleHeight_eq_zero_of_forall_not_reachesClass fun C' hC' hTC' => ?_
  obtain ⟨c', hc', hr⟩ : ∃ c' ∈ C', Matrix.Reachable M c c' :=
    hTC'.elim (fun h => ⟨T, h, hcT⟩) fun ⟨c', hc', h⟩ => ⟨c', hc', hcT.trans hM h⟩
  by_cases hne : C = C'
  · subst hne
    exact hTC'.elim hT fun ⟨x, hx, h⟩ => hT (hC.1.maximal T ⟨x, hx, h⟩ ⟨c, hc, hcT⟩)
  · exact hnc C C' hC hC' hne c hc c' hc' hr

end Heights

end PricedGrammars.DepthTail

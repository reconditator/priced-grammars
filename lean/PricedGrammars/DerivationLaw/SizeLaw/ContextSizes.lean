/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.DerivationLaw.Census.SizeLawResidueClasses
import Mathlib.NumberTheory.FrobeniusNumber
import PricedGrammars.Classical.Combinatorics.SizeSemigroupFekete
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# Context sizes and the size period of a class

A context from `R` to `S` is a derivation from `R` with one node of rule `S` marked and the subtree
there removed; its size is the number of nodes that remain. A loop at `T` is a context from `T` to
`T` with at least one step. This module defines the sizes of the contexts of a polynomial system
directly, without derivations, and uses them for the size period of a class: the gcd of the
differences of the sizes of one of its rules, the same at every rule in a system that finishes.
There the sizes of the loops at a rule of a critical class are, from some point on, exactly the
multiples of the size period.

## Main definitions

* `MonotonePolySystem.IsContextSize`, `MonotonePolySystem.IsStrictContextSize` — the sizes of the
  contexts from `R` to `S`, and of those with at least one step.
* `MonotonePolySystem.classSizePeriod` — the size period of a class.

## Main results

All for a system that finishes (`leastSolution = 1`).

* `MonotonePolySystem.reachable_iff_exists_isStrictContextSize` — `R` reaches `S` exactly when there
  is a context from `R` to `S` with at least one step.
* `MonotonePolySystem.classSizePeriod_eq_sizePeriod`, `MonotonePolySystem.classSizePeriod_pos` — the
  size period is the same at every rule of the class, and positive.
* `MonotonePolySystem.dvd_classSizePeriod_iff_exists_residues` — a number divides the size period
  exactly when the rules in the class and below it carry residues consistent with every monomial of
  positive coefficient.
* `MonotonePolySystem.exists_forall_dvd_isStrictContextSize` — at a rule of a critical class every
  large multiple of the size period is the size of a loop.
* `MonotonePolySystem.classSizePeriod_dvd_of_isStrictContextSize` — the size period of a class
  divides the size of every loop at its rules.

## Modeling decisions

* `IsContextSize` is the least relation with `0` from `R` to `R` and one step: at a monomial of
  positive coefficient choose a slot `z₀`, a context size at `z₀` and a size at every other slot,
  and add one. The numbers at all slots are one function `m`, whose value at `z₀` is the context
  size.
* The subtrees beside the path may lie in any rule, below the class of `R` included; so the size
  period of a class can depend on the rules below it.
* `sizePeriod` is the gcd of the differences of a set of sizes, `0` at a set with fewer than two
  members. `classSizePeriod C` reads it at one rule of `C`. JUNK VALUE: `0` at the empty set, and
  the value at an unspecified rule of `C` when `C` is not a class.

## Scope

* No bound is given on the point from which every multiple of the size period is the size of a
  loop.
* Which multiples of the size period are sizes of loops is not said at a class that is not critical.

## Tags

polynomial system, size period, context, numerical semigroup, critical class
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace MonotonePolySystem

universe u v

variable {V : Type u} [Fintype V] (F : MonotonePolySystem.{u, v} V)

/-! ### Context sizes -/

/-- `F.IsContextSize R S t`: `t` is the size of a context from `R` to `S`. It is `0` from `R` to
`R`; and if `k` is a monomial of `R` of positive coefficient, `z₀` a slot of `k`, `m z₀` the size of
a context from the rule of `z₀` to `S` and `m z` a size of the rule of `z` at every other slot, then
`1 + Σ_z m z` is the size of a context from `R` to `S`. -/
inductive IsContextSize : V → V → ℕ → Prop
  /-- The empty context. -/
  | refl (R : V) : IsContextSize R R 0
  /-- One step down through the slot `z₀`. -/
  | step {R S : V} (k : F.Monomial R) (hk : 0 < F.coeff R k) (z₀ : F.Slot R k)
      (m : F.Slot R k → ℕ) (hm : ∀ z, z ≠ z₀ → m z ∈ F.sizes z.1)
      (h : IsContextSize z₀.1 S (m z₀)) : IsContextSize R S (1 + ∑ z, m z)

/-- `F.IsStrictContextSize R S t`: `t` is the size of a context from `R` to `S` with at least one
step. -/
def IsStrictContextSize (R S : V) (t : ℕ) : Prop :=
  ∃ k : F.Monomial R, 0 < F.coeff R k ∧ ∃ (z₀ : F.Slot R k) (m : F.Slot R k → ℕ),
    (∀ z, z ≠ z₀ → m z ∈ F.sizes z.1) ∧ F.IsContextSize z₀.1 S (m z₀) ∧ t = 1 + ∑ z, m z

variable {F}

theorem IsStrictContextSize.isContextSize {R S : V} {t : ℕ} (h : F.IsStrictContextSize R S t) :
    F.IsContextSize R S t := by
  obtain ⟨k, hk, z₀, m, hm, h0, rfl⟩ := h
  exact .step k hk z₀ m hm h0

/-- A context is empty or has at least one step. -/
theorem isContextSize_iff {R S : V} {t : ℕ} :
    F.IsContextSize R S t ↔ (R = S ∧ t = 0) ∨ F.IsStrictContextSize R S t := by
  constructor
  · rintro (_ | ⟨k, hk, z₀, m, hm, h⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨k, hk, z₀, m, hm, h, rfl⟩
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .refl R
    · exact h.isContextSize

/-- A context with at least one step has positive size. -/
theorem IsStrictContextSize.pos {R S : V} {t : ℕ} (h : F.IsStrictContextSize R S t) : 0 < t := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  omega

/-- Adding `n` to one value of a finite family adds `n` to its sum. -/
theorem _root_.Fintype.sum_update_add {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (i : ι)
    (n : ℕ) :
    ∑ z, Function.update m i (m i + n) z = ∑ z, m z + n := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)]
  omega

/-- A size of `S` filled into a context from `R` to `S` gives a size of `R`. -/
theorem IsContextSize.add_mem_sizes {R S : V} {t n : ℕ} (h : F.IsContextSize R S t)
    (hn : n ∈ F.sizes S) : t + n ∈ F.sizes R := by
  classical
  induction h with
  | refl R => simpa using hn
  | @step R S k hk z₀ m hm _ ih =>
    refine mem_sizes_iff.2 ⟨k, hk, Function.update m z₀ (m z₀ + n), fun z => ?_, ?_⟩
    · rcases eq_or_ne z z₀ with rfl | hz
      · simpa using ih hn
      · simpa [hz] using hm z hz
    · rw [Fintype.sum_update_add]
      omega

/-- Take one step down through the slot `z₀`, with sizes `m z` at the other slots. If the context
below `z₀` ends at `U` and has size `m z₀ + t'`, the whole is a context from `R` to `U` with at
least one step, of size `1 + Σ_z m z + t'`. -/
theorem IsStrictContextSize.of_add {R U : V} {k : F.Monomial R} (hk : 0 < F.coeff R k)
    {z₀ : F.Slot R k} {m : F.Slot R k → ℕ} (hm : ∀ z, z ≠ z₀ → m z ∈ F.sizes z.1) {t' : ℕ}
    (h : F.IsContextSize z₀.1 U (m z₀ + t')) :
    F.IsStrictContextSize R U (1 + ∑ z, m z + t') := by
  classical
  refine ⟨k, hk, z₀, Function.update m z₀ (m z₀ + t'), fun z hz => ?_, by simpa using h, ?_⟩
  · simpa [hz] using hm z hz
  · rw [Fintype.sum_update_add]
    omega

/-- Contexts compose. -/
theorem IsContextSize.add {R S U : V} {t t' : ℕ} (h : F.IsContextSize R S t)
    (h' : F.IsContextSize S U t') : F.IsContextSize R U (t + t') := by
  classical
  induction h with
  | refl R => simpa using h'
  | @step R S k hk z₀ m hm _ ih =>
    exact (IsStrictContextSize.of_add hk hm (ih h')).isContextSize

/-- A context with at least one step followed by a context has at least one step. -/
theorem IsStrictContextSize.add {R S U : V} {t t' : ℕ} (h : F.IsStrictContextSize R S t)
    (h' : F.IsContextSize S U t') : F.IsStrictContextSize R U (t + t') := by
  obtain ⟨k, hk, z₀, m, hm, h0, rfl⟩ := h
  exact .of_add hk hm (h0.add h')

/-- A context followed by a context with at least one step has at least one step. -/
theorem IsContextSize.add_strict {R S U : V} {t t' : ℕ} (h : F.IsContextSize R S t)
    (h' : F.IsStrictContextSize S U t') : F.IsStrictContextSize R U (t + t') := by
  rcases isContextSize_iff.1 h with ⟨rfl, rfl⟩ | h
  · simpa using h'
  · exact h.add h'.isContextSize

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The rule of a slot of a monomial of positive coefficient is referenced. -/
theorem meanMatrix_pos_of_slot {R : V} {k : F.Monomial R} (hk : 0 < F.coeff R k)
    (z : F.Slot R k) : 0 < F.meanMatrix R z.1 :=
  (F.meanMatrix_pos_iff R z.1).2 ⟨k, hk, z.2.pos⟩

/-- If there is a context from `R` to `S` then `R = S` or `R` reaches `S` in the mean matrix. -/
theorem IsContextSize.eq_or_reachable {R S : V} {t : ℕ} (h : F.IsContextSize R S t) :
    R = S ∨ Reachable F.meanMatrix R S := by
  induction h with
  | refl R => exact Or.inl rfl
  | @step R S k hk z₀ m _ _ ih =>
    have he := reachable_of_apply_pos (meanMatrix_pos_of_slot hk z₀)
    rcases ih with h1 | h1
    · exact Or.inr (h1 ▸ he)
    · exact Or.inr (he.trans F.meanMatrix_nonneg h1)

/-- If there is a context from `R` to `S` with at least one step then `R` reaches `S` in the mean
matrix. -/
theorem IsStrictContextSize.reachable {R S : V} {t : ℕ} (h : F.IsStrictContextSize R S t) :
    Reachable F.meanMatrix R S := by
  obtain ⟨k, hk, z₀, m, -, h0, -⟩ := h
  have he := reachable_of_apply_pos (meanMatrix_pos_of_slot hk z₀)
  rcases h0.eq_or_reachable with h1 | h1
  · exact h1 ▸ he
  · exact he.trans F.meanMatrix_nonneg h1

omit [DecidableEq V] in
/-- In a system that finishes a positive entry `(R, S)` of the mean matrix gives a context from `R`
to `S` with at least one step. -/
theorem exists_isStrictContextSize_of_meanMatrix_pos (hF : F.leastSolution = 1) {R S : V}
    (h : 0 < F.meanMatrix R S) : ∃ t, F.IsStrictContextSize R S t := by
  classical
  obtain ⟨k, hk, he⟩ := (F.meanMatrix_pos_iff R S).1 h
  choose g hg using fun T => sizes_nonempty hF T
  let z₀ : F.Slot R k := ⟨S, ⟨0, he⟩⟩
  refine ⟨_, k, hk, z₀, Function.update (fun z => g z.1) z₀ 0, fun z hz => ?_, ?_, rfl⟩
  · simpa [hz] using hg z.1
  · simpa using IsContextSize.refl (F := F) S

/-- In a system that finishes a path of the mean matrix with at least one step carries a context
with at least one step. -/
theorem exists_isStrictContextSize_of_pow_pos (hF : F.leastSolution = 1) {R : V} (m : ℕ) {S : V}
    (h : 0 < (F.meanMatrix ^ (m + 1)) R S) : ∃ t, F.IsStrictContextSize R S t := by
  induction m generalizing S with
  | zero => exact exists_isStrictContextSize_of_meanMatrix_pos hF (by simpa using h)
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨T, -, hT⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : V => (0 : ℝ))
      (by simpa using h)
    have h1 := Matrix.pow_apply_nonneg F.meanMatrix_nonneg (m + 1) R T
    obtain ⟨t, ht⟩ := ih (pos_of_mul_pos_left hT (F.meanMatrix_nonneg T S))
    obtain ⟨t', ht'⟩ := exists_isStrictContextSize_of_meanMatrix_pos hF (pos_of_mul_pos_right hT h1)
    exact ⟨t + t', ht.add ht'.isContextSize⟩

/-- In a system that finishes `R` reaches `S` exactly when there is a context from `R` to `S` with
at least one step. -/
theorem reachable_iff_exists_isStrictContextSize (hF : F.leastSolution = 1) {R S : V} :
    Reachable F.meanMatrix R S ↔ ∃ t, F.IsStrictContextSize R S t := by
  refine ⟨fun ⟨m, hm, h⟩ => ?_, fun ⟨t, h⟩ => h.reachable⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact exists_isStrictContextSize_of_pow_pos hF m h

/-! ### The size period of a class -/

omit [DecidableEq V] in
variable (F) in
open scoped Classical in
/-- The **size period** of a class `C`: the gcd of the differences of the sizes of one of its rules.
In a system that finishes the rule does not matter
(`MonotonePolySystem.classSizePeriod_eq_sizePeriod`). JUNK VALUE: `0` at the empty set, and the
value at an unspecified rule where `C` is not a class. -/
def classSizePeriod (C : Set V) : ℕ :=
  if h : C.Nonempty then sizePeriod (F.sizes h.some) else 0

section Finishing

variable (hF : F.leastSolution = 1)
include hF

/-- In a system that finishes the size period at `R` divides the size period at every rule `R`
reaches. -/
theorem sizePeriod_sizes_dvd_of_reachable {R T : V} (h : Reachable F.meanMatrix R T) :
    sizePeriod (F.sizes R) ∣ sizePeriod (F.sizes T) := by
  obtain ⟨t, ht⟩ := (reachable_iff_exists_isStrictContextSize hF).1 h
  exact sizePeriod_dvd_of_shift (k := t) fun n hn => by
    simpa [add_comm] using ht.isContextSize.add_mem_sizes hn

/-- **The size period belongs to the class**: in a system that finishes it is read at any rule of
the class. -/
theorem classSizePeriod_eq_sizePeriod {C : Set V} (hC : IsClass F.meanMatrix C) {R : V}
    (hR : R ∈ C) :
    F.classSizePeriod C = sizePeriod (F.sizes R) := by
  rw [classSizePeriod, dif_pos hC.nonempty]
  exact Nat.dvd_antisymm
    (sizePeriod_sizes_dvd_of_reachable hF (hC.connected _ hC.nonempty.some_mem _ hR))
    (sizePeriod_sizes_dvd_of_reachable hF (hC.connected _ hR _ hC.nonempty.some_mem))

/-- In a system that finishes the size period of a class is positive. -/
theorem classSizePeriod_pos {C : Set V} (hC : IsClass F.meanMatrix C) :
    0 < F.classSizePeriod C := by
  obtain ⟨R, hR⟩ := hC.nonempty
  obtain ⟨t, ht⟩ := (reachable_iff_exists_isStrictContextSize hF).1 (hC.connected R hR R hR)
  obtain ⟨n, hn⟩ := sizes_nonempty hF R
  rw [classSizePeriod_eq_sizePeriod hF hC hR]
  have := ht.pos
  exact sizePeriod_pos hn (ht.isContextSize.add_mem_sizes hn) (by omega)

/-- In a system that finishes any two sizes of a rule in a class, or reached from it, are congruent
modulo the size period of the class. -/
theorem modEq_classSizePeriod_of_mem_sizes {C : Set V} (hC : IsClass F.meanMatrix C) {T : V}
    (hT : T ∈ amplified F.meanMatrix C) {n n' : ℕ} (hn : n ∈ F.sizes T) (hn' : n' ∈ F.sizes T) :
    n ≡ n' [MOD F.classSizePeriod C] := by
  have hd : F.classSizePeriod C ∣ sizePeriod (F.sizes T) := by
    rcases hT with hT | ⟨c, hc, hcT⟩
    · rw [classSizePeriod_eq_sizePeriod hF hC hT]
    · rw [classSizePeriod_eq_sizePeriod hF hC hc]
      exact sizePeriod_sizes_dvd_of_reachable hF hcT
  exact Nat.modEq_iff_dvd.2 ((dvd_sizePeriod_iff _ _).1 (by exact_mod_cast hd) _ hn' _ hn)

omit [DecidableEq V] hF in
/-- A sum over the slots of a monomial of a function of the rule counts each rule with its
exponent. -/
theorem sum_slot_eq_sum_exponent_mul {R : V} (k : F.Monomial R) (r : V → ℤ) :
    ∑ z : F.Slot R k, r z.1 = ∑ S, (F.exponent R k S : ℤ) * r S := by
  simp [Fintype.sum_sigma]

omit hF in
/-- Let `C` be a set of rules and `r` an integer at every rule with
`r R ≡ 1 + Σ_S e_k(S) r S (mod e)` at every monomial `k` of positive coefficient of every rule `R`
in `C` or reached from it. Then every size of such a rule `R` is `≡ r R (mod e)`. -/
theorem modEq_of_forall_residues {C : Set V} {e : ℕ} {r : V → ℤ}
    (hr : ∀ R ∈ amplified F.meanMatrix C, ∀ k, 0 < F.coeff R k →
      r R ≡ 1 + ∑ S, (F.exponent R k S : ℤ) * r S [ZMOD e]) {R : V}
    (hR : R ∈ amplified F.meanMatrix C) {n : ℕ} (hn : n ∈ F.sizes R) : (n : ℤ) ≡ r R [ZMOD e] := by
  induction n using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    obtain ⟨k, hk, m, hm, rfl⟩ := mem_sizes_iff.1 hn
    refine Int.ModEq.trans ?_ (hr R hR k hk).symm
    rw [← sum_slot_eq_sum_exponent_mul]
    push_cast
    refine Int.ModEq.add_left 1 (Int.modEq_iff_dvd.2 ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun z _ => Int.modEq_iff_dvd.1 ?_
    refine ih (m z) ?_ (forwardClosed_amplified F.meanMatrix_nonneg C R hR _
      (meanMatrix_pos_of_slot hk z)) (hm z)
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ z)
    omega

/-- **The size period by residues.** In a system that finishes a number `e` divides the size period
of the class `C` exactly when the rules in `C` and reached from it carry integers `r` with
`r R ≡ 1 + Σ_S e_k(S) r S (mod e)` at every monomial `k` of `R` of positive coefficient, `e_k(S)`
the exponent of `S` in `k`. -/
theorem dvd_classSizePeriod_iff_exists_residues {C : Set V} (hC : IsClass F.meanMatrix C) {e : ℕ} :
    e ∣ F.classSizePeriod C ↔ ∃ r : V → ℤ, ∀ R ∈ amplified F.meanMatrix C, ∀ k, 0 < F.coeff R k →
      r R ≡ 1 + ∑ S, (F.exponent R k S : ℤ) * r S [ZMOD e] := by
  constructor
  · intro he
    choose g hg using fun T => sizes_nonempty hF T
    refine ⟨fun T => g T, fun R hR k hk => ?_⟩
    have h1 : 1 + ∑ z : F.Slot R k, g z.1 ∈ F.sizes R :=
      mem_sizes_iff.2 ⟨k, hk, fun z => g z.1, fun z => hg z.1, rfl⟩
    have h2 := (modEq_classSizePeriod_of_mem_sizes hF hC hR (hg R) h1).of_dvd he
    rw [← sum_slot_eq_sum_exponent_mul k fun T => (g T : ℤ)]
    simpa using Int.natCast_modEq_iff.2 h2
  · rintro ⟨r, hr⟩
    obtain ⟨R, hR⟩ := hC.nonempty
    have h1 := subset_amplified F.meanMatrix C hR
    rw [classSizePeriod_eq_sizePeriod hF hC hR, ← Int.natCast_dvd_natCast, dvd_sizePeriod_iff]
    intro n hn n' hn'
    exact ((modEq_of_forall_residues hr h1 hn').trans
      (modEq_of_forall_residues hr h1 hn).symm).dvd

/-- In a system that finishes the size period of a class divides the size of every loop at a rule of
the class. -/
theorem classSizePeriod_dvd_of_isStrictContextSize {C : Set V} (hC : IsClass F.meanMatrix C) {T : V}
    (hT : T ∈ C) {t : ℕ} (ht : F.IsStrictContextSize T T t) : F.classSizePeriod C ∣ t := by
  obtain ⟨n, hn⟩ := sizes_nonempty hF T
  have h := (dvd_sizePeriod_iff (F.sizes T) (F.classSizePeriod C)).1
    (by rw [classSizePeriod_eq_sizePeriod hF hC hT]) _ (ht.isContextSize.add_mem_sizes hn) _ hn
  push_cast at h
  rw [add_sub_cancel_right] at h
  exact_mod_cast h

/-- In a system that finishes a critical class branches inside itself, so a loop at a rule `T` of
the class can carry any size of `T` beside its path: for some `l` every `l + n`, `n` a size of `T`,
is the size of a loop at `T`. -/
theorem exists_forall_add_isStrictContextSize {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {T : V} (hT : T ∈ C) : ∃ l, ∀ n ∈ F.sizes T, F.IsStrictContextSize T T (l + n) := by
  classical
  obtain ⟨R₀, hR₀, k, hk, z₁, z₂, hne, hz₁, hz₂⟩ :=
    exists_slot_ne_slot_of_leastSolution_eq_one hF hC
  have hctx : ∀ {R S}, R ∈ C → S ∈ C → ∃ t, F.IsStrictContextSize R S t := fun hR hS =>
    (reachable_iff_exists_isStrictContextSize hF).1 (hC.1.connected _ hR _ hS)
  obtain ⟨s₀, h₀⟩ := hctx hT hR₀
  obtain ⟨s₁, h₁⟩ := hctx hz₁ hT
  obtain ⟨s₂, h₂⟩ := hctx hz₂ hT
  choose g hg using fun S => sizes_nonempty hF S
  set m := Function.update (Function.update (fun z : F.Slot R₀ k => g z.1) z₂ s₂) z₁ s₁ with hm
  have hm₁ : m z₁ = s₁ := by simp [hm]
  have hm₂ : m z₂ = s₂ := by simp [hm, hne.symm]
  refine ⟨s₀ + (1 + ∑ z, m z), fun n hn => ?_⟩
  have h : F.IsStrictContextSize R₀ T (1 + (∑ z, m z + n)) := by
    refine ⟨k, hk, z₁, Function.update m z₂ (m z₂ + n), fun z hz => ?_, ?_, ?_⟩
    · rcases eq_or_ne z z₂ with rfl | hz'
      · simpa [hm₂] using h₂.isContextSize.add_mem_sizes hn
      · simpa [hz', hm, hz] using hg z.1
    · simpa [hne, hm₁] using h₁.isContextSize
    · rw [Fintype.sum_update_add]
  simpa only [add_assoc] using h₀.add h.isContextSize

/-- **Loops generate the size period.** In a system that finishes let `T` be a rule of a critical
class. From some `N ≥ 1` on every multiple of the size period of the class is the size of a loop at
`T`. -/
theorem exists_forall_dvd_isStrictContextSize {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {T : V} (hT : T ∈ C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n → F.classSizePeriod C ∣ n → F.IsStrictContextSize T T n := by
  set L : Set ℕ := {t | F.IsStrictContextSize T T t} with hL
  have hadd : Fekete.AddClosed L := fun s hs t ht => IsStrictContextSize.add hs ht.isContextSize
  obtain ⟨l, hl⟩ := exists_forall_add_isStrictContextSize hF hC hT
  have hd : Nat.setGcd L ∣ F.classSizePeriod C := by
    rw [classSizePeriod_eq_sizePeriod hF hC.1 hT, ← Int.natCast_dvd_natCast, dvd_sizePeriod_iff]
    intro n hn n' hn'
    have h1 := Int.natCast_dvd_natCast.2 (Nat.setGcd_dvd_of_mem (s := L) (hl n hn))
    have h2 := Int.natCast_dvd_natCast.2 (Nat.setGcd_dvd_of_mem (s := L) (hl n' hn'))
    simpa using dvd_sub h1 h2
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge L
  refine ⟨N + 1, by omega, fun n hn hdn => ?_⟩
  exact hadd.mem_of_mem_closure (hN n (by omega) (hd.trans hdn)) (by omega)

end Finishing

end MonotonePolySystem

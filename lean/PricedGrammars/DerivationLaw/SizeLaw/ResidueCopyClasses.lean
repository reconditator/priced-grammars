/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.ResidueCopy
public import PricedGrammars.DerivationLaw.SizeLaw.ContextSizes
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries

/-!
# The classes of the residue copy

Let `𝔉` be a polynomial system that finishes, `D ≥ 1` and `K` the residue copy of `𝔉` at the modulus
`D`. The residue `j` occurs at `R` when the mass of the sizes of `R` that are `≡ j (mod D)` is
positive, and the lift of a set `C` of rules is the set of pairs `(T, i)` with `T ∈ C` and `i`
occurring at `T`. Where `j` occurs at `R` and `i` at `S`, the pair `(R, j)` reaches `(S, i)` in `K`
exactly when a context from `R` to `S` with at least one step has a size `t` with
`j ≡ t + i (mod D)`. If the size period `d` of a critical class `C` divides `D`, exactly `D / d`
residues occur at a rule of `C`, and the lift of `C` is one class of `K`: a critical class does not
split.

## Main definitions

* `MonotonePolySystem.IsSizePeriodMultiple` — `D` is a common multiple of the size periods of the
  critical classes.
* `MonotonePolySystem.residueLift` — the lift of a set of rules.

## Main results

All for a system that finishes (`leastSolution = 1`) and `D ≥ 1`.

* `MonotonePolySystem.reachable_residueCopy_iff` — the paths of the residue copy.
* `MonotonePolySystem.residueMass_pos_iff_castHom_eq`,
  `MonotonePolySystem.card_residueMass_pos` — the residues that occur at a rule of a critical class
  whose size period divides `D`.
* `MonotonePolySystem.isClass_residueLift` — a critical class whose size period divides `D` does not
  split.

## Modeling decisions

* A statement about one critical class asks only that the size period of that class divides `D`;
  `IsSizePeriodMultiple` asks it of all of them. The number `0` satisfies it too; `D ≥ 1` is asked
  apart, as the instance `NeZero D`.
* A residue `i : ZMod D` is read modulo a divisor `d` of `D` by `ZMod.castHom`.

## Scope

* Whether the lift of a class that is not critical is one class is not said here.

## Tags

polynomial system, size period, residue class, strongly connected class, critical class
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

/-! ### Residues modulo a number and modulo a divisor -/

namespace ZMod

/-- If the residues `α z` are those of the numbers `m z`, but for an extra `i` at one place `z₀`,
their sum is the residue of `Σ_z m z` plus `i`. -/
theorem sum_eq_natCast_sum_add {ι : Type*} [Fintype ι] {D : ℕ} {α : ι → ZMod D} {m : ι → ℕ}
    {z₀ : ι} {i : ZMod D} (h : ∀ z, z ≠ z₀ → α z = m z) (h₀ : α z₀ = m z₀ + i) :
    ∑ z, α z = (∑ z, m z : ℕ) + i := by
  classical
  have h1 : α = fun z => (m z : ZMod D) + if z = z₀ then i else 0 := by
    funext z
    rcases eq_or_ne z z₀ with rfl | hz
    · simpa using h₀
    · simpa [hz] using h z hz
  rw [h1, Finset.sum_add_distrib]
  simp

/-- Every residue modulo `D ≥ 1` is that of arbitrarily large numbers. -/
theorem exists_le_natCast_eq {D : ℕ} [NeZero D] (i : ZMod D) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ (n : ZMod D) = i :=
  ⟨i.val + D * N, (Nat.le_mul_of_pos_left N (NeZero.pos D)).trans (Nat.le_add_left _ _), by simp⟩

/-- Let `d ∣ D`. Exactly `D / d` residues modulo `D` lie over a residue modulo `d`. -/
theorem card_castHom_eq {D d : ℕ} [NeZero D] (hd : d ∣ D) (a : ZMod d) :
    Finset.card {i : ZMod D | ZMod.castHom hd (ZMod d) i = a} = D / d := by
  classical
  have : NeZero d := ⟨fun h => NeZero.ne D (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have hs := ZMod.castHom_surjective hd
  have h1 : ∀ b : ZMod d, Finset.card {i : ZMod D | ZMod.castHom hd (ZMod d) i = b} =
      Finset.card {i : ZMod D | ZMod.castHom hd (ZMod d) i = a} := fun b =>
    AddMonoidHom.card_fiber_eq_of_mem_range (ZMod.castHom hd (ZMod d)).toAddMonoidHom
      (hs b) (hs a)
  have h2 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod D)))
    (t := (Finset.univ : Finset (ZMod d))) (f := ZMod.castHom hd (ZMod d))
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    ZMod.card, ZMod.card, smul_eq_mul] at h2
  exact (Nat.div_eq_of_eq_mul_right (NeZero.pos d) h2).symm

end ZMod

namespace MonotonePolySystem

universe u v

variable {V : Type u} [Fintype V] (F : MonotonePolySystem.{u, v} V)

/-- `D` is a **common multiple of the size periods**: the size period of every critical class of the
mean matrix divides `D`. -/
def IsSizePeriodMultiple [DecidableEq V] (D : ℕ) : Prop :=
  ∀ C, IsCriticalClass F.meanMatrix C → F.classSizePeriod C ∣ D

/-- The **lift of a set `C` of rules** to the residue copy: the pairs `(T, i)` with `T ∈ C` and the
residue `i` occurring at `T`, that is, of positive mass. -/
def residueLift (D : ℕ) (C : Set V) : Set (V × ZMod D) :=
  {x | x.1 ∈ C ∧ 0 < F.residueMass D x.1 x.2}

variable {F}

theorem mem_residueLift {D : ℕ} {C : Set V} {x : V × ZMod D} :
    x ∈ F.residueLift D C ↔ x.1 ∈ C ∧ 0 < F.residueMass D x.1 x.2 := Iff.rfl

variable (hF : F.leastSolution = 1)
include hF

/-- In a system that finishes the masses of a rule over the residues sum to one. -/
theorem sum_residueMass_eq_one (D : ℕ) [NeZero D] (R : V) : ∑ j, F.residueMass D R j = 1 := by
  rw [sum_residueMass (isProbabilistic_of_leastSolution_eq_one F hF),
    extinctionProb_eq_one_of_leastSolution_eq_one hF]

/-- In a system that finishes at every rule some residue occurs. -/
theorem exists_residueMass_pos (D : ℕ) (R : V) : ∃ j, 0 < F.residueMass D R j := by
  obtain ⟨n, hn⟩ := sizes_nonempty hF R
  exact ⟨n, (residueMass_pos_iff (isProbabilistic_of_leastSolution_eq_one F hF)).2 ⟨n, hn, rfl⟩⟩

/-- In a system that finishes the rules under the pairs of the lift of `C` are the rules of `C`. -/
theorem image_fst_residueLift (D : ℕ) (C : Set V) : Prod.fst '' F.residueLift D C = C := by
  ext R
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · intro hR
    obtain ⟨j, hj⟩ := exists_residueMass_pos hF D R
    exact ⟨(R, j), ⟨hR, hj⟩, rfl⟩

variable [DecidableEq V]

/-- A system that finishes has a common multiple `D ≥ 1` of its size periods. -/
theorem exists_isSizePeriodMultiple : ∃ D : ℕ, 0 < D ∧ F.IsSizePeriodMultiple D := by
  classical
  refine ⟨∏ C : Set V with IsCriticalClass F.meanMatrix C, F.classSizePeriod C,
    Finset.prod_pos fun C hC => classSizePeriod_pos hF (Finset.mem_filter.1 hC).2.1, fun C hC =>
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ C, hC⟩)⟩

/-! ### Paths -/

omit [DecidableEq V] in
/-- An edge of the residue copy, at the modulus `D ≥ 1`, of a system that finishes, from `(R, j)` to
`(S', i')`, followed by a context of the system from `S'` to `S` of size `t'` with
`i' ≡ t' + i (mod D)`, gives a context from `R` to `S` with at least one step, of a size `t` with
`j ≡ t + i (mod D)`. -/
theorem exists_isStrictContextSize_of_meanMatrix_residueCopy_pos (D : ℕ) [NeZero D] {R S' S : V}
    {j i' i : ZMod D} (he : 0 < (F.residueCopy D).meanMatrix (R, j) (S', i')) {t' : ℕ}
    (ht' : F.IsContextSize S' S t') (hi' : i' = t' + i) :
    ∃ t : ℕ, F.IsStrictContextSize R S t ∧ j = t + i := by
  classical
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  obtain ⟨k, α, hk, hα, rfl, z₀, rfl, rfl⟩ := (meanMatrix_residueCopy_pos_iff D hP).1 he
  choose n hn hnα using fun z => (residueMass_pos_iff hP).1 (hα z)
  refine ⟨_, ⟨k, hk, z₀, Function.update n z₀ t', fun z hz => ?_, ?_, rfl⟩, ?_⟩
  · simpa [hz] using hn z
  · simpa using ht'
  · rw [ZMod.sum_eq_natCast_sum_add (m := Function.update n z₀ t') (z₀ := z₀) (i := i)
      (fun z hz => by simp [hz, hnα]) (by simpa using hi')]
    push_cast
    ring

/-- One step down of a context of a system that finishes is a path of the residue copy. Here the
step takes a monomial of `R` of positive coefficient through its slot `z₀`, `m z₀` is the size of a
context from the rule of `z₀` to `S`, `m z` is a size of the rule of `z` at every other slot `z`,
and the residue `i` occurs at `S`. -/
theorem reachable_residueCopy_of_step (D : ℕ) [NeZero D] {R S : V} {i : ZMod D}
    (hi : 0 < F.residueMass D S i) {k : F.Monomial R} (hk : 0 < F.coeff R k) {z₀ : F.Slot R k}
    {m : F.Slot R k → ℕ} (hm : ∀ z, z ≠ z₀ → m z ∈ F.sizes z.1)
    (h : F.IsContextSize z₀.1 S (m z₀)) :
    Reachable (F.residueCopy D).meanMatrix (R, (1 + ∑ z, m z : ℕ) + i) (z₀.1, m z₀ + i) := by
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  refine reachable_of_apply_pos ((meanMatrix_residueCopy_pos_iff D hP).2
    ⟨k, fun z => m z + if z = z₀ then i else 0, hk, fun z => ?_, ?_, z₀, rfl, by simp⟩)
  · rw [residueMass_pos_iff hP]
    rcases eq_or_ne z z₀ with rfl | hz
    · obtain ⟨n, hn, rfl⟩ := (residueMass_pos_iff hP).1 hi
      exact ⟨m z + n, h.add_mem_sizes hn, by simp⟩
    · exact ⟨m z, hm z hz, by simp [hz]⟩
  · rw [ZMod.sum_eq_natCast_sum_add (m := m) (z₀ := z₀) (i := i) (fun z hz => by simp [hz])
      (by simp)]
    push_cast
    ring

/-- In a system that finishes let `i` occur at `S` and `t` be the size of a context from `R` to `S`.
Then `(R, t + i)` is `(S, i)` or reaches it in the residue copy at the modulus `D ≥ 1`. -/
theorem eq_or_reachable_residueCopy_of_isContextSize (D : ℕ) [NeZero D] {R S : V} {i : ZMod D}
    (hi : 0 < F.residueMass D S i) {t : ℕ} (h : F.IsContextSize R S t) :
    ((R, t + i) : V × ZMod D) = (S, i) ∨
      Reachable (F.residueCopy D).meanMatrix (R, t + i) (S, i) := by
  induction h with
  | refl R => exact Or.inl (by simp)
  | @step R S k hk z₀ m hm h ih =>
    have he := reachable_residueCopy_of_step hF D hi hk hm h
    rcases ih hi with h1 | h1
    · exact Or.inr (h1 ▸ he)
    · exact Or.inr (he.trans (F.residueCopy D).meanMatrix_nonneg h1)

/-- A nonempty path of the residue copy, at the modulus `D ≥ 1`, of a system that finishes, from
`(R, j)` to `(S, i)`, carries a context from `R` to `S` with at least one step, of a size `t` with
`j ≡ t + i (mod D)`. -/
theorem exists_isStrictContextSize_of_pow_residueCopy_pos (D : ℕ) [NeZero D] {S : V} {i : ZMod D}
    (m : ℕ) {R : V} {j : ZMod D}
    (h : 0 < ((F.residueCopy D).meanMatrix ^ (m + 1)) (R, j) (S, i)) :
    ∃ t : ℕ, F.IsStrictContextSize R S t ∧ j = t + i := by
  induction m generalizing R j with
  | zero =>
    exact exists_isStrictContextSize_of_meanMatrix_residueCopy_pos hF D (by simpa using h)
      (.refl S) (by simp)
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨⟨S', i'⟩, -, hT⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ : V × ZMod D => (0 : ℝ)) (by simpa using h)
    have hN := (F.residueCopy D).meanMatrix_nonneg
    obtain ⟨t', ht', hi'⟩ := ih (pos_of_mul_pos_right hT (hN _ _))
    exact exists_isStrictContextSize_of_meanMatrix_residueCopy_pos hF D
      (pos_of_mul_pos_left hT (Matrix.pow_apply_nonneg hN (m + 1) _ _)) ht'.isContextSize hi'

/-- **The paths of the residue copy.** In a system that finishes let `j` occur at `R` and `i` at
`S`. Then `(R, j)` reaches `(S, i)` in the residue copy at the modulus `D ≥ 1` exactly when a
context from `R` to `S` with at least one step has a size `t` with `j ≡ t + i (mod D)`. -/
theorem reachable_residueCopy_iff (D : ℕ) [NeZero D] {R S : V} {j i : ZMod D}
    (hj : 0 < F.residueMass D R j) (hi : 0 < F.residueMass D S i) :
    Reachable (F.residueCopy D).meanMatrix (R, j) (S, i) ↔
      ∃ t : ℕ, F.IsStrictContextSize R S t ∧ j = t + i := by
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact exists_isStrictContextSize_of_pow_residueCopy_pos hF D m h
  · rintro ⟨_, ⟨k, hk, z₀, m, hm, h, rfl⟩, rfl⟩
    have he := reachable_residueCopy_of_step hF D hi hk hm h
    rcases eq_or_reachable_residueCopy_of_isContextSize hF D hi h with h1 | h1
    · exact h1 ▸ he
    · exact he.trans (F.residueCopy D).meanMatrix_nonneg h1

/-- A path of the residue copy of a system that finishes lies over a path of the system. -/
theorem reachable_of_reachable_residueCopy (D : ℕ) [NeZero D] {x y : V × ZMod D}
    (h : Reachable (F.residueCopy D).meanMatrix x y) : Reachable F.meanMatrix x.1 y.1 := by
  obtain ⟨hx, hy⟩ := residueMass_pos_of_reachable D h
  obtain ⟨t, ht, -⟩ := (reachable_residueCopy_iff hF D hx hy).1 h
  exact ht.reachable

/-! ### The residues at the rules of a critical class -/

section Class

variable {D : ℕ} [NeZero D] {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
  (hd : F.classSizePeriod C ∣ D) {T : V} (hT : T ∈ C)
include hC hd hT

omit [NeZero D] in
/-- In a system that finishes let `T` be a rule of a critical class whose size period `d` divides
the modulus `D`, and `n₀` a size of `T`. If `i ≡ n₀ (mod d)`, every large `n ≡ i (mod D)` is a size
of `T`. -/
theorem exists_forall_mem_sizes_of_castHom_eq {n₀ : ℕ} (hn₀ : n₀ ∈ F.sizes T) {i : ZMod D}
    (hi : ZMod.castHom hd (ZMod (F.classSizePeriod C)) i = n₀) :
    ∃ N : ℕ, ∀ n, N ≤ n → (n : ZMod D) = i → n ∈ F.sizes T := by
  obtain ⟨N, -, hN⟩ := exists_forall_dvd_isStrictContextSize hF hC hT
  refine ⟨N + n₀, fun n hn hni => ?_⟩
  subst hni
  rw [map_natCast, eq_comm, ZMod.natCast_eq_natCast_iff] at hi
  have h := (hN (n - n₀) (by omega)
    ((Nat.modEq_iff_dvd' (by omega)).1 hi)).isContextSize.add_mem_sizes hn₀
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- In a system that finishes let `T` be a rule of a critical class whose size period `d` divides
the modulus `D ≥ 1`. The residue `i` occurs at `T` exactly when `i ≡ n₀ (mod d)`, `n₀` any size of
`T`. -/
theorem residueMass_pos_iff_castHom_eq {n₀ : ℕ} (hn₀ : n₀ ∈ F.sizes T) (i : ZMod D) :
    0 < F.residueMass D T i ↔ ZMod.castHom hd (ZMod (F.classSizePeriod C)) i = n₀ := by
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := (residueMass_pos_iff hP).1 h
    rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    exact modEq_classSizePeriod_of_mem_sizes hF hC.1 (subset_amplified F.meanMatrix C hT) hn hn₀
  · intro h
    obtain ⟨N, hN⟩ := exists_forall_mem_sizes_of_castHom_eq hF hC hd hT hn₀ h
    obtain ⟨n, hn, hni⟩ := ZMod.exists_le_natCast_eq i N
    exact (residueMass_pos_iff hP).2 ⟨n, hN n hn hni, hni⟩

/-- In a system that finishes exactly `D / d` residues occur at a rule of a critical class whose
size period `d` divides the modulus `D ≥ 1`. -/
theorem card_residueMass_pos :
    Finset.card {i : ZMod D | 0 < F.residueMass D T i} = D / F.classSizePeriod C := by
  obtain ⟨n₀, hn₀⟩ := sizes_nonempty hF T
  rw [← ZMod.card_castHom_eq hd (n₀ : ZMod (F.classSizePeriod C))]
  exact congrArg Finset.card (Finset.filter_congr fun i _ =>
    residueMass_pos_iff_castHom_eq hF hC hd hT hn₀ i)

/-- In a system that finishes let `T` be a rule of a critical class whose size period divides the
modulus `D ≥ 1`. If the residue `i` occurs at `T`, every large `n ≡ i (mod D)` is a size of `T`. -/
theorem exists_forall_mem_sizes {i : ZMod D} (hi : 0 < F.residueMass D T i) :
    ∃ N : ℕ, ∀ n, N ≤ n → (n : ZMod D) = i → n ∈ F.sizes T := by
  obtain ⟨n₀, hn₀⟩ := sizes_nonempty hF T
  exact exists_forall_mem_sizes_of_castHom_eq hF hC hd hT hn₀
    ((residueMass_pos_iff_castHom_eq hF hC hd hT hn₀ i).1 hi)

omit hT in
/-- **A critical class does not split.** In a system that finishes the lift of a critical class
whose size period divides the modulus `D ≥ 1` is one class of the residue copy. -/
theorem isClass_residueLift : IsClass (F.residueCopy D).meanMatrix (F.residueLift D C) := by
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨T, hT⟩ := hC.1.nonempty
    obtain ⟨i, hi⟩ := exists_residueMass_pos hF D T
    exact ⟨(T, i), hT, hi⟩
  · rintro ⟨T, i⟩ ⟨hT, hi⟩ ⟨T', i'⟩ ⟨hT', hi'⟩
    dsimp only at hT hi hT' hi'
    obtain ⟨t₀, ht₀⟩ := (reachable_iff_exists_isStrictContextSize hF).1
      (hC.1.connected T hT T' hT')
    obtain ⟨n', hn', hni'⟩ := (residueMass_pos_iff hP).1 hi'
    obtain ⟨N, -, hN⟩ := exists_forall_dvd_isStrictContextSize hF hC hT
    obtain ⟨l, hl, hli⟩ := ZMod.exists_le_natCast_eq (i - (t₀ : ZMod D) - i') N
    have hi0 := (residueMass_pos_iff_castHom_eq hF hC hd hT
      (ht₀.isContextSize.add_mem_sizes hn') i).1 hi
    have hdl : F.classSizePeriod C ∣ l := by
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hd (ZMod (F.classSizePeriod C)))
        l,
        hli, map_sub, map_sub, hi0, ← hni', map_natCast, map_natCast]
      push_cast
      ring
    refine (reachable_residueCopy_iff hF D hi hi').2
      ⟨l + t₀, (hN l hl hdl).add ht₀.isContextSize, ?_⟩
    push_cast
    rw [hli]
    ring
  · rintro x ⟨y, hy, hxy⟩ ⟨y', hy', hyx⟩
    exact ⟨hC.1.maximal x.1 ⟨y.1, hy.1, reachable_of_reachable_residueCopy hF D hxy⟩
      ⟨y'.1, hy'.1, reachable_of_reachable_residueCopy hF D hyx⟩,
      (residueMass_pos_of_reachable D hxy).1⟩

end Class

end MonotonePolySystem

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.BlockClass
public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.CondensationSpectralRadius
import PricedGrammars.Classical.NonnegMatrix.LinearCertificates

/-!
# Linear certificates for the spectral radius, class by class

Let `A` be a real square matrix with nonnegative entries on a finite index type. For a principal
block `A|_C` (`Matrix.blockOn`, zero-padded) the two linear systems

* `{y ≥ 𝟙 on C, A|_C y ≤ y on C}` (the *subinvariant system*), and
* `{y ≥ 0 on C, y − A|_C y ≥ 𝟙 on C}` (the *gap system*)

decide the block's spectral radius against one: the gap system is feasible iff the block radius
is below one, at every `C`; the subinvariant system is feasible iff the block radius is at most
one, at every irreducible block (a block class). The spectral radius of `A` is the maximum of the
block radii over the classes of its digraph (the strongly connected, maximal sets of coordinates,
each of whose members lies on a cycle), so one pair of systems per class decides whether the
radius of `A` is below, at or above one.

## Main results

All results take `A` entrywise nonnegative.

* `Matrix.componentRadius_lt_one_iff_exists_gap` — at every `C`: block radius `< 1` iff the gap
  system is feasible on `C`.
* `Matrix.componentRadius_le_one_of_exists_subinvariant` — at every `C`: a feasible subinvariant
  system gives block radius `≤ 1`.
* `Matrix.IsBlockClass.componentRadius_le_one_iff_exists_subinvariant` — at an irreducible block:
  block radius `≤ 1` iff the subinvariant system is feasible;
  `Matrix.IsBlockClass.componentRadius_eq_one_iff_subinvariant_not_gap` — `= 1` iff the first
  system is feasible and the second is not.
* `Matrix.IsClass.isBlockClass`, `Matrix.IsBlockClass.exists_isClass_superset` — a class is an
  irreducible block, and every irreducible block lies in a class.
* `Matrix.realRadius_le_one_iff_forall_isClass_subinvariant`,
  `Matrix.realRadius_lt_one_iff_forall_isClass_gap` — `ρ(A) ≤ 1` (resp. `< 1`) iff the first
  (resp. second) system is feasible at every class.
* `Matrix.exists_isClass_componentRadius_eq_realRadius`,
  `Matrix.realRadius_eq_zero_of_forall_not_isClass` — a class attains `ρ(A)` when `ρ(A) > 0`, and
  `ρ(A) = 0` when there is no class.

## Modeling decisions

* A class is `Matrix.IsClass` (nonempty, strongly connected with nonempty paths, maximal), read on
  a `Finset` because block radii (`Matrix.componentRadius`) are taken at finite sets. Since paths
  are nonempty, a coordinate on no cycle lies in no class: the classes are exactly the cyclic
  classes of the condensation.
* Vectors on `C` are vectors on the whole index type read on `C`; the systems constrain only the
  coordinates of `C`.
* Radii are real (`Matrix.realRadius`, `Matrix.componentRadius`).

## Scope

* The equivalence of the subinvariant system with block radius at most one is stated only at
  irreducible blocks; at any other block only one direction is, that a feasible system gives block
  radius at most one (`Matrix.componentRadius_le_one_of_exists_subinvariant`).
* Signed matrices are not covered.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 2 and 6.
* K. Etessami and M. Yannakakis, *Recursive Markov chains, stochastic grammars, and monotone
  systems of nonlinear equations*, J. ACM 56 (2009).

## Tags

nonnegative matrix, spectral radius, Collatz–Wielandt, linear feasibility, class, condensation
-/

@[expose] public section

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

omit [DecidableEq n] in
/-- The action of a principal block vanishes off its set. -/
theorem mulVec_blockOn_of_notMem {C : Finset n} {i : n} (hi : i ∉ C) (y : n → ℝ) :
    (blockOn A (C : Set n) *ᵥ y) i = 0 := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_eq_zero fun j _ => by
    rw [blockOn_of_notMem_left (by simpa using hi), zero_mul]

/-- **A class is an irreducible block**: the paths between members of a class stay inside it. Here
`A` is entrywise nonnegative. -/
theorem IsClass.isBlockClass (hA : ∀ i j, 0 ≤ A i j) {C : Finset n}
    (h : IsClass A (C : Set n)) : IsBlockClass A (C : Set n) := by
  refine ⟨h.nonempty, fun i hi j hj => ?_⟩
  obtain ⟨k, hk, hp⟩ := h.connected i hi j hj
  refine ⟨k, hk, ?_⟩
  exact lt_of_lt_of_eq (h.pow_pos_submatrix hA k ⟨i, hi⟩ ⟨j, hj⟩ hp)
    (pow_submatrix_eq_pow_blockOn A C k ⟨i, hi⟩ ⟨j, hj⟩)

/-- **Every irreducible block lies in a class**: the coordinates reachable from and reaching a
member of the block. Here `A` is entrywise nonnegative. -/
theorem IsBlockClass.exists_isClass_superset (hA : ∀ i j, 0 ≤ A i j) {C : Set n}
    (h : IsBlockClass A C) : ∃ C' : Finset n, IsClass A (C' : Set n) ∧ C ⊆ C' := by
  classical
  obtain ⟨c, hc⟩ := h.nonempty
  have hR : ∀ {i j : n}, i ∈ C → j ∈ C → Reachable A i j := fun hi hj =>
    reachable_of_reachable_blockOn hA C (h.connected _ hi _ hj)
  refine ⟨Finset.univ.filter fun v => Reachable A c v ∧ Reachable A v c, ⟨⟨c, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hR hc hc, hR hc hc⟩
  · intro i hi j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hi.2.trans hA hj.1
  · rintro v ⟨u, hu, hvu⟩ ⟨w, hw, hwv⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw ⊢
    exact ⟨hw.1.trans hA hwv, hvu.trans hA hu.2⟩
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hR hc hd, hR hd hc⟩

/-- **The subinvariant system is sufficient at every block**: if some `y ≥ 𝟙` on `C` has
`Σ_{j∈C} A(i,j) y(j) ≤ y(i)` at every `i ∈ C`, the block radius on `C` is at most one. Here `A` is
entrywise nonnegative. -/
theorem componentRadius_le_one_of_exists_subinvariant (hA : ∀ i j, 0 ≤ A i j) {C : Finset n}
    (h : ∃ y : n → ℝ, (∀ i ∈ C, 1 ≤ y i) ∧ ∀ i ∈ C, ∑ j ∈ C, A i j * y j ≤ y i) :
    A.componentRadius C ≤ 1 := by
  have hmv : ∀ {i : n}, i ∈ C → ∀ y : n → ℝ,
      (blockOn A (C : Set n) *ᵥ y) i = ∑ j ∈ C, A i j * y j := fun {i} hi y => by
    rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ C) fun j _ hj => by
      rw [blockOn_of_notMem_right (by simpa using hj), zero_mul]]
    exact Finset.sum_congr rfl fun j hj => by
      rw [blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj)]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [componentRadius_eq, realRadius_eq_zero_of_isEmpty]
    exact zero_le_one
  obtain ⟨y, hy1, hy⟩ := h
  rw [componentRadius_eq, realRadius_le_one_iff]
  refine spectralRadius_le_one_of_exists_subinvariant (blockOn_nonneg hA _)
    ⟨fun i => if i ∈ C then y i else 1, fun i => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hy1 i hi, le_rfl]
  · dsimp only
    by_cases hi : i ∈ C
    · rw [hmv hi, if_pos hi]
      calc ∑ j ∈ C, A i j * (if j ∈ C then y j else 1) = ∑ j ∈ C, A i j * y j :=
            Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
        _ ≤ y i := hy i hi
    · rw [mulVec_blockOn_of_notMem hi, if_neg hi]
      exact zero_le_one

/-- **The gap system decides the block radius below one, at every block**: the block radius on `C`
is below one iff some `y ≥ 0` on `C` has `y(i) − Σ_{j∈C} A(i,j) y(j) ≥ 1` at every `i ∈ C`. Here `A`
is entrywise nonnegative. -/
theorem componentRadius_lt_one_iff_exists_gap (hA : ∀ i j, 0 ≤ A i j) (C : Finset n) :
    A.componentRadius C < 1 ↔
      ∃ y : n → ℝ, (∀ i ∈ C, 0 ≤ y i) ∧ ∀ i ∈ C, 1 ≤ y i - ∑ j ∈ C, A i j * y j := by
  have hmv : ∀ {i : n}, i ∈ C → ∀ y : n → ℝ,
      (blockOn A (C : Set n) *ᵥ y) i = ∑ j ∈ C, A i j * y j := fun {i} hi y => by
    rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ C) fun j _ hj => by
      rw [blockOn_of_notMem_right (by simpa using hj), zero_mul]]
    exact Finset.sum_congr rfl fun j hj => by
      rw [blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj)]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [componentRadius_eq, realRadius_eq_zero_of_isEmpty]
    exact ⟨fun _ => ⟨0, fun i => isEmptyElim i, fun i => isEmptyElim i⟩, fun _ => zero_lt_one⟩
  rw [componentRadius_eq, realRadius_lt_one_iff,
    spectralRadius_lt_one_iff_exists_gap (blockOn_nonneg hA _)]
  constructor
  · rintro ⟨y, hy0, hy⟩
    refine ⟨y, fun i _ => hy0 i, fun i hi => ?_⟩
    have := hy i
    rwa [hmv hi] at this
  · rintro ⟨y, hy0, hy⟩
    refine ⟨fun i => if i ∈ C then y i else 1, fun i => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hi
      exacts [hy0 i hi, zero_le_one]
    · dsimp only
      by_cases hi : i ∈ C
      · rw [hmv hi, if_pos hi]
        calc 1 ≤ y i - ∑ j ∈ C, A i j * y j := hy i hi
          _ = y i - ∑ j ∈ C, A i j * (if j ∈ C then y j else 1) := by
            rw [Finset.sum_congr rfl fun j (hj : j ∈ C) =>
              (congrArg (A i j * ·) (if_pos hj) :
                A i j * (if j ∈ C then y j else 1) = A i j * y j)]
      · rw [mulVec_blockOn_of_notMem hi, if_neg hi, sub_zero]

/-- **The subinvariant system decides the radius of an irreducible block against one**: at a block
class `C`, the block radius is at most one iff some `y ≥ 𝟙` on `C` has `Σ_{j∈C} A(i,j) y(j) ≤ y(i)`
at every `i ∈ C`. Here `A` is entrywise nonnegative. -/
theorem IsBlockClass.componentRadius_le_one_iff_exists_subinvariant (hA : ∀ i j, 0 ≤ A i j)
    {C : Finset n} (h : IsBlockClass A (C : Set n)) :
    A.componentRadius C ≤ 1 ↔
      ∃ y : n → ℝ, (∀ i ∈ C, 1 ≤ y i) ∧ ∀ i ∈ C, ∑ j ∈ C, A i j * y j ≤ y i := by
  have hmv : ∀ {i : n}, i ∈ C → ∀ y : n → ℝ,
      (blockOn A (C : Set n) *ᵥ y) i = ∑ j ∈ C, A i j * y j := fun {i} hi y => by
    rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ C) fun j _ hj => by
      rw [blockOn_of_notMem_right (by simpa using hj), zero_mul]]
    exact Finset.sum_congr rfl fun j hj => by
      rw [blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj)]
  refine ⟨fun hle => ?_, componentRadius_le_one_of_exists_subinvariant hA⟩
  have hne : C.Nonempty := Finset.coe_nonempty.1 h.nonempty
  obtain ⟨v, r, hr, hv, -, hev, -⟩ := exists_blockOn_eigenvector hA h
  have hsum : ∀ i ∈ C, ∑ j ∈ C, A i j * v j = r * v i := fun i hi => by
    rw [← hmv hi]
    exact hev i
  have hrle : r ≤ A.componentRadius C :=
    le_componentRadius_of_le_sum_comp hA hne (fun T hT => hv T hT) hr.le
      fun i hi => (hsum i hi).ge
  have hm : 0 < C.inf' hne v := (Finset.lt_inf'_iff hne).2 fun i hi => hv i hi
  refine ⟨fun i => v i / C.inf' hne v, fun i hi => (one_le_div hm).2 (Finset.inf'_le v hi),
    fun i hi => ?_⟩
  calc ∑ j ∈ C, A i j * (v j / C.inf' hne v)
      = (∑ j ∈ C, A i j * v j) / C.inf' hne v := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
    _ = r * (v i / C.inf' hne v) := by rw [hsum i hi, mul_div_assoc]
    _ ≤ v i / C.inf' hne v :=
        mul_le_of_le_one_left (div_nonneg (hv i hi).le hm.le) (hrle.trans hle)

/-- **A critical irreducible block**: at a block class `C`, the block radius is one iff the
subinvariant system is feasible on `C` and the gap system is not. Here `A` is entrywise nonnegative.
-/
theorem IsBlockClass.componentRadius_eq_one_iff_subinvariant_not_gap (hA : ∀ i j, 0 ≤ A i j)
    {C : Finset n} (h : IsBlockClass A (C : Set n)) :
    A.componentRadius C = 1 ↔
      (∃ y : n → ℝ, (∀ i ∈ C, 1 ≤ y i) ∧ ∀ i ∈ C, ∑ j ∈ C, A i j * y j ≤ y i) ∧
        ¬∃ y : n → ℝ, (∀ i ∈ C, 0 ≤ y i) ∧ ∀ i ∈ C, 1 ≤ y i - ∑ j ∈ C, A i j * y j := by
  rw [eq_iff_le_not_lt, h.componentRadius_le_one_iff_exists_subinvariant hA,
    componentRadius_lt_one_iff_exists_gap hA]

/-- **Some class attains the radius**: if `ρ(A) > 0`, a class `C` of the digraph of `A` has block
radius `ρ(A)`. Here `A` is entrywise nonnegative. -/
theorem exists_isClass_componentRadius_eq_realRadius (hA : ∀ i j, 0 ≤ A i j)
    (hpos : 0 < A.realRadius) :
    ∃ C : Finset n, IsClass A (C : Set n) ∧ A.componentRadius C = A.realRadius := by
  have : Nonempty n := nonempty_of_realRadius_pos hpos
  have hsr : 0 < spectralRadius ℂ (A.map Complex.ofReal) :=
    (ENNReal.toReal_pos_iff.1 hpos).1
  obtain ⟨C, hC, heq⟩ := exists_isBlockClass_spectralRadius_eq hA hsr
  obtain ⟨C', hC', hsub⟩ := hC.exists_isClass_superset hA
  refine ⟨C', hC', le_antisymm (realRadius_mono (blockOn_nonneg hA _) (blockOn_le hA _)) ?_⟩
  rw [componentRadius_eq, realRadius, realRadius, ← heq]
  exact ENNReal.toReal_mono (spectralRadius_map_ofReal_ne_top _)
    (spectralRadius_blockOn_le_of_subset hA hsub)

/-- **Without a class the radius is zero.** Here `A` is entrywise nonnegative. -/
theorem realRadius_eq_zero_of_forall_not_isClass (hA : ∀ i j, 0 ≤ A i j)
    (h : ∀ C : Finset n, ¬IsClass A (C : Set n)) : A.realRadius = 0 := by
  by_contra hne
  obtain ⟨C, hC, -⟩ :=
    exists_isClass_componentRadius_eq_realRadius hA (lt_of_le_of_ne (realRadius_nonneg A)
      (Ne.symm hne))
  exact h C hC

/-- **One subinvariant system per class decides `ρ(A) ≤ 1`**: the radius of `A` is at most one iff
at every class `C` of its digraph some `y ≥ 𝟙` on `C` has `Σ_{j∈C} A(i,j) y(j) ≤ y(i)` on `C`. Here
`A` is entrywise nonnegative. -/
theorem realRadius_le_one_iff_forall_isClass_subinvariant (hA : ∀ i j, 0 ≤ A i j) :
    A.realRadius ≤ 1 ↔ ∀ C : Finset n, IsClass A (C : Set n) →
      ∃ y : n → ℝ, (∀ i ∈ C, 1 ≤ y i) ∧ ∀ i ∈ C, ∑ j ∈ C, A i j * y j ≤ y i := by
  constructor
  · intro h C hC
    obtain ⟨c, hc⟩ := hC.nonempty
    have : Nonempty n := ⟨c⟩
    exact ((hC.isBlockClass hA).componentRadius_le_one_iff_exists_subinvariant hA).1
      ((realRadius_mono (blockOn_nonneg hA _) (blockOn_le hA _)).trans h)
  · intro h
    rcases isEmpty_or_nonempty n with hn | hn
    · rw [realRadius_eq_zero_of_isEmpty]
      exact zero_le_one
    rw [realRadius_le_one_iff]
    refine spectralRadius_le_of_forall_isBlockClass hA fun C hC => ?_
    obtain ⟨C', hC', hsub⟩ := hC.exists_isClass_superset hA
    calc spectralRadius ℂ ((blockOn A C).map Complex.ofReal)
        ≤ spectralRadius ℂ ((blockOn A (C' : Set n)).map Complex.ofReal) :=
          spectralRadius_blockOn_le_of_subset hA hsub
      _ = ENNReal.ofReal (A.componentRadius C') := (ofReal_componentRadius C').symm
      _ ≤ 1 := ENNReal.ofReal_le_one.2
          (componentRadius_le_one_of_exists_subinvariant hA (h C' hC'))

/-- **One gap system per class decides `ρ(A) < 1`**: the radius of `A` is below one iff at every
class `C` of its digraph some `y ≥ 0` on `C` has `y(i) − Σ_{j∈C} A(i,j) y(j) ≥ 1` on `C`. Here `A`
is entrywise nonnegative. -/
theorem realRadius_lt_one_iff_forall_isClass_gap (hA : ∀ i j, 0 ≤ A i j) :
    A.realRadius < 1 ↔ ∀ C : Finset n, IsClass A (C : Set n) →
      ∃ y : n → ℝ, (∀ i ∈ C, 0 ≤ y i) ∧ ∀ i ∈ C, 1 ≤ y i - ∑ j ∈ C, A i j * y j := by
  constructor
  · intro h C hC
    obtain ⟨c, hc⟩ := hC.nonempty
    have : Nonempty n := ⟨c⟩
    exact (componentRadius_lt_one_iff_exists_gap hA C).1
      ((realRadius_mono (blockOn_nonneg hA _) (blockOn_le hA _)).trans_lt h)
  · intro h
    rcases (realRadius_nonneg A).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact zero_lt_one
    obtain ⟨C, hC, heq⟩ := exists_isClass_componentRadius_eq_realRadius hA hpos
    rw [← heq]
    exact (componentRadius_lt_one_iff_exists_gap hA C).2 (h C hC)

end Matrix

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.ResolventGap
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# Left eigenvectors of a reducible nonnegative matrix, and its last classes

Let `M` be a nonnegative matrix and `w ≥ 0` a left eigenvector at `r`. If a class of `M` has radius
`r`, then `w` vanishes at every index outside the class from which a path leads to it: the inflow
into the class, paired with the right Perron vector of its block, is zero. So the eigenvector lives
on the last classes, those of radius `r` that lead to no other class of radius `r`, and on what lies
below them. With one last class it is unique up to a factor. With several, a part of `w` can be
split off for each last class on which `w` does not vanish, and a sum that is positive over the part
of every last class is positive over `w`.

## Main results

* `Matrix.vecMul_eq_smul_block` — a nonnegative left eigenvector vanishes at every index outside a
  class of its eigenvalue from which a path leads to the class, and is on the class a multiple of
  the left Perron vector of the block.
* `Matrix.exists_isClass_of_le_realRadius_blockOn` — a set whose block has radius at least `r > 0`
  meets a class of radius at least `r`.
* `Matrix.exists_eq_mul_of_forall_isClass_reachable` — if every class of radius at least `r` in a
  forward closed set leads to one class of radius `r`, the nonnegative left eigenvectors at `r` that
  vanish off the set are the multiples of any nonzero one.
* `Matrix.exists_mem_stdSimplex_vecMul_eq_of_forwardClosed` — a forward closed set that holds a set
  of the radius of `M` carries a left eigenvector of total one, if that radius is positive.
* `Matrix.exists_le_vecMul_eq_of_last_class` — the part of a left eigenvector that one last class
  sends out is a left eigenvector below it.
* `Matrix.sum_mul_pos_of_forall_last_class` — a sum that is positive over the left eigenvectors of
  every last class in a set is positive over every nonzero nonnegative left eigenvector at the
  radius that vanishes off the set.

## Modeling decisions

* A class is a set `C` with `Matrix.IsClass`, its radius `Matrix.componentRadius`; the forward
  closed sets are those of `Matrix.ForwardClosed`, and a path is `Matrix.Reachable`.
* That a class is a last one is written out as a hypothesis on the classes of the radius it reaches.
* The eigenvector equation is written entry by entry, `(w ᵥ* M) j = r * w j`.

## Scope

* Real matrices on a finite index type.
* The uniqueness is proved for one last class only.

## Tags

nonnegative matrix, reducible matrix, class, left eigenvector, Perron vector
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A left eigenvector vanishes above a class that carries its eigenvalue.** Let `M` be
nonnegative and irreducible on `C` with radius `r` there, and `w ≥ 0` a left eigenvector at `r`.
Then `w` vanishes at every index outside `C` from which a path leads to `C`: the inflow into `C`,
paired with the right Perron vector of the block, is zero. On `C` itself `w` is a multiple of the
left Perron vector `u₀` of the block. -/
theorem vecMul_eq_smul_block {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {C : Finset n}
    (hne : C.Nonempty) (hirr : (M.submatrix ((↑) : C → n) ((↑) : C → n)).IsIrreducible) {r : ℝ}
    (hC : M.componentRadius C = r) :
    0 < r ∧ ∃ u₀ : C → ℝ, ∀ w : n → ℝ, (∀ i, 0 ≤ w i) → (∀ j, (w ᵥ* M) j = r * w j) →
      (∃ c : ℝ, ∀ i : C, w i = c * u₀ i) ∧ ∀ i ∉ C, (∃ c ∈ C, M.Reachable i c) → w i = 0 := by
  have hCne : Nonempty C := hne.to_subtype
  obtain ⟨v, ρ, hv, hρ, hvr, hsp⟩ := exists_perron hirr
  have hρr : ρ = r := by
    have h := ofReal_componentRadius_submatrix M C
    rw [hC] at h
    have h2 : ENNReal.ofReal r = ENNReal.ofReal ρ := h.trans hsp
    exact ((ENNReal.ofReal_eq_ofReal_iff (hC ▸ realRadius_nonneg _) hρ.le).1 h2).symm
  subst hρr
  obtain ⟨u₀, hu₀, hu₀r⟩ := exists_left_pos_eigenvector hirr hv hvr
  refine ⟨hρ, u₀, fun w hw hwr => ?_⟩
  set MC := M.submatrix ((↑) : C → n) ((↑) : C → n) with hMC
  have hsplit : ∀ j : C, (w ᵥ* M) j = ((fun i : C => w i) ᵥ* MC) j +
      ∑ i ∈ Cᶜ, w i * M i j := fun j => by
    rw [vecMul, dotProduct, ← Finset.sum_add_sum_compl C, vecMul, dotProduct,
      ← Finset.sum_coe_sort C]
    rfl
  have hsum : ∑ j : C, (∑ i ∈ Cᶜ, w i * M i j) * v j = 0 := by
    have h1 : ∑ j : C, (w ᵥ* M) j * v j = ρ * ∑ j : C, w j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hwr]; ring
    have h2 : (((fun i : C => w i) ᵥ* MC) ⬝ᵥ v) = ρ * ∑ j : C, w j * v j := by
      rw [← dotProduct_mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hvr j]; ring
    rw [dotProduct] at h2
    simp only [hsplit, add_mul, Finset.sum_add_distrib] at h1
    linarith
  have hin : ∀ j : C, ∑ i ∈ Cᶜ, w i * M i j = 0 := fun j => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hM i _)) (hv j).le).1 hsum j
      (Finset.mem_univ _)
    exact (mul_eq_zero.1 h1).resolve_right (hv j).ne'
  have hedge : ∀ i ∉ C, ∀ j ∈ C, w i * M i j = 0 := fun i hi j hj =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (hM i _)).1 (hin ⟨j, hj⟩) i
      (Finset.mem_compl.2 hi)
  refine ⟨hirr.transpose.eq_smul hu₀ (fun j => by rw [mulVec_transpose]; exact hu₀r j)
    (w := fun i : C => w i) (r := ρ) fun j => ?_, ?_⟩
  · rw [mulVec_transpose, ← hwr, hsplit, hin, add_zero]
  · have key : ∀ k : ℕ, ∀ i ∉ C, (∃ c ∈ C, 0 < (M ^ k) i c) → w i = 0 := by
      intro k
      induction k with
      | zero =>
        rintro i hi ⟨c, hc, h⟩
        rw [pow_zero, one_apply_ne (fun h0 : i = c => hi (by rw [h0]; exact hc))] at h
        exact absurd h (lt_irrefl _)
      | succ k ih =>
        rintro i hi ⟨c, hc, h⟩
        rw [pow_succ', mul_apply] at h
        obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
          (g := fun j => M i j * (M ^ k) j c) (by simpa using h)
        have hij : M i j ≠ 0 := fun h0 => by rw [h0, zero_mul] at hj; exact lt_irrefl _ hj
        have hjc : 0 < (M ^ k) j c :=
          (pos_iff_pos_of_mul_pos hj).1 (lt_of_le_of_ne (hM i j) hij.symm)
        by_cases hjC : j ∈ C
        · exact (mul_eq_zero.1 (hedge i hi j hjC)).resolve_right hij
        · have h0 : (w ᵥ* M) j = 0 := by rw [hwr, ih j hjC ⟨c, hc, hjc⟩, mul_zero]
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (hM i j)).1 h0 i
            (Finset.mem_univ _)
          exact (mul_eq_zero.1 h1).resolve_right hij
    rintro i hi ⟨c, hc, k, -, h⟩
    exact key k i hi ⟨c, hc, h⟩

/-- **A block of large radius meets a class of large radius.** Let `M` be nonnegative and `O` a set
whose principal block has radius at least `r > 0`. Then some class of `M` of radius at least `r`
meets `O`. -/
theorem exists_isClass_of_le_realRadius_blockOn {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {r : ℝ}
    (hr : 0 < r) {O : Set n} (hO : r ≤ (M.blockOn O).realRadius) :
    ∃ L : Finset n, M.IsClass L ∧ r ≤ M.componentRadius L ∧ ∃ k ∈ L, k ∈ O := by
  classical
  have hBO : ∀ i j, 0 ≤ M.blockOn O i j := blockOn_nonneg hM O
  obtain ⟨K, hK, hKr⟩ := exists_isClass_componentRadius_eq_realRadius hBO (hr.trans_le hO)
  obtain ⟨k₀, hk₀⟩ := hK.nonempty
  have hself := hK.connected k₀ hk₀ k₀ hk₀
  have hk₀O : k₀ ∈ O := by
    by_contra hno
    obtain ⟨m, hm, hpos⟩ := hself
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ', mul_apply, Finset.sum_eq_zero fun j _ => by
      rw [blockOn_of_notMem_left hno, zero_mul]] at hpos
    exact lt_irrefl _ hpos
  have hKO : (K : Set n) ⊆ O := fun k hk =>
    mem_of_reachable_blockOn hM hk₀O (hK.connected k₀ hk₀ k hk)
  -- the class of `k₀` in `M`
  set L : Finset n := Finset.univ.filter fun x => M.Reachable k₀ x ∧ M.Reachable x k₀ with hL
  have hKL : (K : Set n) ⊆ L := fun k hk => by
    rw [hL, Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, reachable_of_reachable_blockOn hM O (hK.connected k₀ hk₀ k hk),
      reachable_of_reachable_blockOn hM O (hK.connected k hk k₀ hk₀)⟩
  have hmem : ∀ {x}, x ∈ (L : Set n) ↔ M.Reachable k₀ x ∧ M.Reachable x k₀ := fun {x} => by
    rw [hL, Finset.mem_coe, Finset.mem_filter]; simp
  refine ⟨L, ⟨⟨k₀, hKL hk₀⟩, fun i hi j hj => (hmem.1 hi).2.trans hM (hmem.1 hj).1,
    fun x ⟨c, hc, hxc⟩ ⟨c', hc', hcx⟩ => hmem.2 ⟨(hmem.1 hc').1.trans hM hcx,
      hxc.trans hM (hmem.1 hc).2⟩⟩, ?_, k₀, hKL hk₀, hk₀O⟩
  have : Nonempty n := ⟨k₀⟩
  refine hO.trans (hKr.ge.trans ?_)
  rw [componentRadius_eq, componentRadius_eq, blockOn_blockOn_of_subset M hKO]
  exact realRadius_mono (blockOn_nonneg hM _) (blockOn_mono hM hKL)

/-- What an index of a class reaches from a forward closed set stays there: a class that meets a
forward closed set lies in it. Here `M` is entrywise nonnegative. -/
theorem IsClass.subset_of_forwardClosed {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {C S : Set n}
    (hC : M.IsClass C) (hS : M.ForwardClosed S) {k : n} (hkC : k ∈ C) (hkS : k ∈ S) : C ⊆ S :=
  fun x hx => by
    obtain ⟨m, -, hpos⟩ := hC.connected k hkC x hx
    exact hS.mem_of_pow_pos hM m hkS hpos

/-- **One last class carries the radius: the left eigenvector is unique up to a factor.** Let `M` be
nonnegative, `S` a set that `M` does not leave, and `C` a class with radius `r`, such that every
class inside `S` with radius at least `r` has a path to `C`. Then the nonnegative left eigenvectors
of `M` at `r` that vanish off `S` are the multiples of any nonzero one among them. -/
theorem exists_eq_mul_of_forall_isClass_reachable {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {C : Finset n} (hCl : M.IsClass C) {r : ℝ} (hC : M.componentRadius C = r) {S : Set n}
    (hS : M.ForwardClosed S)
    (hlast : ∀ K : Finset n, M.IsClass K → r ≤ M.componentRadius K → (K : Set n) ⊆ S →
      ∃ k ∈ K, ∃ c ∈ C, M.Reachable k c)
    {u : n → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hune : u ≠ 0) (huS : ∀ i ∉ S, u i = 0)
    (hur : ∀ j, (u ᵥ* M) j = r * u j) (w : n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hwS : ∀ i ∉ S, w i = 0)
    (hwr : ∀ j, (w ᵥ* M) j = r * w j) : ∃ c : ℝ, ∀ i, w i = c * u i := by
  classical
  obtain ⟨hr, u₀, hblock⟩ := vecMul_eq_smul_block hM (Finset.coe_nonempty.1 hCl.nonempty)
    ((hCl.isBlockClass hM).isIrreducible_submatrix hM) hC
  -- the part of `S` outside `C` from which no path leads to `C` has a smaller radius
  set O : Set n := {i | i ∈ S ∧ i ∉ C ∧ ¬ ∃ c ∈ C, M.Reachable i c} with hO
  have hBO : ∀ i j, 0 ≤ M.blockOn O i j := fun i j => by
    rw [blockOn, of_apply]; split_ifs; exacts [hM i j, le_rfl]
  have hrad : (M.blockOn O).realRadius < r := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨L, hL, hLr, k₀, hk₀, hk₀O⟩ := exists_isClass_of_le_realRadius_blockOn hM hr hcon
    obtain ⟨k, hk, c, hc, hkc⟩ := hlast L hL hLr (hL.subset_of_forwardClosed hM hS hk₀ hk₀O.1)
    exact hk₀O.2.2 ⟨c, hc, (hL.connected k₀ hk₀ k hk).trans hM hkc⟩
  have hoff : ∀ z : n → ℝ, (∀ i ∉ S, z i = 0) →
      (∀ i ∉ C, (∃ c ∈ C, M.Reachable i c) → z i = 0) → (∀ i ∈ C, z i = 0) → ∀ i ∉ O, z i = 0 :=
    fun z h1 h2 h3 i hi => by
      by_cases hiS : i ∈ S
      · by_cases hiC : i ∈ C
        · exact h3 i hiC
        · refine h2 i hiC (by_contra fun hno => hi ⟨hiS, hiC, hno⟩)
      · exact h1 i hiS
  have hzero : ∀ z : n → ℝ, (∀ i ∉ O, z i = 0) → (∀ j, (z ᵥ* M) j = r * z j) → z = 0 := by
    intro z hzO hz
    have hunit := isUnit_smul_one_sub_of_realRadius_lt hBO hrad
    have hker : z ᵥ* (r • (1 : Matrix n n ℝ) - M.blockOn O) = 0 := by
      funext j
      rw [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, sub_eq_zero]
      by_cases hj : j ∈ O
      · rw [← hz j, vecMul, vecMul, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ O
        · rw [blockOn_of_mem hi hj]
        · rw [hzO i hi, zero_mul, zero_mul]
      · rw [hzO j hj, mul_zero, vecMul, dotProduct]
        exact (Finset.sum_eq_zero fun i _ => by
          rw [blockOn_of_notMem_right hj, mul_zero]).symm
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit
    calc z = z ᵥ* ((r • (1 : Matrix n n ℝ) - M.blockOn O) *
          (r • (1 : Matrix n n ℝ) - M.blockOn O)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, vecMul_one]
      _ = 0 := by rw [← vecMul_vecMul, hker, zero_vecMul]
  obtain ⟨⟨b, hb⟩, hub⟩ := hblock u hu0 hur
  obtain ⟨⟨a, ha⟩, hwb⟩ := hblock w hw0 hwr
  have hb0 : b ≠ 0 := fun h0 => hune
    (hzero u (hoff u huS hub fun i hi => by rw [hb ⟨i, hi⟩, h0, zero_mul]) hur)
  refine ⟨a / b, fun i => ?_⟩
  have hz := hzero (w - (a / b) • u) (hoff _ (fun i hi => ?_) (fun i hi hr => ?_) fun i hi => ?_)
    fun j => ?_
  · have h1 := congrFun hz i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    linarith
  · simp [hwS i hi, huS i hi]
  · simp [hwb i hi hr, hub i hi hr]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [ha ⟨i, hi⟩, hb ⟨i, hi⟩]
    field_simp
    ring
  · rw [sub_vecMul, smul_vecMul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hwr, hur]
    ring

/-- **A set that carries the radius carries a left eigenvector.** Let `M` be nonnegative with radius
`r > 0`, and `S` a set that `M` does not leave and that holds a set `C` of radius `r`. Then `M`
has a nonnegative left eigenvector of total one at `r` that vanishes off `S`. -/
theorem exists_mem_stdSimplex_vecMul_eq_of_forwardClosed {M : Matrix n n ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {S : Set n} (hS : M.ForwardClosed S) {C : Finset n}
    (hCS : (C : Set n) ⊆ S) (hr : 0 < M.realRadius) (hC : M.componentRadius C = M.realRadius) :
    ∃ u ∈ stdSimplex ℝ n, (∀ i ∉ S, u i = 0) ∧ ∀ j, (u ᵥ* M) j = M.realRadius * u j := by
  have hne : Nonempty n := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    exact hr.ne' (realRadius_eq_zero_of_isEmpty M)
  have hB : ∀ (T : Set n) i j, 0 ≤ M.blockOn T i j := fun T i j => by
    rw [blockOn, of_apply]; split_ifs; exacts [hM i j, le_rfl]
  have hBr : (M.blockOn S).realRadius = M.realRadius := by
    refine le_antisymm (realRadius_mono (hB S) (blockOn_le hM S)) ?_
    rw [← hC, componentRadius_eq]
    exact realRadius_mono (hB _) (blockOn_mono hM hCS)
  obtain ⟨u, hu, hur⟩ := exists_mem_stdSimplex_vecMul_eq_realRadius_mul (hB S)
  rw [hBr] at hur
  have huS : ∀ i ∉ S, u i = 0 := fun j hj => by
    have h1 := hur j
    rw [vecMul, dotProduct, Finset.sum_eq_zero fun i _ => by
      rw [blockOn_of_notMem_right hj, mul_zero]] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hr.ne'
  refine ⟨u, hu, huS, fun j => ?_⟩
  rw [← hur j, vecMul, vecMul, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [blockOn_of_mem hi hj]
    · rw [blockOn_of_notMem_right hj, le_antisymm (not_lt.1 fun h => hj (hS i hi j h)) (hM i j)]
  · rw [huS i hi, zero_mul, zero_mul]

/-- **A left eigenvector dominates the part that one last class sends out.** Let `M` be nonnegative,
`w ≥ 0` a left eigenvector at `r`, and `C` a class of radius `r` that reaches no other class of
radius at least `r`. Then `w = u + w'` with nonnegative left eigenvectors `u`, `w'` at `r`, where
`u` agrees with `w` on `C` and vanishes at every index that `C` does not reach. -/
theorem exists_le_vecMul_eq_of_last_class {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {r : ℝ}
    {C : Finset n} (hCl : M.IsClass C) (hC : M.componentRadius C = r)
    (hlast : ∀ K : Finset n, M.IsClass K → r ≤ M.componentRadius K →
      (∃ c ∈ C, ∃ k ∈ K, M.Reachable c k) → K = C)
    {w : n → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwr : ∀ j, (w ᵥ* M) j = r * w j) :
    ∃ u : n → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ w i) ∧ (∀ i ∈ C, u i = w i) ∧
      (∀ i, u i ≠ 0 → ∃ c ∈ C, M.Reachable c i) ∧ ∀ j, (u ᵥ* M) j = r * u j := by
  classical
  obtain ⟨hr, u₀, hblock⟩ := vecMul_eq_smul_block hM (Finset.coe_nonempty.1 hCl.nonempty)
    ((hCl.isBlockClass hM).isIrreducible_submatrix hM) hC
  obtain ⟨-, hup⟩ := hblock w hw0 hwr
  -- the indices strictly below `C`, where the radius is smaller
  set D : Set n := {i | i ∉ C ∧ ∃ c ∈ C, M.Reachable c i} with hD
  have hB0 : ∀ i j, 0 ≤ M.blockOn D i j := blockOn_nonneg hM D
  have hrad : (M.blockOn D).realRadius < r := by
    by_contra hcon
    obtain ⟨L, hL, hLr, k, hkL, hkC, c, hc, hck⟩ :=
      exists_isClass_of_le_realRadius_blockOn hM hr (not_lt.1 hcon)
    exact hkC (hlast L hL hLr ⟨c, hc, k, hkL, hck⟩ ▸ hkL)
  have hcol : ∀ i ∈ D, ∀ j ∈ C, M i j = 0 := fun i hi j hj => by
    refine le_antisymm (not_lt.1 fun h => hi.1 ?_) (hM i j)
    obtain ⟨c, hc, hci⟩ := hi.2
    exact hCl.maximal _ ⟨j, hj, reachable_of_apply_pos h⟩ ⟨c, hc, hci⟩
  -- the inflow from `C`, and the rest of the inflow
  set g : n → ℝ := fun j => if j ∈ D then ∑ i ∈ C, w i * M i j else 0 with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by
    simp only [hg]; split_ifs
    exacts [Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hM i j), le_rfl]
  set N := (r • (1 : Matrix n n ℝ) - M.blockOn D)⁻¹ with hN
  have hN0 : ∀ i j, 0 ≤ N i j := inv_smul_one_sub_nonneg hB0 hrad
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_smul_one_sub_of_realRadius_lt hB0 hrad)
  have hpos : ∀ f : n → ℝ, (∀ j, 0 ≤ f j) → ∀ j, 0 ≤ (f ᵥ* N) j := fun f hf j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hN0 i j)
  obtain ⟨y, hy⟩ : ∃ y : n → ℝ, y = g ᵥ* N := ⟨_, rfl⟩
  have hy0 : ∀ j, 0 ≤ y j := fun j => hy ▸ hpos g hg0 j
  have hyeq : ∀ j, r * y j = g j + (y ᵥ* M.blockOn D) j := fun j => by
    have h1 : y ᵥ* (r • (1 : Matrix n n ℝ) - M.blockOn D) = g := by
      rw [hy, vecMul_vecMul, hN, nonsing_inv_mul _ hdet, vecMul_one]
    have h2 := congrFun h1 j
    rw [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
    linarith
  have hyD : ∀ j ∉ D, y j = 0 := fun j hj => by
    have h1 := hyeq j
    have h2 : (y ᵥ* M.blockOn D) j = 0 := Finset.sum_eq_zero fun i _ => by
      change y i * M.blockOn D i j = 0
      rw [blockOn_of_notMem_right hj, mul_zero]
    rw [h2, show g j = 0 by simp only [hg, if_neg hj], add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hr.ne'
  have hyB : ∀ j ∈ D, (y ᵥ* M.blockOn D) j = ∑ i, y i * M i j := fun j hj =>
    Finset.sum_congr rfl fun i _ => by
      change y i * M.blockOn D i j = _
      by_cases hi : i ∈ D
      · rw [blockOn_of_mem hi hj]
      · rw [hyD i hi, zero_mul, zero_mul]
  -- `y` stays below `w`
  have hyw : ∀ j ∈ D, y j ≤ w j := by
    set z : n → ℝ := fun j => if j ∈ D then w j else 0 with hz
    have h1 : ∀ j, 0 ≤ ((z - y) ᵥ* (r • (1 : Matrix n n ℝ) - M.blockOn D)) j := fun j => by
      rw [sub_vecMul, Pi.sub_apply, vecMul_sub, vecMul_sub, vecMul_smul, vecMul_smul, vecMul_one,
        vecMul_one, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, hyeq j]
      by_cases hj : j ∈ D
      · have h2 : (z ᵥ* M.blockOn D) j + g j ≤ r * z j := by
          have h3 : (z ᵥ* M.blockOn D) j = ∑ i, z i * M i j := Finset.sum_congr rfl fun i _ => by
            change z i * M.blockOn D i j = _
            by_cases hi : i ∈ D
            · rw [blockOn_of_mem hi hj]
            · simp only [hz, if_neg hi, zero_mul]
          have h4 : g j = ∑ i, (if i ∈ C then w i else 0) * M i j := by
            simp only [hg, if_pos hj, ite_mul, zero_mul]
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          have h5 : r * z j = ∑ i, w i * M i j := by
            simp only [hz, if_pos hj]
            exact (hwr j).symm
          rw [h3, h4, h5, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hM i j)
          by_cases hi : i ∈ D
          · simp only [hz, if_pos hi, if_neg hi.1, add_zero, le_refl]
          · simp only [hz, if_neg hi, zero_add]
            split_ifs
            exacts [le_rfl, hw0 i]
        linarith
      · have h2 : ∀ f : n → ℝ, (f ᵥ* M.blockOn D) j = 0 := fun f =>
          Finset.sum_eq_zero fun i _ => by
            change f i * M.blockOn D i j = 0
            rw [blockOn_of_notMem_right hj, mul_zero]
        rw [h2, h2]
        simp [hz, hg, hj]
    intro j hj
    have h2 := hpos _ h1 j
    rw [vecMul_vecMul, hN, mul_nonsing_inv _ hdet, vecMul_one] at h2
    simp only [Pi.sub_apply, hz, if_pos hj] at h2
    linarith
  have hself : ∀ c ∈ C, ∃ c' ∈ C, M.Reachable c' c := fun c hc => ⟨c, hc, hCl.connected c hc c hc⟩
  refine ⟨fun i => if i ∈ C then w i else y i, fun i => ?_, fun i hi => if_pos hi, fun i hi => ?_,
    fun j => ?_⟩
  · by_cases hiC : i ∈ C
    · simp only [if_pos hiC]; exact ⟨hw0 i, le_rfl⟩
    · simp only [if_neg hiC]
      refine ⟨hy0 i, ?_⟩
      by_cases hiD : i ∈ D
      · exact hyw i hiD
      · rw [hyD i hiD]; exact hw0 i
  · by_cases hiC : i ∈ C
    · exact hself i hiC
    · simp only [if_neg hiC] at hi
      exact (not_not.1 fun h => hi (hyD i h) : i ∈ D).2
  · have hsplit : ((fun i => if i ∈ C then w i else y i) ᵥ* M) j =
        ∑ i ∈ C, w i * M i j + ∑ i, y i * M i j := by
      have h1 : ∑ i ∈ C, w i * M i j = ∑ i, (if i ∈ C then w i else 0) * M i j := by
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if i ∈ C then w i else y i) * M i j = _
      by_cases hi : i ∈ C
      · simp only [if_pos hi]
        rw [hyD i fun h => h.1 hi, zero_mul, add_zero]
      · simp only [if_neg hi, zero_mul, zero_add]
    rw [hsplit]
    change _ = r * (if j ∈ C then w j else y j)
    by_cases hjC : j ∈ C
    · have h1 : ∑ i, y i * M i j = 0 := Finset.sum_eq_zero fun i _ => by
        by_cases hi : i ∈ D
        · rw [hcol i hi j hjC, mul_zero]
        · rw [hyD i hi, zero_mul]
      rw [h1, add_zero, if_pos hjC, ← hwr j, vecMul, dotProduct]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      by_cases h : M i j = 0
      · rw [h, mul_zero]
      · rw [hup i hi ⟨j, hjC, reachable_of_apply_pos (lt_of_le_of_ne (hM i j) (Ne.symm h))⟩,
          zero_mul]
    · rw [if_neg hjC]
      by_cases hjD : j ∈ D
      · rw [hyeq j, hyB j hjD]
        simp only [hg, if_pos hjD]
      · have h0 : ∀ i, (∃ c ∈ C, M.Reachable c i) → M i j = 0 := fun i ⟨c, hc, hci⟩ =>
          le_antisymm (not_lt.1 fun h => hjD ⟨hjC, c, hc,
            hci.trans hM (reachable_of_apply_pos h)⟩) (hM i j)
        rw [hyD j hjD, mul_zero, Finset.sum_eq_zero fun i hi => by rw [h0 i (hself i hi), mul_zero],
          Finset.sum_eq_zero fun i _ => ?_, add_zero]
        by_cases hi : i ∈ D
        · rw [h0 i hi.2, mul_zero]
        · rw [hyD i hi, zero_mul]

/-- **What holds over the vectors of the last classes holds over every left eigenvector.** Let `M`
be nonnegative with radius `r > 0`, `S` a set and `f` a vector. Suppose `Σ_i u(i)·f(i) > 0` for
every nonzero nonnegative left eigenvector `u` at `r` that lives on a class `C ⊆ S` of radius `r`
and below it, where `C` reaches no other class of radius `r`. Then `Σ_i w(i)·f(i) > 0` for every
nonzero nonnegative left eigenvector `w` at `r` that vanishes off `S`. -/
theorem sum_mul_pos_of_forall_last_class {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {r : ℝ}
    (hρ : M.realRadius = r) (hr : 0 < r) {S : Set n} {f : n → ℝ}
    (hf : ∀ C : Finset n, M.IsClass C → M.componentRadius C = r → (C : Set n) ⊆ S →
      (∀ K : Finset n, M.IsClass K → M.componentRadius K = r →
        (∃ c ∈ C, ∃ k ∈ K, M.Reachable c k) → K = C) →
      ∀ u : n → ℝ, (∀ i, 0 ≤ u i) → u ≠ 0 → (∀ i, u i ≠ 0 → ∃ c ∈ C, M.Reachable c i) →
        (∀ j, (u ᵥ* M) j = r * u j) → 0 < ∑ i, u i * f i) (w : n → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hwne : w ≠ 0)
    (hwS : ∀ i ∉ S, w i = 0) (hwr : ∀ j, (w ᵥ* M) j = r * w j) : 0 < ∑ i, w i * f i := by
  classical
  induction hk : (Finset.univ.filter fun i => w i ≠ 0).card using Nat.strong_induction_on
    generalizing w with
  | _ k ih =>
    -- the support is forward closed and carries the radius
    set T : Set n := {i | w i ≠ 0} with hT
    have hTf : M.ForwardClosed T := fun i hi j hij h0 => by
      have h1 := hwr j
      rw [h0, mul_zero] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => mul_nonneg (hw0 i) (hM i j)).1 h1 i (Finset.mem_univ _)
      exact (mul_ne_zero hi hij.ne') h2
    have hTr : r ≤ (M.blockOn T).realRadius := by
      have h1 := le_realRadius_of_smul_le_mulVec_of_nonneg (M := (M.blockOn T)ᵀ) (v := w) (c := r)
        (fun i j => blockOn_nonneg hM T j i) hw0 hwne hr.le fun j => by
          rw [mulVec_transpose]
          by_cases hj : j ∈ T
          · rw [← hwr j]
            refine (Finset.sum_congr rfl fun i _ => ?_).le
            change w i * M i j = w i * M.blockOn T i j
            by_cases hi : i ∈ T
            · rw [blockOn_of_mem hi hj]
            · rw [not_not.1 hi, zero_mul, zero_mul]
          · rw [not_not.1 hj, mul_zero]
            exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (blockOn_nonneg hM T i j)
      rwa [realRadius, transpose_map, spectralRadius_transpose] at h1
    obtain ⟨C, hCl, hCr, c₀, hc₀, hc₀T⟩ := exists_isClass_of_le_realRadius_blockOn hM hr hTr
    have hCT := hCl.subset_of_forwardClosed hM hTf (Finset.mem_coe.2 hc₀) hc₀T
    have hCr' : M.componentRadius C = r :=
      le_antisymm (hρ ▸ componentRadius_le_realRadius hM C) hCr
    -- a class of the radius on which `w` does not vanish is a last one
    have hlast : ∀ K : Finset n, M.IsClass K → r ≤ M.componentRadius K →
        (∃ c ∈ C, ∃ k ∈ K, M.Reachable c k) → K = C := by
      rintro K hK hKr ⟨c, hc, k, hkK, hck⟩
      obtain ⟨-, u₀, hbl⟩ := vecMul_eq_smul_block hM (Finset.coe_nonempty.1 hK.nonempty)
        ((hK.isBlockClass hM).isIrreducible_submatrix hM)
        (le_antisymm (hρ ▸ componentRadius_le_realRadius hM K) hKr)
      have hcK : c ∈ K := by_contra fun h => hCT hc ((hbl w hw0 hwr).2 c h ⟨k, hkK, hck⟩)
      ext x
      exact ⟨fun hx => hCl.maximal _ ⟨c, hc, hK.connected x hx c hcK⟩
          ⟨c, hc, hK.connected c hcK x hx⟩,
        fun hx => hK.maximal _ ⟨c, hcK, hCl.connected x hx c hc⟩ ⟨c, hcK, hCl.connected c hc x hx⟩⟩
    obtain ⟨u, hu, huC, hur, hueq⟩ := exists_le_vecMul_eq_of_last_class hM hCl hCr' hlast hw0 hwr
    have h1 := hf C hCl hCr' (fun i hi => by_contra fun h => hCT hi (hwS i h))
      (fun K hK hKr => hlast K hK hKr.ge) u (fun i => (hu i).1)
      (fun h0 => hc₀T (by rw [← huC c₀ hc₀, h0]; rfl)) hur hueq
    by_cases hwu : w = u
    · rw [hwu]; exact h1
    have h2 := ih (Finset.univ.filter fun i => (w - u) i ≠ 0).card (by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2
          ⟨c₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc₀T⟩, by simp [huC c₀ hc₀]⟩)
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, fun h0 => hi.2 ?_⟩
        have := hu i
        rw [Pi.sub_apply, h0]
        linarith) (w - u) (fun i => sub_nonneg.2 (hu i).2)
        (sub_ne_zero.2 hwu) (fun i hi => by
        have h3 := hu i
        rw [hwS i hi] at h3
        rw [Pi.sub_apply, hwS i hi, le_antisymm h3.2 h3.1, sub_zero]) (fun j => by
        rw [sub_vecMul, Pi.sub_apply, Pi.sub_apply, hwr, hueq, mul_sub]) rfl
    have h3 : ∑ i, w i * f i = ∑ i, u i * f i + ∑ i, (w - u) i * f i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    rw [h3]
    exact add_pos h1 h2

end Matrix

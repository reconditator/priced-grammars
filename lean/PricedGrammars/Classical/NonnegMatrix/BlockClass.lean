/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.Classical.Order.MonomialBounds

/-!
# A positive spectral radius of a nonnegative matrix is attained on an irreducible block

A nonnegative matrix that is not irreducible need not have a strictly positive
eigenvector. Its spectral radius is nevertheless read off an *irreducible
principal submatrix*: for every matrix `A` with nonnegative entries over a nonempty finite
index type,

    `ρ(A) = ⨆ { ρ(A on C) : C an irreducible principal block }`,

and, when `ρ(A) > 0`, the supremum is attained. Consequently any strict lower
bound on `ρ(A)` is already a strict lower bound on some irreducible block —
which is what turns a spectral hypothesis on a reducible matrix into a Perron
eigenvector one may actually use.

## Main definitions

* `Matrix.IsBlockClass A C` — the principal block on `C` is irreducible.

## Main results

* `Matrix.pow_submatrix_eq_pow_blockOn`,
  `Matrix.IsBlockClass.isIrreducible_submatrix` — the subtype bridge.
* `Matrix.pow_apply_eq_zero_of_notMem_of_support`,
  `Matrix.pow_submatrix_apply_of_support` — the same two facts from a support
  hypothesis rather than from zero padding: powers do not see the coordinates
  outside a set no edge leaves, so a principal submatrix on such a set carries
  the powers of the matrix itself.
* `Matrix.exists_blockOn_eigenvector` — **the Perron certificate of a block
  class** (for `A ≥ 0`): a nonnegative eigenvector of the padded block, positive exactly on
  the block, at a root `r > 0` with `ρ(block) ≤ r`.
* `Matrix.spectralRadius_le_of_forall_isBlockClass` — the `≤` half (for `A ≥ 0`, nonempty
  index type, any bound `t : ℝ≥0∞`).
* `Matrix.exists_isBlockClass_lt_spectralRadius` — **the extraction** (for `A ≥ 0`, nonempty index
  type): every `t < ρ(A)` is below the radius of some block class.
* `Matrix.spectralRadius_eq_iSup_blockOn` — **the identity**, for `A ≥ 0` on a nonempty index
  type.
* `Matrix.exists_isBlockClass_spectralRadius_eq` — **attainment**, for `A ≥ 0` on a nonempty index
  type, whenever `ρ(A) > 0`.
* `Matrix.exists_uniform_bound_of_subinvariant` — for `M ≥ 0` strongly
  connected on a finite set `C`, three indices `R₀, S₁, S₂ ∈ C` and `q > 0`: one bound `b > 0`
  for every nonnegative `u` with `M^k·u ≤ u` on `C` for all `k`, `q·u S₁·u S₂ ≤ u R₀` and
  `u R₀ > 0`, valid at every index of `C`.
* `Matrix.not_isIrreducible_submatrix_singleton`, `Matrix.not_isBlockClass_singleton` — for a square
  real matrix with `A i i = 0`, neither the submatrix nor the block on `{i}` is irreducible.
* `Matrix.pow_submatrix_apply_of_forwardClosed`,
  `Matrix.stronglyConnectedOn_iff_isIrreducible_submatrix` — for a nonnegative matrix and a finite
  set `T` that no edge leaves, the powers of the submatrix on `T` are those of the matrix, and the
  matrix is strongly connected on `T` iff the submatrix on `T` is irreducible.
* `Matrix.exists_subharmonic_of_one_lt` — a nonnegative matrix of spectral radius above one has
  a nonzero vector `v ≥ 0` and `r > 1` with `r v ≤ A v`.
* `Matrix.exists_subharmonic_of_one_lt_blockOn` — a block of radius above one of a nonnegative
  matrix has a subharmonic vector of the whole matrix that vanishes off the block.
* `Matrix.exists_stronglyConnectedOn_blockOn_of_mulVec_pos` — for `M ≥ 0` and `d` positive
  somewhere with `M d > 0` on `{d > 0}`, a nonempty subset of `{d > 0}`, closed under successors
  in `{d > 0}`, on which the block of `M` is strongly connected.

## Modeling decisions

* `Matrix.IsBlockClass A C` says that the principal block on `C` is irreducible:
  `C` is nonempty and every ordered pair drawn from `C` — the diagonal included —
  is joined by a positive path **of the block itself**, i.e. one that never leaves
  `C`. No maximality is asked for, so a block class need not be a whole strongly
  connected component. A single coordinate carrying a self-loop is a block class; a single
  coordinate without one is not, its block being the zero matrix, which contributes radius `0`.
* Blocks are represented in two ways: zero-padded, `blockOn A C` on the full index type, and
  subtype-indexed, `A.submatrix (↑) (↑)` on a `Finset`. `Matrix.pow_submatrix_eq_pow_blockOn`
  shows they have the same powers on the block, so irreducibility transfers between them.
* `ρ` is the complex spectral radius of the entrywise complexification, valued in `ℝ≥0∞`; the
  supremum in the identity is the `ℝ≥0∞` supremum, and over an empty family it is `0`.
* The support lemmas for complex matrices carry the "no edge leaves `C`" condition as an
  identity on entries, with no sign hypothesis.

## Scope

* The identity is proved for entrywise-nonnegative real matrices on a nonempty index type only.
* Attainment is claimed only when `ρ(A) > 0`; when `ρ(A) = 0` there may be no block class at all.
* The block classes are not required to be maximal, and no Frobenius normal form or
  ordering of the classes is constructed here; the identity is a supremum over all
  irreducible principal blocks.
* The eigenvector of `Matrix.exists_blockOn_eigenvector` is an eigenvector of the padded block,
  not of `A`; its root `r` dominates the block's radius, and equality is not stated here.

## Implementation notes

Neither half uses a normal form: `≥` is entrywise monotonicity
(`Matrix.spectralRadius_blockOn_le`), and `≤` is an induction on the size of a set, splitting it
along a forward-closed subset (`Matrix.spectralRadius_eq_max_of_forwardClosed`).

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (1981),
§1.2 and §2.1.

## Tags

nonnegative matrix, spectral radius, strongly connected component, block matrix

-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Irreducible principal blocks -/

/-- `C` is a **block class** of `A`: the principal block on `C` is irreducible.
Concretely, `C` is nonempty and every ordered pair drawn from `C` is joined by a
positive path of `blockOn A C`, i.e. by a path that never leaves `C`. The
diagonal is included, so every coordinate of a block class lies on a cycle
inside it. -/
structure IsBlockClass (A : Matrix n n ℝ) (C : Set n) : Prop where
  /-- A block class is nonempty. -/
  nonempty : C.Nonempty
  /-- Every ordered pair of the class is joined by a path staying inside it. -/
  connected : StronglyConnectedOn (blockOn A C) C

/-! ## The subtype bridge -/

/-- **Zero padding is invisible to the powers.** Every entry of a power of the
subtype-indexed principal submatrix is the corresponding entry of the same power
of the zero-padded block: the padded matrix contributes nothing off the block,
so no intermediate coordinate of a path can leave it. -/
theorem pow_submatrix_eq_pow_blockOn (A : Matrix n n ℝ) (T : Finset n) :
    ∀ (k : ℕ) (a b : {x // x ∈ T}),
      ((A.submatrix ((↑) : {x // x ∈ T} → n) ((↑) : {x // x ∈ T} → n)) ^ k) a b
        = ((blockOn A (↑T : Set n)) ^ k) (a : n) (b : n) := by
  intro k
  induction k with
  | zero =>
      intro a b
      rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases h : a = b
      · rw [if_pos h, if_pos (congrArg Subtype.val h)]
      · rw [if_neg h, if_neg fun hh => h (Subtype.ext hh)]
  | succ k ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hrestrict :
          (∑ v : n, ((blockOn A (↑T : Set n)) ^ k) (a : n) v
              * blockOn A (↑T : Set n) v (b : n))
            = ∑ v ∈ T, ((blockOn A (↑T : Set n)) ^ k) (a : n) v
              * blockOn A (↑T : Set n) v (b : n) :=
        (Finset.sum_subset (Finset.subset_univ T) fun v _ hv => by
          rw [blockOn_of_notMem_left (by simpa using hv), mul_zero]).symm
      rw [hrestrict, ← Finset.sum_coe_sort T
        (fun v => ((blockOn A (↑T : Set n)) ^ k) (a : n) v
          * blockOn A (↑T : Set n) v (b : n))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih a c, Matrix.submatrix_apply,
        blockOn_of_mem (Finset.mem_coe.mpr c.2) (Finset.mem_coe.mpr b.2)]

/-- **A block class of a nonnegative matrix has an irreducible principal submatrix**, in the
subtype-indexed form taken by the Perron existence theorem `Matrix.exists_perron`. -/
theorem IsBlockClass.isIrreducible_submatrix {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {T : Finset n} (h : IsBlockClass A (↑T : Set n)) :
    Matrix.IsIrreducible
      (A.submatrix ((↑) : {x // x ∈ T} → n) ((↑) : {x // x ∈ T} → n)) := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos
    (A := A.submatrix ((↑) : {x // x ∈ T} → n) ((↑) : {x // x ∈ T} → n))
    fun a b => hA (a : n) (b : n)]
  intro a b
  obtain ⟨k, hk, hkp⟩ :=
    h.connected (a : n) (Finset.mem_coe.mpr a.2) (b : n) (Finset.mem_coe.mpr b.2)
  exact ⟨k, hk, by rw [pow_submatrix_eq_pow_blockOn A T k a b]; exact hkp⟩

/-! ## The Perron certificate of a block class -/

/-- **The Perron certificate of a block class.** For an entrywise nonnegative `A`, the principal
block on a block class carries a nonnegative eigenvector that is positive exactly on the class, at a
strictly positive root dominating the block's spectral radius.

The eigenvector is the Perron vector of the subtype-indexed submatrix, extended
by zero; the domination is the same vector extended by `1` instead, which is a
strictly positive Collatz–Wielandt test vector for the padded block. -/
theorem exists_blockOn_eigenvector {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {C : Set n} (h : IsBlockClass A C) :
    ∃ (v : n → ℝ) (r : ℝ), 0 < r ∧ (∀ i ∈ C, 0 < v i) ∧ (∀ i, i ∉ C → v i = 0) ∧
      (∀ i, (blockOn A C *ᵥ v) i = r * v i) ∧
      spectralRadius ℂ ((blockOn A C).map Complex.ofReal) ≤ ENNReal.ofReal r := by
  classical
  obtain ⟨c₀, hc₀⟩ := h.nonempty
  have hVne : Nonempty n := ⟨c₀⟩
  set T : Finset n := (Set.toFinite C).toFinset with hTdef
  have hTC : (↑T : Set n) = C := Set.Finite.coe_toFinset _
  have hmem : ∀ x : n, x ∈ T ↔ x ∈ C := fun x => by rw [← Finset.mem_coe, hTC]
  have hTne : Nonempty {x // x ∈ T} := ⟨⟨c₀, (hmem c₀).mpr hc₀⟩⟩
  have hirr := IsBlockClass.isIrreducible_submatrix hA (T := T) (by rwa [hTC])
  obtain ⟨z, r, hz, hr, heig, -⟩ := exists_perron hirr
  have hrow : ∀ u : n → ℝ, (∀ (i : n) (hi : i ∈ T), u i = z ⟨i, hi⟩) →
      ∀ (i : n) (hi : i ∈ T), (blockOn A C *ᵥ u) i = r * u i := by
    intro u hu i hi
    have h1 : (∑ j : n, blockOn A C i j * u j) = ∑ j ∈ T, blockOn A C i j * u j :=
      (Finset.sum_subset (Finset.subset_univ T) fun j _ hj => by
        rw [blockOn_of_notMem_right fun hC => hj ((hmem j).mpr hC), zero_mul]).symm
    have h2 : (∑ j ∈ T, blockOn A C i j * u j)
        = ∑ c : {x // x ∈ T},
          (A.submatrix ((↑) : {x // x ∈ T} → n) ((↑) : {x // x ∈ T} → n))
            ⟨i, hi⟩ c * z c := by
      rw [← Finset.sum_coe_sort T fun j => blockOn A C i j * u j]
      exact Finset.sum_congr rfl fun c _ => by
        rw [hu (c : n) c.2, Matrix.submatrix_apply,
          blockOn_of_mem ((hmem i).mp hi) ((hmem (c : n)).mp c.2)]
    rw [Matrix.mulVec_apply_eq_sum, h1, h2, ← Matrix.mulVec_apply_eq_sum, heig ⟨i, hi⟩,
      hu i hi]
  have hrow0 : ∀ (u : n → ℝ) (i : n), i ∉ T → (blockOn A C *ᵥ u) i = 0 := by
    intro u i hi
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [blockOn_of_notMem_left fun hC => hi ((hmem i).mpr hC), zero_mul]
  set v : n → ℝ := fun i => if hi : i ∈ T then z ⟨i, hi⟩ else 0 with hvdef
  have hvin : ∀ (i : n) (hi : i ∈ T), v i = z ⟨i, hi⟩ := fun i hi => by
    simp only [hvdef]; exact dif_pos hi
  have hvout : ∀ i : n, i ∉ T → v i = 0 := fun i hi => by
    simp only [hvdef]; exact dif_neg hi
  refine ⟨v, r, hr, fun i hi => by rw [hvin i ((hmem i).mpr hi)]; exact hz _,
    fun i hi => hvout i fun hT => hi ((hmem i).mp hT), fun i => ?_, ?_⟩
  · by_cases hi : i ∈ T
    · exact hrow v hvin i hi
    · rw [hrow0 v i hi, hvout i hi, mul_zero]
  · set w : n → ℝ := fun i => if hi : i ∈ T then z ⟨i, hi⟩ else 1 with hwdef
    have hwin : ∀ (i : n) (hi : i ∈ T), w i = z ⟨i, hi⟩ := fun i hi => by
      simp only [hwdef]; exact dif_pos hi
    have hwout : ∀ i : n, i ∉ T → w i = 1 := fun i hi => by
      simp only [hwdef]; exact dif_neg hi
    refine spectralRadius_le_of_mulVec_le (blockOn_nonneg hA C) (v := w) (fun i => ?_)
      hr.le fun i => ?_
    · by_cases hi : i ∈ T
      · rw [hwin i hi]; exact hz _
      · rw [hwout i hi]; exact one_pos
    · by_cases hi : i ∈ T
      · exact le_of_eq (hrow w hwin i hi)
      · rw [hrow0 w i hi, hwout i hi, mul_one]
        exact hr.le

/-! ## Every strict lower bound is some block's -/

/-- **The `≤` half of the identity.** If every irreducible principal block of a
nonnegative matrix has spectral radius at most `t`, so has the matrix. -/
theorem spectralRadius_le_of_forall_isBlockClass [Nonempty n] {A : Matrix n n ℝ}
    {t : ℝ≥0∞} (hA : ∀ i j, 0 ≤ A i j)
    (h : ∀ C : Set n, IsBlockClass A C →
      spectralRadius ℂ ((blockOn A C).map Complex.ofReal) ≤ t) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ t := by
  classical
  have key : ∀ (N : ℕ) (S : Set n), S.ncard ≤ N →
      spectralRadius ℂ ((blockOn A S).map Complex.ofReal) ≤ t := by
    intro N
    induction N with
    | zero =>
        intro S hS
        have hempty : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp (Nat.le_zero.mp hS)
        rw [hempty, blockOn_empty, spectralRadius_zero_map_ofReal]
        simp
    | succ N ih =>
        intro S hS
        rcases Set.eq_empty_or_nonempty S with rfl | ⟨i₀, hi₀⟩
        · rw [blockOn_empty, spectralRadius_zero_map_ofReal]; simp
        have hNnn : ∀ i j, 0 ≤ blockOn A S i j := blockOn_nonneg hA S
        by_cases hproper : ∃ i ∈ S, amplified (blockOn A S) ({i} : Set n) ≠ S
        · -- some coordinate's forward closure is a proper subset: split and recurse
          obtain ⟨i, hiS, hCne⟩ := hproper
          set C : Set n := amplified (blockOn A S) ({i} : Set n) with hCdef
          have hiC : i ∈ C := Or.inl rfl
          have hCS : C ⊆ S := by
            rintro v (hv | ⟨c, hc, hcv⟩)
            · rw [Set.eq_of_mem_singleton hv]; exact hiS
            · rw [Set.eq_of_mem_singleton hc] at hcv
              exact mem_of_reachable_blockOn hA hiS hcv
          have hfc : ForwardClosed (blockOn A S) C := forwardClosed_amplified hNnn _
          have hsplit := spectralRadius_eq_max_of_forwardClosed hNnn hfc
          have hb1 : blockOn (blockOn A S) C = blockOn A C := by
            rw [blockOn_blockOn, Set.inter_eq_right.mpr hCS]
          have hb2 : blockOn (blockOn A S) Cᶜ = blockOn A (S \ C) := by
            rw [blockOn_blockOn, Set.sdiff_eq]
          rw [hb1, hb2] at hsplit
          have hSfin : S.Finite := Set.toFinite S
          have hdiffne : S \ C ≠ S := by
            intro hh
            have hmem : i ∈ S \ C := by rw [hh]; exact hiS
            exact hmem.2 hiC
          have hlt1 : C.ncard < S.ncard :=
            Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hCS, hCne⟩) hSfin
          have hlt2 : (S \ C).ncard < S.ncard :=
            Set.ncard_lt_ncard
              (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, hdiffne⟩) hSfin
          rw [hsplit]
          exact max_le (ih C (by omega)) (ih (S \ C) (by omega))
        · -- no coordinate's forward closure is proper: `S` is a block class, or a lone sink
          have hall : ∀ i ∈ S, amplified (blockOn A S) ({i} : Set n) = S := by
            intro i hi
            by_contra hne
            exact hproper ⟨i, hi, hne⟩
          have hreach : ∀ j ∈ S, ∀ k ∈ S, j = k ∨ Reachable (blockOn A S) j k := by
            intro j hj k hk
            have hk' : k ∈ amplified (blockOn A S) ({j} : Set n) := by
              rw [hall j hj]; exact hk
            rcases hk' with h1 | ⟨c, hc, hck⟩
            · exact Or.inl (Set.eq_of_mem_singleton h1).symm
            · exact Or.inr (by rwa [Set.eq_of_mem_singleton hc] at hck)
          by_cases hlone : ∃ j ∈ S, ∀ m ∈ S, m = j
          · -- a lone coordinate: a block class exactly when it carries a self-loop
            obtain ⟨j, hj, hjall⟩ := hlone
            have hSj : S = {j} := Set.Subset.antisymm (fun x hx => hjall x hx) fun x hx => by
              rw [Set.eq_of_mem_singleton hx]; exact hj
            by_cases hloop : Reachable (blockOn A S) j j
            · refine h S ⟨⟨i₀, hi₀⟩, fun a ha b hb => ?_⟩
              rw [hSj] at ha hb
              rw [Set.eq_of_mem_singleton ha, Set.eq_of_mem_singleton hb]
              exact hloop
            · have hjj : blockOn A S j j = 0 :=
                le_antisymm (not_lt.mp fun hp => hloop (reachable_of_apply_pos hp)) (hNnn j j)
              have hzero : blockOn A S = 0 := by
                ext a b
                by_cases ha : a ∈ S
                · by_cases hb : b ∈ S
                  · rw [hSj] at ha hb
                    rw [Set.eq_of_mem_singleton ha, Set.eq_of_mem_singleton hb, hjj,
                      Matrix.zero_apply]
                  · rw [blockOn_of_notMem_right hb, Matrix.zero_apply]
                · rw [blockOn_of_notMem_left ha, Matrix.zero_apply]
              rw [hzero, spectralRadius_zero_map_ofReal]
              simp
          · -- at least two coordinates: every one of them lies on a cycle
            have hpair : ∀ j ∈ S, ∃ m ∈ S, m ≠ j := by
              intro j hj
              by_contra hno
              refine hlone ⟨j, hj, fun m hm => ?_⟩
              by_contra hmj
              exact hno ⟨m, hm, hmj⟩
            have hsc : StronglyConnectedOn (blockOn A S) S := by
              intro j hj k hk
              rcases hreach j hj k hk with rfl | hjk
              · obtain ⟨m, hm, hmj⟩ := hpair j hj
                have h1 : Reachable (blockOn A S) j m :=
                  (hreach j hj m hm).resolve_left fun hh => hmj hh.symm
                have h2 : Reachable (blockOn A S) m j :=
                  (hreach m hm j hj).resolve_left hmj
                exact Reachable.trans hNnn h1 h2
              · exact hjk
            exact h S ⟨⟨i₀, hi₀⟩, hsc⟩
  have hfull := key Set.univ.ncard Set.univ le_rfl
  rwa [blockOn_univ] at hfull

/-- **The extraction.** Any strict lower bound on the spectral radius of a
nonnegative matrix is already a strict lower bound on the spectral radius of one
of its irreducible principal blocks. -/
theorem exists_isBlockClass_lt_spectralRadius [Nonempty n] {A : Matrix n n ℝ}
    {t : ℝ≥0∞} (hA : ∀ i j, 0 ≤ A i j)
    (ht : t < spectralRadius ℂ (A.map Complex.ofReal)) :
    ∃ C : Set n, IsBlockClass A C ∧
      t < spectralRadius ℂ ((blockOn A C).map Complex.ofReal) := by
  by_contra hcon
  refine absurd (spectralRadius_le_of_forall_isBlockClass hA fun C hC => ?_) (not_le.mpr ht)
  by_contra hlt
  exact hcon ⟨C, hC, not_le.mp hlt⟩

/-- **The identity.** The spectral radius of a matrix with nonnegative entries is the supremum of
the spectral radii of its irreducible principal blocks. The supremum over no block class is `0`. -/
theorem spectralRadius_eq_iSup_blockOn [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal)
      = ⨆ C ∈ {C : Set n | IsBlockClass A C},
          spectralRadius ℂ ((blockOn A C).map Complex.ofReal) := by
  refine le_antisymm (spectralRadius_le_of_forall_isBlockClass hA fun C hC => ?_)
    (iSup₂_le fun C _ => spectralRadius_blockOn_le hA C)
  exact le_iSup₂ (f := fun C (_ : C ∈ {C : Set n | IsBlockClass A C}) =>
    spectralRadius ℂ ((blockOn A C).map Complex.ofReal)) C hC

/-- **Attainment.** A nonnegative matrix with nonzero spectral radius has an
irreducible principal block realising it exactly. -/
theorem exists_isBlockClass_spectralRadius_eq [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hpos : 0 < spectralRadius ℂ (A.map Complex.ofReal)) :
    ∃ C : Set n, IsBlockClass A C ∧
      spectralRadius ℂ ((blockOn A C).map Complex.ofReal)
        = spectralRadius ℂ (A.map Complex.ofReal) := by
  classical
  obtain ⟨C₀, hC₀, -⟩ := exists_isBlockClass_lt_spectralRadius hA hpos
  obtain ⟨C, hC, hmax⟩ := Set.exists_max_image {C : Set n | IsBlockClass A C}
    (fun C => spectralRadius ℂ ((blockOn A C).map Complex.ofReal))
    (Set.toFinite _) ⟨C₀, hC₀⟩
  refine ⟨C, hC, le_antisymm (spectralRadius_blockOn_le hA C) ?_⟩
  by_contra hlt
  obtain ⟨C', hC', hC'lt⟩ := exists_isBlockClass_lt_spectralRadius hA (not_le.mp hlt)
  exact absurd (hmax C' hC') (not_le.mpr hC'lt)

/-! ### Powers of a block over an arbitrary field, from a support hypothesis -/

/-- **Starting inside a set no edge leaves, no power reaches outside it.** The complex
counterpart of the real forward-closure argument; positivity plays no role, the support
hypothesis is carried as an identity. -/
theorem pow_apply_eq_zero_of_notMem_of_support {U : Matrix n n ℂ} {C : Finset n}
    (hsupp : ∀ T ∈ C, ∀ S ∉ C, U T S = 0) :
    ∀ (k : ℕ) {T : n}, T ∈ C → ∀ {S : n}, S ∉ C → (U ^ k) T S = 0 := by
  intro k
  induction k with
  | zero =>
      intro T hT S hS
      rw [pow_zero, Matrix.one_apply, if_neg (show ¬ T = S from fun h => hS (h ▸ hT))]
  | succ k ih =>
      intro T hT S hS
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun T' _ => ?_
      by_cases h : T' ∈ C
      · rw [hsupp T' h S hS, mul_zero]
      · rw [ih hT h, zero_mul]

/-- **Zero padding is invisible to the powers of a principal submatrix on a set no edge
leaves.** -/
theorem pow_submatrix_apply_of_support {U : Matrix n n ℂ} {C : Finset n}
    (hsupp : ∀ T ∈ C, ∀ S ∉ C, U T S = 0) (k : ℕ) (T S : {x // x ∈ C}) :
    ((U.submatrix ((↑) : {x // x ∈ C} → n) ((↑) : {x // x ∈ C} → n)) ^ k) T S = (U ^ k) ↑T ↑S := by
  induction k generalizing T S with
  | zero => simp only [pow_zero, Matrix.one_apply, Subtype.coe_inj]
  | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hR : (∑ T' : n, (U ^ k) ↑T T' * U T' ↑S)
          = ∑ T' ∈ C, (U ^ k) ↑T T' * U T' ↑S := by
        refine (Finset.sum_subset (Finset.subset_univ C) ?_).symm
        intro T' _ hT'
        rw [pow_apply_eq_zero_of_notMem_of_support hsupp k T.2 hT', zero_mul]
      rw [hR, ← Finset.sum_coe_sort C fun T' : n => (U ^ k) ↑T T' * U T' ↑S]
      exact Finset.sum_congr rfl fun T' _ => by rw [ih, Matrix.submatrix_apply]

/-! ### Subharmonic vectors above radius one, and closed strongly connected sets -/

/-- **A nonnegative matrix of spectral radius above one has a nonnegative subharmonic vector with
ratio above one**: `r·v ≤ A·v` with `r > 1`, `v ≥ 0`, `v ≠ 0` (the Perron vector of an irreducible
principal block realising a radius above one). -/
theorem exists_subharmonic_of_one_lt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h : 1 < spectralRadius ℂ (A.map Complex.ofReal)) :
    ∃ v : n → ℝ, ∃ r : ℝ, 1 < r ∧ (∀ i, 0 ≤ v i) ∧ (∃ i, 0 < v i) ∧
      ∀ i, r * v i ≤ (A *ᵥ v) i := by
  obtain ⟨C, hC, hlt⟩ := Matrix.exists_isBlockClass_lt_spectralRadius hA h
  obtain ⟨v, r, -, hvpos, hvzero, heig, hle⟩ := Matrix.exists_blockOn_eigenvector hA hC
  have hr1 : 1 < r := ENNReal.one_lt_ofReal.1 (lt_of_lt_of_le hlt hle)
  have hv : ∀ i, 0 ≤ v i := fun i => by
    by_cases hi : i ∈ C
    · exact (hvpos i hi).le
    · rw [hvzero i hi]
  obtain ⟨i₀, hi₀⟩ := hC.nonempty
  refine ⟨v, r, hr1, hv, ⟨i₀, hvpos i₀ hi₀⟩, fun i => ?_⟩
  rw [← heig i]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Matrix.blockOn_le hA C i j) (hv j)

/-- **A subharmonic vector on a block of radius above one.** If the block of a nonnegative matrix
`M` on a set `C` has spectral radius above one, there are `r > 1` and a vector `v ≥ 0`, zero off
`C` and positive somewhere, with `r v ≤ M v`. -/
theorem exists_subharmonic_of_one_lt_blockOn {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (hρ : 1 < spectralRadius ℂ ((M.blockOn C).map Complex.ofReal)) :
    ∃ v : V → ℝ, ∃ r : ℝ, 1 < r ∧ (∀ i, 0 ≤ v i) ∧ (∃ i, 0 < v i) ∧ (∀ i, i ∉ C → v i = 0) ∧
      ∀ i, r * v i ≤ (M *ᵥ v) i := by
  have hne : Nonempty V := by
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [spectrum.SpectralRadius.of_subsingleton] at hρ
      exact absurd hρ (not_lt.2 bot_le)
    · exact hV
  obtain ⟨v, r, hr1, hv0, hvne, hrv⟩ :=
    exists_subharmonic_of_one_lt (Matrix.blockOn_nonneg hM C) hρ
  have hvoff : ∀ i, i ∉ C → v i = 0 := by
    intro i hiC
    refine le_antisymm (not_lt.1 fun hi => ?_) (hv0 i)
    have hz : (M.blockOn C *ᵥ v) i = 0 := Finset.sum_eq_zero fun j _ => by
      change M.blockOn C i j * v j = 0
      rw [Matrix.blockOn_of_notMem_left hiC, zero_mul]
    have h := hrv i
    rw [hz] at h
    exact absurd h (not_le.2 (mul_pos (one_pos.trans hr1) hi))
  exact ⟨v, r, hr1, hv0, hvne, hvoff, fun i => (hrv i).trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (Matrix.blockOn_le hM C i j) (hv0 j))⟩

/-- **A strongly connected set closed under the successors in the support.** Let `M ≥ 0` and let
`d` be positive somewhere, with `(M d)(i) > 0` wherever `d(i) > 0`. Then there is a nonempty set
`K` of indices with `d > 0` that contains every successor `j`, with `d(j) > 0`, of its members,
and on which the block of `M` is strongly connected. -/
theorem exists_stronglyConnectedOn_blockOn_of_mulVec_pos {M : Matrix n n ℝ} {d : n → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hne : ∃ i, 0 < d i) (hsucc : ∀ i, 0 < d i → 0 < (M *ᵥ d) i) :
    ∃ K : Finset n, K.Nonempty ∧ (∀ i ∈ K, 0 < d i) ∧
      (∀ i ∈ K, ∀ j, 0 < d j → 0 < M i j → j ∈ K) ∧
      StronglyConnectedOn (blockOn M (↑K : Set n)) (↑K : Set n) := by
  classical
  set U : Finset n := Finset.univ.filter fun S => 0 < d S with hUdef
  have hmemU : ∀ S, S ∈ U ↔ 0 < d S := fun S => by simp [hUdef]
  -- a smallest nonempty set of indices with `d > 0` closed under successors with `d > 0`
  let FC : Finset n → Prop := fun T =>
    T.Nonempty ∧ T ⊆ U ∧ ∀ i ∈ T, ∀ j ∈ U, 0 < M i j → j ∈ T
  have hFCU : FC U :=
    ⟨hne.imp fun i hi => (hmemU i).mpr hi, subset_rfl, fun _ _ j hj _ => hj⟩
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image (Finset.univ.filter FC) Finset.card
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hFCU⟩⟩
  have hK : FC K := (Finset.mem_filter.mp hKmem).2
  have hKmin' : ∀ T, FC T → K.card ≤ T.card := fun T hT =>
    hKmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)
  have hKU : ∀ i ∈ K, i ∈ U := fun i hi => hK.2.1 hi
  -- the set is strongly connected
  have hconn : StronglyConnectedOn (blockOn M (↑K : Set n)) (↑K : Set n) := by
    intro i hi j hj
    rw [Finset.mem_coe] at hi hj
    set T := K.filter fun k => Reachable (blockOn M (↑K : Set n)) i k with hTdef
    have hTK : T ⊆ K := Finset.filter_subset _ _
    have hT : FC T := by
      refine ⟨?_, hTK.trans hK.2.1, ?_⟩
      · have hlt : ∑ _k : n, (0 : ℝ) < ∑ k, M i k * d k := by
          rw [Finset.sum_const_zero, ← Matrix.mulVec_apply_eq_sum]
          exact hsucc i ((hmemU i).mp (hKU i hi))
        obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt hlt
        obtain ⟨hMk, hdk⟩ := (Real.mul_pos_iff_of_nonneg (hM i k)).mp hk
        have hkU : k ∈ U := (hmemU k).mpr hdk
        have hkK : k ∈ K := hK.2.2 i hi k hkU hMk
        refine ⟨k, Finset.mem_filter.mpr ⟨hkK, reachable_of_apply_pos ?_⟩⟩
        rwa [blockOn_of_mem (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hkK)]
      · intro k hk l hlU hkl
        obtain ⟨hkK, hik⟩ := Finset.mem_filter.mp hk
        have hlK : l ∈ K := hK.2.2 k hkK l hlU hkl
        refine Finset.mem_filter.mpr ⟨hlK, Reachable.trans (blockOn_nonneg hM _) hik
          (reachable_of_apply_pos ?_)⟩
        rwa [blockOn_of_mem (Finset.mem_coe.mpr hkK) (Finset.mem_coe.mpr hlK)]
    have hTeq : T = K := Finset.eq_of_subset_of_card_le hTK (hKmin' T hT)
    have hjT : j ∈ T := by rw [hTeq]; exact hj
    exact (Finset.mem_filter.mp hjT).2
  exact ⟨K, hK.1, fun i hi => (hmemU i).mp (hKU i hi),
    fun i hi j hj h => hK.2.2 i hi j ((hmemU j).mpr hj) h, hconn⟩

end Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A uniform ceiling for a supersolution with a quadratic surplus** on a strongly connected
block: the surplus at one index bounds the value there, and strong connectivity carries the bound to
every index of the block. The ceiling depends only on the matrix, the block, the three indices and
the surplus constant. Here `M` has nonnegative entries and is strongly connected on the block `C`,
`R₀, S₁, S₂` lie in `C`, `q > 0`, and `u ≥ 0` has `M^k·u ≤ u` on `C` for every `k`,
`q·u S₁·u S₂ ≤ u R₀` and `u R₀ > 0`. -/
theorem exists_uniform_bound_of_subinvariant {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {C :
    Finset V}
    (hconn : M.StronglyConnectedOn ((C : Finset V) : Set V)) {R₀ S₁ S₂ : V} (hR₀ : R₀ ∈ C)
    (hS₁ : S₁ ∈ C) (hS₂ : S₂ ∈ C) {q : ℝ} (hq : 0 < q) :
    ∃ b : ℝ, 0 < b ∧ ∀ u : V → ℝ, (∀ T, 0 ≤ u T) →
      (∀ (k : ℕ), ∀ R ∈ C, (M ^ k *ᵥ u) R ≤ u R) → q * (u S₁ * u S₂) ≤ u R₀ → 0 < u R₀ →
        ∀ R ∈ C, u R ≤ b := by
  classical
  obtain ⟨k₁, -, hk₁⟩ := hconn S₁ (Finset.mem_coe.2 hS₁) R₀ (Finset.mem_coe.2 hR₀)
  obtain ⟨k₂, -, hk₂⟩ := hconn S₂ (Finset.mem_coe.2 hS₂) R₀ (Finset.mem_coe.2 hR₀)
  have hex : ∀ R : V, ∃ k : ℕ, R ∈ C → 0 < (M ^ k) R₀ R := by
    intro R
    by_cases hR : R ∈ C
    · obtain ⟨k, -, hk⟩ := hconn R₀ (Finset.mem_coe.2 hR₀) R (Finset.mem_coe.2 hR)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose kk hkk using hex
  have hd : 0 < C.inf' ⟨R₀, hR₀⟩ (fun R => (M ^ kk R) R₀ R) :=
    (Finset.lt_inf'_iff ⟨R₀, hR₀⟩).2 fun R hR => hkk R hR
  refine ⟨(1 / (q * ((M ^ k₁) S₁ R₀ * (M ^ k₂) S₂ R₀)))
      / C.inf' ⟨R₀, hR₀⟩ (fun R => (M ^ kk R) R₀ R),
    div_pos (div_pos one_pos (mul_pos hq (mul_pos hk₁ hk₂))) hd, ?_⟩
  intro u hu0 hiter hbr hpos R hR
  have h1 : (M ^ k₁) S₁ R₀ * u R₀ ≤ u S₁ :=
    le_trans (Finset.single_le_sum (f := fun T : V => (M ^ k₁) S₁ T * u T)
      (fun T _ => mul_nonneg (Matrix.pow_apply_nonneg hMnn k₁ S₁ T) (hu0 T)) (Finset.mem_univ R₀))
      (hiter k₁ S₁ hS₁)
  have h2 : (M ^ k₂) S₂ R₀ * u R₀ ≤ u S₂ :=
    le_trans (Finset.single_le_sum (f := fun T : V => (M ^ k₂) S₂ T * u T)
      (fun T _ => mul_nonneg (Matrix.pow_apply_nonneg hMnn k₂ S₂ T) (hu0 T)) (Finset.mem_univ R₀))
      (hiter k₂ S₂ hS₂)
  have hprodge : ((M ^ k₁) S₁ R₀ * u R₀) * ((M ^ k₂) S₂ R₀ * u R₀) ≤ u S₁ * u S₂ :=
    mul_le_mul h1 h2 (mul_nonneg hk₂.le (hu0 R₀)) (hu0 S₁)
  have hsq : q * ((M ^ k₁) S₁ R₀ * (M ^ k₂) S₂ R₀) * (u R₀ * u R₀) ≤ u R₀ := by
    have := mul_le_mul_of_nonneg_left hprodge hq.le
    nlinarith
  have hR₀le : u R₀ ≤ 1 / (q * ((M ^ k₁) S₁ R₀ * (M ^ k₂) S₂ R₀)) := by
    rw [le_div_iff₀ (mul_pos hq (mul_pos hk₁ hk₂))]
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith
  have hupper : (M ^ kk R) R₀ R * u R ≤ u R₀ :=
    le_trans (Finset.single_le_sum (f := fun T : V => (M ^ kk R) R₀ T * u T)
      (fun T _ => mul_nonneg (Matrix.pow_apply_nonneg hMnn (kk R) R₀ T) (hu0 T))
      (Finset.mem_univ R)) (hiter (kk R) R₀ hR₀)
  have hdle : C.inf' ⟨R₀, hR₀⟩ (fun R => (M ^ kk R) R₀ R) ≤ (M ^ kk R) R₀ R :=
    Finset.inf'_le _ hR
  rw [le_div_iff₀ hd]
  nlinarith [hu0 R]

/-- **The principal submatrix on an index without a loop is not irreducible**: for a square real
matrix with `A i i = 0`, the submatrix on the row and column of `i` is not irreducible. -/
theorem not_isIrreducible_submatrix_singleton {n : Type*}
    {A : Matrix n n ℝ} {i : n} (h : A i i = 0) :
    ¬ (A.submatrix ((↑) : {x // x ∈ ({i} : Finset n)} → n)
      ((↑) : {x // x ∈ ({i} : Finset n)} → n)).IsIrreducible := by
  have : Subsingleton {x // x ∈ ({i} : Finset n)} :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩
  exact not_isIrreducible_of_subsingleton (i := ⟨i, Finset.mem_singleton_self i⟩) h

/-- **An index without a loop is not a block class**: for a square real matrix with `A i i = 0`,
the principal block on `{i}` is not irreducible. -/
theorem not_isBlockClass_singleton {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {i : n} (h : A i i = 0) : ¬ IsBlockClass A {i} :=
  fun hA => not_reachable_blockOn_singleton h (hA.connected i rfl i rfl)

/-- **Powers of a principal submatrix on a set no edge leaves**: for a nonnegative matrix `A` and a
finite set `T` that no edge of `A` leaves, the entries on `T` of the powers of `A` are those of the
powers of the submatrix on `T`. -/
theorem pow_submatrix_apply_of_forwardClosed {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {T : Finset n}
    (hT : ForwardClosed A (T : Set n)) (k : ℕ) (a b : {x // x ∈ T}) :
    ((A.submatrix ((↑) : {x // x ∈ T} → n) ((↑) : {x // x ∈ T} → n)) ^ k) a b =
      (A ^ k) (a : n) (b : n) := by
  induction k generalizing b with
  | zero => simp only [pow_zero, one_apply, Subtype.coe_inj]
  | succ k ih =>
    have hoff : ∀ v ∈ Finset.univ, v ∉ T → (A ^ k) (a : n) v * A v (b : n) = 0 := fun v _ hv => by
      rw [((pow_apply_nonneg hA k (a : n) v).eq_or_lt.resolve_right fun h =>
        hv (Finset.mem_coe.1 (hT.mem_of_pow_pos hA k (Finset.mem_coe.2 a.2) h))).symm, zero_mul]
    rw [pow_succ, pow_succ, mul_apply, mul_apply,
      ← Finset.sum_subset (Finset.subset_univ T) hoff,
      ← Finset.sum_coe_sort T fun v => (A ^ k) (a : n) v * A v (b : n)]
    exact Finset.sum_congr rfl fun c _ => by rw [ih c, submatrix_apply]

/-- **Irreducible on a set no edge leaves means an irreducible principal submatrix**: for a
nonnegative matrix `A` and a finite set `T` of indices that no edge of `A` leaves, every ordered
pair drawn from `T` is joined by a nonempty path of `A` iff the submatrix of `A` on the rows and
columns of `T` is irreducible. -/
theorem stronglyConnectedOn_iff_isIrreducible_submatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {T : Finset n}
    (hT : ForwardClosed A (T : Set n)) :
    StronglyConnectedOn A (T : Set n) ↔
      (A.submatrix ((↑) : {x // x ∈ T} → n) ((↑) : {x // x ∈ T} → n)).IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos
    (A := A.submatrix ((↑) : {x // x ∈ T} → n) ((↑) : {x // x ∈ T} → n))
    fun a b => hA (a : n) (b : n)]
  simp only [pow_submatrix_apply_of_forwardClosed hA hT]
  exact ⟨fun h a b => h a a.2 b b.2, fun h i hi j hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩

end Matrix

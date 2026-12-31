/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.RationalRadiusCertificates

/-!
# Rational certificates for a real spectral radius at most one, and above one

For a square matrix `M` of nonnegative rationals, read in `ℝ`, both "the real spectral radius is
at most one" and its negation have certificates made of finitely many rationals and naturals.

* At most one: a positive rational vector `y` and a level `ℓ` on the indices that never rises
  along a positive entry, such that at every row the sum of `M i j * y j` over the indices `j` of
  the level of `i` is at most `y i`. A class of the matrix lies inside one level, so the vector
  is subinvariant on every class; conversely the level "number of indices reachable from `i`,
  `i` included" separates the classes, and every class carries a positive rational subinvariant
  vector: below one by the rational solution of `y = 1 + M y`, at one by a rational vector of the
  kernel of `1 - M` on the class, a multiple of the Perron vector.
* Above one: a rational `s` with `0 < s < 1` such that `s • M` does not have spectral radius
  below one.

## Main results

* `Matrix.exists_rat_pos_mulVec_le_of_isIrreducible` — an irreducible matrix of nonnegative
  rationals of real spectral radius at most one has a positive rational vector `u` with
  `M u ≤ u`.
* `Matrix.exists_rat_subinvariant_of_isClass` — on a class of component radius at most one,
  a rational vector positive on the class and subinvariant on its block.
* `Matrix.realRadius_ratCast_le_one_iff_exists_level` — the real spectral radius is at most one
  exactly when a positive rational vector and a level certify it as above.
* `Matrix.one_lt_realRadius_ratCast_iff` — the real spectral radius exceeds one exactly when some
  rational `s` with `0 < s < 1` leaves `s • M` without spectral radius below one.

## Modeling decisions

* The matrix has rational entries, nonnegative, and is read in `ℝ` entrywise; the radius is the
  library's `Matrix.realRadius`, and spectral radii in the second criterion are read in `ℂ`
  through `ℝ`, the form of `Matrix.spectralRadius_ratCast_lt_one_iff_exists_pos`.
* Classes are the library's `Matrix.IsClass` (maximal sets of mutually reachable indices along
  nonempty paths). The level is an arbitrary natural number per index, part of the certificate.

## Scope

* No bound on the size of a certificate is stated here.
* Only matrices of rationals are treated; nothing here concerns irrational entries.

## Tags

spectral radius, rational certificate, subinvariant vector, Perron vector, class
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **An irreducible rational matrix of radius at most one has a positive rational subinvariant
vector.** By the Perron vector the radius is attained; below one the rational solution of
`u = 1 + N u` serves, at one a rational vector of the kernel of `1 - N`. -/
theorem exists_rat_pos_mulVec_le_of_isIrreducible [Nonempty n] (N : Matrix n n ℚ)
    (hN : ∀ i j, 0 ≤ N i j) (hirr : (N.map ((↑) : ℚ → ℝ)).IsIrreducible)
    (hρ : (N.map ((↑) : ℚ → ℝ)).realRadius ≤ 1) :
    ∃ u : n → ℚ, (∀ i, 0 < u i) ∧ ∀ i, N.mulVec u i ≤ u i := by
  set S := N.map ((↑) : ℚ → ℝ) with hS
  have hS0 : ∀ i j, 0 ≤ S i j := fun i j ↦ by simp [hS, hN i j]
  obtain ⟨z, r, hz, hr, hzr, -⟩ := exists_perron hirr
  have hrad : S.realRadius = r := realRadius_eq_of_mulVec_eq hS0 hz hr.le hzr
  rcases (hrad ▸ hρ).lt_or_eq with hlt | heq
  · obtain ⟨y, hy, hyeq⟩ := (spectralRadius_ratCast_lt_one_iff_exists_pos N hN).1
      ((realRadius_lt_one_iff S).1 (hrad ▸ hlt))
    refine ⟨y, hy, fun i ↦ ?_⟩
    have := congrFun hyeq i
    simp only [Pi.add_apply, Pi.one_apply] at this
    linarith
  · subst heq
    have hker : (1 - S).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨z, fun h0 ↦ (hz (Classical.arbitrary n)).ne' (congrFun h0 _), ?_⟩
      funext i
      simp [Matrix.sub_mulVec, hzr i]
    have hmap : (1 - S) = (Rat.castHom ℝ).mapMatrix (1 - N) := by
      ext i j
      simp [hS, Matrix.one_apply]
      split_ifs <;> simp
    rw [hmap, ← RingHom.map_det, map_eq_zero_iff _ (Rat.castHom ℝ).injective] at hker
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hker
    have hNw : N.mulVec w = w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
      exact hw.symm
    have hSw : ∀ i, S.mulVec (fun j ↦ (w j : ℝ)) i = 1 * (w i : ℝ) := by
      intro i
      rw [hS, map_ratCast_mulVec, hNw, one_mul]
    obtain ⟨t, ht⟩ := hirr.eq_smul hz (fun i ↦ hzr i) hSw
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hw0 (funext fun i ↦ by exact_mod_cast (ht i).trans (zero_mul _))
    rcases ht0.lt_or_gt with htn | htp
    · refine ⟨-w, fun i ↦ ?_, fun i ↦ ?_⟩
      · have h := ht i
        have : (0 : ℝ) < -(w i : ℝ) := by nlinarith [hz i]
        exact_mod_cast (show (0 : ℝ) < ((-w i : ℚ) : ℝ) by push_cast; exact this)
      · rw [Matrix.mulVec_neg, hNw]
    · refine ⟨w, fun i ↦ ?_, fun i ↦ by rw [hNw]⟩
      have h := ht i
      have : (0 : ℝ) < (w i : ℝ) := by rw [h]; exact mul_pos htp (hz i)
      exact_mod_cast this

/-- **A class of component radius at most one carries a positive rational subinvariant vector.** The
vector is positive on the class `C` and `∑_{j ∈ C} M i j * w j ≤ w i` at every `i ∈ C`. Here `M` is
a matrix of nonnegative rationals and `C` a class of its real cast. -/
theorem exists_rat_subinvariant_of_isClass (M : Matrix n n ℚ) (hM : ∀ i j, 0 ≤ M i j)
    {C : Finset n} (hC : (M.map ((↑) : ℚ → ℝ)).IsClass ↑C)
    (hρ : (M.map ((↑) : ℚ → ℝ)).componentRadius C ≤ 1) :
    ∃ w : n → ℚ, (∀ i ∈ C, 0 < w i) ∧ ∀ i ∈ C, ∑ j ∈ C, M i j * w j ≤ w i := by
  set A := M.map ((↑) : ℚ → ℝ) with hAdef
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by simp [hAdef, hM i j]
  have hirr := (hC.isBlockClass hA).isIrreducible_submatrix hA
  obtain ⟨c, hc⟩ := hC.nonempty
  have : Nonempty C := ⟨⟨c, hc⟩⟩
  set N : Matrix C C ℚ := M.submatrix Subtype.val Subtype.val
  have hrad : (N.map ((↑) : ℚ → ℝ)).realRadius ≤ 1 := by
    have h := componentRadius_eq_of_equiv A (A.submatrix Subtype.val Subtype.val) C
      Finset.univ (Equiv.subtypeUnivEquiv Finset.mem_univ).symm (fun i j ↦ rfl)
    rw [componentRadius, Finset.coe_univ, blockOn_univ] at h
    exact h ▸ hρ
  obtain ⟨u, hu, hNu⟩ :=
    exists_rat_pos_mulVec_le_of_isIrreducible N (fun i j ↦ hM _ _) hirr hrad
  refine ⟨fun i ↦ if h : i ∈ C then u ⟨i, h⟩ else 1, fun i hi ↦ by simp [hi, hu], ?_⟩
  intro i hi
  dsimp only
  rw [dif_pos hi, ← Finset.sum_coe_sort C]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) (hNu ⟨i, hi⟩)
  simp [N, j.2]

/-- Along a path of positive entries a level that never rises along a positive entry does not rise:
for a nonnegative `A`, a positive entry of `A ^ k` at `(i, j)` gives `ℓ j ≤ ℓ i`. -/
theorem le_of_pow_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (ℓ : n → ℕ)
    (hℓ : ∀ i j, 0 < A i j → ℓ j ≤ ℓ i) (k : ℕ) {i j : n} (h : 0 < (A ^ k) i j) :
    ℓ j ≤ ℓ i := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · exact hij ▸ le_rfl
    · exact (lt_irrefl _ h).elim
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ ↦ (0 : ℝ))
      (by simpa using h)
    have h1 : 0 < (A ^ k) i c := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hc with h' | h'
      · exact h'.1
      · exact absurd h'.1 (not_lt.2 (Matrix.pow_apply_nonneg hA k i c))
    have h2 : 0 < A c j := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hc with h' | h'
      · exact h'.2
      · exact absurd h'.2 (not_lt.2 (hA c j))
    exact (hℓ c j h2).trans (ih h1)

/-- **The real spectral radius is at most one exactly when a rational vector and a level
certify it.** For a matrix `M` of nonnegative rationals: a vector `y` of positive rationals and
a level `ℓ` that never rises along a positive entry, with `∑ M i j * y j ≤ y i` at every row,
the sum over the indices `j` of the level of `i`. -/
theorem realRadius_ratCast_le_one_iff_exists_level (M : Matrix n n ℚ) (hM : ∀ i j, 0 ≤ M i j) :
    (M.map ((↑) : ℚ → ℝ)).realRadius ≤ 1 ↔
      ∃ (y : n → ℚ) (ℓ : n → ℕ), (∀ i, 0 < y i) ∧ (∀ i j, 0 < M i j → ℓ j ≤ ℓ i) ∧
        ∀ i, ∑ j ∈ Finset.univ.filter (fun j ↦ ℓ j = ℓ i), M i j * y j ≤ y i := by
  set A := M.map ((↑) : ℚ → ℝ) with hAdef
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by simp [hAdef, hM i j]
  have hApos : ∀ i j, 0 < A i j ↔ 0 < M i j := fun i j ↦ by simp [hAdef]
  have hreach : ∀ (ℓ : n → ℕ), (∀ i j, 0 < M i j → ℓ j ≤ ℓ i) →
      ∀ i j, A.Reachable i j → ℓ j ≤ ℓ i := by
    rintro ℓ hℓ i j ⟨k, -, hk⟩
    exact le_of_pow_apply_pos hA ℓ (fun a b h ↦ hℓ a b ((hApos a b).1 h)) k hk
  constructor
  · intro hρ
    classical
    have hcls : ∀ K : Finset n, ∃ w : n → ℚ, A.IsClass ↑K →
        (∀ i ∈ K, 0 < w i) ∧ ∀ i ∈ K, ∑ j ∈ K, M i j * w j ≤ w i := by
      intro K
      by_cases hK : A.IsClass ↑K
      · obtain ⟨w, hw⟩ := exists_rat_subinvariant_of_isClass M hM hK
          ((componentRadius_le_realRadius hA K).trans hρ)
        exact ⟨w, fun _ ↦ hw⟩
      · exact ⟨0, fun h ↦ (hK h).elim⟩
    choose W hW using hcls
    set K : n → Finset n := fun i ↦ Finset.univ.filter fun v ↦ A.Reachable i v ∧ A.Reachable v i
      with hKdef
    set R : n → Finset n := fun i ↦ Finset.univ.filter fun v ↦ v = i ∨ A.Reachable i v
      with hRdef
    have hmemK : ∀ i v, v ∈ K i ↔ A.Reachable i v ∧ A.Reachable v i := fun i v ↦ by simp [hKdef]
    have hKcls : ∀ i, A.Reachable i i → A.IsClass ↑(K i) := by
      intro i hii
      refine ⟨⟨i, (hmemK i i).2 ⟨hii, hii⟩⟩, fun a ha b hb ↦ ?_,
        fun v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩ ↦ ?_⟩
      · rw [Finset.mem_coe, hmemK] at ha hb
        exact Reachable.trans hA ha.2 hb.1
      · rw [Finset.mem_coe, hmemK] at hc hc' ⊢
        exact ⟨Reachable.trans hA hc'.1 hcv, Reachable.trans hA hvc hc.2⟩
    have hRsub : ∀ i j, 0 < M i j → R j ⊆ R i := by
      intro i j hij v hv
      have h1 : A.Reachable i j := reachable_of_apply_pos ((hApos i j).2 hij)
      simp only [hRdef, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with rfl | hv
      · exact Or.inr h1
      · exact Or.inr (Reachable.trans hA h1 hv)
    have hsame : ∀ i j, 0 < M i j → (R j).card = (R i).card →
        A.Reachable i j ∧ A.Reachable j i := by
      intro i j hij hc
      have hR : R j = R i := Finset.eq_of_subset_of_card_le (hRsub i j hij) hc.ge
      have h1 : A.Reachable i j := reachable_of_apply_pos ((hApos i j).2 hij)
      have hi : i ∈ R j := hR ▸ (by simp [hRdef])
      simp only [hRdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with rfl | h
      · exact ⟨h1, h1⟩
      · exact ⟨h1, h⟩
    have hKeq : ∀ i j, A.Reachable i j → A.Reachable j i → K j = K i := by
      intro i j h1 h2
      ext v
      rw [hmemK, hmemK]
      exact ⟨fun h ↦ ⟨Reachable.trans hA h1 h.1, Reachable.trans hA h.2 h2⟩,
        fun h ↦ ⟨Reachable.trans hA h2 h.1, Reachable.trans hA h.2 h1⟩⟩
    refine ⟨fun i ↦ if A.Reachable i i then W (K i) i else 1, fun i ↦ (R i).card, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with h
      · exact (hW _ (hKcls i h)).1 i ((hmemK i i).2 ⟨h, h⟩)
      · exact one_pos
    · exact fun i j hij ↦ Finset.card_le_card (hRsub i j hij)
    · intro i
      dsimp only
      by_cases hii : A.Reachable i i
      · rw [if_pos hii]
        have hWi := hW _ (hKcls i hii)
        calc ∑ j ∈ Finset.univ.filter (fun j ↦ (R j).card = (R i).card),
              M i j * (if A.Reachable j j then W (K j) j else 1)
            = ∑ j ∈ Finset.univ.filter (fun j ↦ (R j).card = (R i).card),
                if j ∈ K i then M i j * W (K i) j else 0 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rcases (hM i j).lt_or_eq with hpos | hzero
              · obtain ⟨h1, h2⟩ := hsame i j hpos (Finset.mem_filter.1 hj).2
                rw [if_pos (Reachable.trans hA h2 h1), hKeq i j h1 h2,
                  if_pos ((hmemK i j).2 ⟨h1, h2⟩)]
              · rw [← hzero]
                simp
          _ ≤ ∑ j, if j ∈ K i then M i j * W (K i) j else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun j _ _ ↦ ?_
              split_ifs with hj
              · exact mul_nonneg (hM i j) (hWi.1 j hj).le
              · exact le_rfl
          _ = ∑ j ∈ K i, M i j * W (K i) j := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ ≤ W (K i) i := hWi.2 i ((hmemK i i).2 ⟨hii, hii⟩)
      · rw [if_neg hii]
        refine (Finset.sum_eq_zero fun j hj ↦ ?_).le.trans zero_le_one
        rcases (hM i j).lt_or_eq with hpos | hzero
        · obtain ⟨h1, h2⟩ := hsame i j hpos (Finset.mem_filter.1 hj).2
          exact (hii (Reachable.trans hA h1 h2)).elim
        · rw [← hzero, zero_mul]
  · rintro ⟨y, ℓ, hy, hℓ, hsum⟩
    rw [realRadius_le_one_iff_forall_isClass_subinvariant hA]
    intro C hC
    obtain ⟨i₀, hi₀, hmin⟩ := C.exists_min_image y (Finset.coe_nonempty.1 hC.nonempty)
    have hm : (0 : ℝ) < y i₀ := by exact_mod_cast hy i₀
    refine ⟨fun i ↦ (y i : ℝ) / y i₀, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [le_div_iff₀ hm, one_mul]
      exact_mod_cast hmin i hi
    · have hsub : C ⊆ Finset.univ.filter (fun j ↦ ℓ j = ℓ i) := by
        intro j hj
        have h1 := hC.connected i (Finset.mem_coe.2 hi) j (Finset.mem_coe.2 hj)
        have h2 := hC.connected j (Finset.mem_coe.2 hj) i (Finset.mem_coe.2 hi)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_antisymm (hreach ℓ hℓ i j h1) (hreach ℓ hℓ j i h2)
      have key : ∑ j ∈ C, (M i j : ℝ) * y j ≤ y i := by
        calc ∑ j ∈ C, (M i j : ℝ) * y j
            ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ ℓ j = ℓ i), (M i j : ℝ) * y j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
                by exact_mod_cast mul_nonneg (hM i j) (hy j).le
          _ ≤ y i := by exact_mod_cast hsum i
      simp only [hAdef, Matrix.map_apply, mul_div_assoc', ← Finset.sum_div]
      exact div_le_div_of_nonneg_right key hm.le

/-- **The real spectral radius exceeds one exactly when a rational scaling below one leaves the
spectral radius at least one.** For a matrix `M` of nonnegative rationals,
`1 < realRadius M` exactly when some rational `0 < s < 1` has `s • M` not of spectral radius
below one. -/
theorem one_lt_realRadius_ratCast_iff (M : Matrix n n ℚ) (hM : ∀ i j, 0 ≤ M i j) :
    1 < (M.map ((↑) : ℚ → ℝ)).realRadius ↔
      ∃ s : ℚ, 0 < s ∧ s < 1 ∧
        ¬ spectralRadius ℂ (((s • M).map ((↑) : ℚ → ℝ)).map Complex.ofReal) < 1 := by
  set A := M.map ((↑) : ℚ → ℝ) with hAdef
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by simp [hAdef, hM i j]
  have key : ∀ s : ℚ, 0 < s → ((s • M).map ((↑) : ℚ → ℝ)).realRadius = s * A.realRadius := by
    intro s hs
    have : (s • M).map ((↑) : ℚ → ℝ) = (s : ℝ) • A := by
      ext i j
      simp [hAdef]
    rw [this, realRadius_smul_of_nonneg hA (by exact_mod_cast hs)]
  have hρ0 := realRadius_nonneg A
  constructor
  · intro h
    obtain ⟨t, h1t, htρ⟩ := exists_rat_btwn h
    have ht0 : (0 : ℚ) < t := by exact_mod_cast (zero_lt_one.trans h1t)
    refine ⟨t⁻¹, inv_pos.2 ht0, inv_lt_one_of_one_lt₀ (by exact_mod_cast h1t), ?_⟩
    rw [← realRadius_lt_one_iff, key _ (inv_pos.2 ht0), not_lt]
    push_cast
    rw [inv_mul_eq_div, one_le_div (by exact_mod_cast ht0)]
    exact htρ.le
  · rintro ⟨s, hs0, hs1, hns⟩
    rw [← realRadius_lt_one_iff, key s hs0, not_lt] at hns
    have hs1' : (s : ℝ) < 1 := by exact_mod_cast hs1
    have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
    nlinarith

end Matrix

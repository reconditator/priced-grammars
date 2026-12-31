/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Substochastic matrices that leak from every class

Let `B` be a square real matrix with nonnegative entries and row sums at most one. Suppose that
every nonempty set `C` of indices contains a row that keeps at most `1 − δ` of its mass inside
`C`, for one fixed `0 < δ ≤ 1`. Then within `N` steps (`N` the number of indices) every row has
lost at least `δ^N` of its mass: each row sum of `B^N` is at most `1 − δ^N`. Hence the `ℓ∞`
operator norm of `B^N` is at most `1 − δ^N` and Gelfand's bound gives the explicit ceiling
`ρ(B) ≤ (1 − δ^N)^{1/N} < 1`. The weighted form replaces row sums by a strictly positive
subinvariant vector `v` (`B v ≤ v`), through the diagonal similarity `diag(v)⁻¹ B diag(v)`.

## Main results

* `Matrix.sum_pow_succ_apply`, `Matrix.sum_pow_succ_apply_le` — the row-sum recursion of the
  powers, and their decrease under substochasticity.
* `Matrix.sum_pow_apply_le_pow`, `Matrix.summable_pow_apply_of_rowSum_le` — row sums at most `c ≥ 0`
  give, for `B ≥ 0`, row sums of `B^k` at most `c^k`, hence entrywise summable powers when `c < 1`.
* `Matrix.sum_pow_card_apply_le_one_sub_pow` — the leak induction: every row sum of `B^N` is at
  most `1 − δ^N`.
* `Matrix.spectralRadius_le_of_deficient`, `Matrix.spectralRadius_lt_one_of_deficient` — the
  ceiling `ρ(B) ≤ (1 − δ^N)^{1/N}` and its consequence `ρ(B) < 1`.
* `Matrix.spectralRadius_le_of_deficient_mulVec`, `Matrix.spectralRadius_lt_one_of_deficient_mulVec`
  — the same under a strictly positive subinvariant vector `v` and a `v`-weighted deficiency.

## Modeling decisions

* "Every class" is read as "every nonempty `Finset` of indices"; no class decomposition of the
  matrix is formed. The deficiency is uniform: one `δ` serves every set.
* Nonnegativity, row-sum bounds and subinvariance are pointwise hypotheses.
* The spectral radius of a real matrix is that of its complexification,
  `spectralRadius ℂ (B.map Complex.ofReal)`, a value in `ℝ≥0∞`; the ceiling enters through
  `ENNReal.ofReal`.

## Scope

* The ceiling `(1 − δ^N)^{1/N}` is an upper bound only, not claimed sharp; it uses the full number
  of indices `N` whatever the class structure, and, for `δ < 1`, it is close to `1` when `δ` is
  small or `N` large.
* No lower bound on the spectral radius is given.

## References

* J. G. Kemeny, J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, ch. III.
* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 2nd ed., 1981, ch. 1–2.

## Tags

substochastic matrix, nonnegative matrix, spectral radius, leak, Gelfand formula
-/

@[expose] public section

open scoped Matrix.Norms.Operator ENNReal NNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Row sums of the powers -/

/-- One step of the row-sum recursion: `Σ_S (B^{k+1})[R,S] = Σ_T B[R,T] · Σ_S (B^k)[T,S]`. -/
theorem sum_pow_succ_apply (B : Matrix n n ℝ) (k : ℕ) (R : n) :
    ∑ S, (B ^ (k + 1)) R S = ∑ T, B R T * ∑ S, (B ^ k) T S := by
  rw [show B ^ (k + 1) = B * B ^ k from pow_succ' B k]
  simp only [mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm

/-- **Geometric decay of the row sums.** If `B ≥ 0` has every row sum at most `c ≥ 0`, every row
sum of `B^k` is at most `c^k`. -/
theorem sum_pow_apply_le_pow {B : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (hB : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∑ j, B i j ≤ c) (k : ℕ) (R : n) : ∑ S, (B ^ k) R S ≤ c ^ k := by
  induction k generalizing R with
  | zero => simp [one_apply]
  | succ k ih =>
      rw [sum_pow_succ_apply]
      calc ∑ T, B R T * ∑ S, (B ^ k) T S
          ≤ ∑ T, B R T * c ^ k :=
            Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (ih T) (hB R T)
        _ = (∑ T, B R T) * c ^ k := by rw [Finset.sum_mul]
        _ ≤ c * c ^ k := mul_le_mul_of_nonneg_right (hrow R) (pow_nonneg hc k)
        _ = c ^ (k + 1) := by ring

/-- A nonnegative matrix whose row sums are at most some `c < 1` has entrywise summable
powers. -/
theorem summable_pow_apply_of_rowSum_le {B : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j ≤ c) (i j : n) :
    Summable fun k => (B ^ k) i j := by
  refine Summable.of_nonneg_of_le (fun k => pow_apply_nonneg hB k i j)
    (fun k => ?_) (summable_geometric_of_lt_one hc hc1)
  refine le_trans ?_ (sum_pow_apply_le_pow hc hB hrow k i)
  exact Finset.single_le_sum (f := fun S => (B ^ k) i S)
    (fun S _ => pow_apply_nonneg hB k i S) (Finset.mem_univ j)

/-- Under substochasticity the row sums of the powers decrease with the exponent. -/
theorem sum_pow_succ_apply_le {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∑ j, B i j ≤ 1) (k : ℕ) (R : n) :
    ∑ S, (B ^ (k + 1)) R S ≤ ∑ S, (B ^ k) R S := by
  induction k generalizing R with
  | zero => simpa [one_apply] using hrow R
  | succ k ih =>
      rw [sum_pow_succ_apply B (k + 1) R, sum_pow_succ_apply B k R]
      exact Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (ih T) (hB R T)

/-! ### The leak induction -/

/-- **The leak induction.** Let `B ≥ 0` be substochastic, and suppose every nonempty set `C` of
indices contains a row keeping at most `1 − δ` of its mass inside `C`, for a fixed
`0 < δ ≤ 1`. Then every row sum of `B^N`, `N` the number of indices, is at most `1 − δ^N`. -/
theorem sum_pow_card_apply_le_one_sub_pow {B : Matrix n n ℝ} {δ : ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdef : ∀ C : Finset n, C.Nonempty → ∃ R ∈ C, ∑ S ∈ C, B R S ≤ 1 - δ) (R : n) :
    ∑ S, (B ^ Fintype.card n) R S ≤ 1 - δ ^ Fintype.card n := by
  classical
  set r : ℕ → n → ℝ := fun k R => ∑ S, (B ^ k) R S with hr
  have hr0 : ∀ k T, 0 ≤ r k T := fun k T =>
    Finset.sum_nonneg fun S _ => pow_apply_nonneg hB k T S
  have hr1 : ∀ k T, r k T ≤ 1 := fun k T => by
    simpa using sum_pow_apply_le_pow zero_le_one hB hrow k T
  have hrs : ∀ k R, r (k + 1) R = ∑ T, B R T * r k T := fun k R => sum_pow_succ_apply B k R
  set D : ℕ → Finset n := fun k => Finset.univ.filter fun R => r k R ≤ 1 - δ ^ k with hDdef
  have hmemD : ∀ (k : ℕ) (R : n), R ∈ D k ↔ r k R ≤ 1 - δ ^ k := by
    intro k R
    simp [hDdef]
  have hpowanti : ∀ k : ℕ, δ ^ (k + 1) ≤ δ ^ k := by
    intro k
    rw [pow_succ]
    nlinarith [pow_nonneg hδ0.le k]
  have hsub : ∀ k, D k ⊆ D (k + 1) := by
    intro k R hR
    rw [hmemD] at hR ⊢
    have h1 : r (k + 1) R ≤ r k R := sum_pow_succ_apply_le hB hrow k R
    have h2 := hpowanti k
    linarith
  have hcard : ∀ k : ℕ, k ≤ Fintype.card n → k ≤ (D k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hk' : k ≤ Fintype.card n := Nat.le_of_succ_le hk
        by_cases hfull : D k = Finset.univ
        · have hnext : D (k + 1) = Finset.univ :=
            Finset.eq_univ_of_forall fun R =>
              hsub k (by rw [hfull]; exact Finset.mem_univ R)
          rw [hnext, Finset.card_univ]
          exact hk
        · have hCne : ((D k)ᶜ : Finset n).Nonempty := by
            obtain ⟨R₀, hR₀⟩ : ∃ R₀ : n, R₀ ∉ D k := by
              by_contra hcon
              exact hfull (Finset.eq_univ_of_forall fun R =>
                not_not.mp fun h => hcon ⟨R, h⟩)
            exact ⟨R₀, Finset.mem_compl.mpr hR₀⟩
          obtain ⟨R₀, hR₀C, hR₀⟩ := hdef _ hCne
          have hR₀not : R₀ ∉ D k := Finset.mem_compl.mp hR₀C
          have hδk0 : (0 : ℝ) ≤ δ ^ k := pow_nonneg hδ0.le k
          have hR₀in : R₀ ∈ D (k + 1) := by
            rw [hmemD, hrs]
            have hsplit : ∑ T ∈ D k, B R₀ T * r k T + ∑ T ∈ (D k)ᶜ, B R₀ T * r k T
                = ∑ T, B R₀ T * r k T :=
              Finset.sum_add_sum_compl _ _
            have hasum : (0 : ℝ) ≤ ∑ T ∈ D k, B R₀ T :=
              Finset.sum_nonneg fun T _ => hB R₀ T
            have hab : (∑ T ∈ D k, B R₀ T) + (∑ T ∈ (D k)ᶜ, B R₀ T) ≤ 1 := by
              rw [Finset.sum_add_sum_compl]
              exact hrow R₀
            have h1 : ∑ T ∈ D k, B R₀ T * r k T ≤ (∑ T ∈ D k, B R₀ T) * (1 - δ ^ k) := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun T hT =>
                mul_le_mul_of_nonneg_left ((hmemD k T).mp hT) (hB R₀ T)
            have h2 : ∑ T ∈ (D k)ᶜ, B R₀ T * r k T ≤ ∑ T ∈ (D k)ᶜ, B R₀ T := by
              refine Finset.sum_le_sum fun T _ => ?_
              nlinarith [hr1 k T, hB R₀ T, hr0 k T]
            have h3 : (0 : ℝ)
                ≤ (1 - (∑ T ∈ D k, B R₀ T) - (∑ T ∈ (D k)ᶜ, B R₀ T)) * (1 - δ ^ k) :=
              mul_nonneg (by linarith) (by linarith [pow_le_one₀ hδ0.le hδ1 (n := k)])
            have h4 : (0 : ℝ) ≤ δ ^ k * (1 - δ - (∑ T ∈ (D k)ᶜ, B R₀ T)) :=
              mul_nonneg hδk0 (by linarith)
            have hgoal : (1 : ℝ) - δ ^ (k + 1) = 1 - δ * δ ^ k := by
              rw [pow_succ]; ring
            rw [← hsplit, hgoal]
            nlinarith [h1, h2, h3, h4]
          have hss : D k ⊂ D (k + 1) :=
            (Finset.ssubset_iff_of_subset (hsub k)).mpr ⟨R₀, hR₀in, hR₀not⟩
          have hlt := Finset.card_lt_card hss
          have := ih hk'
          omega
  have hN : Fintype.card n ≤ (D (Fintype.card n)).card := hcard _ le_rfl
  have hfullN : D (Fintype.card n) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hN)
  exact (hmemD (Fintype.card n) R).mp (by rw [hfullN]; exact Finset.mem_univ R)

/-! ### The spectral certificates -/

/-- **The quantitative leak bound.** An entrywise nonnegative substochastic matrix, every nonempty
set of whose indices contains a row keeping at most `1 − δ` of its mass inside the set
(`0 < δ ≤ 1`), satisfies `ρ(B) ≤ (1 − δ^N)^{1/N}`, `N` the number of indices. -/
theorem spectralRadius_le_of_deficient [Nonempty n] {B : Matrix n n ℝ} {δ : ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdef : ∀ C : Finset n, C.Nonempty → ∃ R ∈ C, ∑ S ∈ C, B R S ≤ 1 - δ) :
    spectralRadius ℂ (B.map Complex.ofReal)
      ≤ ENNReal.ofReal ((1 - δ ^ Fintype.card n) ^ ((Fintype.card n : ℝ)⁻¹)) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card n = m + 1 :=
    ⟨Fintype.card n - 1, by have := Fintype.card_pos (α := n); omega⟩
  have hc0 : (0 : ℝ) ≤ 1 - δ ^ Fintype.card n := by
    linarith [pow_le_one₀ hδ0.le hδ1 (n := Fintype.card n)]
  have hkey : (‖B ^ Fintype.card n‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (1 - δ ^ Fintype.card n) :=
    linfty_opNNNorm_le_of_rowSum_le hc0 (pow_apply_nonneg hB _)
      (sum_pow_card_apply_le_one_sub_pow hB hrow hδ0 hδ1 hdef)
  have hpow : (B.map Complex.ofReal) ^ (m + 1) = (B ^ Fintype.card n).map Complex.ofReal := by
    rw [hm]
    exact (B.map_pow Complex.ofRealHom (m + 1)).symm
  have hexp : 1 / ((m : ℝ) + 1) = ((Fintype.card n : ℝ))⁻¹ := by
    rw [hm]
    push_cast
    rw [one_div]
  have h1 : (‖(1 : Matrix n n ℂ)‖₊ : ℝ≥0∞) = 1 := by
    rw [nnnorm_one, ENNReal.coe_one]
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ (B.map Complex.ofReal) m
  rw [h1, ENNReal.one_rpow, mul_one, hpow, linfty_opNNNorm_map_ofReal, hexp] at hle
  refine hle.trans ?_
  calc (‖B ^ Fintype.card n‖₊ : ℝ≥0∞) ^ ((Fintype.card n : ℝ))⁻¹
      ≤ (ENNReal.ofReal (1 - δ ^ Fintype.card n)) ^ ((Fintype.card n : ℝ))⁻¹ :=
        ENNReal.rpow_le_rpow hkey (by positivity)
    _ = ENNReal.ofReal ((1 - δ ^ Fintype.card n) ^ ((Fintype.card n : ℝ))⁻¹) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hc0 (by positivity)]

/-- **The leak certificate.** An entrywise nonnegative substochastic matrix, every nonempty set of
whose indices contains a row keeping at most `1 − δ` of its mass inside the set (`0 < δ ≤ 1`),
has `ρ(B) < 1`. -/
theorem spectralRadius_lt_one_of_deficient [Nonempty n] {B : Matrix n n ℝ} {δ : ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdef : ∀ C : Finset n, C.Nonempty → ∃ R ∈ C, ∑ S ∈ C, B R S ≤ 1 - δ) :
    spectralRadius ℂ (B.map Complex.ofReal) < 1 := by
  refine (spectralRadius_le_of_deficient hB hrow hδ0 hδ1 hdef).trans_lt ?_
  rw [ENNReal.ofReal_lt_one]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine Real.rpow_lt_one (by linarith [pow_le_one₀ hδ0.le hδ1 (n := Fintype.card n)]) ?_
    (by positivity)
  linarith [pow_pos hδ0 (Fintype.card n)]

/-- **The weighted quantitative leak bound.** Let `A ≥ 0` and let `v` be strictly positive with
`A v ≤ v`. If every nonempty set `C` of indices contains a row `R` with
`Σ_{S ∈ C} A[R,S] v_S ≤ (1 − δ) v_R` (`0 < δ ≤ 1`), then `ρ(A) ≤ (1 − δ^N)^{1/N}`, `N` the number
of indices. -/
theorem spectralRadius_le_of_deficient_mulVec [Nonempty n] {A : Matrix n n ℝ} {v : n → ℝ}
    {δ : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsub : ∀ i, (A *ᵥ v) i ≤ v i)
    (hdef : ∀ C : Finset n, C.Nonempty → ∃ R ∈ C, ∑ S ∈ C, A R S * v S ≤ (1 - δ) * v R) :
    spectralRadius ℂ (A.map Complex.ofReal)
      ≤ ENNReal.ofReal ((1 - δ ^ Fintype.card n) ^ ((Fintype.card n : ℝ)⁻¹)) := by
  rw [← spectralRadius_diagConj A hv]
  refine spectralRadius_le_of_deficient (diagConj_nonneg hA hv) (fun i => ?_) hδ0 hδ1
    fun C hC => ?_
  · rw [diagConj_rowSum, div_le_one (hv i)]
    exact hsub i
  · obtain ⟨R, hRC, h⟩ := hdef C hC
    refine ⟨R, hRC, ?_⟩
    have hsum : ∑ S ∈ C, diagConj A v R S = (∑ S ∈ C, A R S * v S) / v R := by
      simp only [diagConj_apply]
      rw [← Finset.sum_div]
    rw [hsum, div_le_iff₀ (hv R)]
    linarith

/-- **The weighted leak certificate.** Let `A ≥ 0` and let `v` be strictly positive with
`A v ≤ v`. If every nonempty set `C` of indices contains a row `R` with
`Σ_{S ∈ C} A[R,S] v_S ≤ (1 − δ) v_R` (`0 < δ ≤ 1`), then `ρ(A) < 1`. -/
theorem spectralRadius_lt_one_of_deficient_mulVec [Nonempty n] {A : Matrix n n ℝ} {v : n → ℝ}
    {δ : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsub : ∀ i, (A *ᵥ v) i ≤ v i)
    (hdef : ∀ C : Finset n, C.Nonempty → ∃ R ∈ C, ∑ S ∈ C, A R S * v S ≤ (1 - δ) * v R) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  refine (spectralRadius_le_of_deficient_mulVec hA hv hδ0 hδ1 hsub hdef).trans_lt ?_
  rw [ENNReal.ofReal_lt_one]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine Real.rpow_lt_one (by linarith [pow_le_one₀ hδ0.le hδ1 (n := Fintype.card n)]) ?_
    (by positivity)
  linarith [pow_pos hδ0 (Fintype.card n)]

end Matrix

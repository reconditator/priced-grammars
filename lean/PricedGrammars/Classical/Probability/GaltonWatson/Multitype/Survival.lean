/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.GenFun
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.FixedPoint

/-!
# Survival of a multitype Galton–Watson process with any offspring law

For a multitype Galton–Watson process on a finite type set with any offspring laws (infinite support
and infinite means allowed), this module gives the survival half of the extinction criterion. The
mean matrix, with entries `m_ij`, is read in `[0, ∞]` (`MultitypeGaltonWatson.lmeanMatrix`); a
vector `v ≥ 0` that the mean matrix strictly increases on its support forces the extinction vector
`q` below one there. Consequences: extinction with probability one forces spectral radius at most
one, and an infinite mean between two types of one class forces survival from every type reaching
that class. It also compares extinction vectors: ordered generating functions on the cube give
ordered extinction vectors, and mapping the offspring numbers by a map `g` with `g x ≤ x` (for
instance truncation) can only raise the extinction vector.

## Main definitions

* `MultitypeGaltonWatson.HasMeanMatrixWhereFinite` — a nonnegative real matrix `M` equal to the
  mean matrix wherever the mean is finite and positive where it is infinite.

## Main results

* `MultitypeGaltonWatson.extinctionVector_lt_one_of_lt_lmeanMatrix_mulVec` — if `v ≥ 0` and
  `v i < Σ_j m_ij v_j` (in `[0, ∞]`) wherever `v i > 0`, then `q i < 1` wherever `v i > 0`; no
  hypothesis on the means.
* `MultitypeGaltonWatson.spectralRadius_le_one_of_extinctionVector_eq_one` — under
  `HasMeanMatrixWhereFinite μ M`, `q = 𝟙` forces `ρ(M) ≤ 1`.
* `MultitypeGaltonWatson.extinctionVector_lt_one_of_lmeanMatrix_eq_top` — under
  `HasMeanMatrixWhereFinite μ M`, an infinite mean `m_ab = ⊤` with `b` reaching `a` gives
  `q i < 1` at every type `i` reaching `a`.
* `MultitypeGaltonWatson.extinctionVector_mono` — offspring generating functions ordered on the cube
  give ordered extinction vectors; `MultitypeGaltonWatson.extinctionVector_le_extinctionVector_map`
  — mapping the offspring vectors by `g` with `g x ≤ x` (for instance truncation) can only raise the
  extinction vector.

## Modeling decisions

* **Any offspring law.** The offspring laws are probability measures on `V → ℕ` with no moment
  hypothesis; the means live in `[0, ∞]`. A real matrix enters only through
  `HasMeanMatrixWhereFinite`, which keeps the finite means and the pattern of the infinite ones: the
  value chosen at an infinite entry plays no role in the results here beyond its positivity.
* **Reaching** is read in the digraph of `M` (`(M ^ k) i a > 0` for some `k ≥ 0`), which is the
  digraph of positive means.
* **The survival lemma** is proved by Fatou's lemma on the slopes `(1 - f(𝟙 - t v)) / t` along
  `t = 1/(K (n + 1))`, whose pointwise limit is `Σ_j x_j v_j`; so `𝟙 - t v` is a supersolution of
  the generating function for small `t`, and the extinction vector lies below it. Infinite means
  are allowed because Fatou's lemma needs no integrability.

## Scope

* Only survival (the extinction vector below one) is proved here; a converse, extinction with
  probability one at radius at most one under further hypotheses, is proved
  (`MultitypeGaltonWatson.extinctionVector_eq_one_of_spectralRadius_le_one`) in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/ExtinctionCriterion.lean`.
* Finitely many types: `V` is a `Fintype`. Countably many types are not treated.
* No process on infinite trees is built; the extinction vector is the least fixed point of
  the generating function in the cube.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, ch. II.
* B. A. Sevastyanov, *Branching Processes*, Nauka, 1971, ch. IV.

## Tags

multitype Galton–Watson process, extinction, survival, mean matrix, infinite mean, spectral
radius, comparison of extinction vectors
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Matrix

namespace MultitypeGaltonWatson

variable {V : Type*} {μ : V → Measure (V → ℕ)}

/-! ### A real matrix carrying the finite means -/

variable (μ) in
/-- `M` is the **mean matrix where the means are finite** of the offspring laws `μ`: a nonnegative
real matrix equal to the mean number `m_RS` of children of type `S` of an individual of type `R`
wherever `m_RS < ∞`, and positive wherever `m_RS = ∞`. The value of `M` at an infinite mean is a
positive placeholder: only its positivity (the reachability pattern of the means) is ever read. -/
structure HasMeanMatrixWhereFinite (M : Matrix V V ℝ) : Prop where
  /-- The entries are nonnegative. -/
  nonneg : ∀ R S, 0 ≤ M R S
  /-- A finite mean is the entry. -/
  lmeanMatrix_eq : ∀ R S, lmeanMatrix μ R S ≠ ⊤ → lmeanMatrix μ R S = ENNReal.ofReal (M R S)
  /-- An infinite mean has a positive entry. -/
  pos_of_eq_top : ∀ R S, lmeanMatrix μ R S = ⊤ → 0 < M R S

/-- A real mean matrix `M` satisfies `HasMeanMatrixWhereFinite μ M`. -/
theorem HasMeanMatrix.hasMeanMatrixWhereFinite {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M) :
    HasMeanMatrixWhereFinite μ M where
  nonneg := hM.nonneg
  lmeanMatrix_eq R S _ := hM.lintegral_eq R S
  pos_of_eq_top R S h := absurd (hM.lintegral_eq R S) (by
    rw [← lmeanMatrix_apply, h]; exact (ENNReal.ofReal_ne_top).symm)

namespace HasMeanMatrixWhereFinite

variable {M : Matrix V V ℝ}

/-- Under `HasMeanMatrixWhereFinite μ M`, the entry `M R S`, read in `[0, ∞]`, is at most the mean.
-/
theorem ofReal_le (hM : HasMeanMatrixWhereFinite μ M) (R S : V) :
    ENNReal.ofReal (M R S) ≤ lmeanMatrix μ R S := by
  by_cases h : lmeanMatrix μ R S = ⊤
  · rw [h]; exact le_top
  · rw [hM.lmeanMatrix_eq R S h]

/-- Under `HasMeanMatrixWhereFinite μ M`, an entry of `M` is positive exactly where the mean is
positive. -/
theorem pos_iff (hM : HasMeanMatrixWhereFinite μ M) (R S : V) :
    0 < M R S ↔ 0 < lmeanMatrix μ R S := by
  by_cases h : lmeanMatrix μ R S = ⊤
  · rw [h]; exact ⟨fun _ => ENNReal.zero_lt_top, fun _ => hM.pos_of_eq_top R S h⟩
  · rw [hM.lmeanMatrix_eq R S h, ENNReal.ofReal_pos]

end HasMeanMatrixWhereFinite

/-! ### Means of linear statistics -/

/-- The mean of a nonnegative linear statistic of the offspring vector is read off the mean
matrix: `∫⁻ Σ_j x_j y_j dμ_R = Σ_j m_Rj y_j`, in `[0, ∞]`. -/
theorem lintegral_ofReal_sum_mul [Fintype V] (y : V → ℝ) (hy : ∀ j, 0 ≤ y j) (R : V) :
    ∫⁻ x, ENNReal.ofReal (∑ j, (x j : ℝ) * y j) ∂μ R =
      ∑ j, lmeanMatrix μ R j * ENNReal.ofReal (y j) := by
  have hx : ∀ x : V → ℕ, ENNReal.ofReal (∑ j, (x j : ℝ) * y j) =
      ∑ j, (x j : ℝ≥0∞) * ENNReal.ofReal (y j) := fun x => by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hy j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [hx]
  rw [lintegral_finsetSum _ fun j _ => (Measurable.of_discrete).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_mul_const _ Measurable.of_discrete, lmeanMatrix_apply]

/-! ### The survival lemma -/

variable [Fintype V]

/-- The slope `(1 - Π_j (1 - t v_j)^{x_j}) / t` tends to `Σ_j x_j v_j` as `t → 0`, `t ≠ 0`. -/
theorem tendsto_one_sub_prod_div (v : V → ℝ) (x : V → ℕ) :
    Tendsto (fun t : ℝ => (1 - ∏ j, (1 - t * v j) ^ x j) / t) (𝓝[≠] 0)
      (𝓝 (∑ j, (x j : ℝ) * v j)) := by
  refine Finset.univ.tendsto_one_sub_prod_pow_div x (fun j _ _ => ?_) fun j _ _ => ?_
  · have h : Tendsto (fun t : ℝ => 1 - t * v j) (𝓝 0) (𝓝 (1 - 0 * v j)) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ ht]

/-- **Survival on the support of a strictly increased vector.** For any offspring laws (means `m_ij`
in `[0, ∞]`, possibly infinite): if `v ≥ 0` and `v i < Σ_j m_ij v_j` wherever `v i > 0`, then the
extinction vector is below one wherever `v i > 0`. -/
theorem extinctionVector_lt_one_of_lt_lmeanMatrix_mulVec [∀ R, IsProbabilityMeasure (μ R)]
    {v : V → ℝ} (hv0 : ∀ i, 0 ≤ v i)
    (hlt : ∀ i, 0 < v i → ENNReal.ofReal (v i) < ∑ j, lmeanMatrix μ i j * ENNReal.ofReal (v j))
    {i : V} (hi : 0 < v i) : extinctionVector μ i < 1 := by
  set K : ℝ := ∑ j, v j + 1 with hKdef
  have hK : 0 < K := by
    have := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset V)) => hv0 j
    linarith
  have hvK : ∀ j, v j ≤ K := fun j => by
    have := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset V)) => hv0 k)
      (Finset.mem_univ j)
    linarith
  set t : ℕ → ℝ := fun n => 1 / (K * (n + 1)) with htdef
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have htv : ∀ n j, t n * v j ≤ 1 := fun n j => by
    rw [htdef, one_div_mul_eq_div, div_le_one (by positivity)]
    calc v j ≤ K := hvK j
      _ ≤ K * (n + 1) := le_mul_of_one_le_right hK.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have httend : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (ht0 n).ne'⟩
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / K)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [htdef]
    field_simp
  set s : ℕ → V → ℝ := fun n j => 1 - t n * v j with hsdef
  have hs : ∀ n, s n ∈ Icc (0 : V → ℝ) 1 := fun n =>
    ⟨fun j => sub_nonneg.2 (htv n j), fun j => sub_le_self _ (mul_nonneg (ht0 n).le (hv0 j))⟩
  have hev : ∀ j, 0 < v j → ∀ᶠ n in atTop, genFun μ (s n) j < s n j := by
    intro j hj
    set F : ℕ → (V → ℕ) → ℝ := fun n x => (1 - ∏ k, s n k ^ x k) / t n with hFdef
    have hFlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (∑ k, (x k : ℝ) * v k)) :=
      fun x => (tendsto_one_sub_prod_div v x).comp httend
    have hFnn : ∀ n x, 0 ≤ F n x := fun n x =>
      div_nonneg (sub_nonneg.2 (prod_pow_mem_Icc (hs n) x).2) (ht0 n).le
    have hFint : ∀ n, ∫⁻ x, ENNReal.ofReal (F n x) ∂μ j =
        ENNReal.ofReal ((1 - genFun μ (s n) j) / t n) := by
      intro n
      have hint : Integrable (fun x => F n x) (μ j) :=
        ((integrable_const 1).sub (integrable_prod_pow (hs n) j)).div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hFnn n))]
      congr 1
      rw [hFdef]
      dsimp only
      rw [integral_div, integral_sub (integrable_const 1) (integrable_prod_pow (hs n) j)]
      simp [genFun]
    have hfatou : ∑ k, lmeanMatrix μ j k * ENNReal.ofReal (v k) ≤
        liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ j) atTop := by
      rw [← lintegral_ofReal_sum_mul v hv0 j]
      calc ∫⁻ x, ENNReal.ofReal (∑ k, (x k : ℝ) * v k) ∂μ j
          = ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂μ j :=
            lintegral_congr fun x =>
              (((ENNReal.continuous_ofReal.tendsto _).comp (hFlim x)).liminf_eq).symm
        _ ≤ _ := lintegral_liminf_le fun n => Measurable.of_discrete
    filter_upwards [eventually_lt_of_lt_liminf ((hlt j hj).trans_le hfatou)] with n hn
    rw [hFint, ENNReal.ofReal_lt_ofReal_iff'] at hn
    have h1 := hn.1
    rw [lt_div_iff₀ (ht0 n)] at h1
    simp only [hsdef]
    linarith
  have hall : ∀ᶠ n in atTop, ∀ j, 0 < v j → genFun μ (s n) j < s n j := by
    rw [eventually_all]
    intro j
    by_cases hj : 0 < v j
    · filter_upwards [hev j hj] with n hn _ using hn
    · exact Eventually.of_forall fun n h => absurd h hj
  obtain ⟨n, hn⟩ := hall.exists
  have hsup : genFun μ (s n) ≤ s n := fun j => by
    by_cases hj : 0 < v j
    · exact (hn j hj).le
    · have hv : v j = 0 := le_antisymm (not_lt.1 hj) (hv0 j)
      have h1 : s n j = 1 := by simp [hsdef, hv]
      rw [h1]
      exact (genFun_mem_Icc (hs n)).2 j
  calc extinctionVector μ i ≤ s n i := extinctionVector_le_of_genFun_le (hs n) hsup i
    _ < 1 := by simpa [hsdef] using mul_pos (ht0 n) hi

/-! ### Extinction forces radius at most one -/

/-- **Extinction with probability one forces spectral radius at most one**: under
`HasMeanMatrixWhereFinite μ M`, if the extinction vector is `𝟙` then `ρ(M) ≤ 1`. -/
theorem spectralRadius_le_one_of_extinctionVector_eq_one [DecidableEq V]
    [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ} (hM : HasMeanMatrixWhereFinite μ M)
    (h : extinctionVector μ = 1) : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1 := by
  rw [← Matrix.realRadius_le_one_iff]
  by_contra hρ
  push Not at hρ
  have : Nonempty V := Matrix.nonempty_of_realRadius_pos (zero_lt_one.trans hρ)
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mem_stdSimplex_mulVec_eq_realRadius_mul hM.nonneg
  have hv0 : ∀ i, 0 ≤ v i := hv.1
  obtain ⟨i, hi⟩ : ∃ i, 0 < v i := by
    by_contra hne
    push Not at hne
    have h0 : ∑ j, v j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hne j) (hv0 j)
    rw [hv.2] at h0
    exact one_ne_zero h0
  have hlt : ∀ j, 0 < v j → ENNReal.ofReal (v j) <
      ∑ k, lmeanMatrix μ j k * ENNReal.ofReal (v k) := by
    intro j hj
    calc ENNReal.ofReal (v j) < ENNReal.ofReal (M.realRadius * v j) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos (zero_lt_one.trans hρ) hj)]
          exact lt_mul_of_one_lt_left hj hρ
      _ = ∑ k, ENNReal.ofReal (M j k) * ENNReal.ofReal (v k) := by
          rw [← hMv j, Matrix.mulVec, dotProduct,
            ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hM.nonneg j k) (hv0 k)]
          exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hM.nonneg j k)
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul' (hM.ofReal_le j k) le_rfl
  have := extinctionVector_lt_one_of_lt_lmeanMatrix_mulVec hv0 hlt hi
  rw [h, Pi.one_apply] at this
  exact lt_irrefl _ this

/-! ### An infinite mean inside a class -/

/-- **An infinite mean between two types of one class forces survival** from every type reaching it:
under `HasMeanMatrixWhereFinite μ M`, if `m_ab = ⊤`, `b` reaches `a` and `i` reaches `a` (in the
digraph of `M`, in zero or more steps), then the extinction vector `q` has `q i < 1`. -/
theorem extinctionVector_lt_one_of_lmeanMatrix_eq_top [DecidableEq V]
    [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ} (hM : HasMeanMatrixWhereFinite μ M)
    {a b : V} (htop : lmeanMatrix μ a b = ⊤) (hba : ∃ k, 0 < (M ^ k) b a) {i : V}
    (hia : ∃ k, 0 < (M ^ k) i a) : extinctionVector μ i < 1 := by
  classical
  -- a step size below every positive entry
  have : Nonempty (V × V) := ⟨(a, a)⟩
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun p : V × V => if 0 < M p.1 p.2 then M p.1 p.2 else 1) with hmdef
  have hm : 0 < m := by
    rw [hmdef, Finset.lt_inf'_iff]
    intro p _
    split_ifs with h
    · exact h
    · exact one_pos
  have hmle : ∀ j l, 0 < M j l → m ≤ M j l := fun j l h => by
    have := Finset.inf'_le (fun p : V × V => if 0 < M p.1 p.2 then M p.1 p.2 else 1)
      (Finset.mem_univ (j, l))
    simpa [h] using this
  set c : ℝ := min (1 / 2) (m / 2) with hcdef
  have hc0 : 0 < c := lt_min (by norm_num) (by linarith)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hcM : ∀ j l, 0 < M j l → c < M j l := fun j l h =>
    lt_of_le_of_lt (min_le_right _ _) (by linarith [hmle j l h])
  -- the vector `c ^ (distance to a)` on the types reaching `a`
  set v : V → ℝ := fun j => if h : ∃ k, 0 < (M ^ k) j a then c ^ Nat.find h else 0 with hvdef
  have hv0 : ∀ j, 0 ≤ v j := fun j => by
    rw [hvdef]; dsimp only; split_ifs
    · exact pow_nonneg hc0.le _
    · exact le_rfl
  have hvpos : ∀ j, (∃ k, 0 < (M ^ k) j a) → 0 < v j := fun j h => by
    rw [hvdef]; dsimp only; rw [dif_pos h]; exact pow_pos hc0 _
  have hlt : ∀ j, 0 < v j → ENNReal.ofReal (v j) <
      ∑ l, lmeanMatrix μ j l * ENNReal.ofReal (v l) := by
    intro j hj
    have hr : ∃ k, 0 < (M ^ k) j a := by
      by_contra hn
      rw [hvdef] at hj
      simp only [dif_neg hn, lt_irrefl] at hj
    have hvj : v j = c ^ Nat.find hr := by rw [hvdef]; dsimp only; rw [dif_pos hr]
    rcases hn : Nat.find hr with _ | n
    · -- `j = a`: the infinite mean
      have hja : j = a := by
        have h := Nat.find_spec hr
        rw [hn, pow_zero, Matrix.one_apply] at h
        by_contra hne
        rw [if_neg hne] at h
        exact lt_irrefl _ h
      subst hja
      calc ENNReal.ofReal (v j) < ⊤ := ENNReal.ofReal_lt_top
        _ = lmeanMatrix μ j b * ENNReal.ofReal (v b) := by
            rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.2 (hvpos b hba)).ne']
        _ ≤ _ := Finset.single_le_sum (f := fun l => lmeanMatrix μ j l * ENNReal.ofReal (v l))
            (fun _ _ => zero_le) (Finset.mem_univ b)
    · -- one step closer to `a`
      have h := Nat.find_spec hr
      rw [hn, pow_succ', Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt
        (by simpa using h : (∑ _l : V, (0 : ℝ)) < ∑ l, M j l * (M ^ n) l a)
      have hMl : 0 ≤ M j l := hM.nonneg j l
      have hpos := (pos_and_pos_or_neg_and_neg_of_mul_pos hl).resolve_right
        fun h' => absurd h'.1 (not_lt.2 hMl)
      have hrl : ∃ k, 0 < (M ^ k) l a := ⟨n, hpos.2⟩
      have hvl : c ^ n ≤ v l := by
        have hvl' : v l = c ^ Nat.find hrl := by rw [hvdef]; dsimp only; rw [dif_pos hrl]
        rw [hvl']
        exact pow_le_pow_of_le_one hc0.le hc1 (Nat.find_min' hrl hpos.2)
      calc ENNReal.ofReal (v j) = ENNReal.ofReal (c * c ^ n) := by rw [hvj, hn, pow_succ']
        _ < ENNReal.ofReal (M j l * v l) := by
            rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hpos.1 (hvpos l hrl))]
            exact mul_lt_mul (hcM j l hpos.1) hvl (pow_pos hc0 n) hMl
        _ = ENNReal.ofReal (M j l) * ENNReal.ofReal (v l) := ENNReal.ofReal_mul hMl
        _ ≤ lmeanMatrix μ j l * ENNReal.ofReal (v l) := mul_le_mul' (hM.ofReal_le j l) le_rfl
        _ ≤ _ := Finset.single_le_sum (f := fun l => lmeanMatrix μ j l * ENNReal.ofReal (v l))
            (fun _ _ => zero_le) (Finset.mem_univ l)
  exact extinctionVector_lt_one_of_lt_lmeanMatrix_mulVec hv0 hlt (hvpos i hia)

/-! ### Comparison of extinction vectors -/

/-- **Ordered generating functions give ordered extinction vectors**: if `genFun μ ≤ genFun ν` on
the cube, then the extinction vectors have `q_μ ≤ q_ν`. -/
theorem extinctionVector_mono {ν : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)]
    [∀ R, IsProbabilityMeasure (ν R)]
    (h : ∀ s ∈ Icc (0 : V → ℝ) 1, genFun μ s ≤ genFun ν s) :
    extinctionVector μ ≤ extinctionVector ν :=
  extinctionVector_le_of_genFun_le extinctionVector_mem_Icc
    ((h _ extinctionVector_mem_Icc).trans genFun_extinctionVector.le)

/-- **Fewer children, a generating function at least as large**: mapping the offspring vectors by
`g` with `g x ≤ x` can only raise the generating function on the cube. -/
theorem genFun_le_genFun_map [∀ R, IsProbabilityMeasure (μ R)] {g : (V → ℕ) → (V → ℕ)}
    (hg : ∀ x, g x ≤ x) {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1) :
    genFun μ s ≤ genFun (fun R => (μ R).map g) s := fun R => by
  have : IsProbabilityMeasure ((μ R).map g) :=
    Measure.isProbabilityMeasure_map (Measurable.of_discrete).aemeasurable
  rw [genFun, genFun, integral_map (Measurable.of_discrete).aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable]
  refine integral_mono (integrable_prod_pow hs R) ?_ fun x => ?_
  · exact Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prod_pow_mem_Icc hs (g x)).1]
        exact (prod_pow_mem_Icc hs (g x)).2)
  · exact Finset.prod_le_prod (fun S _ => pow_nonneg (hs.1 S) _) fun S _ =>
      pow_le_pow_of_le_one (hs.1 S) (hs.2 S) (hg x S)

/-- **Truncation can only raise the extinction vector**: mapping the offspring vectors by `g` with
`g x ≤ x` (for instance `x ↦ min x N`) gives an extinction vector at least that of the offspring
laws `μ`. -/
theorem extinctionVector_le_extinctionVector_map [∀ R, IsProbabilityMeasure (μ R)]
    {g : (V → ℕ) → (V → ℕ)} (hg : ∀ x, g x ≤ x) :
    extinctionVector μ ≤ extinctionVector (fun R => (μ R).map g) := by
  have : ∀ R, IsProbabilityMeasure ((μ R).map g) := fun R =>
    Measure.isProbabilityMeasure_map (Measurable.of_discrete).aemeasurable
  exact extinctionVector_mono fun s hs => genFun_le_genFun_map hg hs

end MultitypeGaltonWatson

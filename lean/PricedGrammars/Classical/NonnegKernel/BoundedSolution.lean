/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PricedGrammars.Classical.NonnegKernel.Potential
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The equation `y = s + K y` within a bounded factor of a vector

Let `K` be a nonnegative kernel on a countable index and `w` a finite vector. The equation
`y = s + K y` has exactly one solution within a bounded factor of `w` for every signed source `s`
within a bounded factor of `w` where the potential of `w` is within a bounded factor of `w`, and
conversely where `K • w` is finite and the powers acting on `w` vanish.

## Main results

* `NonnegKernel.existsUnique_eq_add_tsum_of_potential_le` — one solution within a bounded factor,
  where the potential of `w` is within a bounded factor of `w`.
* `NonnegKernel.potential_le_of_eq_add_tsum` — the converse, where `K • w` is finite and the powers
  acting on `w` vanish.
* `NonnegKernel.eq_zero_of_le_smul_of_tendsto` — a bounded solution of the homogeneous inequality
  vanishes where the powers acting on `w` vanish.

## Modeling decisions

* **The space** is the set of real vectors `y` with `|y| ≤ c·w` for a finite `c`; no norm is named.

## Scope

* The kernel and the vector `w` have values in `[0, ∞]`; the source and the solution are real.

## Tags

nonnegative kernel, potential, weighted sup norm, Neumann series
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι} {w : ι → ℝ≥0∞} {C : ℝ≥0∞}

/-- A vector lies below its potential. -/
theorem le_potential (K : NonnegKernel ι) (w : ι → ℝ≥0∞) : w ≤ K.potential w := by
  conv_rhs => rw [potential_eq]
  exact le_self_add

/-- The action of `K` on `w` lies below the potential of `w`. -/
theorem smul_le_potential (K : NonnegKernel ι) (w : ι → ℝ≥0∞) : K • w ≤ K.potential w := by
  conv_rhs => rw [potential_eq]
  exact (NonnegKernel.smul_mono_right K (le_potential K w)).trans le_add_self

/-- The action of `K` on a potential lies below the potential. -/
theorem smul_potential_le (K : NonnegKernel ι) (d : ι → ℝ≥0∞) :
    K • K.potential d ≤ K.potential d := by
  conv_rhs => rw [potential_eq]
  exact le_add_self

/-- **The action in real numbers**: where `(K • z) i` is finite and `z` is finite, its real value is
the sum of the real products. -/
theorem toReal_smul_apply {z : ι → ℝ≥0∞} {i : ι} (h : (K • z) i ≠ ⊤) :
    ((K • z) i).toReal = ∑' j, (K i j).toReal * (z j).toReal := by
  rw [NonnegKernel.smul_apply, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h)]
  exact tsum_congr fun j => ENNReal.toReal_mul

/-- The real products are summable where `(K • z) i` is finite. -/
theorem summable_toReal_mul_toReal {z : ι → ℝ≥0∞} {i : ι} (h : (K • z) i ≠ ⊤) :
    Summable fun j => (K i j).toReal * (z j).toReal := by
  refine (ENNReal.summable_toReal h).congr fun j => ENNReal.toReal_mul

/-- A real vector within a finite factor of a finite vector, against a kernel whose action on that
vector is finite, gives a summable row. -/
theorem summable_toReal_mul {y : ι → ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hw : ∀ i, w i ≠ ⊤)
    (hy : ∀ i, ENNReal.ofReal |y i| ≤ c * w i) {i : ι} (h : (K • w) i ≠ ⊤) :
    Summable fun j => (K i j).toReal * y j := by
  have h1 : (K • (c • w)) i ≠ ⊤ := by
    rw [smul_comm]
    exact ENNReal.mul_ne_top hc h
  refine (summable_toReal_mul_toReal h1).of_norm_bounded fun j => ?_
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hc (hw j))).mp (hy j)

/-- **A bounded solution of the homogeneous inequality vanishes**: if a vector `z` with values in
`[0, ∞]` has `z ≤ K • z` and `z ≤ c·w` with `c` finite, and `(K ^ n • w) i → 0` at every index, then
`z = 0`. -/
theorem eq_zero_of_le_smul_of_tendsto {z : ι → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hz : z ≤ c • w)
    (hK : z ≤ K • z) (h0 : ∀ i, Tendsto (fun n => (K ^ n • w) i) atTop (𝓝 0)) : z = 0 := by
  have hn : ∀ n, z ≤ K ^ n • z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [(pow_succ_smul K n z).1]
      exact ih.trans (NonnegKernel.smul_mono_right _ hK)
  funext i
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => c * (K ^ n • w) i) ?_ fun n => ?_)
    zero_le
  · simpa using ENNReal.Tendsto.const_mul (h0 i) (Or.inr hc)
  · refine (hn n i).trans ((NonnegKernel.smul_mono_right (K ^ n) hz i).trans_eq ?_)
    rw [smul_comm]
    rfl

/-- The powers acting on `w` vanish at every index when the potential of `w` is finite at every
index. -/
theorem tendsto_pow_smul_zero_of_potential_ne_top (h : ∀ i, K.potential w i ≠ ⊤) (i : ι) :
    Tendsto (fun n => (K ^ n • w) i) atTop (𝓝 0) :=
  ENNReal.tendsto_atTop_zero_of_tsum_ne_top (h i)

/-- The absolute value of a real row sum is at most the action on the absolute values. -/
theorem ofReal_abs_tsum_le (y : ι → ℝ) (i : ι) :
    ENNReal.ofReal |∑' j, (K i j).toReal * y j| ≤ (K • fun j => ENNReal.ofReal |y j|) i := by
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun j => ?_)
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  gcongr
  exact ENNReal.ofReal_toReal_le

/-- **One solution within a bounded factor.** Let `w` be a finite vector whose potential under `K`
is at most `C·w`, `C` finite. For every real `s` with `|s| ≤ c·w`, `c` finite, the equation
`y i = s i + Σ_j K i j·y j` has exactly one real solution with `|y| ≤ c'·w` for a finite `c'`, and
that solution has `|y| ≤ c·C·w`. -/
theorem existsUnique_eq_add_tsum_of_potential_le (hw : ∀ i, w i ≠ ⊤) (hC : C ≠ ⊤)
    (h : K.potential w ≤ C • w) {s : ι → ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hs : ∀ i, ENNReal.ofReal |s i| ≤ c * w i) :
    ∃ y : ι → ℝ, (∀ i, ENNReal.ofReal |y i| ≤ c * C * w i) ∧
      (∀ i, y i = s i + ∑' j, (K i j).toReal * y j) ∧
      ∀ y' : ι → ℝ, (∃ c' : ℝ≥0∞, c' ≠ ⊤ ∧ ∀ i, ENNReal.ofReal |y' i| ≤ c' * w i) →
        (∀ i, y' i = s i + ∑' j, (K i j).toReal * y' j) → y' = y := by
  have hCw : ∀ i, C * w i ≠ ⊤ := fun i => ENNReal.mul_ne_top hC (hw i)
  have hpot : ∀ i, K.potential w i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hCw i) (h i)
  have hKw : ∀ i, (K • w) i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (hpot i) (smul_le_potential K w i)
  -- the potentials of the positive and the negative part
  have hpart : ∀ u : ι → ℝ≥0∞, (∀ i, u i ≤ c * w i) →
      ∀ i, K.potential u i ≤ c * C * w i := by
    intro u hu i
    refine (potential_mono K (show u ≤ c • w from hu) i).trans ?_
    rw [← green_smul, smul_comm, green_smul, mul_assoc]
    exact mul_le_mul' le_rfl (h i)
  have hBt : ∀ i, c * C * w i ≠ ⊤ := fun i => ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hC) (hw i)
  set p := K.potential fun i => ENNReal.ofReal (s i) with hp
  set q := K.potential fun i => ENNReal.ofReal (-s i) with hq
  have hple : ∀ i, p i ≤ c * C * w i := hpart _ fun i =>
    (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (hs i)
  have hqle : ∀ i, q i ≤ c * C * w i := hpart _ fun i =>
    (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans (hs i)
  have hpt : ∀ i, p i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hBt i) (hple i)
  have hqt : ∀ i, q i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hBt i) (hqle i)
  have hpe : p = (fun i => ENNReal.ofReal (s i)) + K • p := potential_eq K _
  have hqe : q = (fun i => ENNReal.ofReal (-s i)) + K • q := potential_eq K _
  have hpK : ∀ i, (K • p) i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hpt i) (smul_potential_le K _ i)
  have hqK : ∀ i, (K • q) i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hqt i) (smul_potential_le K _ i)
  have hpr : ∀ i, (p i).toReal = max (s i) 0 + ∑' j, (K i j).toReal * (p j).toReal := fun i => by
    rw [← toReal_smul_apply (hpK i), ← ENNReal.toReal_ofReal', ← ENNReal.toReal_add
      ENNReal.ofReal_ne_top (hpK i)]
    exact congrArg ENNReal.toReal (congrFun hpe i)
  have hqr : ∀ i, (q i).toReal = max (-s i) 0 + ∑' j, (K i j).toReal * (q j).toReal := fun i => by
    rw [← toReal_smul_apply (hqK i), ← ENNReal.toReal_ofReal', ← ENNReal.toReal_add
      ENNReal.ofReal_ne_top (hqK i)]
    exact congrArg ENNReal.toReal (congrFun hqe i)
  have hbd : ∀ i, ENNReal.ofReal |(p i).toReal - (q i).toReal| ≤ c * C * w i := fun i => by
    rw [ENNReal.ofReal_le_iff_le_toReal (hBt i), abs_le]
    have h1 := ENNReal.toReal_mono (hBt i) (hple i)
    have h2 := ENNReal.toReal_mono (hBt i) (hqle i)
    have h3 := ENNReal.toReal_nonneg (a := p i)
    have h4 := ENNReal.toReal_nonneg (a := q i)
    constructor <;> linarith
  have heq : ∀ i, (p i).toReal - (q i).toReal =
      s i + ∑' j, (K i j).toReal * ((p j).toReal - (q j).toReal) := fun i => by
    simp only [mul_sub]
    rw [(summable_toReal_mul_toReal (hpK i)).tsum_sub (summable_toReal_mul_toReal (hqK i)),
      hpr i, hqr i]
    have : max (s i) 0 - max (-s i) 0 = s i := max_zero_sub_max_neg_zero_eq_self (s i)
    linarith
  refine ⟨fun i => (p i).toReal - (q i).toReal, hbd, heq, fun y' ⟨c', hc', hy'⟩ he' => ?_⟩
  -- the difference of two solutions
  set y : ι → ℝ := fun i => (p i).toReal - (q i).toReal
  have hz : (fun i => ENNReal.ofReal |y' i - y i|) = 0 := by
    refine eq_zero_of_le_smul_of_tendsto (K := K) (w := w) (c := c' + c * C)
      (ENNReal.add_ne_top.mpr ⟨hc', ENNReal.mul_ne_top hc hC⟩) (fun i => ?_) (fun i => ?_)
      (tendsto_pow_smul_zero_of_potential_ne_top hpot)
    · refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine (add_le_add (hy' i) (hbd i)).trans_eq ?_
      rw [← add_mul]
      rfl
    · have hd : y' i - y i = ∑' j, (K i j).toReal * (y' j - y j) := by
        simp only [mul_sub]
        rw [(summable_toReal_mul hc' hw hy' (hKw i)).tsum_sub
          (summable_toReal_mul (ENNReal.mul_ne_top hc hC) hw hbd (hKw i)), he' i]
        have := heq i
        change y i = s i + ∑' j, (K i j).toReal * y j at this
        linarith
      change ENNReal.ofReal |y' i - y i| ≤ _
      rw [hd]
      exact ofReal_abs_tsum_le (fun j => y' j - y j) i
  funext i
  have h1 := congrFun hz i
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))

/-- **A bounded solution at the source `w` bounds the potential.** Let `w` be finite with
`(K ^ n • w) i → 0` at every index and `K • w` finite. If a real `y` with `|y| ≤ c·w`, `c` finite,
solves `y i = w i + Σ_j K i j·y j`, then the potential of `w` is at most `c·w`. -/
theorem potential_le_of_eq_add_tsum (hw : ∀ i, w i ≠ ⊤) (hKw : ∀ i, (K • w) i ≠ ⊤)
    (h0 : ∀ i, Tendsto (fun n => (K ^ n • w) i) atTop (𝓝 0)) {y : ι → ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hy : ∀ i, ENNReal.ofReal |y i| ≤ c * w i)
    (he : ∀ i, y i = (w i).toReal + ∑' j, (K i j).toReal * y j) : K.potential w ≤ c • w := by
  have hsum : ∀ i, Summable fun j => (K i j).toReal * y j := fun i =>
    summable_toReal_mul hc hw hy (hKw i)
  have hKy : ∀ (u : ι → ℝ), (∀ i, |u i| ≤ |y i|) → ∀ i,
      (K • fun j => ENNReal.ofReal (u j)) i ≠ ⊤ := by
    intro u hu i
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (hKw i)) ?_
    refine (NonnegKernel.smul_mono_right K (z := c • w) (fun j => ?_) i).trans_eq
      (by rw [smul_comm]; rfl)
    exact (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hu j))).trans (hy j)
  have hneg : ∀ i, |max (-y i) 0| ≤ |y i| := fun i => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  -- the negative part of the solution vanishes
  have hz : (fun i => ENNReal.ofReal (max (-y i) 0)) = 0 := by
    refine eq_zero_of_le_smul_of_tendsto (K := K) (w := w) hc (fun i => ?_) (fun i => ?_) h0
    · exact (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hneg i))).trans (hy i)
    · have hfin := hKy (fun j => max (-y j) 0) hneg i
      refine (ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_
      rw [toReal_smul_apply hfin]
      simp only [ENNReal.toReal_ofReal (le_max_right _ _)]
      have hs2 : Summable fun j => (K i j).toReal * max (-y j) 0 := by
        refine (summable_toReal_mul_toReal hfin).congr fun j => ?_
        rw [ENNReal.toReal_ofReal (le_max_right _ _)]
      refine max_le ?_ (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      have h1 : -∑' j, (K i j).toReal * y j ≤ ∑' j, (K i j).toReal * max (-y j) 0 := by
        rw [← tsum_neg]
        refine (hsum i).neg.tsum_le_tsum (fun j => ?_) hs2
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) ENNReal.toReal_nonneg
      have h2 : 0 ≤ (w i).toReal := ENNReal.toReal_nonneg
      rw [he i]
      linarith
  have hpos : ∀ i, 0 ≤ y i := fun i => by
    have h1 := congrFun hz i
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
    have := (le_max_left (-y i) 0).trans h1
    linarith
  have hfin := hKy y fun i => le_rfl
  refine (potential_le_of_le K (y := fun i => ENNReal.ofReal (y i)) fun i => ?_).trans fun i => ?_
  · refine le_of_eq ?_
    change w i + (K • fun j => ENNReal.ofReal (y j)) i = ENNReal.ofReal (y i)
    rw [he i, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (tsum_nonneg fun j => mul_nonneg ENNReal.toReal_nonneg (hpos j)),
      ENNReal.ofReal_toReal (hw i)]
    congr 1
    rw [← ENNReal.ofReal_toReal (hfin i), toReal_smul_apply (hfin i)]
    simp only [ENNReal.toReal_ofReal (hpos _)]
  · have h1 := hy i
    rw [abs_of_nonneg (hpos i)] at h1
    exact h1

end NonnegKernel

end

end

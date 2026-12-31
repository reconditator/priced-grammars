/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.NeumannAgreement
public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.EntrySumGelfand
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# From a kernel with finite entries on a finite index to a real matrix

A nonnegative kernel `K` with finite entries is read as the real matrix `NonnegKernel.toMatrix K`
(entries through `ENNReal.toReal`), inverse to `NonnegKernel.ofMatrix` on nonnegative matrices.
On a finite index its powers, its action on finite functions and its potential are those of the
matrix (the potential is the Neumann solution `Matrix.neumannSolve` under summability of the
powers), and the spectral radius of a kernel on a finite index is the finite library's
`Matrix.realRadius` of `toMatrix K`: it is below one iff the Green kernel is finite, iff
`K ^ n • x → 0` for one (equivalently every) positive finite `x`; then the only finite harmonic
function is `0`. The `ℓ∞` spectral radius of `PricedGrammars/Classical/NonnegKernel/Rates.lean` is
this spectral radius.

## Main definitions

* `NonnegKernel.toMatrix K` — the real matrix `fun i j => (K i j).toReal`.

## Main results

* `NonnegKernel.toMatrix_ofMatrix`, `NonnegKernel.ofMatrix_toMatrix` — the two readings are
  inverse on nonnegative matrices and on kernels with finite entries.
* `NonnegKernel.toMatrix_pow`, `NonnegKernel.toReal_smul`, `NonnegKernel.potential_eq_neumannSolve`
  — on a finite index with finite entries: powers, the action on a finite function, and (under
  entrywise summability of the powers of `toMatrix K`, with `d` finite) the potential agree with
  the matrix ones; `NonnegKernel.pow_apply_ne_top`, `NonnegKernel.smul_apply_ne_top` — everything
  stays finite.
* `NonnegKernel.pow_eq_ofMatrix`, `NonnegKernel.smul_eq_ofReal_mulVec`,
  `NonnegKernel.tsum_pow_apply_eq_ofReal` — the same identities read in `[0, ∞]`.
* `NonnegKernel.summable_pow_toMatrix_iff` — the powers of `toMatrix K` are summable at `(i, j)`
  iff `green K i j` is finite (finite index, finite entries).
* `NonnegKernel.realRadius_toMatrix_lt_one_iff` — on a finite index with finite entries,
  `(toMatrix K).realRadius < 1` iff `green K i j` is finite for all `i`, `j`.
* `NonnegKernel.realRadius_toMatrix_lt_one_iff_tendsto` — on a finite index with finite entries,
  for `x` positive and finite at every index: `(toMatrix K).realRadius < 1` iff `K ^ n • x → 0`
  at every index.
* `NonnegKernel.tendsto_pow_smul_zero_of_realRadius_lt_one` — below radius one, `K ^ n • y → 0`
  for every finite `y` (finite index, finite entries).
* `NonnegKernel.linftySpectralRadius_eq_realRadius` — on a finite index with finite entries, the
  `ℓ∞` spectral radius is `ENNReal.ofReal (toMatrix K).realRadius`.
* `NonnegKernel.harmonicPart_eq_zero_of_realRadius_lt_one`,
  `NonnegKernel.eq_zero_of_isHarmonic_of_realRadius_lt_one` — below radius one (finite index,
  finite entries) the harmonic part of every finite function vanishes, and the only finite
  harmonic function is `0`.

## Modeling decisions

* The spectral radius of a kernel on a finite index is not redefined: it is read as
  `Matrix.realRadius (toMatrix K)`, and the criteria are the finite library's
  (`Matrix.realRadius_lt_one_iff`, `Matrix.spectralRadius_lt_one_iff_summable_pow_apply`,
  `Matrix.spectralRadius_lt_one_of_pow_mulVec_lt`, `Matrix.tendsto_pow_mulVec_zero_of_summable`),
  transported through the agreement of powers.
* `toMatrix` is defined for every kernel (an infinite entry reads as `0`); the statements carry
  finiteness of the entries wherever the reading must be faithful.

## Scope

* Apart from the two inverse readings `NonnegKernel.toMatrix_ofMatrix` and
  `NonnegKernel.ofMatrix_toMatrix`, only finite index types; on an infinite index the rates of
  `PricedGrammars/Classical/NonnegKernel/Rates.lean` are the available growth rates.
* The criterion in terms of `K ^ n • x → 0` uses one positive finite `x`; no statement is made
  for an `x` with zeros.

## Tags

nonnegative kernel, nonnegative matrix, spectral radius, Neumann series

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-- The real matrix of a kernel: its entries read as real numbers through `ENNReal.toReal` (an
infinite entry is read as `0`). -/
def toMatrix (K : NonnegKernel ι) : Matrix ι ι ℝ := Matrix.of fun i j => (K i j).toReal

theorem toMatrix_apply (K : NonnegKernel ι) (i j : ι) : toMatrix K i j = (K i j).toReal := rfl

theorem toMatrix_nonneg (K : NonnegKernel ι) (i j : ι) : 0 ≤ toMatrix K i j :=
  ENNReal.toReal_nonneg

/-- Reading a nonnegative real matrix as a kernel and back gives the matrix. -/
theorem toMatrix_ofMatrix {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    toMatrix (ofMatrix M) = M := by
  ext i j
  rw [toMatrix_apply, ofMatrix_apply, ENNReal.toReal_ofReal (hM i j)]

/-- Reading a kernel with finite entries as a real matrix and back gives the kernel. -/
theorem ofMatrix_toMatrix {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) :
    ofMatrix (toMatrix K) = K := by
  ext i j
  rw [ofMatrix_apply, toMatrix_apply, ENNReal.ofReal_toReal (hK i j)]

variable [Fintype ι] [DecidableEq ι]

/-- On a finite index, the powers of a kernel with finite entries are the kernels of the powers
of its matrix. -/
theorem pow_eq_ofMatrix {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) (n : ℕ) :
    K ^ n = ofMatrix (toMatrix K ^ n) := by
  conv_lhs => rw [← ofMatrix_toMatrix hK]
  exact ofMatrix_pow (toMatrix_nonneg K) n

omit [Fintype ι] [DecidableEq ι] in
/-- On a finite index, the powers of a kernel with finite entries have finite entries. -/
theorem pow_apply_ne_top [Finite ι] {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) (n : ℕ)
    (i j : ι) : (K ^ n) i j ≠ ⊤ := by
  classical
  have := Fintype.ofFinite ι
  rw [pow_eq_ofMatrix hK]
  exact ENNReal.ofReal_ne_top

/-- On a finite index with finite entries, the matrix of `K ^ n` is the `n`-th power of the matrix
of `K`. -/
theorem toMatrix_pow {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) (n : ℕ) :
    toMatrix (K ^ n) = toMatrix K ^ n := by
  rw [pow_eq_ofMatrix hK, toMatrix_ofMatrix (Matrix.pow_apply_nonneg (toMatrix_nonneg K) n)]

omit [DecidableEq ι] in
/-- On a finite index with finite entries, the action on a finite function is the matrix action,
read in `[0, ∞]`. -/
theorem smul_eq_ofReal_mulVec {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) {y : ι → ℝ≥0∞}
    (hy : ∀ i, y i ≠ ⊤) :
    K • y = fun i => ENNReal.ofReal ((toMatrix K).mulVec (fun j => (y j).toReal) i) := by
  have h := ofMatrix_smul (toMatrix_nonneg K) (d := fun j => (y j).toReal)
    (fun _ => ENNReal.toReal_nonneg)
  rw [ofMatrix_toMatrix hK] at h
  rw [← h]
  congr 1
  funext j
  exact (ENNReal.ofReal_toReal (hy j)).symm

omit [Fintype ι] [DecidableEq ι] in
/-- On a finite index with finite entries, the action on a finite function is finite. -/
theorem smul_apply_ne_top [Finite ι] {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {y : ι → ℝ≥0∞} (hy : ∀ i, y i ≠ ⊤) (i : ι) : (K • y) i ≠ ⊤ := by
  have := Fintype.ofFinite ι
  rw [smul_eq_ofReal_mulVec hK hy]
  exact ENNReal.ofReal_ne_top

omit [DecidableEq ι] in
/-- On a finite index with finite entries, the real reading of the action on a finite function
is the matrix action on its real reading. -/
theorem toReal_smul {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) {y : ι → ℝ≥0∞}
    (hy : ∀ i, y i ≠ ⊤) :
    (fun i => ((K • y) i).toReal) = (toMatrix K).mulVec (fun j => (y j).toReal) := by
  rw [smul_eq_ofReal_mulVec hK hy]
  funext i
  exact ENNReal.toReal_ofReal (Matrix.mulVec_nonneg (toMatrix_nonneg K)
    (fun _ => ENNReal.toReal_nonneg) i)

/-- **The potential is the Neumann solution.** On a finite index with finite entries, a finite
source and entrywise summable powers of `toMatrix K`, the potential is the Neumann solution of the
real system, read in `[0, ∞]`. -/
theorem potential_eq_neumannSolve {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {d : ι → ℝ≥0∞} (hd : ∀ i, d i ≠ ⊤) (hsum : ∀ i j, Summable fun k => (toMatrix K ^ k) i j) :
    potential K d =
      fun i => ENNReal.ofReal ((toMatrix K).neumannSolve (fun j => (d j).toReal) i) := by
  have h := potential_ofMatrix (toMatrix_nonneg K) (d := fun j => (d j).toReal)
    (fun _ => ENNReal.toReal_nonneg) hsum
  rw [ofMatrix_toMatrix hK] at h
  rw [← h]
  congr 1
  funext j
  exact (ENNReal.ofReal_toReal (hd j)).symm

/-- On a finite index with finite entries, the powers of `toMatrix K` are summable at `(i, j)`
iff the Green kernel is finite there. -/
theorem summable_pow_toMatrix_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) (i j : ι) :
    (Summable fun k => (toMatrix K ^ k) i j) ↔ green K i j ≠ ⊤ := by
  have hg : green K i j = ∑' k, ENNReal.ofReal ((toMatrix K ^ k) i j) := by
    rw [green_apply]
    exact tsum_congr fun k => by rw [pow_eq_ofMatrix hK, ofMatrix_apply]
  have hnn : ∀ k, 0 ≤ (toMatrix K ^ k) i j := fun k =>
    Matrix.pow_apply_nonneg (toMatrix_nonneg K) k i j
  rw [hg]
  constructor
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs]
    exact ENNReal.ofReal_ne_top
  · intro h
    have hs := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_ofReal (hnn _)] using hs

/-- **The spectral radius below one.** On a finite index with finite entries,
`(toMatrix K).realRadius < 1` iff the Green kernel of `K` is finite everywhere. -/
theorem realRadius_toMatrix_lt_one_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) :
    (toMatrix K).realRadius < 1 ↔ ∀ i j, green K i j ≠ ⊤ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Matrix.realRadius_eq_zero_of_isEmpty]
    exact ⟨fun _ i => isEmptyElim i, fun _ => one_pos⟩
  · rw [Matrix.realRadius_lt_one_iff,
      Matrix.spectralRadius_lt_one_iff_summable_pow_apply (toMatrix_nonneg K)]
    exact forall_congr' fun i => forall_congr' fun j => summable_pow_toMatrix_iff hK i j

/-- Below radius one, `K ^ n • y → 0` at every index for every finite `y` (finite index, finite
entries). -/
theorem tendsto_pow_smul_zero_of_realRadius_lt_one {K : NonnegKernel ι}
    (hK : ∀ i j, K i j ≠ ⊤) (hρ : (toMatrix K).realRadius < 1) {y : ι → ℝ≥0∞}
    (hy : ∀ i, y i ≠ ⊤) (i : ι) : Tendsto (fun n => (K ^ n • y) i) atTop (𝓝 0) := by
  have hsum := Matrix.summable_pow_apply_of_realRadius_lt_one hρ
  have h := (Matrix.tendsto_pow_mulVec_zero_of_summable hsum (fun j => (y j).toReal) i)
  have h2 := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  rw [smul_eq_ofReal_mulVec (pow_apply_ne_top hK n) hy, toMatrix_pow hK]

/-- **The spectral radius below one, by decay.** On a finite index with finite entries, for `x`
positive and finite at every index: `(toMatrix K).realRadius < 1` iff `K ^ n • x → 0` at every
index. -/
theorem realRadius_toMatrix_lt_one_iff_tendsto {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {x : ι → ℝ≥0∞} (hpos : ∀ i, x i ≠ 0) (hfin : ∀ i, x i ≠ ⊤) :
    (toMatrix K).realRadius < 1 ↔ ∀ i, Tendsto (fun n => (K ^ n • x) i) atTop (𝓝 0) := by
  refine ⟨fun hρ => tendsto_pow_smul_zero_of_realRadius_lt_one hK hρ hfin, fun h => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Matrix.realRadius_eq_zero_of_isEmpty]
    exact one_pos
  have hev : ∀ᶠ n in atTop, (∀ i, (K ^ n • x) i < x i) ∧ 1 ≤ n :=
    (eventually_all.2 fun i => (h i).eventually (gt_mem_nhds (pos_iff_ne_zero.2 (hpos i)))).and
      (eventually_ge_atTop 1)
  obtain ⟨N, hN, hN1⟩ := hev.exists
  rw [Matrix.realRadius_lt_one_iff]
  refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (toMatrix_nonneg K)
    (d := fun j => (x j).toReal) (fun i => ENNReal.toReal_pos (hpos i) (hfin i)) hN1
    fun i => ?_
  have hreal := congrFun (toReal_smul (pow_apply_ne_top hK N) hfin) i
  rw [toMatrix_pow hK] at hreal
  rw [← hreal]
  exact (ENNReal.toReal_lt_toReal (smul_apply_ne_top (pow_apply_ne_top hK N) hfin i)
    (hfin i)).2 (hN i)

/-- Below radius one (finite index, finite entries), the harmonic part of every finite function
vanishes. -/
theorem harmonicPart_eq_zero_of_realRadius_lt_one {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    (hρ : (toMatrix K).realRadius < 1) {x : ι → ℝ≥0∞} (hx : ∀ i, x i ≠ ⊤) :
    harmonicPart K x = 0 := by
  funext i
  exact le_antisymm (ge_of_tendsto (tendsto_pow_smul_zero_of_realRadius_lt_one hK hρ hx i)
    (Eventually.of_forall fun n => harmonicPart_le_pow_smul K x n i)) bot_le

/-- Below radius one (finite index, finite entries), the only finite harmonic function is `0`. -/
theorem eq_zero_of_isHarmonic_of_realRadius_lt_one {K : NonnegKernel ι}
    (hK : ∀ i j, K i j ≠ ⊤) (hρ : (toMatrix K).realRadius < 1) {h : ι → ℝ≥0∞}
    (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤) : h = 0 := by
  have h1 := le_harmonicPart hh le_rfl
  rw [harmonicPart_eq_zero_of_realRadius_lt_one hK hρ hfin] at h1
  exact le_antisymm h1 bot_le

/-- On a finite index with finite entries, the row sums of `K ^ n` are those of the real matrix. -/
theorem tsum_pow_apply_eq_ofReal {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) (n : ℕ) (i : ι) :
    ∑' j, (K ^ n) i j = ENNReal.ofReal (∑ j, (toMatrix K ^ n) i j) := by
  rw [pow_eq_ofMatrix hK, tsum_fintype, ENNReal.ofReal_sum_of_nonneg
    fun j _ => Matrix.pow_apply_nonneg (toMatrix_nonneg K) n i j]
  rfl

/-- **The `ℓ∞` spectral radius is the spectral radius** on a finite index with finite entries:
`linftySpectralRadius K = ofReal (toMatrix K).realRadius` (Gelfand's formula, through the finite
library's `Matrix.tendsto_sum_pow_rpow_realRadius`). -/
theorem linftySpectralRadius_eq_realRadius {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) :
    linftySpectralRadius K = ENNReal.ofReal (toMatrix K).realRadius := by
  set A := toMatrix K with hA
  have hAnn : ∀ i j, 0 ≤ A i j := toMatrix_nonneg K
  set S : ℕ → ℝ := fun n => ∑ i, ∑ j, (A ^ n) i j with hS
  have hrow : ∀ n i, 0 ≤ ∑ j, (A ^ n) i j := fun n i =>
    Finset.sum_nonneg fun j _ => Matrix.pow_apply_nonneg hAnn n i j
  have hSnn : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun i _ => hrow n i
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : ∀ n, linftyNorm (K ^ (n + 1)) = 0 := fun n => by simp [linftyNorm]
    rw [Matrix.realRadius_eq_zero_of_isEmpty, ENNReal.ofReal_zero]
    refine le_antisymm ?_ bot_le
    have := linftySpectralRadius_le K 0
    rw [h0, ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the norm of `K ^ n` lies between `S n / card ι` and `S n`
  have hup : ∀ n, linftyNorm (K ^ n) ≤ ENNReal.ofReal (S n) := fun n =>
    iSup_le fun i => by
      rw [tsum_pow_apply_eq_ofReal hK]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun i _ => hrow n i)
        (Finset.mem_univ i))
  have hlow : ∀ n, ENNReal.ofReal (S n / Fintype.card ι) ≤ linftyNorm (K ^ n) := fun n => by
    rw [ENNReal.ofReal_div_of_pos hc]
    refine ENNReal.div_le_of_le_mul ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hrow n i]
    calc ∑ i, ENNReal.ofReal (∑ j, (A ^ n) i j) ≤ ∑ _i : ι, linftyNorm (K ^ n) :=
          Finset.sum_le_sum fun i _ => by
            rw [← tsum_pow_apply_eq_ofReal hK]
            exact tsum_le_linftyNorm _ i
      _ = linftyNorm (K ^ n) * ENNReal.ofReal (Fintype.card ι) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
            ENNReal.ofReal_natCast]
  -- the real limits
  have hG : Tendsto (fun n : ℕ => S n ^ (1 / (n : ℝ))) atTop (𝓝 A.realRadius) :=
    Matrix.tendsto_sum_pow_rpow_realRadius hAnn
  have hcard : Tendsto (fun n : ℕ => ((Fintype.card ι : ℝ)) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h := ((Real.continuousAt_const_rpow hc.ne').tendsto).comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.rpow_zero] at h
    exact h
  have hGlow : Tendsto (fun n : ℕ => (S n / Fintype.card ι) ^ (1 / (n : ℝ))) atTop
      (𝓝 A.realRadius) := by
    have h := hG.div hcard one_ne_zero
    rw [div_one] at h
    refine h.congr fun n => ?_
    exact (Real.div_rpow (hSnn n) hc.le _).symm
  have hpow : ∀ n : ℕ, (0 : ℝ) ≤ 1 / (n : ℝ) := fun n => by positivity
  refine linftySpectralRadius_eq_of_tendsto ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ENNReal.tendsto_ofReal hGlow)
    (ENNReal.tendsto_ofReal hG) (fun n => ?_) (fun n => ?_)
  · rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hSnn n) hc.le) (hpow n)]
    exact ENNReal.rpow_le_rpow (hlow n) (hpow n)
  · rw [← ENNReal.ofReal_rpow_of_nonneg (hSnn n) (hpow n)]
    exact ENNReal.rpow_le_rpow (hup n) (hpow n)

end NonnegKernel

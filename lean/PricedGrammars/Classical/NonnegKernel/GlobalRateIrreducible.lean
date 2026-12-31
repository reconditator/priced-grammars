/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegMatrix.PerronDirection

/-!
# Growth rates of an irreducible nonnegative kernel

For an irreducible nonnegative kernel `K` (`NonnegKernel.IsIrreducible`: every state reaches every
state along nonzero entries) the row growth rate, the lower row growth rate, the convergence norm
and the attainment of the row growth rate do not depend on the state. On a finite index with finite
entries, the three rates, the bounded spectral radius and the bounded Collatz–Wielandt number equal
the spectral radius `ENNReal.ofReal (toMatrix K).realRadius`.

## Main results

* `NonnegKernel.IsIrreducible.rowGrowthRate_eq`, `NonnegKernel.IsIrreducible.lowerRowGrowthRate_eq`,
  `NonnegKernel.IsIrreducible.convergenceNorm_eq`,
  `NonnegKernel.IsIrreducible.isRowGrowthRateAttained_iff` — invariance over the states, for every
  irreducible kernel on any index.
* `NonnegKernel.IsIrreducible.rowGrowthRate_eq_realRadius` (the row growth rate and its lower
  companion, in one statement),
  `NonnegKernel.IsIrreducible.convergenceNorm_eq_realRadius`,
  `NonnegKernel.IsIrreducible.boundedCollatzWielandt_eq_realRadius`,
  `NonnegKernel.boundedSpectralRadius_eq_realRadius` — on a finite index with finite entries
  (irreducible for the first three), every rate is `ENNReal.ofReal (toMatrix K).realRadius`.

## Modeling decisions

* Irreducibility is `NonnegKernel.IsIrreducible`; a path from `i` to `j` gives a
  power with `(K ^ a) i j ≠ 0` (`NonnegKernel.exists_pow_apply_ne_zero_iff`).
* On a finite index the spectral radius is the finite library's `Matrix.realRadius` of
  `NonnegKernel.toMatrix K`; its Perron vector
  (`Matrix.exists_mem_stdSimplex_mulVec_eq_realRadius_mul`)
  is read as a positive finite eigenfunction of the kernel.

## Scope

* The invariance of the bounded Collatz–Wielandt number over the states of an irreducible kernel
  on an infinite index is not proved (moving a bounded test function along a path need not keep
  it bounded).
* No periodicity is used or claimed.

## Tags

nonnegative kernel, irreducible, growth rate, convergence norm, spectral radius

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter PowerSeries

namespace NonnegKernel

variable {ι : Type*}

theorem IsIrreducible.exists_pow_apply_ne_zero {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (i j : ι) : ∃ a, (K ^ a) i j ≠ 0 :=
  (exists_pow_apply_ne_zero_iff K i j).2 (hK i j).to_reflTransGen

/-- One segment of `a` steps from `i` to `j` in front of the action of the powers on `y` at `j`. -/
theorem pow_apply_mul_le_pow_add_smul (K : NonnegKernel ι) (y : ι → ℝ≥0∞) (a n : ℕ)
    (i j : ι) : (K ^ a) i j * (K ^ n • y) j ≤ (K ^ (n + a) • y) i := by
  rw [add_comm, pow_add, mul_smul, smul_apply]
  exact ENNReal.le_tsum (f := fun l => (K ^ a) i l * (K ^ n • y) l) j

theorem IsIrreducible.rowGrowthRate_le {K : NonnegKernel ι} (hK : K.IsIrreducible) (i j : ι) :
    rowGrowthRate K j ≤ rowGrowthRate K i := by
  obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
  exact ENNReal.limsup_rpow_le_of_le_shift ha a fun n =>
    ⟨a, le_rfl, pow_apply_mul_le_pow_add_smul K _ a n i j⟩

/-- **The row growth rate of an irreducible kernel does not depend on the state.** -/
theorem IsIrreducible.rowGrowthRate_eq {K : NonnegKernel ι} (hK : K.IsIrreducible) (i j : ι) :
    rowGrowthRate K i = rowGrowthRate K j :=
  le_antisymm (hK.rowGrowthRate_le j i) (hK.rowGrowthRate_le i j)

/-- **The lower row growth rate of an irreducible kernel does not depend on the state.** -/
theorem IsIrreducible.lowerRowGrowthRate_eq {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (i j : ι) : lowerRowGrowthRate K i = lowerRowGrowthRate K j := by
  have key : ∀ i j, lowerRowGrowthRate K j ≤ lowerRowGrowthRate K i := fun i j => by
    obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
    exact ENNReal.liminf_rpow_le_of_le_shift ha a fun n => pow_apply_mul_le_pow_add_smul K _ a n i j
  exact le_antisymm (key j i) (key i j)

/-- A loop `i → j → j → i` in front of the return mass at `j`. -/
theorem pow_apply_mul_le_pow_add_apply (K : NonnegKernel ι) (a b n : ℕ) (i j : ι) :
    (K ^ a) i j * (K ^ b) j i * (K ^ n) j j ≤ (K ^ (n + (a + b))) i i := by
  have h : K ^ (n + (a + b)) = K ^ a * (K ^ n * K ^ b) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h, mul_apply]
  calc (K ^ a) i j * (K ^ b) j i * (K ^ n) j j = (K ^ a) i j * ((K ^ n) j j * (K ^ b) j i) := by
        ring
    _ ≤ (K ^ a) i j * (K ^ n * K ^ b) j i := by
        gcongr
        rw [mul_apply]
        exact ENNReal.le_tsum (f := fun l => (K ^ n) j l * (K ^ b) l i) j
    _ ≤ ∑' l, (K ^ a) i l * (K ^ n * K ^ b) l i :=
        ENNReal.le_tsum (f := fun l => (K ^ a) i l * (K ^ n * K ^ b) l i) j

/-- **The convergence norm of an irreducible kernel does not depend on the state.** -/
theorem IsIrreducible.convergenceNorm_eq {K : NonnegKernel ι} (hK : K.IsIrreducible) (i j : ι) :
    convergenceNorm K i = convergenceNorm K j := by
  have key : ∀ i j, convergenceNorm K j ≤ convergenceNorm K i := fun i j => by
    obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
    obtain ⟨b, hb⟩ := hK.exists_pow_apply_ne_zero j i
    exact ENNReal.limsup_rpow_le_of_le_shift (mul_ne_zero ha hb) (a + b) fun n =>
      ⟨a + b, le_rfl, pow_apply_mul_le_pow_add_apply K a b n i j⟩
  exact le_antisymm (key j i) (key i j)

/-- The value of the row-sum series at `i` dominates that at `j`, one segment of `a` steps in
front. -/
theorem mul_evalENNReal_rowSumSeries_le (K : NonnegKernel ι) (a : ℕ) (i j : ι) (z : ℝ≥0∞) :
    (K ^ a) i j * z ^ a * evalENNReal (rowSumSeries K j) z ≤
      evalENNReal (rowSumSeries K i) z := by
  rw [evalENNReal_apply, evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective a)
    (fun m => coeff m (rowSumSeries K i) * z ^ m))
  refine ENNReal.tsum_le_tsum fun n => ?_
  simp only [coeff_rowSumSeries]
  calc (K ^ a) i j * z ^ a * ((K ^ n • fun _ => (1 : ℝ≥0∞)) j * z ^ n)
      = (K ^ a) i j * (K ^ n • fun _ => (1 : ℝ≥0∞)) j * z ^ (n + a) := by ring
    _ ≤ (K ^ (n + a) • fun _ => (1 : ℝ≥0∞)) i * z ^ (n + a) := by
        gcongr; exact pow_apply_mul_le_pow_add_smul K _ a n i j

/-- **Attainment of the row growth rate does not depend on the state** of an irreducible
kernel. -/
theorem IsIrreducible.isRowGrowthRateAttained_iff {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (i j : ι) : IsRowGrowthRateAttained K i ↔ IsRowGrowthRateAttained K j := by
  have key : ∀ i j, IsRowGrowthRateAttained K i → IsRowGrowthRateAttained K j := fun i j hi => by
    rw [NonnegKernel.isRowGrowthRateAttained_iff] at hi ⊢
    rw [hK.rowGrowthRate_eq j i]
    set z := (rowGrowthRate K i)⁻¹
    rcases eq_or_ne z 0 with hz | hz
    · rw [hz, evalENNReal_zero_right, coeff_rowSumSeries]
      simp
    obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
    intro htop
    have h := mul_evalENNReal_rowSumSeries_le K a i j z
    rw [htop, ENNReal.mul_top (mul_ne_zero ha (pow_ne_zero _ hz)), top_le_iff] at h
    exact hi h
  exact ⟨key i j, key j i⟩

/-! ## Finite index -/

theorem linftyNorm_ne_top [Finite ι] {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) :
    linftyNorm K ≠ ⊤ := by
  have := Fintype.ofFinite ι
  refine ne_top_of_le_ne_top (b := ∑ i, ∑ j, K i j) ?_ (iSup_le fun i => ?_)
  · exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => hK i j
  · rw [tsum_fintype]
    exact Finset.single_le_sum (f := fun i => ∑ j, K i j) (fun _ _ => zero_le)
      (Finset.mem_univ i)

/-- On a finite index with finite entries, the bounded spectral radius is the spectral radius. -/
theorem boundedSpectralRadius_eq_realRadius [Fintype ι] [DecidableEq ι] {K : NonnegKernel ι}
    (hK : ∀ i j, K i j ≠ ⊤) :
    boundedSpectralRadius K = ENNReal.ofReal (toMatrix K).realRadius := by
  rw [boundedSpectralRadius_eq_linftySpectralRadius (linftyNorm_ne_top hK),
    linftySpectralRadius_eq_realRadius hK]

/-- The Perron vector of an irreducible kernel with finite entries on a finite index, read in
`[0, ∞]`: positive, finite, and an eigenfunction at `ENNReal.ofReal (toMatrix K).realRadius`. -/
theorem IsIrreducible.exists_perron [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : NonnegKernel ι} (hK : K.IsIrreducible) (hfin : ∀ i j, K i j ≠ ⊤) :
    ∃ v : ι → ℝ≥0∞, (∀ i, v i ≠ 0) ∧ (∀ i, v i ≠ ⊤) ∧
      K • v = ENNReal.ofReal (toMatrix K).realRadius • v := by
  obtain ⟨w, hw, hwK⟩ := Matrix.exists_mem_stdSimplex_mulVec_eq_realRadius_mul
    (toMatrix_nonneg K)
  set r := ENNReal.ofReal (toMatrix K).realRadius
  set v : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (w i) with hv
  have hvtop : ∀ i, v i ≠ ⊤ := fun i => ENNReal.ofReal_ne_top
  have hKv : K • v = r • v := by
    rw [smul_eq_ofReal_mulVec hfin hvtop]
    funext i
    have hw' : (fun j => (v j).toReal) = w := funext fun j => ENNReal.toReal_ofReal (hw.1 j)
    rw [hw', hwK i, ENNReal.ofReal_mul (Matrix.realRadius_nonneg _), Pi.smul_apply, smul_eq_mul]
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have hsum := hw.2
    have : ∀ j, w j = 0 := fun j => le_antisymm (ENNReal.ofReal_eq_zero.1 (h j)) (hw.1 j)
    simp [this] at hsum
  refine ⟨v, fun i => ?_, hvtop, hKv⟩
  obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
  intro hvi
  have hle := pow_smul_le_pow_smul_of_smul_le hKv.le a i
  rw [Pi.smul_apply, smul_eq_mul, hvi, mul_zero, nonpos_iff_eq_zero, smul_apply,
    ENNReal.tsum_eq_zero] at hle
  exact mul_ne_zero ha hj (hle j)

/-- On a finite index with finite entries, for an irreducible kernel: the row growth rate at
every state is the spectral radius. -/
theorem IsIrreducible.rowGrowthRate_eq_realRadius [Fintype ι] [DecidableEq ι]
    {K : NonnegKernel ι} (hK : K.IsIrreducible) (hfin : ∀ i j, K i j ≠ ⊤) (i : ι) :
    rowGrowthRate K i = ENNReal.ofReal (toMatrix K).realRadius ∧
      lowerRowGrowthRate K i = ENNReal.ofReal (toMatrix K).realRadius := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨v, hv0, hvtop, hKv⟩ := hK.exists_perron hfin
  set r := ENNReal.ofReal (toMatrix K).realRadius
  obtain ⟨kmin, hkmin⟩ := Finite.exists_min v
  obtain ⟨kmax, hkmax⟩ := Finite.exists_max v
  set m := v kmin
  set M := v kmax
  -- upper bound
  have hup : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) i ≤ m⁻¹ * v i * r ^ n := by
    intro n
    have h1 : (fun _ => (1 : ℝ≥0∞)) ≤ m⁻¹ • v := fun j => by
      rw [Pi.smul_apply, smul_eq_mul]
      calc (1 : ℝ≥0∞) = m⁻¹ * m := (ENNReal.inv_mul_cancel (hv0 kmin) (hvtop kmin)).symm
        _ ≤ m⁻¹ * v j := by gcongr; exact hkmin j
    calc (K ^ n • fun _ => (1 : ℝ≥0∞)) i ≤ (K ^ n • (m⁻¹ • v)) i := smul_mono_right _ h1 i
      _ = m⁻¹ * (K ^ n • v) i := by rw [smul_comm, Pi.smul_apply, smul_eq_mul]
      _ ≤ m⁻¹ * (r ^ n * v i) := by
          gcongr
          simpa using pow_smul_le_pow_smul_of_smul_le hKv.le n i
      _ = m⁻¹ * v i * r ^ n := by ring
  -- lower bound
  have hlow : ∀ n, v i / M * r ^ n ≤ (K ^ n • fun _ => (1 : ℝ≥0∞)) i := by
    intro n
    have h1 : r ^ n * v i ≤ (K ^ n • v) i := by
      simpa using pow_smul_le_pow_smul_of_le_smul hKv.ge n i
    have h2 : (K ^ n • v) i ≤ M * (K ^ n • fun _ => (1 : ℝ≥0∞)) i := by
      calc (K ^ n • v) i ≤ (K ^ n • (M • fun _ => (1 : ℝ≥0∞))) i :=
            smul_mono_right _ (fun j => by simpa using hkmax j) i
        _ = M * (K ^ n • fun _ => (1 : ℝ≥0∞)) i := by
            rw [smul_comm, Pi.smul_apply, smul_eq_mul]
    calc v i / M * r ^ n = r ^ n * v i * M⁻¹ := by rw [ENNReal.div_eq_inv_mul]; ring
      _ ≤ M * (K ^ n • fun _ => (1 : ℝ≥0∞)) i * M⁻¹ := mul_le_mul_left (h1.trans h2) _
      _ = (K ^ n • fun _ => (1 : ℝ≥0∞)) i := by
          rw [mul_comm M, mul_assoc, ENNReal.mul_inv_cancel (hv0 kmax) (hvtop kmax), mul_one]
  have hC0 : m⁻¹ * v i ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 (hvtop kmin)) (hv0 i)
  have hCtop : m⁻¹ * v i ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (hv0 kmin)) (hvtop i)
  have hc0 : v i / M ≠ 0 := ENNReal.div_ne_zero.2 ⟨hv0 i, hvtop kmax⟩
  have hctop : v i / M ≠ ⊤ := ENNReal.div_ne_top (hvtop i) (hv0 kmax)
  have hU : rowGrowthRate K i ≤ r := by
    rw [rowGrowthRate, ← (ENNReal.tendsto_mul_pow_rpow_one_div hC0 hCtop r).limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun n =>
      ENNReal.rpow_le_rpow (hup n) (by positivity)) (by isBoundedDefault) (by isBoundedDefault)
  have hL : r ≤ lowerRowGrowthRate K i := by
    rw [lowerRowGrowthRate, ← (ENNReal.tendsto_mul_pow_rpow_one_div hc0 hctop r).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      ENNReal.rpow_le_rpow (hlow n) (by positivity)) (by isBoundedDefault) (by isBoundedDefault)
  have hLU := lowerRowGrowthRate_le_rowGrowthRate K i
  exact ⟨le_antisymm hU (hL.trans hLU), le_antisymm (hLU.trans hU) hL⟩

/-- On a finite index with finite entries, for an irreducible kernel: the convergence norm at
every state is the spectral radius. -/
theorem IsIrreducible.convergenceNorm_eq_realRadius [Fintype ι] [DecidableEq ι]
    {K : NonnegKernel ι} (hK : K.IsIrreducible) (hfin : ∀ i j, K i j ≠ ⊤) (i : ι) :
    convergenceNorm K i = ENNReal.ofReal (toMatrix K).realRadius := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨v, hv0, hvtop, hKv⟩ := hK.exists_perron hfin
  set r := ENNReal.ofReal (toMatrix K).realRadius
  refine le_antisymm ((convergenceNorm_le_rowGrowthRate K i).trans
    (hK.rowGrowthRate_eq_realRadius hfin i).1.le) ?_
  obtain ⟨kmax, hkmax⟩ := Finite.exists_max v
  set M := v kmax
  -- a return path from every state, with bounded length and a uniform lower bound
  choose b hb using fun j => hK.exists_pow_apply_ne_zero j i
  set B := Finset.univ.sup b
  obtain ⟨jmin, hjmin⟩ := Finite.exists_min fun j => (K ^ b j) j i
  set c0 := (K ^ b jmin) jmin i
  set N : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  have hN0 : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
  have hNtop : N ≠ ⊤ := ENNReal.natCast_ne_top _
  set c := v i / (N * M) * c0
  have hc : c ≠ 0 := mul_ne_zero (ENNReal.div_ne_zero.2 ⟨hv0 i,
    ENNReal.mul_ne_top hNtop (hvtop kmax)⟩) (hb jmin)
  have hshift : ∀ n, ∃ s ≤ B, c * r ^ n ≤ (K ^ (n + s)) i i := by
    intro n
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => (K ^ n) i j)
      Finset.univ_nonempty
    refine ⟨b j, Finset.le_sup (f := b) (Finset.mem_univ j), ?_⟩
    have h1 : r ^ n * v i ≤ N * M * (K ^ n) i j := by
      calc r ^ n * v i ≤ (K ^ n • v) i := by
            simpa using pow_smul_le_pow_smul_of_le_smul hKv.ge n i
        _ = ∑ l, (K ^ n) i l * v l := by rw [smul_apply, tsum_fintype]
        _ ≤ ∑ _l : ι, (K ^ n) i j * M := Finset.sum_le_sum fun l _ =>
            mul_le_mul' (hj l (Finset.mem_univ l)) (hkmax l)
        _ = N * M * (K ^ n) i j := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h2 : (K ^ n) i j * (K ^ b j) j i ≤ (K ^ (n + b j)) i i := by
      rw [pow_add, mul_apply]
      exact ENNReal.le_tsum (f := fun l => (K ^ n) i l * (K ^ b j) l i) j
    have hNM0 : N * M ≠ 0 := mul_ne_zero hN0 (hv0 kmax)
    have hNMtop : N * M ≠ ⊤ := ENNReal.mul_ne_top hNtop (hvtop kmax)
    calc c * r ^ n = r ^ n * v i * (N * M)⁻¹ * c0 := by
          rw [show c = v i / (N * M) * c0 from rfl, ENNReal.div_eq_inv_mul]; ring
      _ ≤ N * M * (K ^ n) i j * (N * M)⁻¹ * (K ^ b j) j i := by
          gcongr
          exact hjmin j
      _ = (K ^ n) i j * (K ^ b j) j i := by
          rw [mul_comm (N * M), mul_assoc ((K ^ n) i j), ENNReal.mul_inv_cancel hNM0 hNMtop,
            mul_one]
      _ ≤ (K ^ (n + b j)) i i := h2
  have h := ENNReal.limsup_rpow_le_of_le_shift (x := fun m => (K ^ m) i i)
    (y := fun n => r ^ n) hc B hshift
  rw [← ((ENNReal.tendsto_mul_pow_rpow_one_div one_ne_zero ENNReal.one_ne_top r).congr
    fun n => by rw [one_mul]).limsup_eq]
  exact h

/-- On a finite index with finite entries, for an irreducible kernel: the bounded
Collatz–Wielandt number at every state is the spectral radius. -/
theorem IsIrreducible.boundedCollatzWielandt_eq_realRadius [Fintype ι] [DecidableEq ι]
    {K : NonnegKernel ι} (hK : K.IsIrreducible) (hfin : ∀ i j, K i j ≠ ⊤) (i : ι) :
    boundedCollatzWielandt K i = ENNReal.ofReal (toMatrix K).realRadius := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨v, hv0, hvtop, hKv⟩ := hK.exists_perron hfin
  obtain ⟨kmax, hkmax⟩ := Finite.exists_max v
  refine le_antisymm ((boundedCollatzWielandt_le_lowerRowGrowthRate K i).trans
    (hK.rowGrowthRate_eq_realRadius hfin i).2.le) ?_
  exact le_boundedCollatzWielandt (ne_top_of_le_ne_top (hvtop kmax) (iSup_le hkmax)) (hv0 i)
    hKv.ge

end NonnegKernel

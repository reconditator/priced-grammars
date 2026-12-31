/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
import PricedGrammars.Classical.NonnegKernel.FiniteIndexSpectralReadings
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RClassification
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# The bounded Collatz–Wielandt number is attained on finitely supported rows

An irreducible nonnegative kernel on an infinite index set, with finite entries and rows of finite
support, has, at every finite number from its convergence norm up, a positive finite eigenvector
(Pruitt). So, on any number of indices, its bounded Collatz–Wielandt number is finite exactly when
some positive finite vector `y` has `(K y)(j)/y(j)` equal to it at every `j`.

## Main results

* `NonnegKernel.IsIrreducible.exists_scaledHarmonic_of_finite_support` — the eigenvector.
* `NonnegKernel.IsIrreducible.boundedCollatzWielandt_ne_top_iff_exists` — the number is finite
  exactly when it is attained.

## Modeling decisions

* The eigenvector is a limit of columns of Green kernels at eigenvalues decreasing to the given one,
  along column indices leaving every finite set; the limit is taken along an ultrafilter in
  `[0, ∞]`, so the index set need not be countable.

## Scope

* Irreducible kernels with finite entries and rows of finite support. The eigenvector may be
  unbounded. With one infinite row the number need not be attained
  (`PricedGrammars.Classical.NonnegKernel.CollatzWielandtAttainedWitness`).

## References

* W. E. Pruitt, *Eigenvalues of non-negative matrices*, Ann. Math. Statist. 35 (1964).

## Tags

nonnegative kernel, eigenvector, Collatz–Wielandt number, convergence norm, Green kernel, finitely
supported rows
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι}

/-- `K^a` times the Green kernel is at most the Green kernel. -/
theorem pow_apply_mul_green_apply_le (K : NonnegKernel ι) (a : ℕ) (j i k : ι) :
    (K ^ a) j i * green K i k ≤ green K j k := by
  calc (K ^ a) j i * green K i k = ∑' n, (K ^ a) j i * (K ^ n) i k := by
        rw [green_apply, ENNReal.tsum_mul_left]
    _ ≤ ∑' n, (K ^ (n + a)) j k := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [add_comm, pow_add, mul_apply]
        exact ENNReal.le_tsum (f := fun i => (K ^ a) j i * (K ^ n) i k) i
    _ ≤ green K j k := ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective a) _

/-- For an irreducible kernel with a finite diagonal entry of the Green kernel in every column, the
Green kernel is finite and nonzero everywhere. -/
theorem IsIrreducible.green_apply_ne_zero_and_ne_top (hK : K.IsIrreducible)
    (hd : ∀ j, green K j j ≠ ⊤) (i j : ι) : green K i j ≠ 0 ∧ green K i j ≠ ⊤ := by
  constructor
  · obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
    exact fun h => ha (ENNReal.tsum_eq_zero.mp h a)
  · obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero j i
    intro h
    have h1 := pow_apply_mul_green_apply_le K a j i j
    rw [h, ENNReal.mul_top ha, top_le_iff] at h1
    exact hd j h1

/-- **Eigenvectors at every number from the convergence norm up, for finitely supported rows**
(Pruitt). Let `K` be irreducible on an infinite index set, with finite entries and rows of finite
support, and `ρ < ∞` at least the convergence norm at some index. Then some `y`, positive and finite
at every index, has `K y = ρ y`. -/
theorem IsIrreducible.exists_scaledHarmonic_of_finite_support [Infinite ι] (hK : K.IsIrreducible)
    (hfin : ∀ i j, K i j ≠ ⊤) (hrow : ∀ i, (Function.support (K i)).Finite) {ρ : ℝ≥0∞}
    (hρt : ρ ≠ ⊤) {o : ι} (hρ : convergenceNorm K o ≤ ρ) :
    ∃ y : ι → ℝ≥0∞, (∀ i, 0 < y i) ∧ (∀ i, y i ≠ ⊤) ∧ K • y = ρ • y := by
  classical
  -- eigenvalues decreasing to `ρ`
  set r : ℕ → ℝ≥0∞ := fun n => ρ + ((n : ℝ≥0∞) + 1)⁻¹ with hr
  have hinv0 : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := fun n => ENNReal.inv_ne_zero.mpr (by simp)
  have hinv1 : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≤ 1 := fun n => ENNReal.inv_le_one.mpr le_add_self
  have hr0 : ∀ n, r n ≠ 0 := fun n h => hinv0 n (add_eq_zero.mp h).2
  have hr1 : ∀ n, r n ≤ ρ + 1 := fun n => add_le_add le_rfl (hinv1 n)
  have hρ1 : ρ + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hρt, ENNReal.one_ne_top⟩
  have hρ10 : ρ + 1 ≠ 0 := by simp
  have hrt : ∀ n, r n ≠ ⊤ := fun n => ne_top_of_le_ne_top hρ1 (hr1 n)
  have hρr : ∀ n, ρ < r n := fun n => ENNReal.lt_add_right hρt (hinv0 n)
  have hrlim : Tendsto r atTop (𝓝 ρ) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have h2 := (tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
      simpa using h2
    simpa using tendsto_const_nhds.add h1
  set L : ℕ → NonnegKernel ι := fun n => (r n)⁻¹ • K with hL
  have hLapp : ∀ n i j, L n i j = (r n)⁻¹ * K i j := fun _ _ _ => rfl
  have hLirr : ∀ n, (L n).IsIrreducible := fun n => hK.smul (ENNReal.inv_ne_zero.mpr (hrt n))
  have hdiag : ∀ n j, green (L n) j j ≠ ⊤ := by
    intro n j
    rw [green_apply_self_ne_top_iff]
    left
    rw [convergenceNorm_smul K (ENNReal.inv_ne_top.mpr (hr0 n)), hK.convergenceNorm_eq j o]
    calc (r n)⁻¹ * convergenceNorm K o ≤ (r n)⁻¹ * ρ := mul_le_mul' le_rfl hρ
      _ < (r n)⁻¹ * r n := (ENNReal.mul_lt_mul_iff_right (ENNReal.inv_ne_zero.mpr (hrt n))
          (ENNReal.inv_ne_top.mpr (hr0 n))).mpr (hρr n)
      _ = 1 := ENNReal.inv_mul_cancel (hr0 n) (hrt n)
  have hg := fun n i j => (hLirr n).green_apply_ne_zero_and_ne_top (hdiag n) i j
  -- the normalised columns
  set y : ι × ℕ → ι → ℝ≥0∞ := fun p i => green (L p.2) i p.1 / green (L p.2) o p.1 with hy
  have hyo : ∀ p, y p o = 1 := fun p => ENNReal.div_self (hg p.2 o p.1).1 (hg p.2 o p.1).2
  have hcol : ∀ p i, (K • y p) i = r p.2 *
      ((L p.2 * green (L p.2)) i p.1 / green (L p.2) o p.1) := by
    intro p i
    rw [smul_apply, mul_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [hLapp]
    change K i j * (green (L p.2) j p.1 / green (L p.2) o p.1) = _
    calc K i j * (green (L p.2) j p.1 / green (L p.2) o p.1)
        = (r p.2 * (r p.2)⁻¹) * (K i j * (green (L p.2) j p.1 / green (L p.2) o p.1)) := by
          rw [ENNReal.mul_inv_cancel (hr0 _) (hrt _), one_mul]
      _ = _ := by
          rw [div_eq_mul_inv]
          ring
  have hyle : ∀ p, K • y p ≤ r p.2 • y p := by
    intro p i
    rw [hcol, Pi.smul_apply, smul_eq_mul]
    refine mul_le_mul' le_rfl (ENNReal.div_le_div_right ?_ _)
    conv_rhs => rw [green_eq_one_add_mul_green]
    exact le_add_self
  have hyeq : ∀ p i, i ≠ p.1 → (K • y p) i = r p.2 * y p i := by
    intro p i hi
    rw [hcol]
    refine congrArg (fun a => r p.2 * (a / green (L p.2) o p.1)) ?_
    conv_rhs => rw [green_eq_one_add_mul_green]
    rw [add_apply, one_apply_of_ne hi, zero_add]
  -- two-sided bounds
  have hpow : ∀ p (m : ℕ) i j, (K ^ m) i j * y p j ≤ (ρ + 1) ^ m * y p i := by
    intro p m i j
    calc (K ^ m) i j * y p j ≤ (K ^ m • y p) i :=
          ENNReal.le_tsum (f := fun j => (K ^ m) i j * y p j) j
      _ ≤ (r p.2 ^ m • y p) i := pow_smul_le_pow_smul_of_smul_le (hyle p) m i
      _ ≤ (ρ + 1) ^ m * y p i := mul_le_mul' (pow_le_pow_left₀ zero_le (hr1 _) m) le_rfl
  have hlow : ∀ i, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ p, c ≤ y p i := by
    intro i
    obtain ⟨m, hm⟩ := hK.exists_pow_apply_ne_zero i o
    refine ⟨(K ^ m) i o / (ρ + 1) ^ m, ENNReal.div_pos hm (ENNReal.pow_ne_top hρ1), fun p => ?_⟩
    refine ENNReal.div_le_of_le_mul ?_
    have h := hpow p m i o
    rwa [hyo, mul_one, mul_comm] at h
  have hupp : ∀ i, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ p, y p i ≤ C := by
    intro i
    obtain ⟨m, hm⟩ := hK.exists_pow_apply_ne_zero o i
    refine ⟨(ρ + 1) ^ m / (K ^ m) o i, ENNReal.div_ne_top (ENNReal.pow_ne_top hρ1) hm, fun p => ?_⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl hm) (Or.inr (ENNReal.pow_ne_top hρ1)), mul_comm]
    have h := hpow p m o i
    rwa [hyo, mul_one] at h
  -- the limit
  set l : Filter (ι × ℕ) := cofinite ×ˢ atTop with hl
  set U : Ultrafilter (ι × ℕ) := Ultrafilter.of l with hU
  have hUl : (U : Filter (ι × ℕ)) ≤ l := Ultrafilter.of_le l
  set Y : ι → ℝ≥0∞ := fun i => (U.map fun p => y p i).lim with hY
  have hlim : ∀ i, Tendsto (fun p => y p i) U (𝓝 (Y i)) := fun i =>
    (U.map fun p => y p i).le_nhds_lim
  have hYpos : ∀ i, 0 < Y i := fun i => by
    obtain ⟨c, hc, hcy⟩ := hlow i
    exact hc.trans_le (ge_of_tendsto' (hlim i) hcy)
  have hYtop : ∀ i, Y i ≠ ⊤ := fun i => by
    obtain ⟨C, hC, hCy⟩ := hupp i
    exact ne_top_of_le_ne_top hC (le_of_tendsto' (hlim i) hCy)
  refine ⟨Y, hYpos, hYtop, funext fun i => ?_⟩
  have hsum : ∀ u : ι → ℝ≥0∞, (K • u) i = ∑ j ∈ (hrow i).toFinset, K i j * u j := fun u =>
    tsum_eq_sum fun j hj => by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hj
      rw [hj, zero_mul]
  have h1 : Tendsto (fun p => (K • y p) i) U (𝓝 ((K • Y) i)) := by
    simp only [hsum]
    exact tendsto_finsetSum _ fun j _ =>
      ENNReal.Tendsto.const_mul (hlim j) (Or.inr (hfin i j))
  have h2 : Tendsto (fun p : ι × ℕ => r p.2 * y p i) U (𝓝 (ρ * Y i)) :=
    ENNReal.Tendsto.mul ((hrlim.comp tendsto_snd).mono_left hUl) (Or.inr (hYtop i)) (hlim i)
      (Or.inr hρt)
  have h3 : ∀ᶠ p : ι × ℕ in (U : Filter (ι × ℕ)), (K • y p) i = r p.2 * y p i := by
    have h4 : ∀ᶠ j in (cofinite : Filter ι), i ≠ j := by
      have h5 : ({i}ᶜ : Set ι) ∈ (cofinite : Filter ι) :=
        (Set.finite_singleton i).compl_mem_cofinite
      exact Filter.mem_of_superset h5 fun j hj h => hj h.symm
    exact hUl ((tendsto_fst.eventually h4).mono fun p hp => hyeq p i hp)
  exact tendsto_nhds_unique h1 (h2.congr' (h3.mono fun p hp => hp.symm))

/-- **The bounded Collatz–Wielandt number is attained at finitely supported rows**: for an
irreducible kernel with finite entries whose rows have finite support, on finitely or infinitely
many indices, the bounded Collatz–Wielandt number is finite exactly when some vector `y`, positive
and finite at every index, has `(K y)(j)/y(j)` equal to it at every `j`. -/
theorem IsIrreducible.boundedCollatzWielandt_ne_top_iff_exists (hK : K.IsIrreducible)
    (hfin : ∀ i j, K i j ≠ ⊤) (hrow : ∀ i, (Function.support (K i)).Finite) (i : ι) :
    boundedCollatzWielandt K i ≠ ⊤ ↔ ∃ y : ι → ℝ≥0∞, (∀ j, 0 < y j) ∧ (∀ j, y j ≠ ⊤) ∧
      ∀ j, (K • y) j / y j = boundedCollatzWielandt K i := by
  constructor
  · intro h
    rcases finite_or_infinite ι with hι | hι
    · exact hK.exists_smul_div_eq_boundedCollatzWielandt hfin i
    · obtain ⟨y, h0, ht, hy⟩ := hK.exists_scaledHarmonic_of_finite_support hfin hrow h
        (convergenceNorm_le_boundedCollatzWielandt K i)
      refine ⟨y, h0, ht, fun j => ?_⟩
      rw [hy, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.mul_div_cancel_right (h0 j).ne' (ht j)
  · rintro ⟨y, h0, ht, hy⟩
    rw [← hy i]
    refine ENNReal.div_ne_top ?_ (h0 i).ne'
    have hsum : (K • y) i = ∑ j ∈ (hrow i).toFinset, K i j * y j :=
      tsum_eq_sum fun j hj => by
        rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hj
        rw [hj, zero_mul]
    rw [hsum]
    exact ENNReal.sum_ne_top.mpr fun j _ => ENNReal.mul_ne_top (hfin i j) (ht j)

/-! ### One infinite row -/

end NonnegKernel

end

end

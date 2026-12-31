/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Potential
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RClassification

/-!
# Subsolutions of a potential equation, tails of a potential, truncations as restrictions

For a nonnegative kernel `K` on an arbitrary type, a function `f` with `f + g ≤ u + K • f`
(a *subsolution* of the potential equation of `u`, with a nonnegative *gap* `g`) is bounded by
the potential of `u` minus the potential of the gap, wherever the iterates `K ^ n • f` vanish in
the limit: `f i + G g i ≤ G u i`, with `G` the potential. This is the linear half of a renewal
argument: read at a taboo kernel, it bounds a function by the first-return mass times its value
at the taboo state. The tails `K ^ n • G d` of a potential that is finite at `i` vanish at `i`.
Finally the truncation of `K` to a finite set `F` and the restriction of `K` to `F` have the same
powers on `F`, so the same convergence norm at every state of `F`. One-step bounds between
consecutive terms of a sequence are iterated along a power of the kernel.

## Main results

* `NonnegKernel.add_sum_range_pow_smul_le` — from `f + g ≤ u + K • f`:
  `f + ∑_{k<n} K ^ k • g ≤ ∑_{k<n} K ^ k • u + K ^ n • f` for every `n`; no hypothesis.
* `NonnegKernel.add_potential_le_of_add_le` — from `f + g ≤ u + K • f` and
  `(K ^ n • f) i → 0`: `f i + K.potential g i ≤ K.potential u i`.
* `NonnegKernel.tendsto_pow_smul_potential_zero` — if `K.potential d i ≠ ∞`, then
  `(K ^ n • K.potential d) i → 0`.
* `NonnegKernel.pow_smul_const_mul_apply` — the action of `K ^ n` commutes with a constant
  factor.
* `NonnegKernel.smul_apply_eq_mul_add_taboo_smul` — one step of `K` split into the transitions
  into a state `o` and the taboo kernel at `o`; no hypothesis.
* `NonnegKernel.IsIrreducible.apply_ne_top_of_convergenceNorm_ne_top` — an irreducible kernel
  whose convergence norm is finite at every state has finite entries.
* `NonnegKernel.truncation_pow_apply_eq_restrict`,
  `NonnegKernel.convergenceNorm_restrict_eq_truncation` — on a finite set `F`, the powers and the
  convergence norm of the truncation are those of the restriction.
* `NonnegKernel.le_pow_smul_of_succ_le_smul`,
  `NonnegKernel.pow_mul_pow_smul_le_of_mul_smul_le_succ`,
  `NonnegKernel.pow_smul_le_pow_mul_of_smul_le_succ` — one-step bounds between consecutive terms
  of a sequence, iterated along a power of a kernel.

## Modeling decisions

* Functions take values in `[0, ∞]` and the gap enters additively, so no subtraction is formed.
* The vanishing of `K ^ n • f` is asked at the single state `i` where the bound is read.

## Scope

* Only the bound below the potential is given; no equality case is claimed.
* Nothing is said about states where `K ^ n • f` does not vanish.
* The finiteness of entries is derived only for an irreducible kernel whose convergence norm is
  finite at every state.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 5–6.

## Tags

nonnegative kernel, potential, subsolution, renewal, truncation, convergence norm
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-- **A subsolution iterated**: if `f + g ≤ u + K • f`, then for every `n`,
`f + ∑_{k<n} K ^ k • g ≤ ∑_{k<n} K ^ k • u + K ^ n • f`. -/
theorem add_sum_range_pow_smul_le (K : NonnegKernel ι) {f g u : ι → ℝ≥0∞}
    (h : f + g ≤ u + K • f) (n : ℕ) :
    f + ∑ k ∈ Finset.range n, K ^ k • g ≤ ∑ k ∈ Finset.range n, K ^ k • u + K ^ n • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc f + ∑ k ∈ Finset.range (n + 1), K ^ k • g
        = (f + ∑ k ∈ Finset.range n, K ^ k • g) + K ^ n • g := by
          rw [Finset.sum_range_succ, add_assoc]
      _ ≤ (∑ k ∈ Finset.range n, K ^ k • u + K ^ n • f) + K ^ n • g := by gcongr
      _ = ∑ k ∈ Finset.range n, K ^ k • u + K ^ n • (f + g) := by
          rw [smul_add, add_assoc]
      _ ≤ ∑ k ∈ Finset.range n, K ^ k • u + K ^ n • (u + K • f) := by
          gcongr
          exact smul_mono_right _ h
      _ = ∑ k ∈ Finset.range (n + 1), K ^ k • u + K ^ (n + 1) • f := by
          rw [smul_add, Finset.sum_range_succ, (pow_succ_smul K n f).1, add_assoc]

/-- **A subsolution lies below the potential**: if `f + g ≤ u + K • f` and `(K ^ n • f) i → 0`,
then `f i + K.potential g i ≤ K.potential u i`. -/
theorem add_potential_le_of_add_le (K : NonnegKernel ι) {f g u : ι → ℝ≥0∞}
    (h : f + g ≤ u + K • f) {i : ι}
    (ht : Tendsto (fun n => (K ^ n • f) i) atTop (𝓝 0)) :
    f i + K.potential g i ≤ K.potential u i := by
  have hsum : ∀ (d : ι → ℝ≥0∞) (n : ℕ),
      (∑ k ∈ Finset.range n, K ^ k • d) i = ∑ k ∈ Finset.range n, (K ^ k • d) i :=
    fun d n => Finset.sum_apply i _ _
  have hle : ∀ n, ∑ k ∈ Finset.range n, (K ^ k • u) i ≤ K.potential u i := fun n => by
    rw [potential_apply]
    exact ENNReal.sum_le_tsum _
  rw [potential_apply, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine iSup_le fun m => ?_
  have hlim : Tendsto (fun n => K.potential u i + (K ^ n • f) i) atTop
      (𝓝 (K.potential u i + 0)) := ht.const_add _
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
  have hni : f i + ∑ k ∈ Finset.range n, (K ^ k • g) i ≤
      ∑ k ∈ Finset.range n, (K ^ k • u) i + (K ^ n • f) i := by
    have := add_sum_range_pow_smul_le K h n i
    simpa only [Pi.add_apply, hsum] using this
  calc f i + ∑ k ∈ Finset.range m, (K ^ k • g) i
      ≤ f i + ∑ k ∈ Finset.range n, (K ^ k • g) i := by
        gcongr
    _ ≤ ∑ k ∈ Finset.range n, (K ^ k • u) i + (K ^ n • f) i := hni
    _ ≤ K.potential u i + (K ^ n • f) i := by gcongr; exact hle n

/-- **The tails of a potential vanish where it is finite**: if `K.potential d i ≠ ∞`, then
`(K ^ n • K.potential d) i → 0`. -/
theorem tendsto_pow_smul_potential_zero (K : NonnegKernel ι) (d : ι → ℝ≥0∞) {i : ι}
    (hd : K.potential d i ≠ ⊤) :
    Tendsto (fun n => (K ^ n • K.potential d) i) atTop (𝓝 0) := by
  have heq : ∀ n, (K ^ n • K.potential d) i = ∑' k, (K ^ (k + n) • d) i := fun n => by
    have hp : K.potential d = fun j => ∑' k, (K ^ k • d) j := funext (potential_apply K d)
    rw [hp, smul_tsum]
    refine tsum_congr fun k => ?_
    rw [← mul_smul, ← pow_add, add_comm]
  simp_rw [heq]
  rw [potential_apply] at hd
  exact ENNReal.tendsto_sum_nat_add (fun k => (K ^ k • d) i) hd

/-- The action of a power of a kernel commutes with a constant factor. -/
theorem pow_smul_const_mul_apply (K : NonnegKernel ι) (n : ℕ) (c : ℝ≥0∞) (m : ι → ℝ≥0∞)
    (i : ι) : (K ^ n • fun j => c * m j) i = c * (K ^ n • m) i := by
  rw [smul_apply, smul_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => mul_left_comm _ _ _

/-- **One step split at a state**: `(K • y) i = y o · (K • 𝟙_{o}) i + (taboo K {o} • y) i`, the
transitions into `o` and the transitions avoiding `o`. -/
theorem smul_apply_eq_mul_add_taboo_smul (K : NonnegKernel ι) (o : ι) (y : ι → ℝ≥0∞) (i : ι) :
    (K • y) i = y o * (K • ({o} : Set ι).indicator 1) i + (taboo K {o} • y) i := by
  rw [smul_apply, smul_apply, smul_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  by_cases hj : j = o
  · subst hj
    simp [taboo_apply_of_mem K (Set.mem_singleton j), mul_comm]
  · simp [taboo_apply_of_notMem K (show j ∉ ({o} : Set ι) from hj), hj]

/-- **A truncation to a finite set has the powers of the restriction on that set.** -/
theorem truncation_pow_apply_eq_restrict (K : NonnegKernel ι) (F : Finset ι) (n : ℕ)
    (i j : (F : Set ι)) : (K.truncation F ^ n) i j = (K.restrict (F : Set ι) ^ n) i j := by
  induction n generalizing j with
  | zero =>
    by_cases h : i = j
    · subst h
      rw [pow_zero, pow_zero, one_apply_self, one_apply_self]
    · rw [pow_zero, pow_zero, one_apply_of_ne (fun h' => h (Subtype.ext h')), one_apply_of_ne h]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply, mul_apply]
    symm
    simp only [restrict_apply]
    have hsupp : Function.support (fun m => (K.truncation F ^ n) i m * K.truncation F m j) ⊆
        (F : Set ι) := by
      intro m hm
      have h2 := (mul_ne_zero_iff.1 (Function.mem_support.1 hm)).2
      by_contra hmF
      exact h2 (by simp [truncation, show m ∉ F from hmF])
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun m => ?_
    rw [← ih m, truncation_apply_of_mem K m.2 j.2]

/-- **The convergence norm of a truncation is that of the restriction**: at every state of the
finite set `F`. -/
theorem convergenceNorm_restrict_eq_truncation (K : NonnegKernel ι) (F : Finset ι)
    (i : (F : Set ι)) :
    (K.restrict (F : Set ι)).convergenceNorm i = (K.truncation F).convergenceNorm i := by
  simp only [convergenceNorm, ← truncation_pow_apply_eq_restrict]

/-- **An irreducible kernel of finite convergence norm has finite entries**: an infinite entry
`K i j = ∞` closes, with a path back from `j` to `i`, a return to `i` of infinite mass. -/
theorem IsIrreducible.apply_ne_top_of_convergenceNorm_ne_top {K : NonnegKernel ι}
    (hK : K.IsIrreducible) (h : ∀ i, K.convergenceNorm i ≠ ⊤) (i j : ι) : K i j ≠ ⊤ := by
  intro hij
  obtain ⟨n, hn⟩ := hK.exists_pow_apply_ne_zero j i
  refine pow_apply_self_ne_top (h i) (n + 1) ?_
  rw [pow_succ', mul_apply]
  refine top_unique (le_trans ?_ (ENNReal.le_tsum j))
  rw [hij, ENNReal.top_mul hn]

section OneStep

variable {K : NonnegKernel ι} {Y : ℕ → ι → ℝ≥0∞}

/-- A sequence with `Y (n + 1) ≤ K (Y n)` for every `n` satisfies `Y (n + m) ≤ K ^ m (Y n)`. -/
theorem le_pow_smul_of_succ_le_smul (hY : ∀ n, Y (n + 1) ≤ K • Y n) (n m : ℕ) :
    Y (n + m) ≤ K ^ m • Y n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ← add_assoc]
    exact (hY (n + m)).trans (smul_mono_right K ih)

/-- If `t n (K (Y n)) ≤ Y (n + 1)` for every `n`, with `t` nondecreasing, then
`t n ^ m (K ^ m (Y n)) ≤ Y (n + m)`. -/
theorem pow_mul_pow_smul_le_of_mul_smul_le_succ {t : ℕ → ℝ≥0∞} (ht : Monotone t)
    (hY : ∀ n i, t n * (K • Y n) i ≤ Y (n + 1) i) (n m : ℕ) (i : ι) :
    t n ^ m * (K ^ m • Y n) i ≤ Y (n + m) i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hKc : ∀ (b : ℝ≥0∞) (x : ι → ℝ≥0∞), (K • fun j => b * x j) i = b * (K • x) i :=
      fun b x => by simpa using pow_smul_const_mul_apply K 1 b x i
    rw [pow_succ' K, mul_smul, ← add_assoc, pow_succ', mul_assoc, ← hKc]
    calc t n * (K • fun j => t n ^ m * (K ^ m • Y n) j) i
        ≤ t (n + m) * (K • Y (n + m)) i := by
          gcongr
          · exact ht (Nat.le_add_right n m)
          · exact smul_mono_right K (fun j => ih j) i
      _ ≤ Y (n + m + 1) i := hY (n + m) i

/-- If `K (Y n) ≤ b Y (n + 1)` for every `n`, then `K ^ m (Y 0) ≤ b ^ m Y m`. -/
theorem pow_smul_le_pow_mul_of_smul_le_succ {b : ℝ≥0∞}
    (hY : ∀ n i, (K • Y n) i ≤ b * Y (n + 1) i) (m : ℕ) (i : ι) :
    (K ^ m • Y 0) i ≤ b ^ m * Y m i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hKc : (K • fun j => b ^ m * Y m j) i = b ^ m * (K • Y m) i := by
      simpa using pow_smul_const_mul_apply K 1 (b ^ m) (Y m) i
    rw [pow_succ', mul_smul]
    calc (K • (K ^ m • Y 0)) i ≤ (K • fun j => b ^ m * Y m j) i :=
          smul_mono_right K (fun j => ih j) i
      _ = b ^ m * (K • Y m) i := hKc
      _ ≤ b ^ m * (b * Y (m + 1) i) := by gcongr; exact hY m i
      _ = b ^ (m + 1) * Y (m + 1) i := by ring

end OneStep

end NonnegKernel

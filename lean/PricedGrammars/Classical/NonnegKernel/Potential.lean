/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Order.Pi -- shake: keep (instance)
public import Mathlib.Order.FixedPoints
public import PricedGrammars.Classical.NonnegKernel.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The potential of a nonnegative kernel and the minimal-solution theorem

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`), the *Green kernel*
`G = ∑' n, K ^ n` and the *potential* of a function `d : ι → [0, ∞]`, `G d = ∑' n, K ^ n • d`,
always exist in `[0, ∞]`. The potential solves `y = d + K • y` and is its least solution, indeed
the least `y` with `d + K • y ≤ y`; it is the least fixed point of the affine map `y ↦ d + K • y`
and the supremum of that map's iterates from `0`. The discounted form solves
`d + K • y ≤ s • y` for a positive finite `s`.

## Main definitions

* `NonnegKernel.green K` — the Green kernel `∑' n, K ^ n`.
* `NonnegKernel.potential K d` — the potential `∑' n, K ^ n • d` of a function `d`.
* `NonnegKernel.affineOrderHom K d` — the monotone affine map `y ↦ d + K • y`.

## Main results

* `NonnegKernel.green_smul` — `G • d` is the potential of `d`.
* `NonnegKernel.potential_eq` — `G d = d + K • G d`, with no hypothesis.
* `NonnegKernel.green_eq_one_add_mul_green`, `NonnegKernel.green_eq_one_add_green_mul` —
  `G = 1 + K * G = 1 + G * K`.
* `NonnegKernel.potential_le_of_le` — **the minimal-solution theorem**: `d + K • y ≤ y` implies
  `G d ≤ y`; `NonnegKernel.isLeast_potential` and `NonnegKernel.isLeast_potential_of_eq` say it
  as least elements of the supersolutions and of the solutions.
* `NonnegKernel.lfp_affineOrderHom` — `G d` is the least fixed point of `y ↦ d + K • y`;
  `NonnegKernel.iterate_affineOrderHom_zero`, `NonnegKernel.potential_eq_iSup_iterate` — the
  iterates from `0` are the partial sums of the series, whose supremum is `G d`.
* `NonnegKernel.sum_range_add_pow_smul_le` — `∑_{k<n} K ^ k • d + K ^ n • y ≤ y` for every
  supersolution `y`; `NonnegKernel.sum_range_add_pow_smul_eq` — equality for a solution.
* `NonnegKernel.potential_smul_smul`, `NonnegKernel.isLeast_potential_discounted` — for `s`
  positive and finite, the least `y` with `d + K • y ≤ s • y` is
  `∑' n, s⁻¹ ^ (n + 1) * (K ^ n • d)`, the potential of `s⁻¹ • d` under `s⁻¹ • K`;
  `NonnegKernel.isLeast_potential_discounted_of_eq` for the solutions of `d + K • y = s • y`.

## Modeling decisions

* The potential is defined coordinatewise as a sum in `[0, ∞]`, so it exists for every kernel and
  every source with no summability, finiteness or countability hypothesis; it may take the value
  `∞`, and then it is still the least solution (in `[0, ∞]`).
* The least-fixed-point statement uses Mathlib's `OrderHom.lfp` on the complete lattice
  `ι → [0, ∞]`; Park's induction principle there is Mathlib's `OrderHom.lfp_le`.
* The discounted problem is reduced to the undiscounted one for the scaled kernel `s⁻¹ • K` and
  scaled source `s⁻¹ • d`; no separate discounted object is introduced.

## Scope

* No uniqueness is claimed here: every solution of `y = d + K • y` is `G d` plus its harmonic part
  (`NonnegKernel.potential_add_harmonicPart`), and `G d + h` solves it for every harmonic `h`
  (`NonnegKernel.potential_add_eq_of_isHarmonic`).
* The discounted statements assume `s ≠ 0` and `s ≠ ∞`.
* No real-valued reading, no spectral radius and no criterion for finiteness of `G d` is given
  here.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 6.

## Tags

nonnegative kernel, Green kernel, potential, minimal solution, least fixed point

-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-! ## The Green kernel and the potential -/

/-- The **Green kernel** of `K`: `G i j = ∑' n, (K ^ n) i j`, the total mass sent from `i` to `j`
over all numbers of steps. -/
def green (K : NonnegKernel ι) : NonnegKernel ι := fun i j => ∑' n, (K ^ n) i j

/-- The **potential** of a function `d` under `K`: `G d = ∑' n, K ^ n • d`, coordinatewise in
`[0, ∞]`. -/
def potential (K : NonnegKernel ι) (d : ι → ℝ≥0∞) : ι → ℝ≥0∞ := fun i => ∑' n, (K ^ n • d) i

theorem green_apply (K : NonnegKernel ι) (i j : ι) : green K i j = ∑' n, (K ^ n) i j := rfl

theorem potential_apply (K : NonnegKernel ι) (d : ι → ℝ≥0∞) (i : ι) :
    potential K d i = ∑' n, (K ^ n • d) i := rfl

/-- The Green kernel acting on `d` is the potential of `d`. -/
theorem green_smul (K : NonnegKernel ι) (d : ι → ℝ≥0∞) : green K • d = potential K d := by
  funext i
  simp only [smul_apply, green_apply, potential_apply, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

/-- **The potential solves the system**: `G d = d + K • G d`, with no hypothesis. -/
theorem potential_eq (K : NonnegKernel ι) (d : ι → ℝ≥0∞) :
    potential K d = d + K • potential K d := by
  have hK : K • potential K d = fun i => ∑' n, (K ^ (n + 1) • d) i := by
    rw [show potential K d = fun i => ∑' n, (K ^ n • d) i from rfl, smul_tsum]
    funext i
    exact tsum_congr fun n => by rw [(pow_succ_smul K n d).2]
  rw [hK]
  funext i
  rw [potential_apply, tsum_eq_zero_add' ENNReal.summable, pow_zero, one_smul, Pi.add_apply]

/-- The potential is monotone in the source. -/
theorem potential_mono (K : NonnegKernel ι) {d e : ι → ℝ≥0∞} (h : d ≤ e) :
    potential K d ≤ potential K e :=
  fun i => ENNReal.tsum_le_tsum fun _ => smul_mono_right _ h i

/-- The Green kernel's column at `k` is the potential of the identity kernel's column. -/
theorem green_apply_eq_potential (K : NonnegKernel ι) (i k : ι) :
    green K i k = potential K (fun j => (1 : NonnegKernel ι) j k) i := by
  rw [← green_smul, smul_apply]
  exact (tsum_mul_one k (green K i)).symm

/-- **The resolvent identity on the left**: `G = 1 + K * G`. -/
theorem green_eq_one_add_mul_green (K : NonnegKernel ι) : green K = 1 + K * green K := by
  ext i k
  rw [green_apply_eq_potential, potential_eq, Pi.add_apply, add_apply, mul_apply, smul_apply]
  congr 1
  exact tsum_congr fun j => by rw [green_apply_eq_potential]

/-- **The resolvent identity on the right**: `G = 1 + G * K`. -/
theorem green_eq_one_add_green_mul (K : NonnegKernel ι) : green K = 1 + green K * K := by
  ext i k
  rw [add_apply, mul_apply, green_apply, tsum_eq_zero_add' ENNReal.summable, pow_zero]
  congr 1
  simp only [green_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun n => by rw [pow_succ, mul_apply]

/-! ## The minimal-solution theorem -/

/-- Iterating a supersolution: if `d + K • y ≤ y` then `∑_{k<n} K ^ k • d + K ^ n • y ≤ y` for
every `n`. -/
theorem sum_range_add_pow_smul_le (K : NonnegKernel ι) {d y : ι → ℝ≥0∞}
    (hy : d + K • y ≤ y) (n : ℕ) :
    ∑ k ∈ Finset.range n, K ^ k • d + K ^ n • y ≤ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ∑ k ∈ Finset.range (n + 1), K ^ k • d + K ^ (n + 1) • y
        = ∑ k ∈ Finset.range n, K ^ k • d + K ^ n • (d + K • y) := by
          rw [Finset.sum_range_succ, (pow_succ_smul K n y).1, smul_add, add_assoc]
      _ ≤ ∑ k ∈ Finset.range n, K ^ k • d + K ^ n • y := by
          gcongr
          exact smul_mono_right _ hy
      _ ≤ y := ih

/-- Iterating a solution: if `y = d + K • y` then `y = ∑_{k<n} K ^ k • d + K ^ n • y` for every
`n`. -/
theorem sum_range_add_pow_smul_eq (K : NonnegKernel ι) {d y : ι → ℝ≥0∞}
    (hy : y = d + K • y) (n : ℕ) :
    ∑ k ∈ Finset.range n, K ^ k • d + K ^ n • y = y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, (pow_succ_smul K n y).1, add_assoc, ← smul_add, ← hy, ih]

/-- **The minimal-solution theorem.** The potential lies below every supersolution: if
`d + K • y ≤ y` then `G d ≤ y`. -/
theorem potential_le_of_le (K : NonnegKernel ι) {d y : ι → ℝ≥0∞} (hy : d + K • y ≤ y) :
    potential K d ≤ y := by
  intro i
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have h := sum_range_add_pow_smul_le K hy n i
  rw [Pi.add_apply, Finset.sum_apply] at h
  exact le_trans le_self_add h

/-- The potential is the least supersolution of `y = d + K • y`. -/
theorem isLeast_potential (K : NonnegKernel ι) (d : ι → ℝ≥0∞) :
    IsLeast {y | d + K • y ≤ y} (potential K d) :=
  ⟨(potential_eq K d).symm.le, fun _ hy => potential_le_of_le K hy⟩

/-- The potential is the least solution of `y = d + K • y`. -/
theorem isLeast_potential_of_eq (K : NonnegKernel ι) (d : ι → ℝ≥0∞) :
    IsLeast {y | y = d + K • y} (potential K d) :=
  ⟨potential_eq K d, fun _ hy => potential_le_of_le K (le_of_eq (Eq.symm hy))⟩

/-! ## The affine map and its least fixed point -/

/-- The **affine map** `y ↦ d + K • y` of the system, as a monotone map on `ι → [0, ∞]`. -/
def affineOrderHom (K : NonnegKernel ι) (d : ι → ℝ≥0∞) : (ι → ℝ≥0∞) →o (ι → ℝ≥0∞) where
  toFun y := d + K • y
  monotone' _ _ h := add_le_add le_rfl (smul_mono_right K h)

theorem affineOrderHom_apply (K : NonnegKernel ι) (d y : ι → ℝ≥0∞) :
    affineOrderHom K d y = d + K • y := rfl

/-- The potential is the least fixed point of the affine map `y ↦ d + K • y`. -/
theorem lfp_affineOrderHom (K : NonnegKernel ι) (d : ι → ℝ≥0∞) :
    OrderHom.lfp (affineOrderHom K d) = potential K d :=
  le_antisymm (OrderHom.lfp_le _ (potential_eq K d).symm.le)
    (potential_le_of_le K (OrderHom.map_lfp (affineOrderHom K d)).le)

/-- The iterates of the affine map from `0` are the partial sums of the potential's series. -/
theorem iterate_affineOrderHom_zero (K : NonnegKernel ι) (d : ι → ℝ≥0∞) (n : ℕ) :
    (affineOrderHom K d)^[n] 0 = ∑ k ∈ Finset.range n, K ^ k • d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, affineOrderHom_apply, Finset.smul_sum,
      Finset.sum_range_succ']
    simp only [pow_zero, one_smul, (pow_succ_smul K _ d).2]
    exact add_comm _ _

/-- The potential is the supremum of the iterates of the affine map from `0` (Kleene). -/
theorem potential_eq_iSup_iterate (K : NonnegKernel ι) (d : ι → ℝ≥0∞) :
    potential K d = ⨆ n, (affineOrderHom K d)^[n] 0 := by
  funext i
  simp only [iterate_affineOrderHom_zero, iSup_apply, Finset.sum_apply]
  exact ENNReal.tsum_eq_iSup_nat

/-! ## The discounted form -/

/-- The potential of a scaled source under the equally scaled kernel:
`∑' n, ((c • K) ^ n • (c • d)) i = ∑' n, c ^ (n + 1) * (K ^ n • d) i`. -/
theorem potential_smul_smul (K : NonnegKernel ι) (c : ℝ≥0∞) (d : ι → ℝ≥0∞) :
    potential (c • K) (c • d) = fun i => ∑' n, c ^ (n + 1) * (K ^ n • d) i := by
  funext i
  refine tsum_congr fun n => ?_
  rw [smul_pow, smul_assoc, ← smul_comm c (K ^ n) d, smul_smul, Pi.smul_apply, smul_eq_mul,
    pow_succ]

/-- Scaling by `s⁻¹` turns the discounted inequality into the undiscounted one. Here `s` is positive
and finite. -/
theorem le_smul_iff_inv_smul (K : NonnegKernel ι) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (d y : ι → ℝ≥0∞) : d + K • y ≤ s • y ↔ s⁻¹ • d + (s⁻¹ • K) • y ≤ y := by
  rw [smul_assoc, ← smul_add]
  constructor
  · intro h i
    have : s⁻¹ * (d + K • y) i ≤ s⁻¹ * (s • y) i := by gcongr; exact h i
    simpa [← mul_assoc, ENNReal.inv_mul_cancel hs0 hs] using this
  · intro h i
    have : s * (s⁻¹ • (d + K • y)) i ≤ s * y i := by gcongr; exact h i
    simpa [← mul_assoc, ENNReal.mul_inv_cancel hs0 hs] using this

/-- **The discounted minimal-solution theorem.** For `s` positive and finite, the least `y` with
`d + K • y ≤ s • y` is `∑' n, s⁻¹ ^ (n + 1) * (K ^ n • d)`. -/
theorem isLeast_potential_discounted (K : NonnegKernel ι) {s : ℝ≥0∞} (hs0 : s ≠ 0)
    (hs : s ≠ ⊤) (d : ι → ℝ≥0∞) :
    IsLeast {y | d + K • y ≤ s • y} (fun i => ∑' n, s⁻¹ ^ (n + 1) * (K ^ n • d) i) := by
  rw [← potential_smul_smul]
  simp_rw [le_smul_iff_inv_smul K hs0 hs]
  exact isLeast_potential _ _

/-- The discounted potential is also the least solution of `d + K • y = s • y`
(`s` positive and finite). -/
theorem isLeast_potential_discounted_of_eq (K : NonnegKernel ι) {s : ℝ≥0∞} (hs0 : s ≠ 0)
    (hs : s ≠ ⊤) (d : ι → ℝ≥0∞) :
    IsLeast {y | d + K • y = s • y} (fun i => ∑' n, s⁻¹ ^ (n + 1) * (K ^ n • d) i) := by
  refine ⟨?_, fun y hy => (isLeast_potential_discounted K hs0 hs d).2 (le_of_eq hy)⟩
  rw [← potential_smul_smul]
  have h := potential_eq (s⁻¹ • K) (s⁻¹ • d)
  set p := potential (s⁻¹ • K) (s⁻¹ • d)
  change d + K • p = s • p
  conv_rhs => rw [h, smul_add, smul_assoc, smul_smul, smul_smul,
    ENNReal.mul_inv_cancel hs0 hs, one_smul, one_smul]

end NonnegKernel

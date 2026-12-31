/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.BoltzmannMean
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Exponential tilts by the size keep the conditional laws given the size

Let every object `i` of a combinatorial class carry a size `a i ∈ ℕ` and a real weight `w i`.
Multiplying the weights by `c·x^{a i}` (an *exponential tilt* by the size, with a constant `c ≠ 0`
and a base `x ≠ 0`) multiplies every weight of size `n` by the same number `c·xⁿ`, so the weights
normalised within the size `n` do not change. In particular, for nonnegative weights, the Boltzmann
law `w_i·x^{a_i}/C(x)` of `Boltzmann.moment` has, at every parameter `x > 0` where `C(x)` converges,
the same conditional law given the size `n` as the weights themselves: `w` normalised on the objects
of size `n`. Two Boltzmann laws at two parameters therefore have the same conditional laws given the
size.

## Main definitions

* `Boltzmann.sizeConditional p a n` — the table `p` normalised on the objects of size `n`:
  `p i / Σ_{a j = n} p j` at an object of size `n`, `0` elsewhere.
* `Boltzmann.law w a x` — the Boltzmann law `w_i·x^{a_i}/C(x)` at parameter `x`, with
  `C = Boltzmann.moment w a 0`.

## Main results

* `Boltzmann.sizeConditional_mul_pow` — **every exponential tilt by the size keeps the
  conditionals given the size**: for `c ≠ 0` and `x ≠ 0`, the table `c·x^{a i}·p i` has the
  same conditional given every size as `p`. No sign, summability or positivity hypothesis.
* `Boltzmann.sizeConditional_law` — for nonnegative weights and a parameter `x > 0` at which
  `C(x) = Σ_i w_i·x^{a_i}` converges, the conditional of the Boltzmann law given the size `n` is
  the weights normalised on the size `n`.
* `Boltzmann.sizeConditional_law_eq_law` — for nonnegative weights, two Boltzmann laws at parameters
  `x, x′ > 0` of convergence have the same conditional law given every size.
* `Boltzmann.hasSum_law` — the Boltzmann law is a law (nonnegative weights, `x > 0`,
  convergence, one object of positive weight).
* `Boltzmann.hasSum_sizeConditional` — the conditional given the size of a nonnegative table is a
  law when the size `n` carries a convergent, positive total.

## Modeling decisions

* **Tables are real functions.** Weights, laws and conditionals are real functions on the
  objects; sums are real `tsum`s, with Mathlib's junk value `0` for a divergent sum. The
  conditional of a table `p` given the size `n` is defined for every table: on a size whose
  total is `0` or divergent it reads `0` (division by `0`), and the theorems show that the junk
  values agree on both sides of each identity (the tilt multiplies the total of the size by a
  nonzero constant, so the total vanishes or diverges on both sides at once).
* **The tilt carries a constant.** `sizeConditional_mul_pow` allows any constant `c ≠ 0` in
  front of `x^{a i}`, so that a normalised law (`c = 1/C(x)`) and an unnormalised tilt are one
  statement.
* **The Boltzmann law** is `Boltzmann.law w a x i = w i * x ^ a i / Boltzmann.moment w a 0 x`; it
  is not constructed as a measure.

## Scope

* `sizeConditional_law` and `sizeConditional_law_eq_law` ask the series `C(x)` to converge at
  every parameter used: at a divergent parameter the real `tsum` is the junk `0`, the law reads
  `0`, and the identity may fail. They ask nonnegative weights only to exclude a convergent
  `C(x) = 0` with nonzero weights.
* The conditional is that of a table given one size `n`; conditioning on a set of sizes or on
  another statistic is not treated.
* Nothing is said about the Boltzmann law at `x ≤ 0` or at the radius of convergence.

## References

* D. P. Kennedy, *The Galton–Watson process conditioned on the total progeny*, J. Appl. Probab.
  12 (1975), 800–806.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), 103–252, §4.
* P. Duchon, P. Flajolet, G. Louchard and G. Schaeffer, *Boltzmann samplers for the random
  generation of combinatorial structures*, Combin. Probab. Comput. 13 (2004), 577–625.

## Tags

exponential tilt, Boltzmann model, conditional law, size, simply generated
-/

@[expose] public section

namespace Boltzmann

variable {ι : Type*}

/-- **The conditional of a table given the size `n`**: the table `p` normalised on the objects of
size `n`, `p i / Σ_{a j = n} p j` at an object of size `n` and `0` at every other object. On a
size whose total is `0` or divergent it is `0` (Mathlib's conventions for `/ 0` and `tsum`). -/
noncomputable def sizeConditional (p : ι → ℝ) (a : ι → ℕ) (n : ℕ) (i : ι) : ℝ :=
  if a i = n then p i / ∑' j, (if a j = n then p j else 0) else 0

/-- **The Boltzmann law at parameter `x`**: `w_i·x^{a_i}/C(x)` with
`C(x) = Σ_i w_i·x^{a_i}` (`Boltzmann.moment w a 0 x`). JUNK VALUE: `0` where `C(x) = 0`. -/
noncomputable def law (w : ι → ℝ) (a : ι → ℕ) (x : ℝ) (i : ι) : ℝ :=
  w i * x ^ a i / moment w a 0 x

/-- **Every exponential tilt by the size keeps the conditionals given the size.** For a constant
`c ≠ 0` and a base `x ≠ 0`, the table `c·x^{a i}·p i` has the same conditional given every size
`n` as `p`: within the size `n` every entry is multiplied by the same `c·xⁿ`. -/
theorem sizeConditional_mul_pow (p : ι → ℝ) (a : ι → ℕ) {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0)
    (n : ℕ) : sizeConditional (fun i => c * x ^ a i * p i) a n = sizeConditional p a n := by
  funext i
  unfold sizeConditional
  split_ifs with h
  · have hfun : (fun j => if a j = n then c * x ^ a j * p j else 0) =
        fun j => c * x ^ n * (if a j = n then p j else 0) := by
      funext j
      split_ifs with hj
      · rw [hj]
      · rw [mul_zero]
    beta_reduce
    rw [hfun, tsum_mul_left, h, mul_div_mul_left _ _ (mul_ne_zero hc (pow_ne_zero _ hx))]
  · rfl

/-- **The Boltzmann law at every parameter of convergence has the weights' conditionals given
the size.** For nonnegative weights and `x > 0` with `Σ_i w_i·x^{a_i}` convergent, the
conditional of `w_i·x^{a_i}/C(x)` given the size `n` is `w` normalised on the size `n`. -/
theorem sizeConditional_law {w : ι → ℝ} {a : ι → ℕ} (hw : ∀ i, 0 ≤ w i) {x : ℝ} (hx : 0 < x)
    (hC : Summable fun i => w i * x ^ a i) (n : ℕ) :
    sizeConditional (law w a x) a n = sizeConditional w a n := by
  by_cases hC0 : moment w a 0 x = 0
  · have hzero : ∀ i, w i = 0 := by
      have hnn : ∀ i, 0 ≤ w i * x ^ a i := fun i => mul_nonneg (hw i) (pow_pos hx _).le
      have hsum : HasSum (fun i => w i * x ^ a i) 0 := by
        rw [← hC0, moment_zero]
        exact hC.hasSum
      intro i
      have hi := (hasSum_zero_iff_of_nonneg hnn).1 hsum
      have := congrFun hi i
      exact (mul_eq_zero.1 this).resolve_right (pow_pos hx _).ne'
    have hlaw : law w a x = w := by
      funext i
      simp [law, hzero i]
    rw [hlaw]
  · have hlaw : law w a x = fun i => (moment w a 0 x)⁻¹ * x ^ a i * w i := by
      funext i
      rw [law, div_eq_inv_mul]
      ring
    rw [hlaw, sizeConditional_mul_pow w a (inv_ne_zero hC0) hx.ne']

/-- **Two Boltzmann laws have the same conditional laws given the size**, at any two parameters
`x, x′ > 0` at which `Σ_i w_i·x^{a_i}` converges (nonnegative weights). -/
theorem sizeConditional_law_eq_law {w : ι → ℝ} {a : ι → ℕ} (hw : ∀ i, 0 ≤ w i) {x x' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hC : Summable fun i => w i * x ^ a i)
    (hC' : Summable fun i => w i * x' ^ a i) (n : ℕ) :
    sizeConditional (law w a x) a n = sizeConditional (law w a x') a n := by
  rw [sizeConditional_law hw hx hC, sizeConditional_law hw hx' hC']

/-- **The Boltzmann law is a law**: for nonnegative weights, `x > 0` with `Σ_i w_i·x^{a_i}`
convergent and one object of positive weight, the masses `w_i·x^{a_i}/C(x)` are nonnegative and
sum to one. -/
theorem hasSum_law {w : ι → ℝ} {a : ι → ℕ} (hw : ∀ i, 0 ≤ w i) {x : ℝ} (hx : 0 < x)
    (hC : Summable fun i => w i * x ^ a i) {i₀ : ι} (hi₀ : 0 < w i₀) :
    (∀ i, 0 ≤ law w a x i) ∧ HasSum (law w a x) 1 := by
  have hpos : 0 < moment w a 0 x := moment_zero_pos hw hi₀ hx (by simpa using hC)
  refine ⟨fun i => div_nonneg (mul_nonneg (hw i) (pow_pos hx _).le) hpos.le, ?_⟩
  have h := (hC.hasSum.div_const (moment w a 0 x))
  rwa [← moment_zero, div_self hpos.ne'] at h

/-- **The conditional given the size is a law** when the objects of size `n` carry a convergent
positive total of a nonnegative table `p`. -/
theorem hasSum_sizeConditional {p : ι → ℝ} {a : ι → ℕ} (hp : ∀ i, 0 ≤ p i) {n : ℕ}
    (hs : Summable fun j => if a j = n then p j else 0)
    (hpos : 0 < ∑' j, (if a j = n then p j else 0)) :
    (∀ i, 0 ≤ sizeConditional p a n i) ∧ HasSum (sizeConditional p a n) 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold sizeConditional
    split_ifs
    · exact div_nonneg (hp i) hpos.le
    · exact le_rfl
  · have hfun : sizeConditional p a n =
        fun i => (if a i = n then p i else 0) / ∑' j, (if a j = n then p j else 0) := by
      funext i
      unfold sizeConditional
      split_ifs <;> simp
    rw [hfun]
    have h := hs.hasSum.div_const (∑' j, (if a j = n then p j else 0))
    rwa [div_self hpos.ne'] at h

end Boltzmann

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CountableTypeSurvival
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.RClassification
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# The Jacobian of a multitype generating map at countably many types, and Harris's dual

Marked offspring rows on an arbitrary type set `V` (`MultitypeGaltonWatson.markGenFun`,
`MultitypeGaltonWatson.markMeanKernel`: masses `w R p ∈ [0, ∞]` on a mark space `P R`, count vectors
`c R p : V →₀ ℕ`). This module defines the Jacobian `J_x` of the generating map `f` at a point
`x ∈ [0, ∞]^V` and the rows conditioned by `x`, `w_x(R, p) = w R p · Π x ^ c R p / x R` (Harris's
dual when `x` is the tree total `q = lfp f`), and proves: the mean kernel of the conditioned rows is
`J_x` conjugated by `x`; `f(x) + J_x h ≤ f(x + h)` (convexity); for rows of mass at most one,
`𝟙 − q` is superharmonic for `J_q` and `(𝟙 − q)/q` for the conditioned mean kernel; and, when the
convexity defect of `J_q` accumulates uniformly and `q` is bounded away from `0` and `1`, the
conditioned mean kernel decays geometrically in the sup norm. A uniform accumulated defect holds
under a Doeblin condition on the mean kernel, a bounded Perron vector with eigenvalue above one,
bounded degrees and finishing probabilities bounded below.

## Main definitions

* `MultitypeGaltonWatson.markJacobian` — the Jacobian `J_x` of the generating map at `x`.
* `MultitypeGaltonWatson.markDualRows` — the rows conditioned by `x`.

## Main results

* `Finsupp.prod_pow_add_tsum_le_prod_add_pow` — the tangent bound
  `Π x ^ b + Σ_i b i · h i · Π x ^ (b − e_i) ≤ Π (x + h) ^ b` in `[0, ∞]`, no hypothesis;
  `Finsupp.prod_pow_add_tsum_lt_prod_add_pow` — strict at degree at least two, with `x` and `h`
  nonzero on the support and the right side finite.
* `MultitypeGaltonWatson.markMeanKernel_markDualRows_apply` — the Jacobian identity
  `M_{w_x}(R, S) = (x S / x R) · J_x(R, S)`, for every `x`, no hypothesis.
* `MultitypeGaltonWatson.mul_pow_markMeanKernel_markDualRows_smul` — at a fixed point `x` of `f`
  finite at every type: `x · (M_{w_x} ^ n y) = J_x ^ n (x · y)`.
* `MultitypeGaltonWatson.markGenFun_add_markJacobian_smul_le` — `f(x) + J_x h ≤ f(x + h)`, no
  hypothesis; `MultitypeGaltonWatson.markJacobian_one` — `J_𝟙 = M`.
* `MultitypeGaltonWatson.markJacobian_smul_one_sub_le`,
  `MultitypeGaltonWatson.markMeanKernel_markDualRows_smul_le` — rows of mass at most one, a fixed
  point `x ≤ 𝟙`: `J_x (𝟙 − x) ≤ 𝟙 − x` and `M_{w_x} ((𝟙 − x)/x) ≤ (𝟙 − x)/x`.
* `MultitypeGaltonWatson.markMeanKernel_smul_one_le_one_of_le_markJacobian_smul` — rows of mass at
  most one, a fixed point with `0 < x < 1`: where `J_x(𝟙 − x)` reaches `𝟙 − x`, `(M 𝟙)(R) ≤ 1`.
* `NonnegKernel.exists_pow_smul_le_mul_pow_smul_of_add_le` — `K x + g ≤ x`, `x ≤ b < ∞` and
  `Σ_{k<N} K ^ k g ≥ ε > 0` everywhere give `K ^ n x ≤ C r ^ n x` with `C < ∞`, `r < 1`.
* `NonnegKernel.boundedCollatzWielandt_le_one_of_isExcessive` — an excessive vector bounded below
  by a positive constant gives `ρ_1c ≤ 1` where it is finite.
* `NonnegKernel.IsIrreducible.rowGrowthRate_pos` — an irreducible kernel has positive row growth
  rate at every index.
* `MultitypeGaltonWatson.exists_linftyNorm_pow_markMeanKernel_markDualRows_le` — rows of mass at
  most one, a fixed point with `a ≤ x`, `x + a ≤ 1` (`a > 0`) and a uniform accumulated defect:
  `‖M_{w_x} ^ n‖_∞ ≤ C r ^ n`.
* `MultitypeGaltonWatson.exists_le_sum_markJacobian_pow_smul_of_isDoeblin` — the uniform accumulated
  defect from rows of mass at most one, bounded degrees, a fixed point `x` with `a ≤ x < 1`
  (`a > 0`), a bounded Perron vector with eigenvalue above one and a Doeblin condition on `M` (no
  irreducibility).
* `MultitypeGaltonWatson.exists_linftyNorm_pow_markMeanKernel_markDualRows_lfp_le` — Harris's dual
  contracts: rows of mass at most one, bounded degrees, a bounded Perron vector with eigenvalue
  above one, a Doeblin condition and the finishing probabilities bounded below by `a > 0`.

## Modeling decisions

* Everything lives in `[0, ∞]`; the Jacobian is the term-by-term partial derivative, so it is
  defined at every point with no convergence hypothesis, and the tangent bound replaces a
  derivative statement.
* The conditioned rows divide by `x R`, with `[0, ∞]`'s conventions where `x R ∈ {0, ⊤}`; the
  identities are stated so that no hypothesis on `x` is needed, and the vector forms ask a fixed
  point finite at every type.
* "Superharmonic" is `K h ≤ h` (`NonnegKernel.IsExcessive`); the sup norm of a kernel is
  `NonnegKernel.linftyNorm`, the supremum of its row sums.
* The defect of the superharmonic inequality is `(𝟙 − x) − J_x(𝟙 − x)` (truncated subtraction,
  exact since `J_x(𝟙 − x) ≤ 𝟙 − x`).

## Scope

* No probability space is built: the conditioned rows are rows, the tree total is the least
  fixed point, and nothing is claimed about the conditioned process beyond its mean kernel.
* The contraction is proved from a uniform accumulated defect; the proof of that defect here needs a
  Doeblin condition, bounded degrees, a bounded Perron vector with eigenvalue above one and
  finishing probabilities bounded below. Nothing is claimed without such bounds, and no converse is
  claimed.
* The bounded Collatz–Wielandt bound needs the excessive vector bounded below by a positive
  constant.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §I.12 and §V.

## Tags

multitype branching process, countably many types, conditioning on extinction, Harris dual,
Jacobian, superharmonic function, Doeblin condition, geometric decay
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace Finsupp

variable {ι : Type*}

/-- Removing one unit at `i` from a count vector with `b i ≠ 0`: `x i · Π x ^ (b − e_i) = Π x ^ b`.
-/
theorem mul_prod_pow_tsub_single (b : ι →₀ ℕ) (x : ι → ℝ≥0∞) {i : ι} (hi : b i ≠ 0) :
    x i * (b - single i 1).prod (fun j k => x j ^ k) = b.prod fun j k => x j ^ k := by
  have hle : single i 1 ≤ b := single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), mul_comm]
  simp [prod_single_index]

/-- The splitting behind the product rule: at an index with `b i ≠ 0`,
`b i · Π x ^ (b + c − e_i) = b i · Π x ^ (b − e_i) · Π x ^ c`. -/
theorem natCast_mul_prod_pow_add_tsub_single (b c : ι →₀ ℕ) (x : ι → ℝ≥0∞) (i : ι) :
    (b i : ℝ≥0∞) * (b + c - single i 1).prod (fun j k => x j ^ k) =
      (b i : ℝ≥0∞) * ((b - single i 1).prod (fun j k => x j ^ k) *
        c.prod fun j k => x j ^ k) := by
  classical
  by_cases hi : b i = 0
  · simp [hi]
  · have : b + c - single i 1 = (b - single i 1) + c := by
      ext j
      simp only [coe_tsub, coe_add, Pi.sub_apply, Pi.add_apply, single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [this, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

/-- **The product rule** for the first-order term
`D_h(b) = Σ_i b i · h i · Π x ^ (b − e_i)` of a product of powers:
`D_h(f + g) = D_h(f) · Π x ^ g + Π x ^ f · D_h(g)`. -/
theorem tsum_mul_prod_pow_tsub_single_add (f g : ι →₀ ℕ) (x h : ι → ℝ≥0∞) :
    ∑' i, ((f + g) i : ℝ≥0∞) * h i * (f + g - single i 1).prod (fun j k => x j ^ k) =
      (∑' i, (f i : ℝ≥0∞) * h i * (f - single i 1).prod (fun j k => x j ^ k)) *
          (g.prod fun j k => x j ^ k) +
        (f.prod fun j k => x j ^ k) *
          ∑' i, (g i : ℝ≥0∞) * h i * (g - single i 1).prod (fun j k => x j ^ k) := by
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  have h1 := natCast_mul_prod_pow_add_tsub_single f g x i
  have h2 := natCast_mul_prod_pow_add_tsub_single g f x i
  rw [add_comm g f] at h2
  calc ((f + g) i : ℝ≥0∞) * h i * (f + g - single i 1).prod (fun j k => x j ^ k)
      = h i * ((f i : ℝ≥0∞) * (f + g - single i 1).prod (fun j k => x j ^ k)) +
          h i * ((g i : ℝ≥0∞) * (f + g - single i 1).prod (fun j k => x j ^ k)) := by
        rw [coe_add, Pi.add_apply, Nat.cast_add]; ring
    _ = _ := by rw [h1, h2]; ring

/-- The tangent bound for products of powers assembled from the bounds of two factors, with the
cross term kept. -/
theorem prod_pow_add_tsum_add_mul_le_of_le {f g : ι →₀ ℕ} {x h : ι → ℝ≥0∞}
    (hf : (f.prod fun i k => x i ^ k) +
      ∑' i, (f i : ℝ≥0∞) * h i * (f - single i 1).prod (fun j k => x j ^ k) ≤
        f.prod fun i k => (x i + h i) ^ k)
    (hg : (g.prod fun i k => x i ^ k) +
      ∑' i, (g i : ℝ≥0∞) * h i * (g - single i 1).prod (fun j k => x j ^ k) ≤
        g.prod fun i k => (x i + h i) ^ k) :
    ((f + g).prod fun i k => x i ^ k) +
        ∑' i, ((f + g) i : ℝ≥0∞) * h i * (f + g - single i 1).prod (fun j k => x j ^ k) +
        (∑' i, (f i : ℝ≥0∞) * h i * (f - single i 1).prod (fun j k => x j ^ k)) *
          ∑' i, (g i : ℝ≥0∞) * h i * (g - single i 1).prod (fun j k => x j ^ k) ≤
      (f + g).prod fun i k => (x i + h i) ^ k := by
  rw [tsum_mul_prod_pow_tsub_single_add,
    prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  calc _ = ((f.prod fun i k => x i ^ k) +
        ∑' i, (f i : ℝ≥0∞) * h i * (f - single i 1).prod (fun j k => x j ^ k)) *
        ((g.prod fun i k => x i ^ k) +
        ∑' i, (g i : ℝ≥0∞) * h i * (g - single i 1).prod (fun j k => x j ^ k)) := by ring
    _ ≤ _ := mul_le_mul' hf hg

/-- **The tangent bound for a product of powers** in `[0, ∞]`: with
`D_h(b) = Σ_i b i · h i · Π x ^ (b − e_i)` the first-order term of `Π (x + h) ^ b` at `x`,
`Π x ^ b + D_h(b) ≤ Π (x + h) ^ b`. -/
theorem prod_pow_add_tsum_le_prod_add_pow (b : ι →₀ ℕ) (x h : ι → ℝ≥0∞) :
    (b.prod fun i k => x i ^ k) +
      ∑' i, (b i : ℝ≥0∞) * h i * (b - single i 1).prod (fun j k => x j ^ k) ≤
      b.prod fun i k => (x i + h i) ^ k := by
  classical
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => exact le_trans le_self_add (prod_pow_add_tsum_add_mul_le_of_le hf hg)
  | single a k =>
    rw [tsum_eq_single a fun i hi => by rw [single_eq_of_ne hi]; simp, single_eq_same,
      ← single_tsub]
    simp only [prod_single_index, pow_zero]
    exact ENNReal.pow_add_mul_pow_le_add_pow (x a) (h a) k

/-- **The first-order term is positive** at a direction positive somewhere on the support of `b` and
a point with no zero on that support. -/
theorem tsum_mul_prod_pow_tsub_single_ne_zero {b : ι →₀ ℕ} {x h : ι → ℝ≥0∞} {i : ι}
    (hi : i ∈ b.support) (hx : ∀ j ∈ b.support, x j ≠ 0) (hh : h i ≠ 0) :
    ∑' j, (b j : ℝ≥0∞) * h j * (b - single j 1).prod (fun l k => x l ^ k) ≠ 0 := by
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum i))
  refine pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero ?_ hh) ?_)
  · exact_mod_cast mem_support_iff.mp hi
  · rw [Finsupp.prod, Finset.prod_ne_zero_iff]
    intro j hj
    exact pow_ne_zero _ (hx j (support_tsub hj))

/-- **The tangent bound is strict at degree two**: when `b` has degree at least two, `x` has no
zero and `h` no zero on the support of `b`, and `Π (x + h) ^ b` is finite,
`Π x ^ b + D_h(b) < Π (x + h) ^ b`. -/
theorem prod_pow_add_tsum_lt_prod_add_pow {b : ι →₀ ℕ} {x h : ι → ℝ≥0∞} (hdeg : 2 ≤ b.degree)
    (hx : ∀ i ∈ b.support, x i ≠ 0) (hh : ∀ i ∈ b.support, h i ≠ 0)
    (htop : (b.prod fun i k => (x i + h i) ^ k) ≠ ⊤) :
    (b.prod fun i k => x i ^ k) +
      ∑' i, (b i : ℝ≥0∞) * h i * (b - single i 1).prod (fun j k => x j ^ k) <
      b.prod fun i k => (x i + h i) ^ k := by
  classical
  have hb0 : b ≠ 0 := by rintro rfl; simp at hdeg
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hb0
  have hle : single i 1 ≤ b :=
    single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp hi))
  set g := b - single i 1 with hg
  have hbg : single i 1 + g = b := add_tsub_cancel_of_le hle
  have hgdeg : g.degree + 1 = b.degree := by
    rw [← hbg, map_add, degree_single, add_comm]
  have hg0 : g ≠ 0 := by rintro h0; rw [h0, map_zero] at hgdeg; omega
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hg0
  have hgs : ∀ l ∈ g.support, l ∈ b.support := fun l hl => support_tsub hl
  have hDf := tsum_mul_prod_pow_tsub_single_ne_zero (b := single i 1) (x := x) (h := h)
    (i := i) (by simp) (fun l hl => by
      have hl' := Finset.mem_singleton.mp (support_single_subset hl); subst hl'; exact hx _ hi)
    (hh i hi)
  have hDg := tsum_mul_prod_pow_tsub_single_ne_zero (b := g) (x := x) (h := h) hj
    (fun l hl => hx l (hgs l hl)) (hh j (hgs j hj))
  have key := prod_pow_add_tsum_add_mul_le_of_le
    (prod_pow_add_tsum_le_prod_add_pow (single i 1) x h) (prod_pow_add_tsum_le_prod_add_pow g x h)
  rw [hbg] at key
  have hne : (b.prod fun i k => x i ^ k) +
      ∑' i, (b i : ℝ≥0∞) * h i * (b - single i 1).prod (fun j k => x j ^ k) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (le_trans le_self_add key)
  exact lt_of_lt_of_le (ENNReal.lt_add_right hne (mul_ne_zero hDf hDg)) key

end Finsupp

namespace MultitypeGaltonWatson

variable {V : Type*} {P : V → Type*}

/-- **The Jacobian of the generating map** of marked offspring rows at `x ∈ [0, ∞]^V`:
`J_x(R, S) = Σ_p w R p · c R p S · Π_T x T ^ (c R p − e_S) T`, the term-by-term partial derivative
of `markGenFun w c · R` in the variable `S` at `x`. At `x = 𝟙` it is the mean kernel
(`markJacobian_one`); conjugated by `x` it is the mean kernel of the rows conditioned by `x`
(`markMeanKernel_markDualRows_apply`). -/
def markJacobian (w : ∀ R, P R → ℝ≥0∞) (c : ∀ R, P R → V →₀ ℕ) (x : V → ℝ≥0∞) :
    NonnegKernel V :=
  fun R S => ∑' p, w R p * ((c R p S : ℝ≥0∞) *
    (c R p - Finsupp.single S 1).prod fun T k => x T ^ k)

/-- **The rows conditioned by a vector** `x`: `w R p · Π_S x S ^ c R p S / x R`. At the finishing
probabilities of probability rows these are the offspring rows of the process conditioned on
extinction (Harris's dual). Division is that of `[0, ∞]`: where `x R = 0` the value is `0` if the
numerator vanishes and `∞` otherwise, and where `x R = ∞` it is `0`. -/
def markDualRows (w : ∀ R, P R → ℝ≥0∞) (c : ∀ R, P R → V →₀ ℕ) (x : V → ℝ≥0∞) :
    ∀ R, P R → ℝ≥0∞ :=
  fun R p => w R p * (c R p).prod (fun S k => x S ^ k) / x R

variable {w : ∀ R, P R → ℝ≥0∞} {c : ∀ R, P R → V →₀ ℕ}

theorem markJacobian_apply (x : V → ℝ≥0∞) (R S : V) :
    markJacobian w c x R S = ∑' p, w R p * ((c R p S : ℝ≥0∞) *
      (c R p - Finsupp.single S 1).prod fun T k => x T ^ k) := rfl

theorem markDualRows_apply (x : V → ℝ≥0∞) (R : V) (p : P R) :
    markDualRows w c x R p = w R p * (c R p).prod (fun S k => x S ^ k) / x R := rfl

/-- **At `𝟙` the Jacobian is the mean kernel.** -/
theorem markJacobian_one : markJacobian w c 1 = markMeanKernel w c := by
  funext R S
  simp [markJacobian_apply, markMeanKernel, Finsupp.prod]

/-- The action of the Jacobian: `(J_x y)(R) = Σ_p w R p · Σ_S c R p S · y S · Π x ^ (c R p − e_S)`.
-/
theorem markJacobian_smul_apply (x y : V → ℝ≥0∞) (R : V) :
    (markJacobian w c x • y) R = ∑' p, w R p *
      ∑' S, (c R p S : ℝ≥0∞) * y S * (c R p - Finsupp.single S 1).prod fun T k => x T ^ k := by
  rw [NonnegKernel.smul_apply]
  simp_rw [markJacobian_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun S => by ring

/-- **The Jacobian is a tangent of the convex generating map**: for every `x` and every direction
`h` in `[0, ∞]^V`, `f(x) + J_x h ≤ f(x + h)`. -/
theorem markGenFun_add_markJacobian_smul_le (x h : V → ℝ≥0∞) :
    markGenFun w c x + markJacobian w c x • h ≤ markGenFun w c (x + h) := fun R => by
  rw [Pi.add_apply, markGenFun_apply, markJacobian_smul_apply, markGenFun_apply,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [← mul_add]
  exact mul_le_mul' le_rfl (Finsupp.prod_pow_add_tsum_le_prod_add_pow (c R p) x h)

/-- **The Jacobian identity** (Harris's dual): the mean kernel of the rows conditioned by `x` is the
Jacobian at `x` conjugated by `x`, `M_{w_x}(R, S) = (x S / x R) · J_x(R, S)`, for every `x` in
`[0, ∞]^V`. -/
theorem markMeanKernel_markDualRows_apply (x : V → ℝ≥0∞) (R S : V) :
    markMeanKernel (markDualRows w c x) c R S = x S / x R * markJacobian w c x R S := by
  simp only [markMeanKernel, markDualRows_apply, markJacobian_apply, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases h : c R p S = 0
  · simp [h]
  · rw [← Finsupp.mul_prod_pow_tsub_single _ x h]
    ring

end MultitypeGaltonWatson

namespace NonnegKernel

variable {ι : Type*}

/-- **The defect accumulates along the powers**: if `K x + g ≤ x`, then
`K ^ N x + Σ_{k < N} K ^ k g ≤ x` for every `N`. -/
theorem pow_smul_add_sum_le {K : NonnegKernel ι} {x g : ι → ℝ≥0∞} (hx : K • x + g ≤ x)
    (N : ℕ) : K ^ N • x + ∑ k ∈ Finset.range N, K ^ k • g ≤ x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, (pow_succ_smul K N x).1]
    calc K ^ N • (K • x) + (∑ k ∈ Finset.range N, K ^ k • g + K ^ N • g)
        = K ^ N • (K • x + g) + ∑ k ∈ Finset.range N, K ^ k • g := by rw [smul_add]; abel
      _ ≤ K ^ N • x + ∑ k ∈ Finset.range N, K ^ k • g := by
          gcongr
          exact smul_mono_right _ hx
      _ ≤ x := ih

/-- **A uniform accumulated defect contracts in `N` steps**: if `K x + g ≤ x`, `x ≤ b < ∞` and
`Σ_{k < N} K ^ k g ≥ ε` at every index, then `K ^ N x ≤ (1 − ε / b) x`. -/
theorem pow_smul_le_smul_of_add_le {K : NonnegKernel ι} {x g : ι → ℝ≥0∞} (hx : K • x + g ≤ x)
    {b ε : ℝ≥0∞} (hb : ∀ i, x i ≤ b) (hbt : b ≠ ⊤) {N : ℕ}
    (hε : ∀ i, ε ≤ ∑ k ∈ Finset.range N, (K ^ k • g) i) :
    K ^ N • x ≤ (1 - ε / b) • x := by
  intro i
  have h := pow_smul_add_sum_le hx N i
  rw [Pi.add_apply, Finset.sum_apply] at h
  have hxi : x i ≠ ⊤ := ne_top_of_le_ne_top hbt (hb i)
  have h1 : (K ^ N • x) i + ε ≤ x i := le_trans (add_le_add le_rfl (hε i)) h
  have h2 : ε / b * x i ≤ ε := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · have : x i = 0 := le_antisymm (hb0 ▸ hb i) bot_le
      rw [this, mul_zero]; exact bot_le
    · calc ε / b * x i ≤ ε / b * b := mul_le_mul' le_rfl (hb i)
        _ = ε := ENNReal.div_mul_cancel hb0 hbt
  have h3 : ε / b * x i ≠ ⊤ :=
    ne_top_of_le_ne_top hxi (h2.trans (le_trans le_add_self h1))
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.sub_mul fun _ _ => hxi, one_mul]
  exact ENNReal.le_sub_of_add_le_right h3 (le_trans (add_le_add le_rfl h2) h1)

/-- **Geometric decay from a uniform accumulated defect**: if `K x + g ≤ x`, `x ≤ b < ∞` and
`Σ_{k < N} K ^ k g ≥ ε > 0` at every index, then `K ^ n x ≤ C r ^ n x` for some `C < ∞` and
`r < 1`, at every `n`. -/
theorem exists_pow_smul_le_mul_pow_smul_of_add_le {K : NonnegKernel ι} {x g : ι → ℝ≥0∞}
    (hx : K • x + g ≤ x) {b ε : ℝ≥0∞} (hb : ∀ i, x i ≤ b) (hbt : b ≠ ⊤) (hε0 : ε ≠ 0) {N : ℕ}
    (hε : ∀ i, ε ≤ ∑ k ∈ Finset.range N, (K ^ k • g) i) :
    ∃ C r : ℝ≥0∞, C ≠ ⊤ ∧ r < 1 ∧ ∀ n, K ^ n • x ≤ (C * r ^ n) • x := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, 0, ENNReal.one_ne_top, zero_lt_one, fun n i => isEmptyElim i⟩
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have := hε i₀; rw [h0, Finset.sum_range_zero, nonpos_iff_eq_zero] at this
      exact absurd this hε0
    · exact h0
  set θ := 1 - ε / b with hθ
  have hθ1 : θ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.div_pos hε0 hbt).ne'
  have hstep := pow_smul_le_smul_of_add_le hx hb hbt hε
  have hKx : K • x ≤ x := le_trans le_self_add hx
  have hmono : ∀ j, K ^ j • x ≤ x := fun j => by
    have := pow_smul_le_pow_smul_of_smul_le (K := K) (x := x) (r := 1) (by rwa [one_smul]) j
    rwa [one_pow, one_smul] at this
  have hmul : ∀ m, K ^ (N * m) • x ≤ θ ^ m • x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, mul_smul]
      intro i
      calc (K ^ (N * m) • K ^ N • x) i ≤ (K ^ (N * m) • θ • x) i :=
            smul_mono_right _ hstep i
        _ = θ * (K ^ (N * m) • x) i := by rw [smul_comm, Pi.smul_apply, smul_eq_mul]
        _ ≤ θ * (θ ^ m * x i) := mul_le_mul' le_rfl (by simpa using ih i)
        _ = (θ ^ (m + 1) • x) i := by rw [Pi.smul_apply, smul_eq_mul, pow_succ]; ring
  obtain ⟨C, r, hC, hr, hCr⟩ := ENNReal.exists_pow_div_le_mul_pow hθ1 hN
  refine ⟨C, r, hC, hr, fun n i => ?_⟩
  have hn : n = n % N + N * (n / N) := (Nat.mod_add_div n N).symm
  calc (K ^ n • x) i = (K ^ (n % N) • K ^ (N * (n / N)) • x) i := by
        rw [← mul_smul, ← pow_add, ← hn]
    _ ≤ (K ^ (n % N) • θ ^ (n / N) • x) i := smul_mono_right _ (hmul _) i
    _ = θ ^ (n / N) * (K ^ (n % N) • x) i := by rw [smul_comm, Pi.smul_apply, smul_eq_mul]
    _ ≤ (C * r ^ n) * x i := mul_le_mul' (hCr n) (hmono _ i)
    _ = ((C * r ^ n) • x) i := rfl

/-- **Row sums decaying geometrically bound the potential of `𝟙`**: if
`‖K ^ n‖_∞ ≤ C r ^ n` with `r < 1`, then `Σ_n (K ^ n 𝟙)(i) ≤ C (1 − r)⁻¹` at every index. -/
theorem potential_one_le_of_linftyNorm_pow_le {K : NonnegKernel ι} {C r : ℝ≥0∞}
    (h : ∀ n, linftyNorm (K ^ n) ≤ C * r ^ n) (i : ι) :
    potential K 1 i ≤ C * (1 - r)⁻¹ := by
  rw [potential_apply, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => le_trans ?_ (h n)
  rw [smul_apply]
  simp only [Pi.one_apply, mul_one]
  exact tsum_le_linftyNorm _ i

/-- **A superharmonic vector bounded below caps the bounded Collatz–Wielandt number**: if
`K h ≤ h` and `a ≤ h` everywhere with `a > 0`, then `ρ_1c(i) ≤ 1` at every index where `h` is
finite. -/
theorem boundedCollatzWielandt_le_one_of_isExcessive {K : NonnegKernel ι} {h : ι → ℝ≥0∞}
    (hK : IsExcessive K h) {a : ℝ≥0∞} (ha : a ≠ 0) (hlow : ∀ j, a ≤ h j) {i : ι}
    (hi : h i ≠ ⊤) : boundedCollatzWielandt K i ≤ 1 := by
  refine boundedCollatzWielandt_le fun ρ u hu hui hρ => ?_
  by_contra hlt
  rw [not_le] at hlt
  set B := ⨆ j, u j with hB
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top hi (hlow i)
  have hule : u ≤ (B / a) • h := fun j => by
    rw [Pi.smul_apply, smul_eq_mul]
    calc u j ≤ B := le_iSup u j
      _ = B / a * a := (ENNReal.div_mul_cancel ha hat).symm
      _ ≤ B / a * h j := mul_le_mul' le_rfl (hlow j)
  have hpow : ∀ n, ρ ^ n • u ≤ K ^ n • u := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, (pow_succ_smul K n u).2]
      calc ρ • ρ ^ n • u ≤ ρ • K ^ n • u := fun j => mul_le_mul' le_rfl (ih j)
        _ = K ^ n • ρ • u := (smul_comm _ _ _)
        _ ≤ K ^ n • K • u := smul_mono_right _ hρ
        _ = K • K ^ n • u := by rw [← (pow_succ_smul K n u).1, ← (pow_succ_smul K n u).2]
  have hKh : ∀ n, K ^ n • h ≤ h := fun n => by
    have := pow_smul_le_pow_smul_of_smul_le (K := K) (x := h) (r := 1)
      (by rw [one_smul]; exact hK) n
    rwa [one_pow, one_smul] at this
  have hbd : ∀ n, ρ ^ n * u i ≤ B / a * h i := fun n => by
    calc ρ ^ n * u i ≤ (K ^ n • u) i := hpow n i
      _ ≤ (K ^ n • ((B / a) • h)) i := smul_mono_right _ hule i
      _ = B / a * (K ^ n • h) i := by rw [smul_comm, Pi.smul_apply, smul_eq_mul]
      _ ≤ B / a * h i := mul_le_mul' le_rfl (hKh n i)
  have hfin : B / a * h i ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.div_ne_top hu ha) hi
  have htend : Filter.Tendsto (fun n => ρ ^ n * u i) Filter.atTop (nhds ⊤) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr hlt)
      (Or.inr (ne_top_of_le_ne_top hu (le_iSup u i)))
    rw [ENNReal.top_mul hui] at this
    exact this
  obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds (lt_top_iff_ne_top.mpr hfin))).exists
  exact (hbd n).not_gt hn

/-- **An irreducible kernel has positive row growth rate at every index** (the global rate
`ρ_glob`): it is at least the convergence norm, which is positive. -/
theorem IsIrreducible.rowGrowthRate_pos {K : NonnegKernel ι} (hK : K.IsIrreducible) (i : ι) :
    0 < K.rowGrowthRate i :=
  lt_of_lt_of_le (pos_iff_ne_zero.mpr (hK.convergenceNorm_ne_zero i))
    (convergenceNorm_le_rowGrowthRate K i)

end NonnegKernel

namespace MultitypeGaltonWatson

variable {V : Type*} {P : V → Type*} {w : ∀ R, P R → ℝ≥0∞} {c : ∀ R, P R → V →₀ ℕ}

/-- Rows of mass at most one send `𝟙` to at most `𝟙`. -/
theorem markGenFun_one_le (hw : ∀ R, ∑' p, w R p ≤ 1) : markGenFun w c 1 ≤ 1 := fun R => by
  rw [markGenFun_apply]
  simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  exact hw R

/-- **The superharmonic vector of the Jacobian**: for rows of mass at most one and a fixed point
`x ≤ 𝟙` of the generating map (the finishing probabilities among them), `J_x (𝟙 − x) ≤ 𝟙 − x`. -/
theorem markJacobian_smul_one_sub_le (hw : ∀ R, ∑' p, w R p ≤ 1) {x : V → ℝ≥0∞} (hx : x ≤ 1)
    (hfix : markGenFun w c x = x) : markJacobian w c x • (1 - x) ≤ 1 - x := fun R => by
  have h := markGenFun_add_markJacobian_smul_le (w := w) (c := c) x (1 - x) R
  have h1 : x + (1 - x) = 1 := funext fun S => add_tsub_cancel_of_le (hx S)
  rw [h1, Pi.add_apply, hfix] at h
  rw [Pi.sub_apply, Pi.one_apply]
  exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top (hx R))
    (h.trans (markGenFun_one_le hw R))

/-- **The conjugation in vector form**: for the Jacobian `J_x` and the mean kernel `M_{w_x}` of the
rows conditioned by `x`, at a fixed point `x` of the generating map finite at every type,
`x · (M_{w_x} y) = J_x (x · y)` for every `y` (coordinatewise products), with no division. -/
theorem mul_markMeanKernel_markDualRows_smul {x : V → ℝ≥0∞} (hfix : markGenFun w c x = x)
    (htop : ∀ R, x R ≠ ⊤) (y : V → ℝ≥0∞) :
    x * (markMeanKernel (markDualRows w c x) c • y) = markJacobian w c x • (x * y) := by
  funext R
  rw [Pi.mul_apply, NonnegKernel.smul_apply, NonnegKernel.smul_apply]
  by_cases h0 : x R = 0
  · rw [h0, zero_mul]
    symm
    have hterm : ∀ p, w R p * (c R p).prod (fun T k => x T ^ k) = 0 := by
      have := congrFun hfix R
      rw [markGenFun_apply, h0] at this
      exact ENNReal.tsum_eq_zero.mp this
    refine ENNReal.tsum_eq_zero.mpr fun S => ?_
    have hJ : markJacobian w c x R S * x S = 0 := by
      rw [markJacobian_apply, ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_eq_zero.mpr fun p => ?_
      by_cases hc : c R p S = 0
      · simp [hc]
      · calc w R p * ((c R p S : ℝ≥0∞) *
              (c R p - Finsupp.single S 1).prod (fun T k => x T ^ k)) * x S
            = (c R p S : ℝ≥0∞) * (w R p *
                (x S * (c R p - Finsupp.single S 1).prod fun T k => x T ^ k)) := by ring
          _ = 0 := by rw [Finsupp.mul_prod_pow_tsub_single _ x hc, hterm p, mul_zero]
    rw [Pi.mul_apply, ← mul_assoc, hJ, zero_mul]
  · simp_rw [markMeanKernel_markDualRows_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun S => ?_
    rw [div_eq_mul_inv, Pi.mul_apply]
    calc x R * (x S * (x R)⁻¹ * markJacobian w c x R S * y S)
        = (x R * (x R)⁻¹) * (markJacobian w c x R S * (x S * y S)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel h0 (htop R), one_mul]

/-- The conjugation along the powers, for the Jacobian `J_x` and the mean kernel `M_{w_x}` of the
rows conditioned by `x`, at a fixed point `x` of the generating map finite at every type:
`x · (M_{w_x} ^ n y) = J_x ^ n (x · y)`. -/
theorem mul_pow_markMeanKernel_markDualRows_smul {x : V → ℝ≥0∞} (hfix : markGenFun w c x = x)
    (htop : ∀ R, x R ≠ ⊤) (n : ℕ) (y : V → ℝ≥0∞) :
    x * (markMeanKernel (markDualRows w c x) c ^ n • y) = markJacobian w c x ^ n • (x * y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n y).1, ih, mul_markMeanKernel_markDualRows_smul hfix htop,
      ← (NonnegKernel.pow_succ_smul _ n _).1]

/-- **The superharmonic vector of the conditioned rows**: for rows of mass at most one and a fixed
point `x ≤ 𝟙` of the generating map, `(𝟙 − x)/x` is superharmonic for the mean kernel of the rows
conditioned by `x`. It is `⊤` where `x` vanishes, where the inequality is trivial; the
division-free form is `markJacobian_smul_one_sub_le`. -/
theorem markMeanKernel_markDualRows_smul_le (hw : ∀ R, ∑' p, w R p ≤ 1) {x : V → ℝ≥0∞}
    (hx : x ≤ 1) (hfix : markGenFun w c x = x) :
    markMeanKernel (markDualRows w c x) c • (fun R => (1 - x R) / x R) ≤
      fun R => (1 - x R) / x R := by
  intro R
  have htop : ∀ R, x R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hx R)
  by_cases h0 : x R = 0
  · simp [h0]
  · have hconj := congrFun (mul_markMeanKernel_markDualRows_smul hfix htop
      (fun R => (1 - x R) / x R)) R
    have hle : x * (fun R => (1 - x R) / x R) ≤ 1 - x := fun S => ENNReal.mul_div_le
    have h1 := hconj ▸ (NonnegKernel.smul_mono_right _ hle R).trans
      (markJacobian_smul_one_sub_le hw hx hfix R)
    rw [Pi.mul_apply] at h1
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (htop R)), mul_comm]
    exact h1

/-- **Contraction of the conditioned rows from a uniform accumulated defect**: rows of mass at
most one, a fixed point `x` of the generating map with `a ≤ x ≤ 1 − a` at every type (`a > 0`),
and a uniform positive lower bound `ε` on the defect `g = (𝟙 − x) − J_x(𝟙 − x)` accumulated over
`N` steps of `J_x`. Then the mean kernel of the rows conditioned by `x` decays geometrically in the
sup norm: `‖M_{w_x} ^ n‖_∞ ≤ C r ^ n` with `C < ∞`, `r < 1`. -/
theorem exists_linftyNorm_pow_markMeanKernel_markDualRows_le (hw : ∀ R, ∑' p, w R p ≤ 1)
    {x : V → ℝ≥0∞} (hfix : markGenFun w c x = x) {a : ℝ≥0∞} (ha : a ≠ 0)
    (hlow : ∀ R, a ≤ x R) (hup : ∀ R, x R + a ≤ 1) {N : ℕ} {ε : ℝ≥0∞} (hε0 : ε ≠ 0)
    (hε : ∀ R, ε ≤ ∑ k ∈ Finset.range N,
      (markJacobian w c x ^ k • ((1 - x) - markJacobian w c x • (1 - x))) R) :
    ∃ C r : ℝ≥0∞, C ≠ ⊤ ∧ r < 1 ∧ ∀ n,
      NonnegKernel.linftyNorm (markMeanKernel (markDualRows w c x) c ^ n) ≤ C * r ^ n := by
  set J := markJacobian w c x with hJ
  have hx : x ≤ 1 := fun R => le_trans le_self_add (hup R)
  have htop : ∀ R, x R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hx R)
  have hsup := markJacobian_smul_one_sub_le hw hx hfix
  have hadd : J • (1 - x) + ((1 - x) - J • (1 - x)) ≤ 1 - x := fun R => by
    rw [Pi.add_apply, Pi.sub_apply (1 - x)]
    exact (add_tsub_cancel_of_le (hsup R)).le
  obtain ⟨C, r, hC, hr, hCr⟩ := NonnegKernel.exists_pow_smul_le_mul_pow_smul_of_add_le hadd
    (b := 1) (fun R => tsub_le_self) ENNReal.one_ne_top hε0 hε
  refine ⟨(a⁻¹ * a⁻¹) * C, r, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha)
    (ENNReal.inv_ne_top.mpr ha)) hC, hr, fun n => iSup_le fun R => ?_⟩
  have hrow : ∑' S, (markMeanKernel (markDualRows w c x) c ^ n) R S =
      (markMeanKernel (markDualRows w c x) c ^ n • (1 : V → ℝ≥0∞)) R := by
    rw [NonnegKernel.smul_apply]; simp
  rw [hrow]
  have hconj := congrFun (mul_pow_markMeanKernel_markDualRows_smul hfix htop n 1) R
  rw [mul_one, Pi.mul_apply] at hconj
  have ha1 : a ≠ ⊤ := ne_top_of_le_ne_top (htop R) (hlow R)
  -- `x ≤ a⁻¹ (𝟙 − x)`
  have hxle : x ≤ a⁻¹ • (1 - x) := fun S => by
    rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply]
    calc x S ≤ 1 := hx S
      _ = a⁻¹ * a := (ENNReal.inv_mul_cancel ha ha1).symm
      _ ≤ a⁻¹ * (1 - x S) := mul_le_mul' le_rfl
          (ENNReal.le_sub_of_add_le_left (htop S) (hup S))
  have hJn : (J ^ n • x) R ≤ a⁻¹ * (C * r ^ n) := by
    calc (J ^ n • x) R ≤ (J ^ n • (a⁻¹ • (1 - x))) R := NonnegKernel.smul_mono_right _ hxle R
      _ = a⁻¹ * (J ^ n • (1 - x)) R := by rw [smul_comm, Pi.smul_apply, smul_eq_mul]
      _ ≤ a⁻¹ * ((C * r ^ n) * (1 - x) R) := mul_le_mul' le_rfl (hCr n R)
      _ ≤ a⁻¹ * (C * r ^ n) := mul_le_mul' le_rfl (mul_le_of_le_one_right' tsub_le_self)
  have hmain :
      a * (markMeanKernel (markDualRows w c x) c ^ n • (1 : V → ℝ≥0∞)) R ≤ a⁻¹ * (C * r ^ n) :=
    le_trans (mul_le_mul' (hlow R) le_rfl) (hconj ▸ hJn)
  calc (markMeanKernel (markDualRows w c x) c ^ n • (1 : V → ℝ≥0∞)) R
      = a⁻¹ * (a * (markMeanKernel (markDualRows w c x) c ^ n • (1 : V → ℝ≥0∞)) R) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha ha1, one_mul]
    _ ≤ a⁻¹ * (a⁻¹ * (C * r ^ n)) := mul_le_mul' le_rfl hmain
    _ = a⁻¹ * a⁻¹ * C * r ^ n := by ring

end MultitypeGaltonWatson

namespace Finsupp

variable {ι : Type*}

/-- A product of powers above a floor: `a ≤ x` gives `a ^ deg b ≤ Π x ^ b`. -/
theorem pow_degree_le_prod_pow (b : ι →₀ ℕ) {a : ℝ≥0∞} {x : ι → ℝ≥0∞} (hx : ∀ i, a ≤ x i) :
    a ^ b.degree ≤ b.prod fun i k => x i ^ k := by
  rw [Finsupp.prod, degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => pow_le_pow_left' (hx i) _

end Finsupp

namespace MultitypeGaltonWatson

variable {V : Type*} {P : V → Type*} {w : ∀ R, P R → ℝ≥0∞} {c : ∀ R, P R → V →₀ ℕ}

/-- **The Jacobian dominates a multiple of the mean kernel**: with degrees at most `bd` and
`a ≤ x` at every type, `a ≤ 1`, `a ^ bd · M ≤ J_x` entrywise. -/
theorem smul_markMeanKernel_le_markJacobian {bd : ℕ} (hc : ∀ R p, (c R p).degree ≤ bd)
    {x : V → ℝ≥0∞} {a : ℝ≥0∞} (ha1 : a ≤ 1) (hlow : ∀ R, a ≤ x R) :
    a ^ bd • markMeanKernel w c ≤ markJacobian w c x := by
  rw [NonnegKernel.le_def]
  intro R S
  rw [NonnegKernel.smul_kernel_apply, markJacobian_apply]
  simp only [markMeanKernel]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  calc a ^ bd * (w R p * c R p S) = w R p * (c R p S * a ^ bd) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_trans (pow_le_pow_right_of_le_one' ha1
        (le_trans (Finsupp.degree_mono tsub_le_self) (hc R p)))
        (Finsupp.pow_degree_le_prod_pow _ hlow)))

/-- **Where the defect vanishes, the mean number of children is at most one**: for rows of mass at
most one and a fixed point `x` of the generating map with `0 < x < 1` at every type, a type at which
`J_x(𝟙 − x)` reaches `𝟙 − x` has mean number of children `(M 𝟙)(R)` at most one. -/
theorem markMeanKernel_smul_one_le_one_of_le_markJacobian_smul (hw : ∀ R, ∑' p, w R p ≤ 1)
    {x : V → ℝ≥0∞} (hfix : markGenFun w c x = x) (hpos : ∀ R, x R ≠ 0) (hx1 : ∀ R, x R < 1)
    {R : V} (h : (1 - x) R ≤ (markJacobian w c x • (1 - x)) R) :
    (markMeanKernel w c • (1 : V → ℝ≥0∞)) R ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hex : ∃ p, w R p ≠ 0 ∧ 2 ≤ (c R p).degree := by
    by_contra hne
    refine hlt.not_ge ?_
    rw [markMeanKernel_smul_apply]
    calc ∑' p, w R p * ∑' S, (c R p S : ℝ≥0∞) * (1 : V → ℝ≥0∞) S ≤ ∑' p, w R p := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          simp only [Pi.one_apply, mul_one]
          rw [Finsupp.tsum_natCast_eq_degree]
          by_cases hw0 : w R p = 0
          · simp [hw0]
          · have hd : (c R p).degree ≤ 1 := by
              by_contra hd; exact hne ⟨p, hw0, by omega⟩
            calc w R p * ((c R p).degree : ℝ≥0∞) ≤ w R p * 1 :=
                  mul_le_mul' le_rfl (by exact_mod_cast hd)
              _ = w R p := mul_one _
      _ ≤ 1 := hw R
  obtain ⟨p₀, hw₀, hdeg⟩ := hex
  have hx' : ∀ S, x S + (1 - x) S = 1 := fun S => add_tsub_cancel_of_le (hx1 S).le
  have hprod : ∀ p, ((c R p).prod fun S k => (x S + (1 - x) S) ^ k) = 1 := fun p => by
    simp only [hx', one_pow, Finsupp.prod, Finset.prod_const_one]
  have hwt : w R p₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum p₀).trans (hw R))
  have hlt' : x R + (markJacobian w c x • (1 - x)) R < 1 := by
    rw [← congrFun hfix R, markGenFun_apply, markJacobian_smul_apply, ← ENNReal.tsum_add]
    refine lt_of_lt_of_le (ENNReal.tsum_lt_tsum (g := fun p => w R p) (i := p₀) ?_ ?_ ?_) (hw R)
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (ENNReal.tsum_le_tsum fun p => by
        rw [← mul_add]
        exact (mul_le_mul' le_rfl ((Finsupp.prod_pow_add_tsum_le_prod_add_pow _ x _).trans
          (hprod p).le)).trans (mul_one _).le) (hw R))
    · intro p
      rw [← mul_add]
      exact (mul_le_mul' le_rfl ((Finsupp.prod_pow_add_tsum_le_prod_add_pow _ x _).trans
        (hprod p).le)).trans (mul_one _).le
    · rw [← mul_add]
      refine lt_of_lt_of_le (ENNReal.mul_lt_mul_right hw₀ hwt ?_) (mul_one _).le
      rw [← hprod p₀]
      exact Finsupp.prod_pow_add_tsum_lt_prod_add_pow hdeg (fun S _ => hpos S)
        (fun S _ => (tsub_pos_of_lt (hx1 S)).ne') (by rw [hprod p₀]; exact ENNReal.one_ne_top)
  refine h.not_gt ?_
  rw [Pi.sub_apply, Pi.one_apply]
  exact lt_tsub_iff_left.mpr hlt'

/-- **A uniform accumulated defect under a Doeblin condition**: rows of mass at most one, degrees
at most `bd`, a fixed point `x` of the generating map with `a ≤ x < 1` at every type (`a > 0`), a
bounded Perron vector of the mean kernel with eigenvalue above one, and the Doeblin condition
`M ^ n (R, S) ≥ κ 𝔡(S)`. Then the defect `g = (𝟙 − x) − J_x(𝟙 − x)`, accumulated over some `N`
steps of `J_x`, is bounded below by some `ε > 0` at every type. No irreducibility is used. -/
theorem exists_le_sum_markJacobian_pow_smul_of_isDoeblin (hw : ∀ R, ∑' p, w R p ≤ 1) {bd : ℕ}
    (hc : ∀ R p, (c R p).degree ≤ bd) {x : V → ℝ≥0∞} (hfix : markGenFun w c x = x)
    {a : ℝ≥0∞} (ha : a ≠ 0) (hlow : ∀ R, a ≤ x R) (hx1 : ∀ R, x R < 1)
    (v : (markMeanKernel w c).BoundedPerronVector) (hv : 1 < v.radius) {n : ℕ} {κ : ℝ≥0∞}
    {𝔡 : PMF V} (hD : (markMeanKernel w c).IsDoeblin n κ 𝔡) :
    ∃ (N : ℕ) (ε : ℝ≥0∞), ε ≠ 0 ∧ ∀ R, ε ≤ ∑ k ∈ Finset.range N,
      (markJacobian w c x ^ k • ((1 - x) - markJacobian w c x • (1 - x))) R := by
  set J := markJacobian w c x with hJ
  set g := (1 - x) - J • (1 - x) with hg
  obtain ⟨S₀, hS₀⟩ := 𝔡.support_nonempty
  have hd0 : 𝔡 S₀ ≠ 0 := (PMF.mem_support_iff _ _).mp hS₀
  have ha1 : a ≤ 1 := (hlow S₀).trans (hx1 S₀).le
  have hκbd : a ^ bd ≠ 0 := pow_ne_zero _ ha
  have hJM := smul_markMeanKernel_le_markJacobian (w := w) hc ha1 hlow
  have hJMn : ∀ m, (a ^ bd) ^ m • (markMeanKernel w c) ^ m ≤ J ^ m := fun m => by
    rw [← smul_pow]; exact NonnegKernel.pow_le_pow_of_le hJM m
  have hex : ∃ S k, 𝔡 S ≠ 0 ∧ (J ^ k • g) S ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have hclosed : ∀ S T, (∀ k, (J ^ k • g) S = 0) → (markMeanKernel w c) S T ≠ 0 →
        ∀ k, (J ^ k • g) T = 0 := by
      intro S T hS hMT k
      have h := hS (k + 1)
      rw [(NonnegKernel.pow_succ_smul J k g).2, NonnegKernel.smul_apply] at h
      rcases mul_eq_zero.mp (ENNReal.tsum_eq_zero.mp h T) with h1 | h1
      · exfalso
        have := (NonnegKernel.le_def.mp hJM) S T
        rw [NonnegKernel.smul_kernel_apply] at this
        change a ^ bd * (markMeanKernel w c) S T ≤ J S T at this
        rw [h1, nonpos_iff_eq_zero] at this
        exact mul_ne_zero hκbd hMT this
      · exact h1
    have hlin : ∀ S, (∀ k, (J ^ k • g) S = 0) →
        ((markMeanKernel w c) • (1 : V → ℝ≥0∞)) S ≤ 1 := fun S hS => by
      have h0 := hS 0
      rw [pow_zero, one_smul, hg, Pi.sub_apply, tsub_eq_zero_iff_le] at h0
      exact markMeanKernel_smul_one_le_one_of_le_markJacobian_smul hw hfix
        (fun R => (lt_of_lt_of_le (pos_iff_ne_zero.mpr ha) (hlow R)).ne') hx1 h0
    obtain ⟨B, hB⟩ := v.upper
    have hbound : ∀ m S, (∀ k, (J ^ k • g) S = 0) → ((markMeanKernel w c) ^ m • v.vec) S ≤ B := by
      intro m
      induction m with
      | zero => intro S _; rw [pow_zero, one_smul]; exact hB S
      | succ m ih =>
        intro S hS
        rw [(NonnegKernel.pow_succ_smul (markMeanKernel w c) m v.vec).2, NonnegKernel.smul_apply]
        calc ∑' T, (markMeanKernel w c) S T * ((markMeanKernel w c) ^ m • v.vec) T
            ≤ ∑' T, (markMeanKernel w c) S T * (B : ℝ≥0∞) :=
              ENNReal.tsum_le_tsum fun T => by
                by_cases hT : (markMeanKernel w c) S T = 0
                · simp [hT]
                · exact mul_le_mul' le_rfl (ih T (hclosed S T hS hT))
          _ = ((markMeanKernel w c) • (1 : V → ℝ≥0∞)) S * B := by
              rw [NonnegKernel.smul_apply, ENNReal.tsum_mul_right]; simp
          _ ≤ 1 * B := mul_le_mul' (hlin S hS) le_rfl
          _ = B := one_mul _
    have hA : ∀ k, (J ^ k • g) S₀ = 0 := fun k => hne S₀ k hd0
    obtain ⟨av, hav, hlowv⟩ := v.lower
    have hgrow : ∀ m, v.radius ^ m * av ≤ B := fun m => by
      calc v.radius ^ m * av ≤ v.radius ^ m * v.vec S₀ := mul_le_mul' le_rfl (hlowv S₀)
        _ = ((markMeanKernel w c) ^ m • v.vec) S₀ := by rw [v.pow_smul_vec]; rfl
        _ ≤ B := hbound m S₀ hA
    have htend : Filter.Tendsto (fun m => v.radius ^ m * (av : ℝ≥0∞)) Filter.atTop (nhds ⊤) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr hv)
        (Or.inr (ENNReal.coe_ne_top (r := av)))
      rw [ENNReal.top_mul (by exact_mod_cast hav.ne')] at this
      exact this
    obtain ⟨m, hm⟩ := (htend.eventually (lt_mem_nhds (ENNReal.coe_lt_top (r := B)))).exists
    exact (hgrow m).not_gt hm
  obtain ⟨S₁, k₀, hd1, hg1⟩ := hex
  refine ⟨n + k₀ + 1, (a ^ bd) ^ n * κ * 𝔡 S₁ * (J ^ k₀ • g) S₁,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκbd) hD.2.1.ne') hd1) hg1,
    fun R => ?_⟩
  have hJn : (a ^ bd) ^ n * κ * 𝔡 S₁ ≤ (J ^ n) R S₁ := by
    calc (a ^ bd) ^ n * κ * 𝔡 S₁ = (a ^ bd) ^ n * (κ * 𝔡 S₁) := mul_assoc _ _ _
      _ ≤ (a ^ bd) ^ n * ((markMeanKernel w c) ^ n) R S₁ := mul_le_mul' le_rfl (hD.2.2 R S₁)
      _ ≤ (J ^ n) R S₁ := by
          have := (NonnegKernel.le_def.mp (hJMn n)) R S₁
          rwa [NonnegKernel.smul_kernel_apply] at this
  calc (a ^ bd) ^ n * κ * 𝔡 S₁ * (J ^ k₀ • g) S₁ ≤ (J ^ n) R S₁ * (J ^ k₀ • g) S₁ :=
        mul_le_mul' hJn le_rfl
    _ ≤ (J ^ n • J ^ k₀ • g) R := by rw [NonnegKernel.smul_apply]; exact ENNReal.le_tsum S₁
    _ = (J ^ (n + k₀) • g) R := by rw [pow_add, mul_smul]
    _ ≤ ∑ k ∈ Finset.range (n + k₀ + 1), (J ^ k • g) R :=
        Finset.single_le_sum (f := fun k => (J ^ k • g) R) (fun _ _ => bot_le)
          (Finset.mem_range.mpr (Nat.lt_succ_self _))

/-- **Harris's dual contracts under a Doeblin condition** (the conditioned process at countably many
types): rows of mass at most one, degrees at most `bd`, a bounded Perron vector of the mean kernel
with eigenvalue above one, the Doeblin condition, and the finishing probabilities
`q = lfp (markGenFun w c)` bounded below by `a > 0`. Then the mean kernel of the rows conditioned by
`q` decays geometrically in the sup norm: `‖M_{w_q} ^ n‖_∞ ≤ C r ^ n` with `C < ∞`, `r < 1`. -/
theorem exists_linftyNorm_pow_markMeanKernel_markDualRows_lfp_le (hw : ∀ R, ∑' p, w R p ≤ 1)
    {bd : ℕ} (hc : ∀ R p, (c R p).degree ≤ bd) (v : (markMeanKernel w c).BoundedPerronVector)
    (hv : 1 < v.radius) {a : ℝ≥0∞} (ha : a ≠ 0)
    (hlow : ∀ R, a ≤ OrderHom.lfp (markGenFun w c) R) {n : ℕ} {κ : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (markMeanKernel w c).IsDoeblin n κ 𝔡) :
    ∃ C r : ℝ≥0∞, C ≠ ⊤ ∧ r < 1 ∧ ∀ m, NonnegKernel.linftyNorm
      (markMeanKernel (markDualRows w c (OrderHom.lfp (markGenFun w c))) c ^ m) ≤ C * r ^ m := by
  set q := OrderHom.lfp (markGenFun w c) with hq
  have hfix : markGenFun w c q = q := OrderHom.map_lfp _
  obtain ⟨B, hB⟩ := v.upper
  obtain ⟨av, hav, hlowv⟩ := v.lower
  have hu : ⨆ S, v.vec S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le hB)
  obtain ⟨δ, hδ, hδu, hsup⟩ := exists_markGenFun_one_sub_smul_le hc hw hu hv
    (le_of_eq (by rw [v.eq]))
  have hqle : q ≤ 1 - (δ : ℝ≥0∞) • v.vec := OrderHom.lfp_le _ hsup
  set a' := min a ((δ : ℝ≥0∞) * av) with ha'
  have ha'0 : a' ≠ 0 := by
    rw [ha']
    exact (lt_min (pos_iff_ne_zero.mpr ha)
      (ENNReal.mul_pos (by exact_mod_cast hδ.ne') (by exact_mod_cast hav.ne'))).ne'
  have hup : ∀ R, q R + a' ≤ 1 := fun R => by
    have h1 : (δ : ℝ≥0∞) * v.vec R ≤ 1 := hδu R
    have h2 : q R ≤ 1 - (δ : ℝ≥0∞) * v.vec R := hqle R
    calc q R + a' ≤ (1 - (δ : ℝ≥0∞) * v.vec R) + (δ : ℝ≥0∞) * v.vec R :=
          add_le_add h2 ((min_le_right _ _).trans (mul_le_mul' le_rfl (hlowv R)))
      _ = 1 := tsub_add_cancel_of_le h1
  have hx1 : ∀ R, q R < 1 := fun R => by
    have hqt : q R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add (hup R))
    exact lt_of_lt_of_le (ENNReal.lt_add_right hqt ha'0) (hup R)
  have hlow' : ∀ R, a' ≤ q R := fun R => (min_le_left _ _).trans (hlow R)
  obtain ⟨N, ε, hε0, hε⟩ := exists_le_sum_markJacobian_pow_smul_of_isDoeblin hw hc hfix ha
    hlow hx1 v hv hD
  exact exists_linftyNorm_pow_markMeanKernel_markDualRows_le hw hfix ha'0 hlow' hup hε0 hε

end MultitypeGaltonWatson

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# The quadratic-phase majorant

A self-contained scalar analysis of the recursion

```
  μ_{k+1} ≤ f(μ_k),      f(t) := t²/(2t+1),
```

a per-step law of a quadratically convergent iteration. The point of the
file is that this single recursion has a closed-form solution, so the majorant bounds need no
basin hypothesis and no crossover threshold: the closed form covers both the regime `μ ≫ 1` and
the regime `μ ≪ 1`.

## Main definitions

* `Real.quadStep` — the majorant map `f(t) = t²/(2t+1)`.
* `Real.quadMajorant` — the closed-form majorant
  `M_k = ((1 + 1/μ₀)^{2^k} − 1)⁻¹`.

## Main results

* `Real.quadStep_mono` — the majorant map is monotone on `[0,∞)`.
* `Real.quadStep_one_div_sub_one` — the linearizing identity. Writing `t = 1/(C−1)`,
  `f(t) = 1/(C²−1)`: the substitution `b = 1/t`, `b+1 ↦ (b+1)²` turns the
  recursion into repeated squaring.
* `Real.le_quadMajorant` — **the closed-form envelope.** Any nonnegative sequence obeying the
  per-step law from a positive start satisfies
  `μ_k ≤ ((1 + 1/μ₀)^{2^k} − 1)⁻¹` for every `k`.
* `Real.quadMajorant_le_of_le_pow`, `Real.quadMajorant_le_of_log_le`,
  `Real.quadMajorant_le_of_logb_le`,
  `Real.quadMajorant_le_of_ceil_le` — **the iteration count**, for `μ₀ > 0` and `ε > 0`:
  `M_k ≤ ε` as soon as `2^k` clears `log(1+1/ε)/log(1+1/μ₀)`, in particular as soon as
  `k ≥ ⌈log₂(log(1+1/ε)/log(1+1/μ₀))⌉`.

## Modeling decisions

* The majorant results are about real sequences only; no graph, matrix or operator appears in
  them, so any per-step law of this shape can be fed to them, however it is obtained.
* The per-step law `μ_{k+1} ≤ f(μ_k)` is a hypothesis of the sequence statements, not
  derived here.

## Scope

* The module does not prove that any particular iteration obeys the per-step law; the law is
  a hypothesis on the sequence.
* All bounds are upper bounds; no lower bound on the convergence of a trajectory is claimed.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Theorem 5.6 (the
  Newton sign iteration; Heron's square-root iteration is its scalar case)

## Tags

quadratic convergence, majorant, real sequence, iteration count, Newton method
-/

@[expose] public section

open scoped BigOperators

namespace Real

/-! ### The majorant map -/

/-- The one-step majorant `f(t) = t²/(2t+1)`. JUNK VALUE: `0` at `t = -1/2`. -/
noncomputable def quadStep (t : ℝ) : ℝ := t ^ 2 / (2 * t + 1)

/-- The one-step majorant `f` is monotone on `[0, ∞)`: the difference factors as
`(v − u)(2uv + u + v)`. -/
lemma quadStep_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    quadStep u ≤ quadStep v := by
  have hv : 0 ≤ v := hu.trans huv
  have h1 : (0 : ℝ) < 2 * u + 1 := by linarith
  have h2 : (0 : ℝ) < 2 * v + 1 := by linarith
  rw [quadStep, quadStep, div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (mul_nonneg hu hv) (sub_nonneg.2 huv),
    mul_nonneg (add_nonneg hu hv) (sub_nonneg.2 huv)]

/-- **The linearizing identity.** At `t = 1/(C−1)` with `C > 1`, the one-step majorant `f` has
`f(t) = 1/(C²−1)`. Equivalently: in the coordinate `b = 1/t` the recursion is `b + 1 ↦ (b + 1)²`,
i.e. repeated squaring. -/
lemma quadStep_one_div_sub_one {C : ℝ} (hC : 1 < C) :
    quadStep (1 / (C - 1)) = 1 / (C ^ 2 - 1) := by
  have h1 : (0 : ℝ) < C - 1 := by linarith
  have h2 : (0 : ℝ) < C + 1 := by linarith
  have h1' : C - 1 ≠ 0 := ne_of_gt h1
  have h2' : C + 1 ≠ 0 := ne_of_gt h2
  have hsq : C ^ 2 - 1 ≠ 0 := by
    have : (0:ℝ) < C ^ 2 - 1 := by nlinarith
    exact ne_of_gt this
  rw [quadStep]
  field_simp
  ring

/-! ### The closed-form envelope -/

/-- The closed-form majorant `M_k = ((1 + 1/μ₀)^{2^k} − 1)⁻¹`. JUNK VALUE: `0` at `μ₀ = 0`. -/
noncomputable def quadMajorant (m₀ : ℝ) (k : ℕ) : ℝ :=
  1 / ((1 + 1 / m₀) ^ (2 ^ k) - 1)

/-- The base `1 + 1/μ₀` of the closed-form majorant exceeds `1` for `μ₀ > 0`. -/
lemma one_lt_quadMajorant_base {m₀ : ℝ} (h : 0 < m₀) : 1 < 1 + 1 / m₀ := by
  have : 0 < 1 / m₀ := by positivity
  linarith

/-- Every power `(1 + 1/μ₀)^{2^k}` of the majorant's base exceeds `1` for `μ₀ > 0`. -/
lemma one_lt_quadMajorant_pow {m₀ : ℝ} (h : 0 < m₀) (k : ℕ) :
    1 < (1 + 1 / m₀) ^ (2 ^ k) :=
  one_lt_pow₀ (one_lt_quadMajorant_base h) (by positivity)

/-- The closed-form majorant starts at `μ₀`. -/
lemma quadMajorant_zero (m₀ : ℝ) : quadMajorant m₀ 0 = m₀ := by
  rw [quadMajorant]
  norm_num

/-- One step of the closed-form majorant: `f(M_k) = M_{k+1}` for `μ₀ > 0`, with `f` the one-step
majorant. -/
lemma quadStep_quadMajorant {m₀ : ℝ} (h : 0 < m₀) (k : ℕ) :
    quadStep (quadMajorant m₀ k) = quadMajorant m₀ (k + 1) := by
  rw [quadMajorant, quadMajorant, quadStep_one_div_sub_one (one_lt_quadMajorant_pow h k),
    ← pow_mul, ← pow_succ]

/-- **The exact majorant (closed-form envelope).** Every nonnegative sequence obeying the per-step
law `μ_{k+1} ≤ f(μ_k)`, with `f` the one-step majorant, from a positive start is dominated for all
time by `((1 + 1/μ₀)^{2^k} − 1)⁻¹`. -/
theorem le_quadMajorant {μ : ℕ → ℝ} (hnn : ∀ k, 0 ≤ μ k) (h0 : 0 < μ 0)
    (hstep : ∀ k, μ (k + 1) ≤ quadStep (μ k)) (k : ℕ) :
    μ k ≤ quadMajorant (μ 0) k := by
  induction k with
  | zero => exact le_of_eq (quadMajorant_zero (μ 0)).symm
  | succ k ih =>
      calc μ (k + 1) ≤ quadStep (μ k) := hstep k
        _ ≤ quadStep (quadMajorant (μ 0) k) := quadStep_mono (hnn k) ih
        _ = quadMajorant (μ 0) (k + 1) := quadStep_quadMajorant h0 k

/-! ### The iteration count -/

/-- The majorant is at most `ε`, for `ε > 0`, as soon as the base's `2^k`-th power clears `1 + 1/ε`.
-/
lemma quadMajorant_le_of_le_pow {m₀ ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 1 + 1 / ε ≤ (1 + 1 / m₀) ^ (2 ^ k)) : quadMajorant m₀ k ≤ ε := by
  have hεinv : 0 < 1 / ε := by positivity
  have hge : 1 / ε ≤ (1 + 1 / m₀) ^ (2 ^ k) - 1 := by linarith
  rw [quadMajorant]
  calc 1 / ((1 + 1 / m₀) ^ (2 ^ k) - 1) ≤ 1 / (1 / ε) :=
        one_div_le_one_div_of_le hεinv hge
    _ = ε := one_div_one_div ε

/-- **The iteration count, logarithmic form.** The closed-form majorant `M_k` from `μ₀` is at most
`ε` as soon as `2^k` clears the ratio `log(1 + 1/ε) / log(1 + 1/μ₀)`. Here `μ₀ > 0` and `ε > 0`. -/
theorem quadMajorant_le_of_log_le {m₀ ε : ℝ} (h0 : 0 < m₀) (hε : 0 < ε) {k : ℕ}
    (hk : Real.log (1 + 1 / ε) / Real.log (1 + 1 / m₀) ≤ 2 ^ k) :
    quadMajorant m₀ k ≤ ε := by
  have hb : 1 < 1 + 1 / m₀ := one_lt_quadMajorant_base h0
  have hb0 : (0 : ℝ) < 1 + 1 / m₀ := by linarith
  have hlogb : 0 < Real.log (1 + 1 / m₀) := Real.log_pos hb
  have he : (0 : ℝ) < 1 + 1 / ε := by positivity
  have hmul : Real.log (1 + 1 / ε) ≤ (2 : ℝ) ^ k * Real.log (1 + 1 / m₀) :=
    (div_le_iff₀ hlogb).1 hk
  have hpow : Real.log ((1 + 1 / m₀) ^ (2 ^ k))
      = (2 : ℝ) ^ k * Real.log (1 + 1 / m₀) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hle : Real.log (1 + 1 / ε) ≤ Real.log ((1 + 1 / m₀) ^ (2 ^ k)) := by
    rw [hpow]; exact hmul
  exact quadMajorant_le_of_le_pow hε
    ((Real.log_le_log_iff he (by positivity)).1 hle)

/-- **The iteration count, base-2 form.** `M_k ≤ ε` as soon as `k ≥ log₂( log(1 + 1/ε) / log(1 +
1/m₀) )`, with `m₀ > 0` the start and `ε > 0`. -/
theorem quadMajorant_le_of_logb_le {m₀ ε : ℝ} (h0 : 0 < m₀) (hε : 0 < ε) {k : ℕ}
    (hk : Real.logb 2 (Real.log (1 + 1 / ε) / Real.log (1 + 1 / m₀)) ≤ k) :
    quadMajorant m₀ k ≤ ε := by
  set r : ℝ := Real.log (1 + 1 / ε) / Real.log (1 + 1 / m₀) with hr
  have hlogb : 0 < Real.log (1 + 1 / m₀) := Real.log_pos (one_lt_quadMajorant_base h0)
  have hloge : 0 < Real.log (1 + 1 / ε) :=
    Real.log_pos (by have : 0 < 1 / ε := by positivity
                     linarith)
  have hrpos : 0 < r := div_pos hloge hlogb
  refine quadMajorant_le_of_log_le h0 hε ?_
  have h1 : (2 : ℝ) ^ Real.logb 2 r = r := Real.rpow_logb (by norm_num) (by norm_num) hrpos
  have h2 : (2 : ℝ) ^ Real.logb 2 r ≤ (2 : ℝ) ^ ((k : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  rw [h1, Real.rpow_natCast] at h2
  exact h2

/-- **The iteration count, ceiling form.** The closed-form majorant `M_k` from `μ₀` is at most `ε`
for every `k ≥ ⌈log₂( log(1 + 1/ε) / log(1 + 1/μ₀) )⌉`. Here `μ₀ > 0` and `ε > 0`. -/
theorem quadMajorant_le_of_ceil_le {m₀ ε : ℝ} (h0 : 0 < m₀) (hε : 0 < ε) {k : ℕ}
    (hk : ⌈Real.logb 2 (Real.log (1 + 1 / ε) / Real.log (1 + 1 / m₀))⌉₊ ≤ k) :
    quadMajorant m₀ k ≤ ε :=
  quadMajorant_le_of_logb_le h0 hε
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.cast_le.2 hk))

end Real

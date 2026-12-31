/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PricedGrammars.Skeleton.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import PricedGrammars.ChargedOperator.StepProductionChargeBounds

/-!
# Monotonicity and convergence of the synchronous iteration

The convergence engine, in `ℝ`, for the **synchronous (Jacobi) iteration** `Φ^[k] 0` of the
charged operator `Φ` at the step charge (production charge `1 + κ_p + Σ_S c_p(S)·x(S)`). Given a
nonnegative post-fixed point `b` (`Φ b ≤ b`), the trajectory from `0` rises monotonically,
stays below `b`, and converges to a nonnegative fixed point of `Φ`. Fair schedules for
an asynchronous iteration are defined in `Schedules`.

## Main definitions

* `Skeleton.stepChargedLfp` — the coordinatewise supremum `⨆ k, Φ^[k] 0` of the
  synchronous trajectory; when a nonnegative post-fixed point exists it is the limit of the
  trajectory and a nonnegative fixed point of `Φ`.

## Main results

* `Skeleton.Phi_mono` — monotonicity of `Φ` on the nonnegative orthant.
* `Skeleton.iter_monotone` — the trajectory `Φ^[k] 0` is nondecreasing.
* `Skeleton.iter_le_postfixed` — the trajectory stays below any nonnegative
  post-fixed point `b` (`Φ b ≤ b`).
* `Skeleton.tendsto_iter` — convergence: given such a `b`,
  `Φ^[k] 0 → stepChargedLfp` coordinatewise.
* `Skeleton.Phi_stepChargedLfp` — given such a `b`,
  `Φ stepChargedLfp = stepChargedLfp`.
* `Skeleton.one_le_stepChargedLfp`, `Skeleton.zero_le_stepChargedLfp` —
  given such a `b`, the bounds `1 ≤ stepChargedLfp` and
  `0 ≤ stepChargedLfp` at every rule.

## Modeling decisions

* **The charge.** `Φ` is built on `stepProdCharge`, the step-charge production charge
  `1 + κ_p + Σ_S c_p(S)·x(S)` with `κ_p = cost R p ≥ 0`; the results here are at the step
  charge `1 + cost`. With zero costs `Φ 0 = 1`; with costs only `1 ≤ Φ x`
  (`one_le_Phi`) is used.
* **Real-valued, nonnegativity explicit.** The state is `V → ℝ`; nonnegativity is an
  explicit hypothesis.
* **Parametrized on a bound.** Convergence is proved against an abstract `b` with `0 ≤ b`
  and `Φ b ≤ b`. Constructing such a `b` from productivity is done in `Productivity`; the
  monotone trajectory, boundedness and convergence to a fixed point are proved here against
  `b`.
* **Junk value.** `stepChargedLfp` is a real `⨆`; without a bound on the trajectory the
  supremum is Mathlib's junk value and none of the convergence statements applies.

## Scope

* Only the synchronous iteration from the start `0` is treated here; asynchronous schedules
  and other starts are not.
* Every convergence and fixed-point statement assumes a nonnegative post-fixed point `b`;
  the file does not decide when one exists.
* That the limit is the *least* nonnegative fixed point, and the bound
  `stepChargedLfp ≤ b`, are not stated here; only the trajectory is bounded by `b`
  (`Skeleton.iter_le_postfixed`).
* Results are at the step charge `1 + cost`; a general charge is not covered here.
* Convergence is qualitative: no rate is given.

## Tags

skeleton, harmonic mean, fixed point, monotone convergence
-/

@[expose] public section

open scoped BigOperators Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- `Φ` is nonnegative on the nonnegative orthant. -/
lemma Phi_nonneg {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) : 0 ≤ G.Φ x R := by
  unfold Φ
  refine div_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  exact inv_nonneg.mpr (le_of_lt (G.stepProdCharge_pos hx p))

/-- The production charges through the productions are monotone in the trial state on the
nonnegative orthant. -/
lemma stepProdCharge_mono {x y : V → ℝ} (hxy : ∀ S, x S ≤ y S) {R : V} (p : G.Production R)
    :
    G.stepProdCharge x p ≤ G.stepProdCharge y p := by
  unfold stepProdCharge
  have h : ∑ S, (G.mult R p S : ℝ) * x S ≤ ∑ S, (G.mult R p S : ℝ) * y S :=
    Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (hxy S) (by positivity)
  linarith

/-- **Monotonicity.** `Φ` is order-preserving on `[0,∞)^V`. -/
lemma Phi_mono {x y : V → ℝ} (hx : ∀ S, 0 ≤ x S) (hxy : ∀ S, x S ≤ y S) (R : V) :
    G.Φ x R ≤ G.Φ y R := by
  have hy : ∀ S, 0 ≤ y S := fun S => le_trans (hx S) (hxy S)
  unfold Φ
  -- n / Σ(γ_x⁻¹) ≤ n / Σ(γ_y⁻¹) since Σ(γ_y⁻¹) ≤ Σ(γ_x⁻¹)
  have hSy : 0 < ∑ p : G.Production R, (G.stepProdCharge y p)⁻¹ :=
      G.sum_inv_stepProdCharge_pos hy
  have hle : ∑ p : G.Production R, (G.stepProdCharge y p)⁻¹ ≤ ∑ p : G.Production R,
      (G.stepProdCharge x p)⁻¹ := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact inv_anti₀ (G.stepProdCharge_pos hx p) (G.stepProdCharge_mono hxy p)
  exact div_le_div_of_nonneg_left (by positivity) hSy hle

/-- `1 ≤ Φ x R` for any nonnegative `x`: `Φ` is a harmonic
mean of production charges `≥ 1`. (With zero costs `Φ 0 = 1` exactly; with cost surcharges only
the inequality holds.) -/
lemma one_le_Phi {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V} :
    1 ≤ G.Φ x R := by
  rw [Φ, le_div_iff₀ (G.sum_inv_stepProdCharge_pos hx), one_mul]
  exact G.sum_inv_stepProdCharge_le hx

/-- Every iterate `Φ^[k] 0` is nonnegative. -/
lemma zero_le_iter (k : ℕ) (R : V) : 0 ≤ (G.Φ^[k] (0 : V → ℝ)) R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact G.Phi_nonneg (fun S => ih S) R

/-- One step of the trajectory is nondecreasing. -/
lemma iter_le_succ (k : ℕ) (R : V) :
    (G.Φ^[k] (0 : V → ℝ)) R ≤ (G.Φ^[k+1] (0 : V → ℝ)) R := by
  induction k generalizing R with
  | zero =>
      simp only [Function.iterate_zero, id]
      exact G.Phi_nonneg (fun _ => le_refl 0) R
  | succ k ih =>
      conv_lhs => rw [Function.iterate_succ_apply' (n := k)]
      conv_rhs => rw [Function.iterate_succ_apply' (n := k+1)]
      exact G.Phi_mono (fun S => G.zero_le_iter k S) (fun S => ih S) R

/-- The trajectory `k ↦ Φ^[k] 0` is nondecreasing at each rule. -/
lemma iter_monotone (R : V) : Monotone (fun k => (G.Φ^[k] (0 : V → ℝ)) R) :=
  monotone_nat_of_le_succ (fun k => G.iter_le_succ k R)

/-- **Boundedness.** The trajectory stays below any nonnegative post-fixed point `b`, `Φ b ≤ b`. -/
lemma iter_le_postfixed {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.Φ b R ≤ b R) (k : ℕ) (R : V) :
    (G.Φ^[k] (0 : V → ℝ)) R ≤ b R := by
  induction k generalizing R with
  | zero => simpa using hb R
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (G.Phi_mono (fun S => G.zero_le_iter k S) (fun S => ih S) R) (hΦb R)

/-- The from-zero solve: the coordinatewise supremum of the trajectory. It is
the limit of the trajectory when a nonnegative post-fixed point bounds it (`tendsto_iter`). JUNK
VALUE: `0` at a rule where the trajectory is unbounded. -/
noncomputable def stepChargedLfp (R : V) : ℝ := ⨆ k, (G.Φ^[k] (0 : V → ℝ)) R

section Bounded
variable {b : V → ℝ} (hb : ∀ S, 0 ≤ b S) (hΦb : ∀ R, G.Φ b R ≤ b R)

include hb hΦb in
/-- The trajectory at each rule is bounded above by `b`. Here `b` is a nonnegative post-fixed point,
`Φ b ≤ b`. -/
lemma bddAbove_iter (R : V) :
    BddAbove (Set.range (fun k => (G.Φ^[k] (0 : V → ℝ)) R)) :=
  ⟨b R, by rintro _ ⟨k, rfl⟩; exact G.iter_le_postfixed hb hΦb k R⟩

include hb hΦb in
/-- **Convergence.** `Φ^[k] 0 → stepChargedLfp` coordinatewise. Here `Φ` has a nonnegative
post-fixed point `b`, `Φ b ≤ b`. -/
lemma tendsto_iter (R : V) :
    Filter.Tendsto (fun k =>
        (G.Φ^[k] (0 : V → ℝ)) R) Filter.atTop (𝓝 (G.stepChargedLfp R)) := by
  have := tendsto_atTop_ciSup (G.iter_monotone R) (G.bddAbove_iter hb hΦb R)
  simpa [stepChargedLfp] using this

include hb hΦb in
/-- Lower bound `1 ≤ stepChargedLfp` (from `1 ≤ Φ^[1] 0`). Here `Φ` has a nonnegative post-fixed
point `b`, `Φ b ≤ b`. -/
lemma one_le_stepChargedLfp {R : V} : 1 ≤ G.stepChargedLfp R := by
  have h1 : (1 : ℝ) ≤ (G.Φ^[1] (0 : V → ℝ)) R := by
    rw [Function.iterate_one]
    exact G.one_le_Phi (fun _ => le_refl 0)
  have h2 : (G.Φ^[1] (0 : V → ℝ)) R ≤ G.stepChargedLfp R :=
    le_ciSup (G.bddAbove_iter hb hΦb R) 1
  linarith

/-- `stepChargedLfp` is nonnegative. -/
lemma zero_le_stepChargedLfp (R : V) : 0 ≤ G.stepChargedLfp R :=
  Real.iSup_nonneg fun k => G.zero_le_iter k R

include hb hΦb in
/-- **The limit is a fixed point.** `stepChargedLfp` is a fixed point of `Φ`. Here `Φ` has a
nonnegative post-fixed point `b`, `Φ b ≤ b`. -/
lemma Phi_stepChargedLfp (R : V) : G.Φ G.stepChargedLfp R = G.stepChargedLfp R := by
  -- `Φ (seq k) R = seq (k+1) R → stepChargedLfp R`, and by continuity of `Φ(·) R`
  -- along `seq k → stepChargedLfp`, `Φ (seq k) R → Φ stepChargedLfp R`; limits agree.
  have hconv := G.tendsto_iter hb hΦb
  -- pointwise convergence of the whole vector
  have hptwise : ∀ S, Filter.Tendsto (fun k => (G.Φ^[k] (0 : V → ℝ)) S)
      Filter.atTop (𝓝 (G.stepChargedLfp S)) := fun S => hconv S
  -- γ_{seq k}(p) → γ_{stepChargedLfp}(p)
  have hw : ∀ (p : G.Production R), Filter.Tendsto (fun k =>
      G.stepProdCharge (G.Φ^[k] (0 : V → ℝ)) p)
      Filter.atTop (𝓝 (G.stepProdCharge G.stepChargedLfp p)) := by
    intro p
    unfold stepProdCharge
    refine Filter.Tendsto.const_add _ ?_
    refine tendsto_finsetSum _ (fun S _ => ?_)
    exact (hptwise S).const_mul _
  -- γ_{seq k}(p)⁻¹ → γ_{stepChargedLfp}(p)⁻¹  (production charges ≥ 1 > 0)
  have hwpos : ∀ p : G.Production R, G.stepProdCharge G.stepChargedLfp p ≠ 0 :=
    fun p => ne_of_gt (G.stepProdCharge_pos (fun S =>
        G.zero_le_stepChargedLfp S) p)
  have hinv : ∀ p : G.Production R, Filter.Tendsto (fun k =>
      (G.stepProdCharge (G.Φ^[k] (0 : V → ℝ)) p)⁻¹)
      Filter.atTop (𝓝 (G.stepProdCharge G.stepChargedLfp p)⁻¹) :=
    fun p => (hw p).inv₀ (hwpos p)
  -- Σ_p γ_{seq k}(p)⁻¹ → Σ_p γ_{stepChargedLfp}(p)⁻¹
  have hsum : Filter.Tendsto (fun k => ∑ p : G.Production R,
      (G.stepProdCharge (G.Φ^[k] (0 : V → ℝ)) p)⁻¹)
      Filter.atTop (𝓝 (∑ p : G.Production R, (G.stepProdCharge G.stepChargedLfp p)⁻¹))
          :=
    tendsto_finsetSum _ (fun p _ => hinv p)
  -- Φ (seq k) R = seq (k+1) R, take limits both ways
  have hden : (∑ p : G.Production R, (G.stepProdCharge G.stepChargedLfp p)⁻¹) ≠ 0 :=
    ne_of_gt (G.sum_inv_stepProdCharge_pos (fun S =>
        G.zero_le_stepChargedLfp S))
  -- LHS target: Φ (seq k) R → Φ stepChargedLfp R
  have hΦseq : Filter.Tendsto (fun k => G.Φ (G.Φ^[k] (0 : V → ℝ)) R)
      Filter.atTop (𝓝 (G.Φ G.stepChargedLfp R)) := by
    have : Filter.Tendsto
        (fun k => (G.n R : ℝ) / ∑ p : G.Production R,
            (G.stepProdCharge (G.Φ^[k] (0 : V → ℝ)) p)⁻¹)
        Filter.atTop (𝓝 ((G.n R : ℝ) / ∑ p : G.Production R,
            (G.stepProdCharge G.stepChargedLfp p)⁻¹)) :=
      (tendsto_const_nhds).div hsum hden
    simpa [Φ] using this
  -- but Φ (seq k) R = seq (k+1) R → stepChargedLfp R
  have hshift : Filter.Tendsto (fun k => G.Φ (G.Φ^[k] (0 : V → ℝ)) R)
      Filter.atTop (𝓝 (G.stepChargedLfp R)) := by
    have h2 : (fun k => G.Φ (G.Φ^[k] (0 : V → ℝ)) R)
        = fun k => (G.Φ^[k+1] (0 : V → ℝ)) R := by
      funext k; rw [Function.iterate_succ_apply']
    rw [h2]
    exact (hconv R).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hΦseq hshift

end Bounded

end Skeleton

end PricedGrammars

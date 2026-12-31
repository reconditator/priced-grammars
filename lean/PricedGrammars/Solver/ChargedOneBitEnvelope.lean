/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.Order.TsumMax
public import PricedGrammars.Solver.OneBitEnvelope
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Order.EngelCauchySchwarz
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.TangentCalculus
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# One tangent step at a general charge and general shares: the graded envelope, and an inexact inner
  solve

One tangent step `x⁺` from a supersolution `x` overshoots the nonnegative fixed point `Γ̄` by
`x⁺ − Γ̄ = (1 − D_x)⁻¹·src_x`, with `D_x` the tangent matrix and `src_x` the error source. This
module proves the graded cap on that overshoot at a general charge and general unnormalised shares:
at every rule `R`,

  `x⁺(R) − Γ̄(R) ≤ Env_{ξ^rel_∞}(ξ^rel_R)·Γ̄(R)`,
  `Env_{ξ^rel_∞}(u) = u(2ξ^rel_∞ − u)/(2ξ^rel_∞ + 1)`,

where `ξ^rel_R = (x(R) − Γ̄(R))/Γ̄(R)` is the relative error at `R` and `ξ^rel_∞ = ‖x − Γ̄‖_{Γ̄}` is
the weighted sup-norm of the error. Maximising `Env_{ξ^rel_∞}` over `u` gives the uniform
contraction `‖x⁺ − Γ̄‖_{Γ̄} ≤ (ξ^rel_∞)²/(2ξ^rel_∞ + 1)`, which is at most `ξ^rel_∞/2` and at most
`(ξ^rel_∞)²`: one guaranteed bit per step, with quadratic behaviour once `ξ^rel_∞` is small.

The engine is an amplifier estimate: if a nonnegative vector `v` already obeys the graded cap
then so does `src_x + D_x·v`. Applied to the cap vector itself this exhibits the cap vector as a
supersolution of the affine map `z ↦ src_x + D_x·z`, and the nonnegativity of the resolvent
transfers the cap to its fixed point `x⁺ − Γ̄`. The per-production algebra is an exact identity
(completing the square) followed by one Engel-form Cauchy–Schwarz on the references of each
production.

The module then measures how much accuracy an inexact inner solve loses. A practical solver returns
a vector `x⁺_v` that satisfies the tangent system only up to a defect `v`,
`x⁺_v = Φ^lin_x(0) + D_x·x⁺_v + v`. The correction is exact and linear:
`x⁺_v − x⁺ = (1 − D_x)⁻¹·v`, of whatever sign `v` has; a nonnegative defect leaves `x⁺_v` a
supersolution, so the next step is again covered by the supersolution theory. In the weighted
sup-norm the error after the inexact step is the error after the exact step plus the transported
defect,

  `‖x⁺_v − Γ̄‖_{Γ̄} ≤ (ξ^rel_∞)²/(2ξ^rel_∞ + 1) + ‖(1 − D_x)⁻¹‖_{Γ̄}·‖v‖_{Γ̄}`,

and the amplification factor is explicitly bounded,
`‖(1 − D_x)⁻¹‖_{Γ̄} ≤ (max_R Γ̄(R)/γ_min)·(1 + ξ^rel_∞)`, with `γ_min` the least charge. Two
thresholds follow by arithmetic: a defect of norm at most
`ξ^rel_∞/(2(2ξ^rel_∞+1)‖(1 − D_x)⁻¹‖_{Γ̄})` still halves the error — the guaranteed bit of the exact
step survives — and a defect of norm at most `(ξ^rel_∞)²/((2ξ^rel_∞+1)‖(1 − D_x)⁻¹‖_{Γ̄})` loses at
most a factor two in the quadratic bound.

## Main results

### The exact step

* `Skeleton.errorSource_add_tangentMap_mulVec_le` — the amplifier estimate: the graded cap
  propagates through one application of the affine map `z ↦ src_x + D_x·z`.
* `Skeleton.newtonStep_sub_le_onebitEnvelope` — the graded cap at the tangent step,
  `x⁺(R) − Γ̄(R) ≤ Env_{ξ^rel_∞}(ξ^rel_R)·Γ̄(R)`.
* `Skeleton.errorNorm_newtonStep_le_and_le_min` — the uniform form: the error norm after a
  step is at most `(ξ^rel_∞)²/(2ξ^rel_∞ + 1)`, which is at most `min(ξ^rel_∞/2, (ξ^rel_∞)²)` and
  strictly below `ξ^rel_∞/2` when `ξ^rel_∞ > 0`.

### An inexact inner solve

* `Skeleton.sub_newtonStep_eq_inv_one_sub_mulVec_defect` — `x⁺_v − x⁺ = (1 − D_x)⁻¹·v`.
* `Skeleton.isSupersolution_of_isInexactSolve` — a nonnegative defect leaves `x⁺_v` a supersolution,
  at a nonnegative trial state with a subcritical tangent map.
* `Skeleton.errorNorm_le_add_newtonLipschitz_mul` — the error after the inexact step.
* `Skeleton.newtonLipschitz_le_vectorMax_div_mul` — the cap on the amplification factor, at a share
  vector.
* `Skeleton.errorNorm_le_half_of_weightedSupNorm_le`,
  `Skeleton.errorNorm_le_two_mul_of_weightedSupNorm_le` — the two defect thresholds.
* `Skeleton.sub_newtonStep_eq_of_isSupersolution`,
  `Skeleton.isSupersolution_of_isInexactSolve_of_isSupersolution` — at a share vector, an inexact
  Newton step from a supersolution misses the exact step by `(1 − D_x)⁻¹·v`, and lands on a
  supersolution when the defect `v` is nonnegative.

## Modeling decisions

* **Everything is at a general charge and general positive unnormalised shares.** No statement here
  specialises the charge to the step charge or the unnormalised shares to the all-ones family (equal
  shares); the one-bit results in those special families are not used. The amplification factor's
  cap is read at a share vector.
* **The fixed point is positive at every rule.** The cap divides by `Γ̄(R)`.
* **Unnormalised shares are never normalised.** The hypotheses are a positive charge and positive
  unnormalised shares, and no share row or output row is formed or edited anywhere.
* **The reference state is a hypothesised nonnegative fixed point**, not the from-zero solve, and
  the trial state is a supersolution, where the tangent matrix is automatically subcritical, or
  carries the invertibility or the subcriticality as a hypothesis. So `1 − D_x` is genuinely
  invertible and Mathlib's matrix inverse is the true one: junk values are ruled out, not tolerated.
* **`Γ̄` is positive but the relative error is formed with Lean's `a / 0 = 0` convention**, so the
  named envelope form is meaningful at every rule under the standing hypotheses.
* **The inexact solve is a hypothesis, not a construction.** Nothing here builds `x⁺_v`, fixes an
  inner iteration or asks that the defect be small: `x⁺_v` and `v` are whatever the inner solver
  returned, related by the affine identity alone.
* **Either sign of the defect.** The exact correction identity asks nothing of `v`; only the
  supersolution clause asks `v ≥ 0`. A defect of mixed sign is covered by the norm bounds, which
  see `‖v‖_{Γ̄}` alone.
* **The amplification factor is the induced operator norm** of the resolvent against the weight
  `Γ̄`, and its cap is the resolvent cap at a supersolution divided by the least charge.

## Scope

* One step only, exact or inexact, and its error is bounded only from a supersolution. Nothing here
  iterates the step, gives an accumulated-error recursion for a sequence of inexact steps, converts
  the contraction into a step count, chooses the inner tolerance adaptively, or bounds the error at
  a trial state that is not a supersolution. Single steps compose along an inexact run exactly when
  each returned state is again a supersolution, which the nonnegative-defect clause supplies.
* The constant `(ξ^rel_∞)²/(2ξ^rel_∞ + 1)` is shown to be an upper bound, not to be attained; no
  lower bound on the overshoot and no sharpness witness appears. The defect thresholds are
  sufficient conditions, not necessary ones, and neither is shown sharp.
* The converse of the supersolution clause is not treated: at a defect of mixed sign nothing is said
  of whether `x⁺_v` is a supersolution.
* Nothing is claimed about a damped step.

## Tags

tangent step, graded envelope, error norm, Cauchy–Schwarz, harmonic mean, contraction,
inexact solve, resolvent, weighted sup-norm, supersolution, defect
-/

@[expose] public section
section ExactTangentStep

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The amplifier estimate -/

/-- **The squared error of a production charge is at most the references' share of it.** At a
production `p` with `γ(p) ≥ 0`, and a state `Γ` positive at every rule that `p` references,
`(x(p) − Γ(p))²/Γ(p) ≤ Σ_S c_p(S)·(x_S − Γ_S)²/Γ_S` at every state `x`, where `x(p)` and `Γ(p)` are
the production charges. -/
private theorem sq_prodCharge_sub_div_le_sum {γ : G.ProdFun} {x Γ : V → ℝ} {R : V}
    {p : G.Production R} (hγp : 0 ≤ γ R p) (hΓ : ∀ S, G.mult R p S ≠ 0 → 0 < Γ S) :
    (G.prodCharge γ x p - G.prodCharge γ Γ p) ^ 2 / G.prodCharge γ Γ p
      ≤ ∑ S, (G.mult R p S : ℝ) * ((x S - Γ S) ^ 2 / Γ S) := by
  have hz : G.prodCharge γ x p - G.prodCharge γ Γ p = ∑ S, (G.mult R p S : ℝ) * (x S - Γ S) :=
    prodCharge_sub_prodCharge_eq_sum x Γ p
  have hm0 : ∀ S, 0 ≤ (G.mult R p S : ℝ) * Γ S := fun S => by
    by_cases hc : G.mult R p S = 0
    · simp [hc]
    · exact mul_nonneg (Nat.cast_nonneg _) (hΓ S hc).le
  have hQnn : 0 ≤ ∑ S, (G.mult R p S : ℝ) * ((x S - Γ S) ^ 2 / Γ S) :=
    Finset.sum_nonneg fun S _ => by
      by_cases hc : G.mult R p S = 0
      · simp [hc]
      · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (hΓ S hc).le)
  by_cases hc : ∀ S, G.mult R p S = 0
  · have hz0 : G.prodCharge γ x p - G.prodCharge γ Γ p = 0 := by
      rw [hz]
      exact Finset.sum_eq_zero fun S _ => by rw [hc S]; norm_num
    rw [hz0]
    simpa using hQnn
  · simp only [not_forall] at hc
    obtain ⟨S₀, hS₀⟩ := hc
    have hmass : 0 < ∑ S, (G.mult R p S : ℝ) * Γ S := by
      refine Finset.sum_pos' (fun S _ => hm0 S) ⟨S₀, Finset.mem_univ S₀, ?_⟩
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hS₀) (hΓ S₀ hS₀)
    have hmassle : ∑ S, (G.mult R p S : ℝ) * Γ S ≤ G.prodCharge γ Γ p := by
      simp only [prodCharge]
      linarith
    have hCS := Finset.sq_sum_le_sum_mul_sum_div (Finset.univ : Finset V)
      (fun S => (G.mult R p S : ℝ) * Γ S) (fun S => (G.mult R p S : ℝ) * (x S - Γ S))
      (fun S _ => hm0 S)
      (fun S _ h0 => by
        rcases mul_eq_zero.mp h0 with hcz | hw
        · rw [hcz, zero_mul]
        · by_cases hS : G.mult R p S = 0
          · simp [hS]
          · exact absurd hw (hΓ S hS).ne')
    have hterm : ∀ S : V, ((G.mult R p S : ℝ) * (x S - Γ S)) ^ 2
        / ((G.mult R p S : ℝ) * Γ S) = (G.mult R p S : ℝ) * ((x S - Γ S) ^ 2 / Γ S) := by
      intro S
      rcases eq_or_ne ((G.mult R p S : ℝ)) 0 with hcz | hcz
      · simp [hcz]
      · field_simp
    rw [Finset.sum_congr rfl fun S _ => hterm S] at hCS
    rw [← hz] at hCS
    calc (G.prodCharge γ x p - G.prodCharge γ Γ p) ^ 2 / G.prodCharge γ Γ p
        ≤ (G.prodCharge γ x p - G.prodCharge γ Γ p) ^ 2 / ∑ S, (G.mult R p S : ℝ) * Γ S :=
          div_le_div_of_nonneg_left (sq_nonneg _) hmass hmassle
      _ ≤ ∑ S, (G.mult R p S : ℝ) * ((x S - Γ S) ^ 2 / Γ S) := by
          rw [div_le_iff₀ hmass]
          calc (G.prodCharge γ x p - G.prodCharge γ Γ p) ^ 2
              ≤ (∑ S, (G.mult R p S : ℝ) * Γ S)
                * ∑ S, (G.mult R p S : ℝ) * ((x S - Γ S) ^ 2 / Γ S) := hCS
            _ = (∑ S, (G.mult R p S : ℝ) * ((x S - Γ S) ^ 2 / Γ S))
                * ∑ S, (G.mult R p S : ℝ) * Γ S := mul_comm _ _

/-- **The graded cap propagates through the affine tangent map.** Let `Γ` be a positive fixed point,
`x` a supersolution above `Γ` with `x − Γ ≤ μ·Γ`, and let `v` be a vector obeying the graded cap
`(2μ+1)·v(S)·Γ(S) ≤ (x(S) − Γ(S))·(2μ·Γ(S) − (x(S) − Γ(S)))` at every rule. Then `src_x + D_x·v`
obeys the same cap at every rule. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem errorSource_add_tangentMap_mulVec_le {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {μ : ℝ} {Γ x v : V → ℝ} (hΓpos : ∀ S, 0 < Γ S)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hΓx : ∀ S, Γ S ≤ x S)
    (hxμ : ∀ S, x S - Γ S ≤ μ * Γ S) (hsup : ∀ S, G.chargedPhiAtShares γ m x S ≤ x S)
    (hv : ∀ S, (2 * μ + 1) * (v S * Γ S) ≤ (x S - Γ S) * (2 * μ * Γ S - (x S - Γ S)))
    {R : V} :
    (2 * μ + 1) * ((G.errorSource γ m Γ x R + (G.tangentMap γ m x).mulVec v R) * Γ R)
      ≤ (x R - Γ R) * (2 * μ * Γ R - (x R - Γ R)) := by
  classical
  have hx : ∀ S, 0 ≤ x S := fun S => (hΓpos S).le.trans (hΓx S)
  have hn : (0 : ℝ) < (G.n R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hΓR : 0 < Γ R := hΓpos R
  have ha : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    G.prodCharge_pos_of_pos_charge hγ hx p
  have hb : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
    G.prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hAge : Γ R ≤ G.chargedPhiAtShares γ m x R := by
    calc Γ R = G.chargedPhiAtShares γ m Γ R := (hΓ.2 R).symm
      _ ≤ G.chargedPhiAtShares γ m x R := chargedPhiAtShares_mono_of_nonneg hγ hm hΓ.1 hΓx R
  have hApos : 0 < G.chargedPhiAtShares γ m x R := lt_of_lt_of_le hΓR hAge
  have hAle : G.chargedPhiAtShares γ m x R ≤ x R := hsup R
  -- the two normalisations of the harmonic mean
  have hSa : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ :=
    sum_mul_inv_prodCharge_pos hm ha
  have hSb : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ :=
    sum_mul_inv_prodCharge_pos hm hb
  have hsum1 : ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      = (G.n R : ℝ) / G.chargedPhiAtShares γ m x R := by
    rw [eq_div_iff hApos.ne', mul_comm, chargedPhiAtShares_apply,
      div_mul_cancel₀ _ hSa.ne']
  have hsum2 : ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ = (G.n R : ℝ) / Γ R := by
    rw [eq_div_iff hΓR.ne', mul_comm, ← hΓ.2 R, chargedPhiAtShares_apply,
      div_mul_cancel₀ _ hSb.ne']
  -- the two pieces in explicit form
  have hES : G.errorSource γ m Γ x R
      = 1 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * G.prodCharge γ Γ p *
          (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2 :=
    G.errorSource_apply γ m Γ x R
  have hDV : (G.tangentMap γ m x).mulVec v R
      = G.chargedPhiAtShares γ m x R ^ 2 / (G.n R : ℝ) * ∑ p : G.Production R,
          m R p / G.prodCharge γ x p ^ 2 * ∑ S, (G.mult R p S : ℝ) * v S := by
    have h1 : (G.tangentMap γ m x).mulVec v R = ∑ S, G.tangentMap γ m x R S * v S := rfl
    have h2 : ∀ S : V, G.tangentMap γ m x R S * v S
        = ∑ p : G.Production R, G.chargedPhiAtShares γ m x R ^ 2 / (G.n R : ℝ) *
            (m R p / G.prodCharge γ x p ^ 2 * ((G.mult R p S : ℝ) * v S)) := by
      intro S
      rw [tangentMap_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h1, Finset.sum_congr rfl fun S _ => h2 S, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  -- the bundle error mass of a production
  have hz : ∀ p : G.Production R, G.prodCharge γ x p - G.prodCharge γ Γ p
      = ∑ S, (G.mult R p S : ℝ) * (x S - Γ S) := fun p => prodCharge_sub_prodCharge_eq_sum x Γ p
  -- the graded cap in divided form
  have hpt : ∀ S, (2 * μ + 1) * v S ≤ 2 * μ * (x S - Γ S) - (x S - Γ S) ^ 2 / Γ S := by
    intro S
    have hS := hΓpos S
    have hexp : (2 * μ * (x S - Γ S) - (x S - Γ S) ^ 2 / Γ S) * Γ S
        = (x S - Γ S) * (2 * μ * Γ S - (x S - Γ S)) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ hS
    rw [hexp]
    calc (2 * μ + 1) * v S * Γ S = (2 * μ + 1) * (v S * Γ S) := by ring
      _ ≤ (x S - Γ S) * (2 * μ * Γ S - (x S - Γ S)) := hv S
  -- the per-production bound on the bundle
  have hprod : ∀ p : G.Production R, (2 * μ + 1) * ∑ S, (G.mult R p S : ℝ) * v S
      ≤ 2 * μ * (G.prodCharge γ x p - G.prodCharge γ Γ p)
        - (G.prodCharge γ x p - G.prodCharge γ Γ p) ^ 2 / G.prodCharge γ Γ p := by
    intro p
    have h1 : (2 * μ + 1) * ∑ S, (G.mult R p S : ℝ) * v S
        ≤ 2 * μ * (G.prodCharge γ x p - G.prodCharge γ Γ p)
          - ∑ S, (G.mult R p S : ℝ) * ((x S - Γ S) ^ 2 / Γ S) := by
      rw [hz p, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      have hc : (0 : ℝ) ≤ (G.mult R p S : ℝ) := Nat.cast_nonneg _
      calc (2 * μ + 1) * ((G.mult R p S : ℝ) * v S)
          = (G.mult R p S : ℝ) * ((2 * μ + 1) * v S) := by ring
        _ ≤ (G.mult R p S : ℝ) * (2 * μ * (x S - Γ S) - (x S - Γ S) ^ 2 / Γ S) :=
            mul_le_mul_of_nonneg_left (hpt S) hc
        _ = 2 * μ * ((G.mult R p S : ℝ) * (x S - Γ S))
            - (G.mult R p S : ℝ) * ((x S - Γ S) ^ 2 / Γ S) := by ring
    have hengel := sq_prodCharge_sub_div_le_sum (x := x) (hγ R p).le fun S _ => hΓpos S
    linarith [h1, hengel]
  -- the exact per-production identity (completing the square)
  have hper : ∀ p : G.Production R,
      (2 * μ + 1) * (m R p * G.prodCharge γ Γ p *
          (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2)
        + G.chargedPhiAtShares γ m x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2)
            * (2 * μ * (G.prodCharge γ x p - G.prodCharge γ Γ p)
              - (G.prodCharge γ x p - G.prodCharge γ Γ p) ^ 2 / G.prodCharge γ Γ p)
      = (2 * (μ + 1) * G.chargedPhiAtShares γ m x R ^ 2
            - 2 * (2 * μ + 1) * Γ R * G.chargedPhiAtShares γ m x R) * (m R p * (G.prodCharge γ x
                p)⁻¹)
        + ((2 * μ + 1) * Γ R ^ 2 - G.chargedPhiAtShares γ m x R ^ 2)
            * (m R p * (G.prodCharge γ Γ p)⁻¹) := by
    intro p
    have h1 := (ha p).ne'
    have h2 := (hb p).ne'
    field_simp
    ring
  -- assemble the production sum
  have hkey : ∀ p : G.Production R,
      (2 * μ + 1) * (m R p * G.prodCharge γ Γ p *
          (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2)
        + (2 * μ + 1) * (G.chargedPhiAtShares γ m x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2)
            * ∑ S, (G.mult R p S : ℝ) * v S)
      ≤ (2 * (μ + 1) * G.chargedPhiAtShares γ m x R ^ 2
            - 2 * (2 * μ + 1) * Γ R * G.chargedPhiAtShares γ m x R) * (m R p * (G.prodCharge γ x
                p)⁻¹)
        + ((2 * μ + 1) * Γ R ^ 2 - G.chargedPhiAtShares γ m x R ^ 2)
            * (m R p * (G.prodCharge γ Γ p)⁻¹) := by
    intro p
    have hfac : (0 : ℝ) ≤ G.chargedPhiAtShares γ m x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2) :=
      mul_nonneg (sq_nonneg _) (div_nonneg (hm R p).le (sq_nonneg _))
    have := mul_le_mul_of_nonneg_left (hprod p) hfac
    rw [← hper p]
    nlinarith [this]
  have hLsum : ∑ p : G.Production R,
      ((2 * μ + 1) * (m R p * G.prodCharge γ Γ p *
          (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2)
        + (2 * μ + 1) * (G.chargedPhiAtShares γ m x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2)
            * ∑ S, (G.mult R p S : ℝ) * v S))
      = (G.n R : ℝ)
        * ((2 * μ + 1) * (G.errorSource γ m Γ x R + (G.tangentMap γ m x).mulVec v R)) := by
    rw [hES, hDV, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 : ∑ p : G.Production R, G.chargedPhiAtShares γ m x R ^ 2 * (m R p / G.prodCharge γ x p ^
        2)
          * ∑ S, (G.mult R p S : ℝ) * v S
        = G.chargedPhiAtShares γ m x R ^ 2 * ∑ p : G.Production R,
            m R p / G.prodCharge γ x p ^ 2 * ∑ S, (G.mult R p S : ℝ) * v S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h3]
    field_simp
  have hRsum : ∑ p : G.Production R,
      ((2 * (μ + 1) * G.chargedPhiAtShares γ m x R ^ 2
            - 2 * (2 * μ + 1) * Γ R * G.chargedPhiAtShares γ m x R) * (m R p * (G.prodCharge γ x
                p)⁻¹)
        + ((2 * μ + 1) * Γ R ^ 2 - G.chargedPhiAtShares γ m x R ^ 2)
            * (m R p * (G.prodCharge γ Γ p)⁻¹))
      = (G.n R : ℝ) * (2 * (μ + 1) * G.chargedPhiAtShares γ m x R - (2 * μ + 1) * Γ R
          - G.chargedPhiAtShares γ m x R ^ 2 / Γ R) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum2]
    field_simp
    ring
  have hstep : (2 * μ + 1) * (G.errorSource γ m Γ x R + (G.tangentMap γ m x).mulVec v R)
      ≤ 2 * (μ + 1) * G.chargedPhiAtShares γ m x R - (2 * μ + 1) * Γ R
        - G.chargedPhiAtShares γ m x R ^ 2 / Γ R := by
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (G.Production R))) => hkey p
    rw [hLsum, hRsum] at hsum
    exact le_of_mul_le_mul_left hsum hn
  -- close with the operator gap
  have hfinal : (2 * (μ + 1) * G.chargedPhiAtShares γ m x R - (2 * μ + 1) * Γ R
        - G.chargedPhiAtShares γ m x R ^ 2 / Γ R) * Γ R
      ≤ (x R - Γ R) * (2 * μ * Γ R - (x R - Γ R)) := by
    have hg : (2 * (μ + 1) * G.chargedPhiAtShares γ m x R - (2 * μ + 1) * Γ R
          - G.chargedPhiAtShares γ m x R ^ 2 / Γ R) * Γ R
        = (G.chargedPhiAtShares γ m x R - Γ R) * (2 * μ * Γ R - (G.chargedPhiAtShares γ m x R
            - Γ R)) := by
      field_simp
      ring
    rw [hg]
    have h1 : 0 ≤ (x R - Γ R) - (G.chargedPhiAtShares γ m x R - Γ R) := by linarith
    have h2 : 0 ≤ 2 * μ * Γ R - (x R - Γ R) - (G.chargedPhiAtShares γ m x R - Γ R) := by
      linarith [hxμ R]
    nlinarith [mul_nonneg h1 h2]
  calc (2 * μ + 1) * ((G.errorSource γ m Γ x R + (G.tangentMap γ m x).mulVec v R) * Γ R)
      = ((2 * μ + 1) * (G.errorSource γ m Γ x R + (G.tangentMap γ m x).mulVec v R)) * Γ R := by
        ring
    _ ≤ (2 * (μ + 1) * G.chargedPhiAtShares γ m x R - (2 * μ + 1) * Γ R
          - G.chargedPhiAtShares γ m x R ^ 2 / Γ R) * Γ R :=
        mul_le_mul_of_nonneg_right hstep hΓR.le
    _ ≤ (x R - Γ R) * (2 * μ * Γ R - (x R - Γ R)) := hfinal

/-! ### The graded cap at the tangent step -/

/-- **The graded cap at one tangent step.** From a supersolution `x` above a positive fixed point
`Γ`, the overshoot of the tangent step at every rule is at most the envelope of the relative error
there, scaled by the solved charge. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem newtonStep_sub_le_onebitEnvelope [DecidableEq V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V) :
    G.newtonStep γ m x R - Γ R
      ≤ onebitEnvelope (errorNorm Γ x) (relError Γ x R) * Γ R := by
  have hΓpos : ∀ S, 0 < Γ S := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hΓx : ∀ S, Γ S ≤ x S :=
    ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution hx
  have hμ0 : 0 ≤ errorNorm Γ x := Matrix.weightedSupNorm_nonneg _ _
  have hc : (0 : ℝ) < 2 * errorNorm Γ x + 1 := by linarith
  have hxμ : ∀ S, x S - Γ S ≤ errorNorm Γ x * Γ S := by
    intro S
    have h := Matrix.abs_le_weightedSupNorm_mul Γ (errorVec Γ x) (hΓpos S)
    have h2 : x S - Γ S ≤ |errorVec Γ x S| := le_abs_self _
    simpa [errorNorm, errorVec] using h2.trans h
  have hu : ∀ S, (2 * errorNorm Γ x + 1)
      * (onebitEnvelope (errorNorm Γ x) (relError Γ x S) * Γ S * Γ S)
      ≤ (x S - Γ S) * (2 * errorNorm Γ x * Γ S - (x S - Γ S)) :=
    fun S => (mul_le_mul_sub_iff_le_onebitEnvelope hc (hΓpos S)).2 le_rfl
  have hcap : ∀ S, G.errorSource γ m Γ x S
      + (G.tangentMap γ m x).mulVec (fun T => onebitEnvelope (errorNorm Γ x) (relError Γ x T)
          * Γ T) S
      ≤ onebitEnvelope (errorNorm Γ x) (relError Γ x S) * Γ S := by
    intro S
    exact (mul_le_mul_sub_iff_le_onebitEnvelope hc (hΓpos S)).1
      (errorSource_add_tangentMap_mulVec_le hγ hm hΓpos hΓ hΓx hxμ hx.2 hu)
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hdet := isUnit_det_one_sub_tangentMap hρ
  have hvv : G.newtonStep γ m x - Γ = (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.errorSource γ m Γ x :=
    newtonStep_sub_eq_inv_one_sub_mulVec_errorSource hγ hm hΓ hx.1 hdet
  set u : V → ℝ := fun T => onebitEnvelope (errorNorm Γ x) (relError Γ x T) * Γ T with hudef
  have hcalc : (1 - G.tangentMap γ m x) *ᵥ (u - (G.newtonStep γ m x - Γ))
      = (u - G.tangentMap γ m x *ᵥ u) - G.errorSource γ m Γ x := by
    rw [Matrix.mulVec_sub, hvv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have h0 : ∀ T, 0 ≤ ((1 - G.tangentMap γ m x) *ᵥ (u - (G.newtonStep γ m x - Γ))) T := by
    intro T
    rw [hcalc]
    simp only [Pi.sub_apply, hudef]
    linarith [hcap T]
  have hd := Matrix.mulVec_nonneg (fun i j => inv_one_sub_tangentMap_nonneg hm hρ i j) h0 R
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hd
  simp only [Pi.sub_apply, hudef] at hd
  linarith

/-! ### The uniform contraction -/

/-- **One guaranteed bit per tangent step.** From a supersolution `x` above a positive fixed point,
the error norm after one tangent step is at most `(ξ^rel_∞)²/(2ξ^rel_∞ + 1)`, which is at most both
`ξ^rel_∞/2` and `(ξ^rel_∞)²`, and strictly below `ξ^rel_∞/2` whenever `ξ^rel_∞ > 0`. Here `γ` is a
positive charge and `m` unnormalised shares. -/
theorem errorNorm_newtonStep_le_and_le_min [DecidableEq V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) :
    errorNorm Γ (G.newtonStep γ m x) ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) ∧
      errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1)
        ≤ min (errorNorm Γ x / 2) (errorNorm Γ x ^ 2) ∧
      (0 < errorNorm Γ x →
        errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) < errorNorm Γ x / 2) := by
  have hΓpos : ∀ S, 0 < Γ S := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hμ0 : 0 ≤ errorNorm Γ x := Matrix.weightedSupNorm_nonneg _ _
  have hc : (0 : ℝ) < 2 * errorNorm Γ x + 1 := by linarith
  have hhalf : errorNorm Γ x / 2 - errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1)
      = errorNorm Γ x / (2 * (2 * errorNorm Γ x + 1)) := by
    field_simp
    ring
  have hsq : errorNorm Γ x ^ 2 - errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1)
      = errorNorm Γ x ^ 2 * (2 * errorNorm Γ x) / (2 * errorNorm Γ x + 1) := by
    field_simp
    ring
  have hqnn : 0 ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) :=
    div_nonneg (sq_nonneg _) hc.le
  refine ⟨?_, ?_, ?_⟩
  · have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
    refine (Matrix.weightedSupNorm_le_iff hΓpos hqnn).2 fun R => ?_
    have hlow : Γ R ≤ G.newtonStep γ m x R := le_newtonStep hγ hm hΓ hx.1 hρ R
    have hupp : G.newtonStep γ m x R - Γ R
        ≤ onebitEnvelope (errorNorm Γ x) (relError Γ x R) * Γ R :=
      newtonStep_sub_le_onebitEnvelope hγ hm hΓ hx R
    have henv : onebitEnvelope (errorNorm Γ x) (relError Γ x R)
        ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) := by
      have hgap : errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1)
          - onebitEnvelope (errorNorm Γ x) (relError Γ x R)
          = (errorNorm Γ x - relError Γ x R) ^ 2 / (2 * errorNorm Γ x + 1) := by
        rw [onebitEnvelope]
        field_simp
        ring
      linarith [div_nonneg (sq_nonneg (errorNorm Γ x - relError Γ x R)) hc.le, hgap]
    have hmul : onebitEnvelope (errorNorm Γ x) (relError Γ x R) * Γ R
        ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) * Γ R :=
      mul_le_mul_of_nonneg_right henv (hΓpos R).le
    rw [abs_of_nonneg (by simpa [errorVec] using sub_nonneg.2 hlow)]
    simpa [errorVec] using hupp.trans hmul
  · refine le_min ?_ ?_
    · linarith [div_nonneg hμ0 (by linarith : (0:ℝ) ≤ 2 * (2 * errorNorm Γ x + 1)), hhalf]
    · have : 0 ≤ errorNorm Γ x ^ 2 * (2 * errorNorm Γ x) / (2 * errorNorm Γ x + 1) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hc.le
      linarith [hsq]
  · intro hpos
    have : 0 < errorNorm Γ x / (2 * (2 * errorNorm Γ x + 1)) := by positivity
    linarith [hhalf]

end Skeleton

end PricedGrammars

end ExactTangentStep

section InexactInnerSolve

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {γ m : G.ProdFun}

/-! ### The exact form of the inexact step -/

/-- **The defect is transported by the resolvent**: wherever `1 − D_x` is invertible, a state `x⁺_v`
solving the tangent system up to a defect `v` at `x` differs from the exact tangent step `x⁺` by
`x⁺_v − x⁺ = (1 − D_x)⁻¹·v`, with `D_x` the tangent map at `x`, of whatever sign the defect has. -/
theorem sub_newtonStep_eq_inv_one_sub_mulVec_defect {x xp v : V → ℝ}
    (hsolve : G.IsInexactSolve γ m x xp v) (hdet : IsUnit (1 - G.tangentMap γ m x).det) :
    xp - G.newtonStep γ m x = (1 - G.tangentMap γ m x)⁻¹ *ᵥ v := by
  have hsol : xp = G.tangentAffine γ m x xp + v := hsolve
  have hsol' : xp = G.tangentConst γ m x + (G.tangentMap γ m x) *ᵥ xp + v := by
    rw [tangentAffine_eq] at hsol
    exact hsol
  have hkey : (1 - G.tangentMap γ m x) *ᵥ (xp - G.newtonStep γ m x) = v := by
    rw [Matrix.mulVec_sub, newtonStep_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    funext R
    have h := congrFun hsol' R
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
    linarith
  rw [← hkey, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **A nonnegative defect leaves a supersolution**: at a trial state with a subcritical tangent
map, an inexact solve with `v ≥ 0` returns a supersolution. Here `Γ` is a nonnegative fixed point of
the charged operator at `γ` and `m`, `γ` is a positive charge, `m` unnormalised shares and the trial
state `x` is nonnegative. -/
theorem isSupersolution_of_isInexactSolve (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares
    m)
    {Γ x xp v : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : ∀ S, 0 ≤ x S)
    (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) (hsolve : G.IsInexactSolve γ m x xp v)
    (hv : ∀ R, 0 ≤ v R) : G.IsSupersolution γ m xp := by
  have hsol : xp = G.tangentAffine γ m x xp + v := hsolve
  have hdet := isUnit_det_one_sub_tangentMap hρ
  have hd := congrFun (sub_newtonStep_eq_inv_one_sub_mulVec_defect hsolve hdet)
  have hres : ∀ R, 0 ≤ ((1 - G.tangentMap γ m x)⁻¹ *ᵥ v) R := fun R =>
    Matrix.mulVec_nonneg (fun i j => inv_one_sub_tangentMap_nonneg hm hρ i j) hv R
  have hnn : ∀ R, 0 ≤ xp R := by
    intro R
    have h1 := hd R
    simp only [Pi.sub_apply] at h1
    have h2 := le_newtonStep hγ hm hΓ hx hρ R
    have h3 := hres R
    have h4 := hΓ.1 R
    linarith
  refine ⟨hnn, fun R => ?_⟩
  have henv := chargedPhiAtShares_le_tangentAffine hγ hm hx hnn R
  have h := congrFun hsol R
  simp only [Pi.add_apply] at h
  linarith [hv R]

/-! ### The amplification factor -/

/-- **The cap on the amplification factor**: at a supersolution `x` above a nonnegative fixed point
`Γ`, the operator norm of the resolvent against `Γ` is at most `(max_R Γ(R)/γ_min)·(1 + ‖x − Γ‖_Γ)`,
with `γ_min` the least charge. Here `γ` is a positive charge and `m` a share vector. -/
theorem newtonLipschitz_le_vectorMax_div_mul [Nonempty ((R : V) × G.Production R)]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSupersolution γ m x) :
    G.newtonLipschitz γ m Γ x ≤ Real.vectorMax Γ / G.leastCharge γ * (1 + errorNorm Γ x)
        := by
  have hV : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  have hΓpos : ∀ R, 0 < Γ R := pos_of_isSupersolution hγ hm.1 hΓ.isSupersolution
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hmax : ∀ R, Γ R ≤ Real.vectorMax Γ := fun R => le_ciSup (Finite.bddAbove_range Γ) R
  have hmaxpos : 0 < Real.vectorMax Γ :=
    lt_of_lt_of_le (hΓpos (Classical.arbitrary V)) (hmax (Classical.arbitrary V))
  have hμ : 0 ≤ errorNorm Γ x := Matrix.weightedSupNorm_nonneg _ _
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hx
  have hA : ∀ R S, 0 ≤ (1 - G.tangentMap γ m x)⁻¹ R S := fun R S =>
    inv_one_sub_tangentMap_nonneg hm.1 hρ R S
  have hxle : ∀ R, x R ≤ (1 + errorNorm Γ x) * Γ R := by
    intro R
    have h := Matrix.abs_le_weightedSupNorm_mul Γ (errorVec Γ x) (hΓpos R)
    have h2 : x R - Γ R ≤ errorNorm Γ x * Γ R := by
      rw [errorNorm_eq]
      exact (le_abs_self _).trans h
    have hexp : (1 + errorNorm Γ x) * Γ R = Γ R + errorNorm Γ x * Γ R := by ring
    linarith
  rw [newtonLipschitz_eq, solvedChargeOpNorm_eq]
  refine (Matrix.weightedSupNorm_le_iff hΓpos
    (mul_nonneg (div_nonneg hmaxpos.le hc.le) (by linarith))).2 fun R => ?_
  have hsumnn : 0 ≤ ∑ S, |(1 - G.tangentMap γ m x)⁻¹ R S| * Γ S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (abs_nonneg _) (hΓpos S).le
  have hrow : ∑ S, (1 - G.tangentMap γ m x)⁻¹ R S
      = ((1 - G.tangentMap γ m x)⁻¹ *ᵥ fun _ => (1 : ℝ)) R := by
    simp [Matrix.mulVec, dotProduct]
  have hcap : ∑ S, (1 - G.tangentMap γ m x)⁻¹ R S ≤ x R / G.leastCharge γ := by
    rw [hrow]
    exact inv_one_sub_tangentMap_mulVec_one_le hγ hm hx R
  rw [abs_of_nonneg hsumnn]
  calc ∑ S, |(1 - G.tangentMap γ m x)⁻¹ R S| * Γ S
      = ∑ S, (1 - G.tangentMap γ m x)⁻¹ R S * Γ S :=
        Finset.sum_congr rfl fun S _ => by rw [abs_of_nonneg (hA R S)]
    _ ≤ ∑ S, (1 - G.tangentMap γ m x)⁻¹ R S * Real.vectorMax Γ :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hmax S) (hA R S)
    _ = (∑ S, (1 - G.tangentMap γ m x)⁻¹ R S) * Real.vectorMax Γ := (Finset.sum_mul _ _
        _).symm
    _ ≤ x R / G.leastCharge γ * Real.vectorMax Γ := mul_le_mul_of_nonneg_right hcap
        hmaxpos.le
    _ ≤ (1 + errorNorm Γ x) * Γ R / G.leastCharge γ * Real.vectorMax Γ := by
        gcongr; exact hxle R
    _ = Real.vectorMax Γ / G.leastCharge γ * (1 + errorNorm Γ x) * Γ R := by ring

/-! ### The error after one inexact step -/

/-- **The error after one inexact step**: the error of the exact step plus the transported defect,
`‖x⁺_v − Γ‖_Γ ≤ (ξ^rel_∞)²/(2ξ^rel_∞ + 1) + ‖(1 − D_x)⁻¹‖_Γ·‖v‖_Γ` with `ξ^rel_∞ = ‖x − Γ‖_Γ`. Here
`Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge,
`m` unnormalised shares and `x` a supersolution. -/
theorem errorNorm_le_add_newtonLipschitz_mul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x xp v : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : G.IsSupersolution γ m x) (hsolve : G.IsInexactSolve γ m x xp v) :
    errorNorm Γ xp ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1)
      + G.newtonLipschitz γ m Γ x * Matrix.weightedSupNorm Γ v := by
  have hΓpos : ∀ R, 0 < Γ R := pos_of_isSupersolution hγ hm hΓ.isSupersolution
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hdet := isUnit_det_one_sub_tangentMap hρ
  have hsplit : errorVec Γ xp
      = errorVec Γ (G.newtonStep γ m x) + (1 - G.tangentMap γ m x)⁻¹ *ᵥ v := by
    funext R
    have h := congrFun (sub_newtonStep_eq_inv_one_sub_mulVec_defect hsolve hdet) R
    simp only [Pi.sub_apply] at h
    simp only [errorVec_apply, Pi.add_apply]
    linarith
  have h1 : Matrix.weightedSupNorm Γ (errorVec Γ (G.newtonStep γ m x))
      ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) := by
    rw [← errorNorm_eq]
    exact (errorNorm_newtonStep_le_and_le_min hγ hm hΓ hx).1
  have h2 : Matrix.weightedSupNorm Γ ((1 - G.tangentMap γ m x)⁻¹ *ᵥ v)
      ≤ G.newtonLipschitz γ m Γ x * Matrix.weightedSupNorm Γ v := by
    rw [newtonLipschitz_eq]
    exact weightedSupNorm_mulVec_le hΓpos _ v
  have h3 := Matrix.weightedSupNorm_add_le Γ (errorVec Γ (G.newtonStep γ m x))
    ((1 - G.tangentMap γ m x)⁻¹ *ᵥ v)
  rw [errorNorm_eq, hsplit]
  linarith

/-! ### The two defect thresholds -/

/-- **A small enough defect still halves the error**: under `‖v‖_Γ ≤ ξ^rel_∞/(2(2ξ^rel_∞+1)‖(1 −
D_x)⁻¹‖_Γ)` the guaranteed bit of the exact step survives the inexact solve. Here `Γ` is a
nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge, `m`
unnormalised shares and `x` a supersolution. -/
theorem errorNorm_le_half_of_weightedSupNorm_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x xp v : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : G.IsSupersolution γ m x) (hsolve : G.IsInexactSolve γ m x xp v)
    (hv : Matrix.weightedSupNorm Γ v
      ≤ errorNorm Γ x / (2 * (2 * errorNorm Γ x + 1) * G.newtonLipschitz γ m Γ x)) :
    errorNorm Γ xp ≤ errorNorm Γ x / 2 := by
  have hmain := errorNorm_le_add_newtonLipschitz_mul hγ hm hΓ hx hsolve
  have hμ : 0 ≤ errorNorm Γ x := Matrix.weightedSupNorm_nonneg _ _
  have hL : 0 ≤ G.newtonLipschitz γ m Γ x := by
    rw [newtonLipschitz_eq]
    exact solvedChargeOpNorm_nonneg _ _
  have hden : (0 : ℝ) < 2 * (2 * errorNorm Γ x + 1) := by linarith
  have hprod : G.newtonLipschitz γ m Γ x * Matrix.weightedSupNorm Γ v
      ≤ errorNorm Γ x / (2 * (2 * errorNorm Γ x + 1)) := by
    rcases eq_or_lt_of_le hL with hL0 | hLpos
    · rw [← hL0, zero_mul]
      exact div_nonneg hμ hden.le
    · have hLne : G.newtonLipschitz γ m Γ x ≠ 0 := hLpos.ne'
      have hdne : (2 : ℝ) * (2 * errorNorm Γ x + 1) ≠ 0 := hden.ne'
      calc G.newtonLipschitz γ m Γ x * Matrix.weightedSupNorm Γ v
          ≤ G.newtonLipschitz γ m Γ x
              * (errorNorm Γ x
                / (2 * (2 * errorNorm Γ x + 1) * G.newtonLipschitz γ m Γ x)) :=
            mul_le_mul_of_nonneg_left hv hL
        _ = errorNorm Γ x / (2 * (2 * errorNorm Γ x + 1)) := by
            field_simp
  have harith : errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1)
      + errorNorm Γ x / (2 * (2 * errorNorm Γ x + 1)) = errorNorm Γ x / 2 := by
    have h1 : (2 : ℝ) * errorNorm Γ x + 1 ≠ 0 := by linarith
    field_simp
  linarith

/-- **A larger defect loses at most a factor two**: under `‖v‖_Γ ≤ (ξ^rel_∞)²/((2ξ^rel_∞+1)‖(1 −
D_x)⁻¹‖_Γ)` the quadratic bound `(ξ^rel_∞)²/(2ξ^rel_∞ + 1)` of the exact step is lost only up to the
factor two. Here `Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a
positive charge, `m` unnormalised shares, `x` a supersolution and `xp` an inexact solve at `x` with
defect `v`. -/
theorem errorNorm_le_two_mul_of_weightedSupNorm_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x xp v : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : G.IsSupersolution γ m x) (hsolve : G.IsInexactSolve γ m x xp v)
    (hv : Matrix.weightedSupNorm Γ v
      ≤ errorNorm Γ x ^ 2 / ((2 * errorNorm Γ x + 1) * G.newtonLipschitz γ m Γ x)) :
    errorNorm Γ xp ≤ 2 * (errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1)) := by
  have hmain := errorNorm_le_add_newtonLipschitz_mul hγ hm hΓ hx hsolve
  have hμ : 0 ≤ errorNorm Γ x := Matrix.weightedSupNorm_nonneg _ _
  have hL : 0 ≤ G.newtonLipschitz γ m Γ x := by
    rw [newtonLipschitz_eq]
    exact solvedChargeOpNorm_nonneg _ _
  have hden : (0 : ℝ) < 2 * errorNorm Γ x + 1 := by linarith
  have hprod : G.newtonLipschitz γ m Γ x * Matrix.weightedSupNorm Γ v
      ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) := by
    rcases eq_or_lt_of_le hL with hL0 | hLpos
    · rw [← hL0, zero_mul]
      exact div_nonneg (sq_nonneg _) hden.le
    · have hLne : G.newtonLipschitz γ m Γ x ≠ 0 := hLpos.ne'
      have hdne : (2 : ℝ) * errorNorm Γ x + 1 ≠ 0 := hden.ne'
      calc G.newtonLipschitz γ m Γ x * Matrix.weightedSupNorm Γ v
          ≤ G.newtonLipschitz γ m Γ x
              * (errorNorm Γ x ^ 2
                / ((2 * errorNorm Γ x + 1) * G.newtonLipschitz γ m Γ x)) :=
            mul_le_mul_of_nonneg_left hv hL
        _ = errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) := by
            field_simp
  linarith

/-! ### The six statements together -/

/-- At a positive charge, a share vector and a supersolution `x`, an inexact Newton step with defect
`v` misses the exact step by `(1 − D_x)⁻¹·v`, with `D_x` the tangent map at `x`. -/
theorem sub_newtonStep_eq_of_isSupersolution {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) {xp v : V → ℝ} (hsolve : G.IsInexactSolve γ m x xp v) : xp -
    G.newtonStep γ m x = ((1 : Matrix V V ℝ) - G.tangentMap γ m x)⁻¹.mulVec v :=
  sub_newtonStep_eq_inv_one_sub_mulVec_defect hsolve
    (isUnit_det_one_sub_tangentMap (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hx))

/-- At a positive charge, a share vector, a nonnegative fixed point and a supersolution, an inexact
Newton step with a nonnegative defect lands on a supersolution. -/
theorem isSupersolution_of_isInexactSolve_of_isSupersolution {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x)
    {xp v : V → ℝ} (hsolve : G.IsInexactSolve γ m x xp v) (hv : ∀ (R : V), (0 : ℝ) ≤ v R) :
    G.IsSupersolution γ m xp := by
  classical
  exact isSupersolution_of_isInexactSolve hγ hm.1 hΓ hx.1
    (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hx) hsolve hv

end Skeleton

end PricedGrammars

end InexactInnerSolve

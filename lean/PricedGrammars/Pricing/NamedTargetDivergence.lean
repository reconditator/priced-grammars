/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
import PricedGrammars.Pricing.SizeTargetClosest
import PricedGrammars.Pricing.SizeTargetParameter

/-!
# The derivation divergence of a law's size tilt and of its conditioned law from the law

Two named laws are read against a law `Q`: its size tilt `ℙ^Q_x = Skeleton.sizeTiltRows Q x`
below the radius of convergence of `Q`'s size transform, and its law conditioned on finishing
`Q_fin = Skeleton.extinctionDualRows Q`. The derivation divergence `KL_s(· ‖ Q)`
(`VisitKL.treeDivergence`, the derivation sum of `P(τ)(ln P(τ) − ln Q(τ))`) of each from `Q` has a
closed form: `n̄_Q(x) ln x − ln Z^x_s` for the size tilt and `−ln q_s` for the conditioned law. In
both cases the derivation sum is summable, so the divergence is the true sum.

## Main results

* `Skeleton.treeDivergence_sizeTiltRows` — on a productive skeleton, at strictly positive rows
  `Q` and `0 < x` below the radius of convergence at `s`: the tilted mean size is finite, the
  divergence sum is summable, and `KL_s(ℙ^Q_x ‖ Q) = n̄_Q(x) ln x − ln Z^x_s`.
* `Skeleton.treeDivergence_extinctionDualRows` — on a skeleton, at a proper `Q` with
  `q_s > 0`: the divergence sum is summable and `KL_s(Q_fin ‖ Q) = −ln q_s`.

## Modeling decisions

* The divergence is `VisitKL.treeDivergence`, a `tsum` that is `0` off summability; each result
  therefore states summability alongside the value.
* `n̄_Q(x) = Skeleton.sizeTiltExpectedSize Q x s` and `Z^x_s = BranchingGap.sizeTransform G Q x s`
  live in `ℝ≥0∞` and are read through `ENNReal.toReal`; both are finite below the radius.
* The size tilt and the conditioned law are read as named laws measured against `Q`; nothing here
  produces a law.

## Scope

* The size-tilt identity needs a productive skeleton and strictly positive rows `Q` (properness of
  `Q` is not used) and `0 < x` strictly below the radius of convergence; the value at the radius
  is not covered.
* The conditioned identity needs a proper `Q` and `q_s > 0`; neither
  `q_s < 1` nor subcriticality of `Q_fin` is used.

## Tags

derivation divergence, size tilt, conditioned law, finishing probability
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **The divergence of the size tilt from the law.** On a productive skeleton, at strictly
positive rows `Q` and `0 < x` below the radius of convergence at `s`: the tilted mean size
`n̄_Q(x)` is finite, the derivation divergence sum is summable, and
`KL_s(ℙ^Q_x ‖ Q) = n̄_Q(x) ln x − ln Z^x_s`. -/
theorem treeDivergence_sizeTiltRows (G : Skeleton V) (hprod : G.Productive) (Q : G.ProdFun)
    (hQpos : G.IsPositiveLaw Q) (s : V) (x : ℝ) (hx : 0 < x)
    (hxQ : ENNReal.ofReal x < G.sizeWall Q s) :
    G.sizeTiltExpectedSize Q x s ≠ ⊤ ∧
    Summable (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows Q x) *
      (Real.log (τ.prob (G.sizeTiltRows Q x)) - Real.log (τ.prob Q))) ∧
    VisitKL.treeDivergence G s (G.sizeTiltRows Q x) Q =
      (G.sizeTiltExpectedSize Q x s).toReal * Real.log x -
        Real.log (BranchingGap.sizeTransform G Q x s).toReal := by
  have hQ0 : ∀ T (p : G.Production T), 0 ≤ Q T p := fun T p => (hQpos T p).le
  have hmem : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall Q s} := ⟨hx, hxQ⟩
  have hZ : BranchingGap.sizeTransform G Q x s ≠ 0 :=
    (BranchingGap.sizeTransform_pos hprod hQpos hx s).ne'
  have hsum := hasSum_prob_sizeTiltRows_mul_log_div hQ0 hmem hZ
  have hterm : (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows Q x) *
      Real.log (τ.prob (G.sizeTiltRows Q x) / τ.prob Q)) =
      fun τ => τ.prob (G.sizeTiltRows Q x) *
        (Real.log (τ.prob (G.sizeTiltRows Q x)) - Real.log (τ.prob Q)) := by
    funext τ
    have hq := (RootConditioning.prob_pos hQpos τ).ne'
    rcases eq_or_ne (τ.prob (G.sizeTiltRows Q x)) 0 with h | h
    · rw [h, zero_mul, zero_mul]
    · rw [Real.log_div h hq]
  rw [hterm] at hsum
  exact ⟨sizeTiltExpectedSize_ne_top_of_mem_belowWall hQ0 hmem, hsum.summable,
    (treeDivergence_eq_tsum_prob s _ Q).trans hsum.tsum_eq⟩

/-- **The divergence of the conditioned law from the law.** On a skeleton, at a
proper `Q` with finishing probability `q_s > 0`: the derivation divergence sum of
`Q_fin = Skeleton.extinctionDualRows Q` from `Q` is summable and `KL_s(Q_fin ‖ Q) = −ln q_s`. -/
theorem treeDivergence_extinctionDualRows (G : Skeleton V) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (s : V) (hq : 0 < G.extinctionVector Q s) :
    Summable (fun τ : G.Derivation s => τ.prob (G.extinctionDualRows Q) *
      (Real.log (τ.prob (G.extinctionDualRows Q)) - Real.log (τ.prob Q))) ∧
    VisitKL.treeDivergence G s (G.extinctionDualRows Q) Q =
      -Real.log (G.extinctionVector Q s) := by
  have hnn : ∀ τ : G.Derivation s, 0 ≤ τ.prob Q := fun τ => Derivation.prob_nonneg hQ.1 τ
  have hmass := tsum_ofReal_prob_eq_ofReal_extinctionVector hQ s
  have hfin : ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) ≠ ⊤ := by
    rw [hmass]; exact ENNReal.ofReal_ne_top
  have hsQ : Summable (fun τ : G.Derivation s => τ.prob Q) := by
    have := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (hnn _)] using this
  have htQ : ∑' τ : G.Derivation s, τ.prob Q = G.extinctionVector Q s := by
    have h := congrArg ENNReal.toReal hmass
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal hq.le] at h
    simpa [ENNReal.toReal_ofReal (hnn _)] using h
  have hterm : (fun τ : G.Derivation s => τ.prob (G.extinctionDualRows Q) *
      (Real.log (τ.prob (G.extinctionDualRows Q)) - Real.log (τ.prob Q))) =
      fun τ => (-Real.log (G.extinctionVector Q s) / G.extinctionVector Q s) * τ.prob Q := by
    funext τ
    rw [prob_extinctionDualRows hQ τ]
    rcases eq_or_ne (τ.prob Q) 0 with h | h
    · rw [h]; simp
    · rw [Real.log_div h hq.ne']
      ring
  have hsum : HasSum (fun τ : G.Derivation s => τ.prob (G.extinctionDualRows Q) *
      (Real.log (τ.prob (G.extinctionDualRows Q)) - Real.log (τ.prob Q)))
      (-Real.log (G.extinctionVector Q s)) := by
    rw [hterm]
    have h := (hsQ.hasSum.mul_left (-Real.log (G.extinctionVector Q s) /
      G.extinctionVector Q s))
    rw [htQ, div_mul_cancel₀ _ hq.ne'] at h
    exact h
  exact ⟨hsum.summable, (treeDivergence_eq_tsum_prob s _ Q).trans hsum.tsum_eq⟩

end Skeleton

end PricedGrammars

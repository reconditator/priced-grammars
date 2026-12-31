/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.DerivationLaw.Collision.InferenceLawWitness
public import PricedGrammars.Estimation.ChargeInference
import PricedGrammars.Estimation.ChargeInferenceCone

/-!
# Charge inference on the one-rule self-loop

On the one-rule skeleton `R → ⟨R⟩ | a` (the stay `true` refers to the rule once, the exit `false`
refers to nothing; `RigidSelfLoopWitness.skeleton`), read the law `Q = (q, 1 − q)` with
`0 < q < 1`. It is proper, strictly positive and subcritical. The selection of the stay has the
one-entry matrix `(2q)`, the candidate charges are `γ_E(stay) = E·(1/(2q) − 1)` and
`γ_E(exit) = E/(2(1 − q))`, so the inference region is nonempty exactly when `q < 1/2`, and is
then the whole ray `E > 0`. At `q ≥ 1/2` the law is proper and subcritical yet no positive charge
prices it at equal shares.

## Main results

The law `StayExitInference.law` and its readability (`StayExitInference.law_isProperLaw`,
`StayExitInference.law_isPositiveLaw`, `StayExitInference.law_isSubcriticalLaw`) are in
`PricedGrammars.DerivationLaw.Collision.InferenceLawWitness`.

* `StayExitInference.selectionMatrix_stay`, `StayExitInference.candidateCharge_stay`,
  `StayExitInference.candidateCharge_exit` — the selection matrix and the candidate charges.
* `StayExitInference.inferenceRegion_nonempty_iff`, `StayExitInference.inferenceRegion_eq` — the
  region is nonempty iff `q < 1/2`, and is then `{E > 0}`.
* `StayExitInference.stayExit_inference_witness` — the bundle, with the refusal at `q ≥ 1/2`.

## Modeling decisions

* **The skeleton is the one-rule self-loop `RigidSelfLoopWitness.skeleton`.** No new skeleton is
  built; the law is a two-row assignment on it, read by the chart, never edited.

## Scope

One witness grammar: the emptiness criterion is sharp on the smallest recursive skeleton. It
proves nothing beyond this skeleton and this family of laws.

## Tags

charge inference, witness, one-rule self-loop, equal shares, selection
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace StayExitInference

open Skeleton RigidSelfLoopWitness

/-- **The selection of the stay has the one-entry matrix `(2q)`.** Here the law is `(q, 1 − q)` on
`R → ⟨R⟩ | a`. -/
theorem selectionMatrix_stay (q : ℝ)
    (σ : (R : Unit) → skeleton.Production R) (hσ : ∀ R, σ R = true) :
    skeleton.selectionMatrix (law q) σ () () = 2 * q := by
  rw [selectionMatrix_apply skeleton (law q) σ, hσ,
    skeleton_n, show law q () true = q from rfl,
    show ((skeleton.mult () true () : ℕ) : ℝ) = 1 by norm_num]
  norm_num

/-- **The candidate charge of the stay**: `γ_E(stay) = E·(1/(2q) − 1)`. Here the law is `(q, 1 − q)`
on `R → ⟨R⟩ | a`. -/
theorem candidateCharge_stay (q : ℝ) (E : Unit → ℝ) :
    skeleton.candidateCharge (law q) E () true = E () * (1 / (2 * q) - 1) := by
  rw [candidateCharge_apply, skeleton_n, show law q () true = q from rfl, Fintype.sum_unique,
    show ((skeleton.mult () true default : ℕ) : ℝ) = 1 by norm_num]
  push_cast
  ring

/-- **The candidate charge of the exit**: `γ_E(exit) = E/(2(1 − q))`. Here the law is `(q, 1 − q)`
on `R → ⟨R⟩ | a`. -/
theorem candidateCharge_exit (q : ℝ) (E : Unit → ℝ) :
    skeleton.candidateCharge (law q) E () false = E () / (2 * (1 - q)) := by
  rw [candidateCharge_apply, skeleton_n, show law q () false = 1 - q from rfl,
    Fintype.sum_unique,
    show ((skeleton.mult () false default : ℕ) : ℝ) = 0 by norm_num]
  push_cast
  ring

/-- **At `q < 1/2` the inference region is the ray `E > 0`.** Here `0 < q` and the law is
`(q, 1 − q)` on `R → ⟨R⟩ | a`. -/
theorem inferenceRegion_eq {q : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2) :
    skeleton.inferenceRegion (law q) = {E | 0 < E ()} := by
  ext E
  refine ⟨fun h => h.1 (), fun h => ⟨fun R => h, fun R p => ?_⟩⟩
  cases p
  · rw [candidateCharge_exit]
    exact div_pos h (by linarith)
  · rw [candidateCharge_stay]
    refine mul_pos h (sub_pos.2 ?_)
    rw [lt_div_iff₀ (by linarith)]
    linarith

/-- **The inference region is nonempty iff `q < 1/2`** (for `0 < q`). Here the law is `(q, 1 − q)`
on `R → ⟨R⟩ | a`. -/
theorem inferenceRegion_nonempty_iff {q : ℝ} (hq0 : 0 < q) :
    (skeleton.inferenceRegion (law q)).Nonempty ↔ q < 1 / 2 := by
  constructor
  · rintro ⟨E, hE⟩
    have h := hE.2 () true
    rw [candidateCharge_stay] at h
    have h1 : 0 < 1 / (2 * q) - 1 := pos_of_mul_pos_right h (hE.1 ()).le
    rw [sub_pos, lt_div_iff₀ (by linarith)] at h1
    linarith
  · intro hq
    refine ⟨fun _ => 1, ?_⟩
    rw [inferenceRegion_eq hq0 hq]
    exact (one_pos : (0 : ℝ) < 1)

/-- **Charge inference on the one-rule self-loop, bundled.** For `0 < q < 1`, the law `(q, 1 − q)`
on `R → ⟨R⟩ | a` is proper, strictly positive and subcritical; the selection of the stay has matrix
`(2q)`; the inference region is nonempty iff `q < 1/2`, and is then the ray `E > 0`, with
`γ_E(stay) = E·(1/(2q) − 1)` and `γ_E(exit) = E/(2(1 − q))`; at `q ≥ 1/2` no positive charge prices
the law at equal shares. -/
theorem stayExit_inference_witness (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    skeleton.IsProperLaw (law q) ∧
    skeleton.IsPositiveLaw (law q) ∧
    skeleton.IsSubcriticalLaw (law q) ∧
    (∀ σ : (R : Unit) → skeleton.Production R,
      (∀ R, σ R = true) → skeleton.selectionMatrix (law q) σ () () = 2 * q) ∧
    ((skeleton.inferenceRegion (law q)).Nonempty ↔ q < 1 / 2) ∧
    (q < 1 / 2 →
      skeleton.inferenceRegion (law q) = {E | 0 < E ()} ∧
      ∀ E : Unit → ℝ,
        skeleton.candidateCharge (law q) E () true = E () * (1 / (2 * q) - 1) ∧
        skeleton.candidateCharge (law q) E () false = E () / (2 * (1 - q))) ∧
    (1 / 2 ≤ q → ∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      skeleton.chart γ skeleton.equalShares ≠ law q) := by
  refine ⟨law_isProperLaw hq0 hq1, law_isPositiveLaw hq0 hq1, law_isSubcriticalLaw hq0 hq1,
    fun σ hσ => selectionMatrix_stay q σ hσ, inferenceRegion_nonempty_iff hq0,
    fun hq => ⟨inferenceRegion_eq hq0 hq, fun E => ⟨candidateCharge_stay q E,
      candidateCharge_exit q E⟩⟩, fun hq γ hγ hchart => ?_⟩
  obtain ⟨E, hE, -⟩ := (chart_equalShares_eq_iff (law_isProperLaw hq0 hq1)
    (law_isPositiveLaw hq0 hq1) (law_isSubcriticalLaw hq0 hq1) hγ).1 hchart
  exact absurd ((inferenceRegion_nonempty_iff hq0).1 ⟨E, hE⟩) (not_lt.2 hq)

end StayExitInference

end PricedGrammars

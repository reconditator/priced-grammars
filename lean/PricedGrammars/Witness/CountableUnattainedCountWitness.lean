/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RefusalSoundness
public import PricedGrammars.Witness.CountableRootlessFlowWitness
import PricedGrammars.Countable.TerminalUseCount

/-!
# Anchored counts beyond every law, at one condition on one production

On the skeleton of `RootlessFlowWitness` every derivation from the start uses the production that
ends the descent at most once. A flow with an incoming part from infinity uses it twice in the mean.
It conserves flow, is anchored and meets the condition that this production is used at most twice, a
condition that reads one production only. So the largest value over the anchored counts is above the
expected number of uses under every law on the derivations, already with finitely supported
conditions.

## Main results

* `CountableSkeleton.RootlessFlowWitness.anchored_optimum_not_attained` — the counts meet the
  condition with the value two, and every law on the derivations has at most one use in the mean.

## Modeling decisions

* The condition is `stopUses`, the indicator of one production, with the bound `2`; conditions are
  met in the sense of `CountableSkeleton.MeetsCountConditions`. The laws are all probability
  distributions on the derivations from the start.

## Scope

* One skeleton, one condition and one objective.

## Tags

witness, count conditions, flow conservation, anchored counts, use count
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RootlessFlowWitness

/-- **The production that ends the descent** in the rootless skeleton, the only production of `R_0`.
-/
def stopZero : rootlessSkeleton.Production (some 0) := (0 : Fin 1)

open Classical in
/-- **The condition and the objective**: the number of uses of the production that ends the descent
in the rootless skeleton.
-/
def stopUses : Fin 1 → ∀ R, rootlessSkeleton.Production R → ℝ := fun _ R p =>
  if (⟨R, p⟩ : Σ R, rootlessSkeleton.Production R) = ⟨some 0, stopZero⟩ then 1 else 0

/-- Every production has at most one reference in the rootless skeleton. -/
theorem refsBoundedBy_one : rootlessSkeleton.RefsBoundedBy 1 := by
  intro R p
  match R with
  | none => exact (Finsupp.degree_single _ _).le
  | some 0 =>
    change (0 : Option ℕ →₀ ℕ).degree ≤ 1
    simp
  | some (n + 1) =>
    change ((![0, Finsupp.single (some n) 1] : Fin 2 → Option ℕ →₀ ℕ) p).degree ≤ 1
    have : ∀ q : Fin 2, ((![0, Finsupp.single (some n) 1] : Fin 2 → Option ℕ →₀ ℕ) q).degree ≤ 1 :=
      fun q => by fin_cases q <;> simp [Finsupp.degree_single]
    exact this p

/-- **The flow at the constant `4/3` uses the production that ends the descent twice**, in the
rootless skeleton. -/
theorem flow_stopZero : flow (4 / 3) (some 0) stopZero = 2 := by
  have h : flow (4 / 3) (some 0) stopZero = (2 / 3 * 2⁻¹ ^ 0 + 4 / 3 * 2 ^ 0) * 1 := by
    change (rootlessSkeleton.treeLawVisitation rootlessLaw.rows none (some 0) + _) * _ = _
    rw [treeLawVisitation_rootlessLaw]; rfl
  rw [h, pow_zero, pow_zero, mul_one, mul_one, mul_one, ENNReal.div_add_div_same]
  rw [show (2 : ℝ≥0∞) + 4 = 2 * 3 by norm_num,
    ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- **Anchored counts beyond every law** on the rootless skeleton: the flow at the constant `4/3`
conserves flow, is anchored, meets one finitely supported condition and uses the production that
ends the descent twice, while every law on the derivations from the start uses it at most once in
the mean. -/
theorem anchored_optimum_not_attained :
    (∀ i, {x : Σ R, rootlessSkeleton.Production R | stopUses i x.1 x.2 ≠ 0}.Finite) ∧
      rootlessSkeleton.ConservesFlow (flow (4 / 3)) (Pi.single none 1) ∧
      rootlessSkeleton.IsAnchored (flow (4 / 3)) (Pi.single none 1) ∧
      rootlessSkeleton.MeetsCountConditions stopUses (fun _ => 2) (flow (4 / 3)) ∧
      ∑' x : Σ R, rootlessSkeleton.Production R,
        stopUses 0 x.1 x.2 * (flow (4 / 3) x.1 x.2).toReal = 2 ∧
      ∀ μ : PMF (rootlessSkeleton.Derivation none), ∑' τ, μ τ * τ.useCount stopZero ≤ 1 := by
  classical
  have hc : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hzero : ∀ x : Σ R, rootlessSkeleton.Production R, x ≠ ⟨some 0, stopZero⟩ →
      stopUses 0 x.1 x.2 * (flow (4 / 3) x.1 x.2).toReal = 0 := fun x hx => by
    rw [stopUses, if_neg hx, zero_mul]
  have hval : ∑' x : Σ R, rootlessSkeleton.Production R,
      stopUses 0 x.1 x.2 * (flow (4 / 3) x.1 x.2).toReal = 2 := by
    rw [tsum_eq_single ⟨some 0, stopZero⟩ hzero, flow_stopZero, stopUses, if_pos rfl]
    norm_num
  refine ⟨fun i => (Set.finite_singleton (⟨some 0, stopZero⟩ :
      Σ R, rootlessSkeleton.Production R)).subset fun x hx => ?_,
    conservesFlow_flow hc, isAnchored_flow _, ⟨fun R p => ?_, fun i => ⟨?_, ?_⟩⟩, hval, fun μ => ?_⟩
  · by_contra hne
    exact hx (if_neg hne)
  · refine ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨treeLawVisitation_ne_top R, ?_⟩)
      (ENNReal.ne_top_of_tsum_ne_top (rootlessLaw.tsum_rows R ▸ ENNReal.one_ne_top) p)
    match R with
    | none => exact ENNReal.zero_ne_top
    | some n => exact ENNReal.mul_ne_top hc (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  · rw [Subsingleton.elim i 0]
    exact (hasSum_single _ hzero).summable
  · rw [Subsingleton.elim i 0, hval]
  · calc ∑' τ, μ τ * τ.useCount stopZero ≤ ∑' τ, μ τ * 1 := ENNReal.tsum_le_tsum fun τ => by
          gcongr
          exact useCount_le_one_of_isTerminal refsBoundedBy_one
            (show rootlessSkeleton.mult (some 0) stopZero = 0 from rfl) τ
      _ = 1 := by simp only [mul_one]; exact μ.tsum_coe

end RootlessFlowWitness

end CountableSkeleton

end PricedGrammars

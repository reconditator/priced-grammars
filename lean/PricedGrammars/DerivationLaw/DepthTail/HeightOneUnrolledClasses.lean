/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.HeightOneSystem
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationDirectionAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationReadings

/-!
# The critical classes of the unrolled height-one system

Unrolled by depth modulo a multiple `H` of its period, a critical class becomes as many critical
classes as its period. This module reads the count among the rules of critical height at most one,
for a critical class of height one of the mean matrix of a law.

## Main results

* `PricedGrammars.DepthTail.ncard_isCriticalClass_unrolled_heightOne` — the count, for a
  polynomial system.
* `PricedGrammars.Skeleton.ncard_isCriticalClass_unrolled_finishing` — the count at every proper
  law, for a critical class that finishes surely and has critical height one, with the period read
  on the law itself.

## Modeling decisions

* The rules of critical height at most one keep their productions and the others stop
  (`heightOneSystem`); the rules of the unrolled system are pairs of a rule and a residue.

## Scope

* Finite skeletons, one class at a time. The classes above height one are not read.

## Tags

critical class, period, depth, height
-/

@[expose] public section

open PricedGrammars.DepthTail MonotonePolySystem

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

open scoped Classical in
/-- **A critical class of height one and period `h` becomes `h` critical classes** of the height-one
system unrolled by depth modulo a multiple `H` of `h`. -/
theorem ncard_isCriticalClass_unrolled_heightOne {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hC1 : ∀ c ∈ C, ruleHeight F.meanMatrix c = 1) {c₀ : C} {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h) {H : ℕ}
    [NeZero H] (hdvd : h ∣ H) :
    {Ct | IsCriticalClass (depthUnrolledMod (heightOneSystem F) H).meanMatrix Ct ∧
      ∀ p ∈ Ct, p.1 ∈ C}.ncard = h := by
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  have hsub : C ⊆ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun c hc => (hC1 c hc).le
  refine ncard_isCriticalClass_depthUnrolledMod (c₀ := c₀)
    ((isCriticalClass_stopOutside_iff F hL).2 ⟨hC, hsub⟩) ?_ hdvd
  have hM : (heightOneSystem F).meanMatrix.submatrix (Subtype.val : C → V) (Subtype.val : C → V) =
      F.meanMatrix.submatrix (Subtype.val : C → V) (Subtype.val : C → V) := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, meanMatrix_stopOutside_apply,
      if_pos (hsub a.2)]
  rw [hM]
  exact hper

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

open scoped Classical in
/-- **The count at every proper law.** A critical class of `Q` that finishes surely, of critical
height one and of period `h`, becomes `h` critical classes of the height-one system of the law of
the finite derivations, unrolled by depth modulo a multiple `H` of `h`. -/
theorem ncard_isCriticalClass_unrolled_finishing (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) (hC1 : ∀ c ∈ C, G.criticalHeight Q c = 1) {c₀ : C} {h : ℕ}
    (hper : ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h) {H : ℕ}
    [NeZero H] (hdvd : h ∣ H) :
    {Ct | IsCriticalClass
        (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H).meanMatrix Ct ∧
      ∀ p ∈ Ct, p.1 ∈ C}.ncard = h := by
  have hM : (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) :=
    meanMatrix_finishingLaw Q
  refine ncard_isCriticalClass_unrolled_heightOne (c₀ := c₀) ?_ (fun c hc => ?_) ?_ hdvd
  · rw [hM]
    exact (isCriticalClass_extinctionDualRows_iff hQ).2 hC
  · rw [hM, ruleHeight_extinctionDualRows hQ]
    exact hC1 c hc
  · rw [hM, submatrix_meanMatrix_extinctionDualRows hQ hC.2]
    exact hper

end PricedGrammars.Skeleton

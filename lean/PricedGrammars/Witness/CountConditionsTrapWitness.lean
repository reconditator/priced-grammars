/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.MaskGatePricing

/-!
# Count conditions that force a production to zero: two witnesses

Conditions on expected production uses may force a production to zero. The flow equations alone
then do not decide the target: a vector can conserve flow and meet the conditions while putting
uses on a cyclic component that no derivation enters, because the only way into it is the production
the conditions forbid. Two hand-built witness grammars show what goes wrong. They guard the
strict-positivity hypothesis of `Skeleton.strictConvexOn_countDivergence` and the share-vector
hypothesis of `Skeleton.discreteRelEntropy_shareLaw_eq_countDivergence`: the count function is
the relative entropy of a law only at the uses of a share vector, and where the conditions allow no
share vector (`Skeleton.IsRefusalCertificate`) a flow meeting them can have a smaller count
function than the expected uses of every law meeting them.

* On `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c` with `N(S→⟨A⟩) ≤ 0`, `N(A→b⟨A⟩) ≥ 1`, a flow meets the
  conditions but no law on the derivations from `S` does (refusal).
* On `S → ⟨A⟩ | ⟨B⟩`, `A → b⟨A⟩ | c`, `B → d⟨B⟩ | e` with `N(S→⟨A⟩) ≤ 0`,
  `N(A→b⟨A⟩) + N(B→d⟨B⟩) ≥ 10` and base rows `(1/2, 1/2; 9/10, 1/10; 1/2, 1/2)`, the laws meeting
  the conditions are closest to the base law exactly at the expected uses `N⋆` (all ten stay uses on
  `B`), while the flow `N°` (all ten on `A`) has a strictly smaller count function (wrong answer).
* No share vector meets either set of conditions: `ζ = (1, 0)`, `π = 0` certifies refusal.

## Main definitions

* `CountConditionsTrap.refusalSkeleton`, `refusalConds`, `refusalBounds`, `refusalVec` — the
  refusal witness and its data.
* `CountConditionsTrap.trapSkeleton`, `trapConds`, `trapBounds`, `trapBase`, `trapNstar`,
  `trapNcirc` — the wrong-answer witness and its data; `trapFlow k` the flows with `k` uses of the
  stay `B→d⟨B⟩`; `trapMaskShares` a closed share vector on the mask keeping `S→⟨B⟩`.

## Main results

The refusal witness:

* `CountConditionsTrap.refusalSkeleton_isAdmissibleGrammar` — admissible at every positive charge.
* `CountConditionsTrap.refusalVec_conservesFlow`, `CountConditionsTrap.refusalVec_meets` —
  `refusalVec` conserves flow from `S` and meets the conditions.
* `CountConditionsTrap.refusal_not_uses_of_isProbabilityMeasure` — no probability law on the
  derivations from `S` meets them.
* `CountConditionsTrap.refusal_not_usesMeetCountConditions` — nor does the law of any closed share
  vector at any charge on either arm.
* `CountConditionsTrap.countDivergence_circulation` — with one use of `S→a` and `k ≥ 0` uses of
  `A→b⟨A⟩` the count function at strictly positive rows is affine in `k`.
* `CountConditionsTrap.not_strictConvexOn_countDivergence_of_conservesFlow` — so at every strictly
  positive rows the count function is not strictly convex on all the flows from `S`: the anchoring
  asked in `Skeleton.strictConvexOn_countDivergence_of_isAnchored` cannot be dropped.

The wrong-answer witness:

* `CountConditionsTrap.trapSkeleton_isAdmissibleGrammar` — admissible at every positive charge;
  `CountConditionsTrap.exists_drawnChart_eq_trapBase` — the base rows are the drawn rows of a
  positive charge and a share vector.
* `CountConditionsTrap.trapNstar_countDivergence`, `CountConditionsTrap.trapNcirc_countDivergence`,
  `CountConditionsTrap.trapNcirc_lt_trapNstar`, `CountConditionsTrap.trap_pow_lt_pow` — the values
  `𝒟(N⋆) = ln 2 + 10 ln(20/11) + ln(2/11)`, `𝒟(N°) = 2 ln 2 + 10 ln(10/9) < 𝒟(N⋆)`, the last in
  integer form `11^11 < 18^10`; `CountConditionsTrap.trapNcirc_conservesFlow`,
  `CountConditionsTrap.trapNcirc_meets` — `N°` conserves flow from `S` and meets the conditions.
* `CountConditionsTrap.trap_expectedCountsUnder_eq` — the expected uses of every law meeting the
  conditions are `trapFlow k` with `k ≥ 10`.
* `CountConditionsTrap.strictMonoOn_trapFlow_countDivergence` — the count function along these
  flows strictly increases on `k ≥ 1`.
* `CountConditionsTrap.trap_repricedMeasure_isProbabilityMeasure`,
  `CountConditionsTrap.trap_repricedMeasure_usesMeetCountConditions`,
  `CountConditionsTrap.trap_repricedMeasure_expectedCountsUnder`,
  `CountConditionsTrap.trap_repricedMeasure_discreteRelEntropy_eq` — at the unit charge, the law of
  a closed share vector keeping `S→⟨B⟩` with `m(S→⟨B⟩) = 2`, `m(B→d⟨B⟩) = 240/121`,
  `m(B→e) = 2/121` (any positive pair at `A`) is a probability law meeting the conditions, with
  expected uses `N⋆`, and its relative entropy to the law of proper, strictly positive, subcritical
  rows `P` is `𝒦_P(N⋆)`.
* `CountConditionsTrap.trap_minimizers_of_drawnChart_eq` — for every base pricing carrying the base
  rows (any positive charge, any share vector, either arm), the least relative entropy over the laws
  meeting the conditions is attained, every minimiser has expected uses `N⋆`, and the mask law
  above is a minimiser.

The strictly positive version:

* `CountConditionsTrap.refusal_isRefusalCertificate`,
  `CountConditionsTrap.trap_isRefusalCertificate` — `ζ = (1, 0)`, `π = 0` certifies refusal on both
  witnesses.
* `CountConditionsTrap.refusal_not_meetsCountConditions_drawnUses`,
  `CountConditionsTrap.trap_not_meetsCountConditions_drawnUses` — no share vector at any positive
  charge on either arm meets either set of conditions.

## Modeling decisions

* The witnesses are concrete skeletons with `Production := Bool` and cost `0`. Production `true` is
  `S→⟨A⟩`, `A→b⟨A⟩` in the first and `S→⟨B⟩`, `A→b⟨A⟩`, `B→d⟨B⟩` in the second; `false` is the
  other production of the rule.
  Conditions read `Σ_p a_i(p)·N(p) ≤ a_{i,0}`, so a lower bound `N ≥ c` is written `−N ≤ −c`.
* A law on derivations is any probability measure on `Der(S)`; meeting the conditions is
  `Skeleton.UsesMeetCountConditions` (finite expected uses, conditions on the real vector).
* The law of a closed share vector is the derivation law of its re-priced output, `repricedMeasure`
  on the full skeleton or `cutRepricedMeasure` on the cut skeleton;
  `refusal_not_usesMeetCountConditions` states the arm choice as `cond cut`. Either may be the
  zero measure off its proper subcritical range; the zero measure meets no lower bound.
* The base law is `shareLaw` at a positive charge and a share vector whose drawn rows are
  `trapBase`; the relative entropy is `InformationTheory.discreteRelEntropy` and `𝒟` is
  `Skeleton.countDivergence` of the base rows. The comparison runs through the bound
  `ofReal 𝒦(t^ν_s) ≤ KL(ν ‖ P⁰)` and its equality at the law of the mask shares.

## Scope

Everything here is about the two hand-built witnesses: they are counterexamples showing that the
flow equations do not decide a target that forces a production to zero, not general theorems. The
mask law is computed only at the unit charge, and only for closed share vectors with the stated
values at `S` and `B`. No general description of the minimiser of the relative entropy under count
conditions that force zeros is given.

## Tags

count conditions, expected uses, flow conservation, relative entropy, refusal certificate, witness
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace CountConditionsTrap

open Skeleton

/-! ### The refusal witness -/

/-- The skeleton `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c` on `Fin 2` (`S = 0`, `A = 1`): production `true`
references `A` once, production `false` is terminal. Every production has cost `0`. -/
abbrev refusalSkeleton : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := if p = true ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The conditions on `refusalSkeleton`: condition `0` reads `N(S→⟨A⟩)`, condition `1` reads
`−N(A→b⟨A⟩)`. -/
def refusalConds : Fin 2 → refusalSkeleton.ProdFun :=
  fun i R p => if i = 0 then (if R = 0 ∧ (show Bool from p) = true then 1 else 0)
    else (if R = 1 ∧ (show Bool from p) = true then -1 else 0)

/-- The bounds `N(S→⟨A⟩) ≤ 0` and `−N(A→b⟨A⟩) ≤ −1`. -/
def refusalBounds : Fin 2 → ℝ := ![0, -1]

/-- The vector `N(S→a) = 1`, `N(A→b⟨A⟩) = 1`, `N(S→⟨A⟩) = N(A→c) = 0`. -/
def refusalVec : refusalSkeleton.ProdFun :=
  fun R p => if R = 0 then (if (show Bool from p) = true then 0 else 1)
    else (if (show Bool from p) = true then 1 else 0)



/-- `refusalSkeleton` is admissible from `S` at every strictly positive charge. -/
theorem refusalSkeleton_isAdmissibleGrammar {γ : refusalSkeleton.ProdFun}
    (hγ : refusalSkeleton.IsPositiveCharge γ) : refusalSkeleton.IsAdmissibleGrammar 0 γ where
  preconditioned R := by
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step (G := refusalSkeleton) (used := fun _ _ => True)
        (T := 0) CountFlow.UsedReaches.refl true trivial (by decide)
  productive R := IsProductive.step (R := R) false fun S h => absurd (by simp) h
  activeCharge := hγ.isActiveCharge 0

/-- The vector `refusalVec` is nonnegative and conserves flow on `refusalSkeleton` with root mass
one at `S`. -/
theorem refusalVec_conservesFlow : refusalSkeleton.ConservesFlow refusalVec (Pi.single 0 1) where
  count_nonneg R p := by
    simp only [refusalVec]; split_ifs <;> norm_num
  root_nonneg R := by
    fin_cases R <;> simp
  balance R := by
    fin_cases R <;> simp [refusalVec, Fin.sum_univ_two]

/-- The vector `refusalVec` meets the conditions `refusalConds ≤ refusalBounds` on
`refusalSkeleton`. -/
theorem refusalVec_meets :
    refusalSkeleton.MeetsCountConditions refusalConds refusalBounds refusalVec := by
  intro i
  fin_cases i <;> simp [refusalConds, refusalBounds, refusalVec, Fin.sum_univ_two]

/-- Along productions with positive `U`, nothing but `S` is reached from `S` when
`U(S→⟨A⟩) ≤ 0`. -/
theorem refusal_usedReaches_eq_zero {U : refusalSkeleton.ProdFun} (h0 : U 0 true ≤ 0) {S : Fin 2}
    (h : CountFlow.UsedReaches refusalSkeleton (fun T q => 0 < U T q) 0 S) : S = 0 := by
  induction h with
  | refl => rfl
  | step _ q hq hm ih =>
    subst ih
    cases q
    · exact absurd (by simp) hm
    · exact absurd hq (not_lt.2 h0)

/-- **No law meets the conditions.** No probability law on the derivations from `S` has
expected uses meeting `refusalConds ≤ refusalBounds`: its expected uses are anchored at `S`, and
with `S→⟨A⟩` unused the rule `A` is never visited. -/
theorem refusal_not_uses_of_isProbabilityMeasure (μ : Measure (refusalSkeleton.Derivation 0))
    [IsProbabilityMeasure μ] :
    ¬ refusalSkeleton.UsesMeetCountConditions refusalConds refusalBounds μ := by
  intro h
  have hanc := isAnchored_expectedCountsUnder μ
    (hasFiniteMeanSize_of_usesMeetCountConditions h)
  have hm := ((usesMeetCountConditions_iff _ _ _ μ).1 h).2
  have hnn : 0 ≤ refusalSkeleton.expectedCountsUnder μ 1 false := ENNReal.toReal_nonneg
  generalize refusalSkeleton.expectedCountsUnder μ = U at hm hanc hnn
  have h0 : U 0 true ≤ 0 := by simpa [refusalConds, refusalBounds] using hm 0
  have h1 : 1 ≤ U 1 true := by simpa [refusalConds, refusalBounds] using hm 1
  have hpos : 0 < refusalSkeleton.ruleMass U 1 := by
    rw [ruleMass_apply, Fintype.sum_bool]
    linarith
  obtain ⟨T, hT, hr⟩ := hanc 1 hpos
  have hT0 : T = 0 := by
    by_contra hne
    simp [hne] at hT
  subst hT0
  exact absurd (refusal_usedReaches_eq_zero h0 hr) (by decide)

/-- **The count function is affine along the cycle no derivation enters.** On `S → ⟨A⟩ | a`, `A →
b⟨A⟩ | c`, at positive base rows `P`, the vector with `N(S→a) = 1`, `N(A→b⟨A⟩) = k` and zero at the
other two productions, `k ≥ 0`, conserves flow with root mass one at `S`, and the count function
there is `−ln P(a | S) − k·ln P(b⟨A⟩ | A)`, affine in `k`.
Kept, though the proof does not read it: that `P` is strictly positive. At a zero entry the formula
would rest on the value `0` that Lean gives to `ln 0`. -/
theorem countDivergence_circulation {P : refusalSkeleton.ProdFun}
    (hP : refusalSkeleton.IsPositiveLaw P) {k : ℝ} (hk : 0 ≤ k) :
    refusalSkeleton.ConservesFlow
      (fun R p => if R = 0 then (if (show Bool from p) = true then 0 else 1)
        else (if (show Bool from p) = true then k else 0)) (Pi.single 0 1) ∧
    refusalSkeleton.countDivergence P
      (fun R p => if R = 0 then (if (show Bool from p) = true then 0 else 1)
        else (if (show Bool from p) = true then k else 0)) =
      -Real.log (P 0 false) - k * Real.log (P 1 true) := by
  refine ⟨⟨fun R p => ?_, fun R => ?_, fun R => ?_⟩, ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact hk
  · fin_cases R <;> simp
  · fin_cases R <;> simp [countInflow_apply, Fin.sum_univ_two]
  · have h1 := hP 1 true
    rw [countDivergence_eq]
    simp only [Fin.sum_univ_two, ruleMass_apply, Fintype.sum_bool]
    rcases hk.eq_or_lt with rfl | h
    · simp
    · simp [div_mul_cancel_left₀ h.ne', sub_eq_add_neg]

/-- The zero measure does not meet the conditions (`−N(A→b⟨A⟩) ≤ −1` fails at `N = 0`). -/
theorem refusal_not_uses_zero :
    ¬ refusalSkeleton.UsesMeetCountConditions refusalConds refusalBounds
      (0 : Measure (refusalSkeleton.Derivation 0)) := by
  intro h
  have h1 := ((usesMeetCountConditions_iff _ _ _ _).1 h).2 1
  simp [refusalConds, refusalBounds, expectedCountsUnder_apply] at h1
  linarith

/-- The derivation law from `S` of any rows on `refusalSkeleton`, proper or not (a probability
measure or the zero measure), does not meet the conditions `refusalConds ≤ refusalBounds`. -/
theorem refusal_not_uses_rowsMeasure (Q : refusalSkeleton.ProdFun) :
    ¬ refusalSkeleton.UsesMeetCountConditions refusalConds refusalBounds
      (refusalSkeleton.rowsMeasure Q 0) := by
  by_cases hQ : refusalSkeleton.IsProperLaw Q
  · rw [rowsMeasure_of_isProperLaw _ Q 0 hQ]
    by_cases hs : DerivationLaw.IsSubcritical (refusalSkeleton.rowsLaw Q hQ)
    · rw [derivationMeasure_of_isSubcritical _ Q hQ 0 hs]
      exact refusal_not_uses_of_isProbabilityMeasure _
    · rw [derivationMeasure_of_not_isSubcritical _ Q hQ 0 hs]
      exact refusal_not_uses_zero
  · rw [rowsMeasure_of_not_isProperLaw _ Q 0 hQ]
    exact refusal_not_uses_zero

/-- **No closed share vector's law meets the conditions.** On the refusal witness the law of
a closed share vector, at any charge and on either arm (the full-skeleton law `repricedMeasure` or
the cut law `cutRepricedMeasure`, selected by `cut`), does not meet `refusalConds ≤ refusalBounds`:
a proper law never visits `A`, and the zero measure fails the lower bound. -/
theorem refusal_not_usesMeetCountConditions (cut : Bool) (γ m : refusalSkeleton.ProdFun) :
    ¬ refusalSkeleton.UsesMeetCountConditions refusalConds refusalBounds
      (cond cut (refusalSkeleton.cutRepricedMeasure γ m 0)
        (refusalSkeleton.repricedMeasure γ m 0)) := by
  cases cut <;> exact refusal_not_uses_rowsMeasure _

/-! ### The wrong-answer witness -/

/-- The skeleton `S → ⟨A⟩ | ⟨B⟩`, `A → b⟨A⟩ | c`, `B → d⟨B⟩ | e` on `Fin 3` (`S = 0`, `A = 1`,
`B = 2`): at `S` production `false` is `⟨A⟩` and `true` is `⟨B⟩`; at `A` and `B` production `true`
references the rule itself once and `false` is terminal. Every production has cost `0`. -/
abbrev trapSkeleton : Skeleton (Fin 3) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 then (if p = true then (if S = 2 then 1 else 0)
      else (if S = 1 then 1 else 0))
    else (if p = true ∧ S = R then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The conditions on `trapSkeleton`: condition `0` reads `N(S→⟨A⟩)`, condition `1` reads
`−(N(A→b⟨A⟩) + N(B→d⟨B⟩))`. -/
def trapConds : Fin 2 → trapSkeleton.ProdFun :=
  fun i R p => if i = 0 then (if R = 0 ∧ (show Bool from p) = false then 1 else 0)
    else (if R ≠ 0 ∧ (show Bool from p) = true then -1 else 0)

/-- The bounds `N(S→⟨A⟩) ≤ 0` and `−(N(A→b⟨A⟩) + N(B→d⟨B⟩)) ≤ −10`. -/
def trapBounds : Fin 2 → ℝ := ![0, -10]

/-- The base rows `(1/2, 1/2; 9/10, 1/10; 1/2, 1/2)` (`true` first at `A`). -/
noncomputable def trapBase : trapSkeleton.ProdFun :=
  fun R p => if R = 1 then (if (show Bool from p) = true then 9 / 10 else 1 / 10) else 1 / 2

/-- The vector `N⋆`: `N⋆(S→⟨B⟩) = 1`, `N⋆(B→d⟨B⟩) = 10`, `N⋆(B→e) = 1`, zero elsewhere. -/
def trapNstar : trapSkeleton.ProdFun :=
  fun R p => if R = 0 then (if (show Bool from p) = true then 1 else 0)
    else if R = 2 then (if (show Bool from p) = true then 10 else 1) else 0

/-- The vector `N°`: `N°(S→⟨B⟩) = 1`, `N°(B→e) = 1`, `N°(A→b⟨A⟩) = 10`, zero elsewhere. -/
def trapNcirc : trapSkeleton.ProdFun :=
  fun R p => if R = 0 then (if (show Bool from p) = true then 1 else 0)
    else if R = 1 then (if (show Bool from p) = true then 10 else 0)
    else (if (show Bool from p) = true then 0 else 1)

/-- The flows of `S → ⟨B⟩`, `B → d⟨B⟩ | e` with `k` uses of the stay: `N(S→⟨B⟩) = 1`,
`N(B→d⟨B⟩) = k`, `N(B→e) = 1`, zero elsewhere. -/
def trapFlow (k : ℝ) : trapSkeleton.ProdFun :=
  fun R p => if R = 0 then (if (show Bool from p) = true then 1 else 0)
    else if R = 2 then (if (show Bool from p) = true then k else 1) else 0





/-- Every rule of `trapSkeleton` derives a finite tree. -/
theorem trapSkeleton_productive : trapSkeleton.Productive := by
  have h12 : ∀ R : Fin 3, R ≠ 0 → trapSkeleton.IsProductive R := fun R hR =>
    IsProductive.step (R := R) false fun S h => absurd (by simp [hR]) h
  intro R
  by_cases hR : R = 0
  · subst hR
    refine IsProductive.step (R := 0) false fun S h => h12 S ?_
    rintro rfl
    exact h (by simp)
  · exact h12 R hR

/-- `trapSkeleton` is admissible from `S` at every strictly positive charge. -/
theorem trapSkeleton_isAdmissibleGrammar {γ : trapSkeleton.ProdFun}
    (hγ : trapSkeleton.IsPositiveCharge γ) : trapSkeleton.IsAdmissibleGrammar 0 γ where
  preconditioned R := by
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step (G := trapSkeleton) (used := fun _ _ => True)
        (T := 0) CountFlow.UsedReaches.refl false trivial (by decide)
    · exact CountFlow.UsedReaches.step (G := trapSkeleton) (used := fun _ _ => True)
        (T := 0) CountFlow.UsedReaches.refl true trivial (by decide)
  productive := trapSkeleton_productive
  activeCharge := hγ.isActiveCharge 0

/-- The base rows `trapBase` on `trapSkeleton` are a proper law. -/
theorem trapBase_isProperLaw : trapSkeleton.IsProperLaw trapBase := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [trapBase]; split_ifs <;> norm_num
  · rw [Fintype.sum_bool]
    fin_cases R <;> norm_num [trapBase]

/-- The base rows `trapBase` on `trapSkeleton` are strictly positive. -/
theorem trapBase_isPositiveLaw : trapSkeleton.IsPositiveLaw trapBase := by
  intro R p
  simp only [trapBase]; split_ifs <;> norm_num

/-- The base rows `trapBase` on `trapSkeleton` are subcritical (the vector `(11, 10, 10)` is
strictly excessive). -/
theorem trapBase_isSubcriticalLaw : trapSkeleton.IsSubcriticalLaw trapBase := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (d := ![11, 10, 10])
    trapBase_isProperLaw.1 (fun R => by fin_cases R <;> norm_num) fun R => ?_
  simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Fin.sum_univ_three]
  fin_cases R <;> simp [trapBase] <;> norm_num

/-- The count function of the base rows `trapBase` on `trapSkeleton` along the flows `trapFlow k`,
`k ≥ 0`: `ln 2 + k·ln(2k/(k+1)) + ln(2/(k+1))`. -/
theorem trapFlow_countDivergence {k : ℝ} (hk : 0 ≤ k) :
    trapSkeleton.countDivergence trapBase (trapFlow k) =
      Real.log 2 + k * Real.log (2 * k / (k + 1)) + Real.log (2 / (k + 1)) := by
  rw [countDivergence_eq]
  simp only [Fin.sum_univ_three, ruleMass_apply]
  norm_num [trapFlow, trapBase]
  simp only [Fin.isValue, Fin.reduceEq, if_false]
  rw [show k / ((k + 1) * (1 / 2)) = 2 * k / (k + 1) by field_simp,
    show (1 : ℝ) / ((k + 1) * (1 / 2)) = 2 / (k + 1) by field_simp]
  ring

/-- `𝒟(N⋆) = ln 2 + 10 ln(20/11) + ln(2/11)`. Here `𝒟` is the count function of the base rows
`trapBase` on `trapSkeleton`, and `N⋆` is the vector `trapNstar`. -/
theorem trapNstar_countDivergence :
    trapSkeleton.countDivergence trapBase trapNstar =
      Real.log 2 + 10 * Real.log (20 / 11) + Real.log (2 / 11) := by
  rw [show trapNstar = trapFlow 10 from rfl, trapFlow_countDivergence (by norm_num)]
  norm_num

/-- The vector `N°`, `trapNcirc`, is nonnegative and conserves flow on `trapSkeleton` with root mass
one at `S`. -/
theorem trapNcirc_conservesFlow : trapSkeleton.ConservesFlow trapNcirc (Pi.single 0 1) where
  count_nonneg R p := by
    simp only [trapNcirc]; split_ifs <;> norm_num
  root_nonneg R := by
    fin_cases R <;> simp
  balance R := by
    simp only [ruleMass_apply, countInflow_apply, Fin.sum_univ_three]
    fin_cases R <;> simp [trapNcirc]

/-- The vector `N°`, `trapNcirc`, meets the conditions `trapConds ≤ trapBounds` on `trapSkeleton`.
-/
theorem trapNcirc_meets :
    trapSkeleton.MeetsCountConditions trapConds trapBounds trapNcirc := by
  intro i
  simp only [Fin.sum_univ_three]
  fin_cases i <;> simp [trapConds, trapBounds, trapNcirc]

/-- `𝒟(N°) = 2 ln 2 + 10 ln(10/9)`. Here `𝒟` is the count function of the base rows `trapBase` on
`trapSkeleton`, and `N°` is the vector `trapNcirc`. -/
theorem trapNcirc_countDivergence :
    trapSkeleton.countDivergence trapBase trapNcirc = 2 * Real.log 2 + 10 * Real.log (10 / 9) := by
  rw [countDivergence_eq]
  simp only [Fin.sum_univ_three, ruleMass_apply]
  norm_num [trapNcirc, trapBase]
  simp
  ring

/-- `𝒟(N°) < 𝒟(N⋆)` (equivalently `11^11 < 18^10`). Here `𝒟` is the count function of the base rows
`trapBase` on `trapSkeleton`, `N°` is the vector `trapNcirc` and `N⋆` the vector `trapNstar`. -/
theorem trapNcirc_lt_trapNstar :
    trapSkeleton.countDivergence trapBase trapNcirc <
      trapSkeleton.countDivergence trapBase trapNstar := by
  rw [trapNcirc_countDivergence, trapNstar_countDivergence]
  have e1 : 2 * Real.log 2 + 10 * Real.log (10 / 9) = Real.log (2 ^ 2 * (10 / 9) ^ 10) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have e2 : Real.log 2 + 10 * Real.log (20 / 11) + Real.log (2 / 11) =
      Real.log (2 * (20 / 11) ^ 10 * (2 / 11)) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  rw [e1, e2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Along the flows `trapFlow k` the count function `ln 2 + k·ln(2k/(k+1)) + ln(2/(k+1))`
strictly increases on `k ≥ 1`. -/
theorem strictMonoOn_trapFlow_countDivergence :
    StrictMonoOn (fun k : ℝ => Real.log 2 + k * Real.log (2 * k / (k + 1)) +
      Real.log (2 / (k + 1))) (Set.Ici 1) := by
  have heq : ∀ k : ℝ, 0 < k → Real.log 2 + k * Real.log (2 * k / (k + 1)) +
      Real.log (2 / (k + 1)) = (k + 2) * Real.log 2 + k * Real.log k -
        (k + 1) * Real.log (k + 1) := by
    intro k hk
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by norm_num) (by positivity),
      Real.log_mul (by norm_num) hk.ne']
    ring
  have hg : StrictMonoOn (fun k : ℝ => (k + 2) * Real.log 2 + k * Real.log k -
      (k + 1) * Real.log (k + 1)) (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun x hx => ?_
    · exact (((continuous_id.add continuous_const).mul continuous_const).add
        Real.continuous_mul_log |>.sub
          (Real.continuous_mul_log.comp (continuous_id.add continuous_const))).continuousOn
    · rw [interior_Ici, Set.mem_Ioi] at hx
      have hd : HasDerivAt (fun k : ℝ => (k + 2) * Real.log 2 + k * Real.log k -
          (k + 1) * Real.log (k + 1))
          (1 * Real.log 2 + (Real.log x + 1) - (Real.log (x + 1) + 1) * 1) x :=
        ((((hasDerivAt_id x).add_const 2).mul_const (Real.log 2)).add
          (Real.hasDerivAt_mul_log (by linarith))).sub
          ((Real.hasDerivAt_mul_log (by linarith)).comp x ((hasDerivAt_id x).add_const 1))
      rw [hd.deriv]
      have : Real.log (x + 1) < Real.log 2 + Real.log x := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_lt_log (by linarith) (by linarith)
      linarith
  intro a ha b hb hab
  have ha' : (1 : ℝ) ≤ a := ha
  have hb' : (1 : ℝ) ≤ b := hb
  simp only
  rw [heq a (by linarith), heq b (by linarith)]
  exact hg ha hb hab

/-- Along productions with positive `U`, the rule `A` is not reached from `S` when
`U(S→⟨A⟩) ≤ 0`. -/
theorem trap_usedReaches_ne_one {U : trapSkeleton.ProdFun} (h0 : U 0 false ≤ 0) {S : Fin 3}
    (h : CountFlow.UsedReaches trapSkeleton (fun T q => 0 < U T q) 0 S) : S ≠ 1 := by
  induction h with
  | refl => decide
  | @step T S _ q hq hm ih =>
    rintro rfl
    fin_cases T <;> cases q <;>
      first | exact absurd hq (not_lt.2 h0) | exact ih rfl | exact hm (by simp)

/-- **The expected uses of a law meeting the conditions.** A probability law on the derivations of
`trapSkeleton` from `S` whose expected uses meet `trapConds ≤ trapBounds` has expected uses
`trapFlow k` for some `k ≥ 10`: `A` is never visited, so the stay of `B` carries the uses. -/
theorem trap_expectedCountsUnder_eq (ν : Measure (trapSkeleton.Derivation 0))
    [IsProbabilityMeasure ν] (h : trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν) :
    ∃ k, 10 ≤ k ∧ trapSkeleton.expectedCountsUnder ν = trapFlow k := by
  have hfs := hasFiniteMeanSize_of_usesMeetCountConditions h
  have hanc := isAnchored_expectedCountsUnder ν hfs
  have hfl := conservesFlow_expectedCountsUnder ν hfs
  have hm := ((usesMeetCountConditions_iff _ _ _ ν).1 h).2
  generalize trapSkeleton.expectedCountsUnder ν = U at hm hanc hfl ⊢
  have hnn := hfl.count_nonneg
  have h0 : U 0 false ≤ 0 := by simpa [trapConds, trapBounds, Fin.sum_univ_three] using hm 0
  have h1 : 10 ≤ U 2 true + U 1 true := by
    simpa [trapConds, trapBounds, Fin.sum_univ_three] using hm 1
  have hA : trapSkeleton.ruleMass U 1 ≤ 0 := by
    by_contra hne
    obtain ⟨T, hT, hr⟩ := hanc 1 (not_le.1 hne)
    have hT0 : T = 0 := by
      by_contra hne'
      simp [hne'] at hT
    subst hT0
    exact trap_usedReaches_ne_one h0 hr rfl
  rw [ruleMass_apply, Fintype.sum_bool] at hA
  have b0 := hfl.balance 0
  have b2 := hfl.balance 2
  simp only [ruleMass_apply, countInflow_apply, Fin.sum_univ_three] at b0 b2
  simp at b0 b2
  have a1 := hnn 1 true
  have a2 := hnn 1 false
  have a3 := hnn 0 false
  refine ⟨U 2 true, by linarith, funext fun R => funext fun p => ?_⟩
  fin_cases R <;> cases p <;> simp [trapFlow] <;> linarith

/-- The vector `N⋆`, `trapNstar`, is nonnegative and conserves flow on `trapSkeleton` with root mass
one at `S`. -/
theorem trapNstar_conservesFlow : trapSkeleton.ConservesFlow trapNstar (Pi.single 0 1) where
  count_nonneg R p := by
    simp only [trapNstar]; split_ifs <;> norm_num
  root_nonneg R := by
    fin_cases R <;> simp
  balance R := by
    simp only [ruleMass_apply, countInflow_apply, Fin.sum_univ_three]
    fin_cases R <;> simp [trapNstar, add_comm]

/-- The vector `N⋆`, `trapNstar`, meets the conditions `trapConds ≤ trapBounds` on `trapSkeleton`.
-/
theorem trapNstar_meets : trapSkeleton.MeetsCountConditions trapConds trapBounds trapNstar := by
  intro i
  simp only [Fin.sum_univ_three]
  fin_cases i <;> simp [trapConds, trapBounds, trapNstar]

/-- `𝒟(N⋆) ≥ 0`. Here `𝒟` is the count function of the base rows `trapBase` on `trapSkeleton`, and
`N⋆` is the vector `trapNstar`. -/
theorem trapNstar_countDivergence_nonneg :
    0 ≤ trapSkeleton.countDivergence trapBase trapNstar := by
  refine le_trans ?_ trapNcirc_lt_trapNstar.le
  rw [trapNcirc_countDivergence]
  have h1 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10 / 9)
  positivity

/-- Every probability law on the derivations from `S` meeting the conditions
`trapConds ≤ trapBounds` has expected uses with count function at least `𝒟(N⋆)`. Here `𝒟` is the
count function of the base rows `trapBase` on `trapSkeleton`, and `N⋆` is the vector `trapNstar`. -/
theorem trap_countDivergence_le (ν : Measure (trapSkeleton.Derivation 0))
    [IsProbabilityMeasure ν] (h : trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν) :
    trapSkeleton.countDivergence trapBase trapNstar ≤
      trapSkeleton.countDivergence trapBase (trapSkeleton.expectedCountsUnder ν) := by
  obtain ⟨k, hk, he⟩ := trap_expectedCountsUnder_eq ν h
  rw [he, show trapNstar = trapFlow 10 from rfl, trapFlow_countDivergence (k := 10) (by norm_num),
    trapFlow_countDivergence (k := k) (by linarith)]
  exact strictMonoOn_trapFlow_countDivergence.monotoneOn (Set.mem_Ici.2 (by norm_num))
    (Set.mem_Ici.2 (by linarith)) hk

/-- A probability law on the derivations from `S` meeting the conditions `trapConds ≤ trapBounds`
whose expected uses have count function at most `𝒟(N⋆)` has expected uses `N⋆`. Here `𝒟` is the
count function of the base rows `trapBase` on `trapSkeleton`, and `N⋆` is the vector `trapNstar`.
-/
theorem trap_expectedCountsUnder_eq_trapNstar (ν : Measure (trapSkeleton.Derivation 0))
    [IsProbabilityMeasure ν] (h : trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν)
    (hle : trapSkeleton.countDivergence trapBase (trapSkeleton.expectedCountsUnder ν) ≤
      trapSkeleton.countDivergence trapBase trapNstar) :
    trapSkeleton.expectedCountsUnder ν = trapNstar := by
  obtain ⟨k, hk, he⟩ := trap_expectedCountsUnder_eq ν h
  rcases hk.eq_or_lt with rfl | hlt
  · exact he
  · exfalso
    rw [he, show trapNstar = trapFlow 10 from rfl, trapFlow_countDivergence (k := 10) (by norm_num),
      trapFlow_countDivergence (k := k) (by linarith)] at hle
    have := strictMonoOn_trapFlow_countDivergence (Set.mem_Ici.2 (by norm_num))
      (Set.mem_Ici.2 (by linarith)) hlt
    simp only at this
    linarith

section Mask

variable {m : trapSkeleton.ProdFun}

/-- **The support of `m` keeps a production at every rule** of `trapSkeleton`: here `m(S→⟨B⟩) = 2`,
`m(A→c) > 0` and `m(B→e) = 2/121`. -/
theorem trap_isKeptSet_supportMask (h0t : m 0 true = 2) (h1f : 0 < m 1 false)
    (h2f : m 2 false = 2 / 121) : trapSkeleton.IsKeptSet (trapSkeleton.supportMask m) := by
  intro R
  fin_cases R
  · exact ⟨true, by rw [mem_supportMask]; change 0 < m 0 true; rw [h0t]; norm_num⟩
  · exact ⟨false, by rw [mem_supportMask]; exact h1f⟩
  · exact ⟨false, by rw [mem_supportMask]; change 0 < m 2 false; rw [h2f]; norm_num⟩

/-- **The grammar restricted to the support of `m` is productive**, on `trapSkeleton` with
`m(S→⟨B⟩) = 2`, `m(A→c) > 0` and `m(B→e) = 2/121`. -/
theorem trap_maskSub_productive (h0t : m 0 true = 2) (h1f : 0 < m 1 false)
    (h2f : m 2 false = 2 / 121) :
    (trapSkeleton.maskSub (trapSkeleton.supportOf m
      (trap_isKeptSet_supportMask h0t h1f h2f))).Productive := by
  have hp : ∀ R : Fin 3, R ≠ 0 → (trapSkeleton.maskSub (trapSkeleton.supportOf m
      (trap_isKeptSet_supportMask h0t h1f h2f))).IsProductive R := by
    intro R hR
    refine IsProductive.step (R := R) ⟨false, ?_⟩ fun S h => absurd (by simp [maskSub, hR]) h
    rw [coe_supportOf, mem_supportMask]
    fin_cases R
    · exact absurd rfl hR
    · exact h1f
    · exact h2f ▸ (by norm_num)
  intro R
  by_cases hR : R = 0
  · subst hR
    refine IsProductive.step (R := 0) ⟨true, by rw [coe_supportOf, mem_supportMask, h0t]; norm_num⟩
      fun S h => hp S ?_
    rintro rfl
    exact h (by simp [maskSub])
  · exact hp R hR

/-- At the unit charge and `m(B→d⟨B⟩) = 240/121`, `m(B→e) = 2/121`, the from-zero solve at `B` is
`11`. Here `m` is a closed share vector with `m(S→⟨B⟩) = 2` and `m(A→c) > 0`. -/
theorem trap_chargedLfp_two (hm : trapSkeleton.IsClosedShare m) (h0t : m 0 true = 2)
    (h1f : 0 < m 1 false) (h2t : m 2 true = 240 / 121) (h2f : m 2 false = 2 / 121) :
    trapSkeleton.chargedLfp trapSkeleton.unitCharge m 2 = 11 := by
  have hW := isNonnegFixedPoint_chargedLfp_of_isClosedShare trapSkeleton _
    (fun _ _ => one_pos) m hm (trap_maskSub_productive h0t h1f h2f)
  have h0 := hW.2 2
  have hnn := hW.1 2
  rw [chargedPhiAtShares_apply, show trapSkeleton.n 2 = 2 from Fintype.card_bool,
    Fintype.sum_bool] at h0
  have h : 2 / (240 / 121 * (1 + trapSkeleton.chargedLfp (fun _ _ => 1) m 2)⁻¹ + 2 / 121) =
      trapSkeleton.chargedLfp (fun _ _ => 1) m 2 := by
    simpa [prodCharge, h2t, h2f] using h0
  change trapSkeleton.chargedLfp (fun _ _ => 1) m 2 = 11
  generalize trapSkeleton.chargedLfp (fun _ _ => 1) m 2 = x at h hnn ⊢
  have hx : (0 : ℝ) < 1 + x := by linarith
  have hd : 0 < 240 / 121 * (1 + x)⁻¹ + 2 / 121 := by positivity
  rw [div_eq_iff hd.ne'] at h
  field_simp at h
  nlinarith

/-- `N⋆` is read by the re-priced output of the mask shares: `N⋆(p) = N⋆(R)·Q(p|R)` (`Q(S→⟨B⟩) = 1`,
`Q(B→d⟨B⟩) = 10/11`, `Q(B→e) = 1/11`). Here `Q` is the re-priced output at the unit charge of a
closed share vector `m` on `trapSkeleton` with `m(S→⟨A⟩) = 0`, `m(S→⟨B⟩) = 2`, `m(A→c) > 0`,
`m(B→d⟨B⟩) = 240/121` and `m(B→e) = 2/121`. -/
theorem trap_nstar_eq_ruleMass_mul (hm : trapSkeleton.IsClosedShare m) (h0f : m 0 false = 0)
    (h0t : m 0 true = 2) (h1f : 0 < m 1 false) (h2t : m 2 true = 240 / 121)
    (h2f : m 2 false = 2 / 121) (R : Fin 3) (p : trapSkeleton.Production R) :
    trapNstar R p = trapSkeleton.ruleMass trapNstar R *
      trapSkeleton.repricedOutput trapSkeleton.unitCharge m R p := by
  have hQ : trapSkeleton.repricedOutput trapSkeleton.unitCharge m =
      trapSkeleton.chart trapSkeleton.unitCharge m :=
    trapSkeleton.repricedOutput_eq _ _
  have hW2 := trap_chargedLfp_two hm h0t h1f h2t h2f
  have hpr : trapSkeleton.IsProperLaw (trapSkeleton.repricedOutput trapSkeleton.unitCharge m) :=
    (repricedOutput_pricing trapSkeleton (fun _ _ => one_pos) hm
      (trap_maskSub_productive h0t h1f h2f)).2.1
  have hsum := hpr.2 0
  rw [Fintype.sum_bool] at hsum
  have q0f : trapSkeleton.repricedOutput trapSkeleton.unitCharge m 0 false = 0 := by
    rw [hQ, chart_eq, pricingOutput_apply, h0f, zero_mul, zero_div]
  have q2 : ∀ p : trapSkeleton.Production 2, trapSkeleton.repricedOutput trapSkeleton.unitCharge m 2
      p =
      if p = true then 10 / 11 else 1 / 11 := by
    intro p
    rw [hQ, chart_eq, pricingOutput_apply]
    simp only [prodCharge, Fin.sum_univ_three, show trapSkeleton.n 2 = 2 from Fintype.card_bool,
        hW2]
    cases p
    · norm_num [h2f, unitCharge]
    · norm_num [h2t, unitCharge]
  have q0t : trapSkeleton.repricedOutput trapSkeleton.unitCharge m 0 true = 1 := by
    linarith
  obtain rfl | rfl | rfl : R = 0 ∨ R = 1 ∨ R = 2 := by fin_cases R <;> simp
  all_goals cases p <;> simp [trapNstar, q0f, q0t, q2] <;> norm_num

/-- Under the law at the unit charge of a closed share vector `m` with `m(S→⟨A⟩) = 0`,
`m(S→⟨B⟩) = 2`, `m(A→c) > 0`, `m(B→d⟨B⟩) = 240/121` and `m(B→e) = 2/121` on `trapSkeleton`, on the
derivations from `S`, the expected use of every production, as a lower integral, is `ofReal N⋆(p)`.
-/
theorem trap_lintegral_derivProductionCount_repricedMeasure (hm : trapSkeleton.IsClosedShare m)
    (h0f : m 0 false = 0) (h0t : m 0 true = 2) (h1f : 0 < m 1 false) (h2t : m 2 true = 240 / 121)
    (h2f : m 2 false = 2 / 121) (R : Fin 3) (p : trapSkeleton.Production R) :
    ∫⁻ τ, DerivationLaw.derivProductionCount trapSkeleton p τ
        ∂trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0 =
      ENNReal.ofReal (trapNstar R p) := by
  obtain ⟨-, hQ, -, hQsub⟩ := repricedOutput_pricing trapSkeleton
    (γ := trapSkeleton.unitCharge) (fun _ _ => one_pos) hm (trap_maskSub_productive h0t h1f h2f)
  have hrm : trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0 =
      trapSkeleton.derivationMeasure _ hQ 0 := rowsMeasure_of_isProperLaw _ _ _ hQ
  rw [hrm]
  simp only [← VisitationNeumann.useCount_cast]
  exact lintegral_useCount_of_conservesFlow hQ hQsub 0 trapNstar_conservesFlow
    (trap_nstar_eq_ruleMass_mul hm h0f h0t h1f h2t h2f) R p

/-- **The law of the mask shares is a probability law.** At a closed share vector keeping
`S→⟨B⟩` with `m(S→⟨B⟩) = 2`, `m(B→d⟨B⟩) = 240/121`, `m(B→e) = 2/121` and a positive share at
`A→c`, the law at the unit charge is a probability measure. -/
theorem trap_repricedMeasure_isProbabilityMeasure (hm : trapSkeleton.IsClosedShare m)
    (h0t : m 0 true = 2) (h1f : 0 < m 1 false) (h2f : m 2 false = 2 / 121) :
    IsProbabilityMeasure (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) := by
  obtain ⟨-, hQ, -, hQsub⟩ := repricedOutput_pricing trapSkeleton
    (γ := trapSkeleton.unitCharge) (fun _ _ => one_pos) hm (trap_maskSub_productive h0t h1f h2f)
  have hrm : trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0 =
      trapSkeleton.derivationMeasure _ hQ 0 := rowsMeasure_of_isProperLaw _ _ _ hQ
  rw [hrm]
  exact isProbabilityMeasure_derivationMeasure hQ hQsub 0

/-- **The expected uses of the law of the mask shares are `N⋆`.** At a closed share vector `m` with
`m(S→⟨A⟩) = 0`, `m(S→⟨B⟩) = 2`, `m(A→c) > 0`, `m(B→d⟨B⟩) = 240/121` and `m(B→e) = 2/121` on
`trapSkeleton`, the law at the unit charge on the derivations from `S` has expected uses
`trapNstar`. -/
theorem trap_repricedMeasure_expectedCountsUnder (hm : trapSkeleton.IsClosedShare m)
    (h0f : m 0 false = 0) (h0t : m 0 true = 2) (h1f : 0 < m 1 false) (h2t : m 2 true = 240 / 121)
    (h2f : m 2 false = 2 / 121) :
    trapSkeleton.expectedCountsUnder (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) =
      trapNstar := by
  funext R p
  rw [expectedCountsUnder_apply,
    trap_lintegral_derivProductionCount_repricedMeasure hm h0f h0t h1f h2t h2f,
    ENNReal.toReal_ofReal (trapNstar_conservesFlow.count_nonneg R p)]

/-- **The law of the mask shares meets the conditions.** At a closed share vector `m` with
`m(S→⟨A⟩) = 0`, `m(S→⟨B⟩) = 2`, `m(A→c) > 0`, `m(B→d⟨B⟩) = 240/121` and `m(B→e) = 2/121` on
`trapSkeleton`, the law at the unit charge on the derivations from `S` has finite expected uses,
equal to `N⋆`, which meet `trapConds ≤ trapBounds`. -/
theorem trap_repricedMeasure_usesMeetCountConditions (hm : trapSkeleton.IsClosedShare m)
    (h0f : m 0 false = 0) (h0t : m 0 true = 2) (h1f : 0 < m 1 false) (h2t : m 2 true = 240 / 121)
    (h2f : m 2 false = 2 / 121) :
    trapSkeleton.UsesMeetCountConditions trapConds trapBounds
      (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) :=
  (usesMeetCountConditions_iff _ _ _ _).2
    ⟨fun R p => by
      rw [trap_lintegral_derivProductionCount_repricedMeasure hm h0f h0t h1f h2t h2f]
      exact ENNReal.ofReal_ne_top,
    by rw [trap_repricedMeasure_expectedCountsUnder hm h0f h0t h1f h2t h2f]; exact trapNstar_meets⟩

/-- **The relative entropy of the law of the mask shares.** At a closed share vector `m` with
`m(S→⟨A⟩) = 0`, `m(S→⟨B⟩) = 2`, `m(A→c) > 0`, `m(B→d⟨B⟩) = 240/121` and `m(B→e) = 2/121` on
`trapSkeleton`, the relative entropy of the law at the unit charge, on the derivations from `S`, to
the law of any proper, strictly positive, subcritical rows `P` is `𝒦_P(N⋆)`. -/
theorem trap_repricedMeasure_discreteRelEntropy_eq (hm : trapSkeleton.IsClosedShare m)
    (h0f : m 0 false = 0) (h0t : m 0 true = 2) (h1f : 0 < m 1 false) (h2t : m 2 true = 240 / 121)
    (h2f : m 2 false = 2 / 121) {P : trapSkeleton.ProdFun} (hP : trapSkeleton.IsProperLaw P)
    (hPpos : trapSkeleton.IsPositiveLaw P) (hPsub : trapSkeleton.IsSubcriticalLaw P) :
    InformationTheory.discreteRelEntropy
        (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0)
        (trapSkeleton.derivationMeasure P hP 0) =
      ENNReal.ofReal (trapSkeleton.countDivergence P trapNstar) := by
  obtain ⟨-, hQ, -, hQsub⟩ := repricedOutput_pricing trapSkeleton
    (γ := trapSkeleton.unitCharge) (fun _ _ => one_pos) hm (trap_maskSub_productive h0t h1f h2f)
  have hrm : trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0 =
      trapSkeleton.derivationMeasure _ hQ 0 := rowsMeasure_of_isProperLaw _ _ _ hQ
  have hexp := trap_repricedMeasure_expectedCountsUnder hm h0f h0t h1f h2t h2f
  rw [hrm] at hexp ⊢
  rw [discreteRelEntropy_derivationMeasure_eq_countDivergence hQ hQsub hP hPpos hPsub 0,
    ← expectedCountsUnder_derivationMeasure hQ hQsub 0, hexp]

end Mask

/-- A closed share vector on the mask that keeps `S→⟨B⟩`: `m(S→⟨A⟩) = 0`, `m(S→⟨B⟩) = 2`,
`m(A→b⟨A⟩) = m(A→c) = 1`, `m(B→d⟨B⟩) = 240/121`, `m(B→e) = 2/121`. -/
noncomputable def trapMaskShares : trapSkeleton.ProdFun :=
  fun R p => if R = 0 then (if (show Bool from p) = true then 2 else 0)
    else if R = 1 then 1 else (if (show Bool from p) = true then 240 / 121 else 2 / 121)

/-- `trapMaskShares` is a closed share vector on `trapSkeleton`. -/
theorem trapMaskShares_isClosedShare : trapSkeleton.IsClosedShare trapMaskShares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [trapMaskShares]; split_ifs <;> norm_num
  · rw [Fintype.sum_bool, show trapSkeleton.n R = 2 from Fintype.card_bool]
    obtain rfl | rfl | rfl : R = 0 ∨ R = 1 ∨ R = 2 := by fin_cases R <;> simp
    all_goals simp [trapMaskShares]
    all_goals norm_num

/-- **The base rows are drawn.** Some positive charge and share vector on the wrong-answer witness
`trapSkeleton` have drawn rows `trapBase` on the full skeleton: the unit charge, and the share
vector reading those rows off the chart. -/
theorem exists_drawnChart_eq_trapBase :
    ∃ γb mb : trapSkeleton.ProdFun, trapSkeleton.IsPositiveCharge γb ∧
      trapSkeleton.IsShareVector mb ∧ trapSkeleton.drawnChart false γb mb = trapBase := by
  obtain ⟨mb0, ⟨hmb0, hch0⟩, -⟩ := existsUnique_chart_eq_of_isSubcriticalLaw
    trapSkeleton_productive trapBase_isProperLaw trapBase_isPositiveLaw trapBase_isSubcriticalLaw
    (γ := trapSkeleton.unitCharge) fun _ _ => one_pos
  exact ⟨trapSkeleton.unitCharge, mb0, fun _ _ => one_pos, hmb0, hch0⟩

/-- `11^11 < 18^10`: the integer form of `𝒟(N°) < 𝒟(N⋆)` on the wrong-answer witness. -/
theorem trap_pow_lt_pow : (11 : ℕ) ^ 11 < 18 ^ 10 := by norm_num

/-- **The minimisers of the relative entropy on the wrong-answer witness.** For every base pricing
(positive charge, share vector, either arm) whose drawn rows are `trapBase`: among the probability
laws on the derivations from `S` meeting the conditions, the least relative entropy to the base law
is attained, at `ofReal 𝒟(N⋆)`, by a law with expected uses `N⋆`; every minimiser has expected uses
`N⋆`; and the law at the unit charge of every closed share vector `m` with `m(S→⟨A⟩) = 0`,
`m(S→⟨B⟩) = 2`, `m(A→c) > 0`, `m(B→d⟨B⟩) = 240/121` and `m(B→e) = 2/121` is a minimiser, whether or
not the orphan's production `A→b⟨A⟩` keeps a positive share. -/
theorem trap_minimizers_of_drawnChart_eq (cutb : Bool) (γb mb : trapSkeleton.ProdFun)
    (hγb : trapSkeleton.IsPositiveCharge γb) (hmb : trapSkeleton.IsShareVector mb)
    (hch : trapSkeleton.drawnChart cutb γb mb = trapBase) :
    (∃ μ : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure μ ∧
      trapSkeleton.UsesMeetCountConditions trapConds trapBounds μ ∧
      trapSkeleton.expectedCountsUnder μ = trapNstar ∧
      InformationTheory.discreteRelEntropy μ (trapSkeleton.shareLaw cutb γb mb 0) =
        ENNReal.ofReal (trapSkeleton.countDivergence trapBase trapNstar) ∧
      ∀ ν : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure ν →
        trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν →
        InformationTheory.discreteRelEntropy μ (trapSkeleton.shareLaw cutb γb mb 0) ≤
          InformationTheory.discreteRelEntropy ν (trapSkeleton.shareLaw cutb γb mb 0)) ∧
    (∀ μ : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure μ →
      trapSkeleton.UsesMeetCountConditions trapConds trapBounds μ →
      (∀ ν : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure ν →
        trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν →
        InformationTheory.discreteRelEntropy μ (trapSkeleton.shareLaw cutb γb mb 0) ≤
          InformationTheory.discreteRelEntropy ν (trapSkeleton.shareLaw cutb γb mb 0)) →
      trapSkeleton.expectedCountsUnder μ = trapNstar) ∧
    ∀ m : trapSkeleton.ProdFun, trapSkeleton.IsClosedShare m →
      m 0 false = 0 → m 0 true = 2 → 0 < m 1 false →
      m 2 true = 240 / 121 → m 2 false = 2 / 121 →
      IsProbabilityMeasure (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) ∧
      trapSkeleton.expectedCountsUnder
          (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) = trapNstar ∧
      ∀ ν : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure ν →
        trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν →
        InformationTheory.discreteRelEntropy
            (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0)
            (trapSkeleton.shareLaw cutb γb mb 0) ≤
          InformationTheory.discreteRelEntropy ν (trapSkeleton.shareLaw cutb γb mb 0) := by
  obtain ⟨hP, hPpos, hPsub⟩ := drawnChart_safe (trapSkeleton_isAdmissibleGrammar hγb) cutb hmb
  have hlaw := trapSkeleton.shareLaw_of_isProperLaw cutb γb mb 0 hP
  have hlow : ∀ ν : Measure (trapSkeleton.Derivation 0), IsProbabilityMeasure ν →
      trapSkeleton.UsesMeetCountConditions trapConds trapBounds ν →
      ENNReal.ofReal (trapSkeleton.countDivergence trapBase trapNstar) ≤
        InformationTheory.discreteRelEntropy ν (trapSkeleton.shareLaw cutb γb mb 0) := by
    intro ν _ h
    rw [hlaw]
    refine le_trans ?_ (ofReal_countDivergence_le_discreteRelEntropy ν h.1 hP hPpos hPsub)
    rw [hch]
    exact ENNReal.ofReal_le_ofReal (trap_countDivergence_le ν h)
  have hmask : ∀ m : trapSkeleton.ProdFun, trapSkeleton.IsClosedShare m →
      m 0 false = 0 → m 0 true = 2 → 0 < m 1 false →
      m 2 true = 240 / 121 → m 2 false = 2 / 121 →
      IsProbabilityMeasure (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) ∧
      trapSkeleton.UsesMeetCountConditions trapConds trapBounds
        (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) ∧
      trapSkeleton.expectedCountsUnder (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0) =
        trapNstar ∧
      InformationTheory.discreteRelEntropy
          (trapSkeleton.repricedMeasure trapSkeleton.unitCharge m 0)
          (trapSkeleton.shareLaw cutb γb mb 0) =
        ENNReal.ofReal (trapSkeleton.countDivergence trapBase trapNstar) := by
    intro m hm h0f h0t h1f h2t h2f
    refine ⟨trap_repricedMeasure_isProbabilityMeasure hm h0t h1f h2f,
      trap_repricedMeasure_usesMeetCountConditions hm h0f h0t h1f h2t h2f,
      trap_repricedMeasure_expectedCountsUnder hm h0f h0t h1f h2t h2f, ?_⟩
    rw [hlaw, trap_repricedMeasure_discreteRelEntropy_eq hm h0f h0t h1f h2t h2f hP hPpos hPsub,
      hch]
  obtain ⟨hprobS, huseS, hexpS, hklS⟩ := hmask trapMaskShares trapMaskShares_isClosedShare
    (by simp [trapMaskShares]) (by simp [trapMaskShares]) (by norm_num [trapMaskShares])
    (by simp [trapMaskShares]) (by simp [trapMaskShares])
  refine ⟨⟨_, hprobS, huseS, hexpS, hklS, fun ν hν h => hklS ▸ hlow ν hν h⟩,
    fun μ hμ h hmin => ?_, fun m hm h0f h0t h1f h2t h2f => ?_⟩
  · refine trap_expectedCountsUnder_eq_trapNstar μ h ?_
    have h1 := (hmin _ hprobS huseS).trans_eq hklS
    rw [hlaw] at h1
    have h2 := (ofReal_countDivergence_le_discreteRelEntropy μ h.1 hP hPpos hPsub).trans h1
    rw [hch] at h2
    exact (ENNReal.ofReal_le_ofReal_iff trapNstar_countDivergence_nonneg).1 h2
  · obtain ⟨hprob, -, hexp, hkl⟩ := hmask m hm h0f h0t h1f h2t h2f
    exact ⟨hprob, hexp, fun ν hν h => hkl ▸ hlow ν hν h⟩

/-! ### The strictly positive version refuses both -/

/-- The multipliers `ζ = (1, 0)` and the potentials `π = 0` are a refusal certificate from `S` for
the conditions `refusalConds ≤ refusalBounds` on `refusalSkeleton`. -/
theorem refusal_isRefusalCertificate :
    refusalSkeleton.IsRefusalCertificate refusalConds refusalBounds 0 ![1, 0] (fun _ => 0) := by
  rw [isRefusalCertificate_iff]
  refine ⟨fun i => by fin_cases i <;> simp, fun R p => ?_, Or.inr ⟨?_, 0, true, ?_⟩⟩
  · rw [refusalReducedCost_apply]
    simp only [refusalConds]
    simp [Fin.sum_univ_two]
    split_ifs <;> norm_num
  · simp [refusalValue_eq, refusalBounds]
  · simp [refusalReducedCost_apply, refusalConds]

/-- The multipliers `ζ = (1, 0)` and the potentials `π = 0` are a refusal certificate from `S` for
the conditions `trapConds ≤ trapBounds` on `trapSkeleton`. -/
theorem trap_isRefusalCertificate :
    trapSkeleton.IsRefusalCertificate trapConds trapBounds 0 ![1, 0] (fun _ => 0) := by
  rw [isRefusalCertificate_iff]
  refine ⟨fun i => by fin_cases i <;> simp, fun R p => ?_, Or.inr ⟨?_, 0, false, ?_⟩⟩
  · rw [refusalReducedCost_apply]
    simp only [trapConds]
    simp [Fin.sum_univ_two]
    split_ifs <;> norm_num
  · simp [refusalValue_eq, trapBounds]
  · simp [refusalReducedCost_apply, trapConds]

/-- **No share vector meets the refusal witness's conditions.** At any positive charge and
share vector, on either arm, the expected uses `drawnUses` put positive mass on `S→⟨A⟩`, so
`N(S→⟨A⟩) ≤ 0` fails. -/
theorem refusal_not_meetsCountConditions_drawnUses (cut : Bool) (γ m : refusalSkeleton.ProdFun)
    (hγ : refusalSkeleton.IsPositiveCharge γ) (hm : refusalSkeleton.IsShareVector m) :
    ¬ refusalSkeleton.MeetsCountConditions refusalConds refusalBounds
      (refusalSkeleton.drawnUses cut γ m 0) := by
  intro hmeet
  have hpos := drawnUses_pos (refusalSkeleton_isAdmissibleGrammar hγ) cut hm 0 true
  have h0 := hmeet 0
  generalize refusalSkeleton.drawnUses cut γ m 0 = U at hpos h0
  have h0' : U 0 true ≤ 0 := by simpa [refusalConds, refusalBounds] using h0
  linarith

/-- **No share vector meets the wrong-answer witness's conditions.** At any positive charge and
share vector, on either arm, the expected uses `drawnUses` put positive mass on `S→⟨A⟩`, so
`N(S→⟨A⟩) ≤ 0` fails. -/
theorem trap_not_meetsCountConditions_drawnUses (cut : Bool) (γ m : trapSkeleton.ProdFun)
    (hγ : trapSkeleton.IsPositiveCharge γ) (hm : trapSkeleton.IsShareVector m) :
    ¬ trapSkeleton.MeetsCountConditions trapConds trapBounds
      (trapSkeleton.drawnUses cut γ m 0) := by
  intro hmeet
  have hpos := drawnUses_pos (trapSkeleton_isAdmissibleGrammar hγ) cut hm 0 false
  have h0 := hmeet 0
  generalize trapSkeleton.drawnUses cut γ m 0 = U at hpos h0
  have h0' : U 0 false ≤ 0 := by
    simpa [trapConds, trapBounds, Fin.sum_univ_three] using h0
  linarith

end CountConditionsTrap

end PricedGrammars

open scoped BigOperators

namespace PricedGrammars

namespace CountConditionsTrap

open Skeleton

/-- **On all the flows from the start the count function need not be strictly convex.** On
`S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`, at every strictly positive rows `P`, the count function is not
strictly convex on the count vectors that conserve flow with root mass one at `S`: it is affine in
the flow around the cycle `A → b⟨A⟩`, which `S → a` does not enter.

Kept, though the proof does not read it: that `P` is strictly positive. At a zero entry the count
function would rest on the value `0` that Lean gives to `ln 0`. -/
theorem not_strictConvexOn_countDivergence_of_conservesFlow {P : refusalSkeleton.ProdFun}
    (hP : refusalSkeleton.IsPositiveLaw P) :
    ¬ StrictConvexOn ℝ {N : refusalSkeleton.ProdFun |
      refusalSkeleton.ConservesFlow N (Pi.single 0 1)} (refusalSkeleton.countDivergence P) := by
  intro h
  set f : ℝ → refusalSkeleton.ProdFun := fun k R p =>
    if R = 0 then (if (show Bool from p) = true then 0 else 1)
      else (if (show Bool from p) = true then k else 0) with hf
  have hc : ∀ {k : ℝ}, 0 ≤ k → refusalSkeleton.ConservesFlow (f k) (Pi.single 0 1) ∧
      refusalSkeleton.countDivergence P (f k) =
        -Real.log (P 0 false) - k * Real.log (P 1 true) := fun hk =>
    countDivergence_circulation hP hk
  have hne : f 0 ≠ f 2 := fun h0 => by
    have h1 : f 0 1 true = f 2 1 true := by rw [h0]
    simp [hf] at h1
  have hmid : (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 2 = f 1 := by
    funext R p
    change 1 / 2 * f 0 R p + 1 / 2 * f 2 R p = f 1 R p
    simp only [hf]
    split_ifs <;> norm_num
  have h1 := h.2 (hc le_rfl).1 (hc zero_le_two).1 hne (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rw [hmid, (hc zero_le_one).2, (hc le_rfl).2, (hc zero_le_two).2, smul_eq_mul, smul_eq_mul] at h1
  linarith

end CountConditionsTrap

end PricedGrammars

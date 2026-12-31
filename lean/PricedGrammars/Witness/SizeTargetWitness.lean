/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Witness.ConditionedImportWitness
public import PricedGrammars.Witness.CriticalPairWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.SizeTargetImport

/-!
# Witnesses for the size-tilted reading: the critical and the supercritical binary grammar

Two witnesses on the one-rule witness grammar "branch or halt", `S → ⟨S⟩⟨S⟩ | ε`
(`CriticalPair.branchOrHalt`; production `0` is the branch).

At the critical even-odds law `(1/2, 1/2)` (`CriticalPair.branchOrHaltLaw`), whose derivations
finish almost surely but whose expected size is infinite, the size transform is `(1 − √(1 − x²))/x`
up to its radius of convergence `1`, and the expected size at `1` is infinite, so the law is recast
below its radius of convergence.
At `x = 4/5` the transform is `1/2`, the reading has rows `(1/5, 4/5)` with mean `2/5`, is
subcritical with expected size `5/3`, and still gives two derivations of one size the same mass.

At the supercritical law `(3/5, 2/5)` (`ConditionedWitness.importLaw`) the radius of convergence
lies beyond `1`, the expected size at `1` is `5`, and the reading at `1` is the conditioned law
`(2/5, 3/5)`: the recast table at scale one, the reading's rows, imported exactly.

## Main results

* `SizeTargetWitness.sizeTransform_branchOrHalt_eq`,
  `SizeTargetWitness.sizeTransform_branchOrHalt_eq_top` — at rows `(a, b)` with `a, b > 0` and
  `x > 0`: `Z^x = (1 − √(1 − 4abx²))/(2ax)` when `4abx² ≤ 1`, and `Z^x = ∞` when `4abx² > 1`.
* `SizeTargetWitness.tsum_nodeCount_branchOrHalt` — a proper subcritical law with branching value
  `c` has expected size `1/(1 − 2c)`.
* `SizeTargetWitness.criticalWitness_sizeTarget` — the critical witness.
* `SizeTargetWitness.conditionedWitness_sizeTarget` — the supercritical witness.

## Modeling decisions

* **The grammar and the laws are the existing witnesses** `CriticalPair.branchOrHalt`,
  `CriticalPair.branchOrHaltLaw` and `ConditionedWitness.importLaw`; nothing new is built.
* **The closed form is the least root** of the root split `Z = ax·Z² + bx`: it is a supersolution,
  so it bounds the transform, and the transform, being finite, is a root not above it.
* **Expected sizes are read through the expected charge** of the read rows at the unit
  charge, which solves `Γ = 1 + 2c·Γ` on the one rule.

## Scope

These are witnesses on one hand-built grammar; nothing here is a statement about every admissible
grammar. The closed forms use the two multiplicities `2` and `0` of "branch or halt" explicitly.

## Tags

witness, size tilt, critical law, conditioned law, closed form, branch or halt
-/
@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace SizeTargetWitness

open Skeleton DerivationLaw BranchingGap CriticalPair

/-- The root split of the size transform on "branch or halt". Here `Q` is nonnegative. -/
theorem sizeTransform_branchOrHalt {Q : branchOrHalt.ProdFun}
    (hQ : ∀ R (p : branchOrHalt.Production R), 0 ≤ Q R p) (x : ℝ) :
    sizeTransform branchOrHalt Q x () = ENNReal.ofReal x * ENNReal.ofReal (Q () 0) *
      sizeTransform branchOrHalt Q x () ^ 2 + ENNReal.ofReal x * ENNReal.ofReal (Q () 1) := by
  conv_lhs => rw [sizeTransform_node hQ x ()]
  rw [Fin.sum_univ_two, Fintype.prod_unique, Fintype.prod_unique]
  change ENNReal.ofReal x * ENNReal.ofReal (Q () 0) * sizeTransform branchOrHalt Q x () ^ 2 +
    ENNReal.ofReal x * ENNReal.ofReal (Q () 1) * sizeTransform branchOrHalt Q x () ^ 0 = _
  rw [pow_zero, mul_one]

/-- A law on "branch or halt" given by two nonnegative values is nonnegative. -/
theorem nonneg_of_apply {Q : branchOrHalt.ProdFun} {a b : ℝ} (hQ0 : Q () 0 = a)
    (hQ1 : Q () 1 = b) (ha : 0 ≤ a) (hb : 0 ≤ b) (R : Unit) (p : branchOrHalt.Production R) :
    0 ≤ Q R p := by
  fin_cases p
  · exact hQ0 ▸ ha
  · exact hQ1 ▸ hb

/-- **The size transform of "branch or halt" in closed form**, up to the radius of convergence: at
positive rows `(a, b)` and `0 < x` with `4abx² ≤ 1`, `Z^x = (1 − √(1 − 4abx²)) / (2ax)`, the least
root of `Z = ax·Z² + bx`. -/
theorem sizeTransform_branchOrHalt_eq {Q : branchOrHalt.ProdFun} {a b : ℝ} (hQ0 : Q () 0 = a)
    (hQ1 : Q () 1 = b) (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : 0 < x)
    (hD : 4 * a * b * x ^ 2 ≤ 1) :
    sizeTransform branchOrHalt Q x () =
      ENNReal.ofReal ((1 - Real.sqrt (1 - 4 * a * b * x ^ 2)) / (2 * a * x)) := by
  have hQ := nonneg_of_apply hQ0 hQ1 ha.le hb.le
  set u := Real.sqrt (1 - 4 * a * b * x ^ 2) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - 4 * a * b * x ^ 2 := Real.sq_sqrt (by linarith)
  have hu1 : u ≤ 1 := by nlinarith [mul_pos (mul_pos ha hb) (pow_pos hx 2)]
  have hax : 0 < 2 * a * x := by positivity
  set r := (1 - u) / (2 * a * x) with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hax.le
  have h2r : 2 * a * x * r = 1 - u := by rw [hr]; field_simp
  have ha0 : a ≠ 0 := ha.ne'
  have hx0 : x ≠ 0 := hx.ne'
  have hroot : a * x * r ^ 2 + b * x = r := by
    have : a * x * r ^ 2 + b * x - r = (u ^ 2 - (1 - 4 * a * b * x ^ 2)) / (4 * a * x) := by
      rw [hr]; field_simp; ring
    rw [hu2, sub_self, zero_div] at this
    linarith
  have hup : sizeTransform branchOrHalt Q x () ≤ ENNReal.ofReal r := by
    refine sizeTransform_le_of_supersolution branchOrHalt hQ hx.le (y := fun _ => ENNReal.ofReal r)
      (fun R => le_of_eq ?_) ()
    rw [Fin.sum_univ_two, Fintype.prod_unique, Fintype.prod_unique]
    change ENNReal.ofReal x * ENNReal.ofReal (Q () 0) * ENNReal.ofReal r ^ 2 +
      ENNReal.ofReal x * ENNReal.ofReal (Q () 1) * ENNReal.ofReal r ^ 0 = ENNReal.ofReal r
    rw [hQ0, hQ1, pow_zero, mul_one, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul hx.le,
      ← ENNReal.ofReal_mul (mul_nonneg hx.le ha.le), ← ENNReal.ofReal_mul hx.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    linarith
  have hfin : sizeTransform branchOrHalt Q x () ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  set z := (sizeTransform branchOrHalt Q x ()).toReal with hz
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have hzr : z ≤ r := ENNReal.toReal_le_of_le_ofReal hr0 hup
  have hzeq : z = x * a * z ^ 2 + x * b := by
    have h := congrArg ENNReal.toReal (sizeTransform_branchOrHalt hQ x)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx.le,
      ENNReal.toReal_ofReal (hQ () 0), ENNReal.toReal_ofReal (hQ () 1), hQ0, hQ1] at h
    exact h
  have hzr' : r ≤ z := by
    by_contra hlt
    push Not at hlt
    have hfac : (z - r) * (a * x * (z + r) - 1) = 0 := by linear_combination -hzeq - hroot
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left hlt (show 0 < a * x by positivity)]
  rw [← ENNReal.ofReal_toReal hfin, ← hz, le_antisymm hzr hzr']

/-- **Beyond the radius of convergence the transform of "branch or halt" is infinite**: at rows
`(a, b)` with `a, b > 0`, at `x > 0` and `4abx² > 1` the quadratic `Z = ax·Z² + bx` has no real
root. -/
theorem sizeTransform_branchOrHalt_eq_top {Q : branchOrHalt.ProdFun} {a b : ℝ}
    (hQ0 : Q () 0 = a) (hQ1 : Q () 1 = b) (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : 0 < x)
    (hD : 1 < 4 * a * b * x ^ 2) : sizeTransform branchOrHalt Q x () = ⊤ := by
  have hQ := nonneg_of_apply hQ0 hQ1 ha.le hb.le
  by_contra hfin
  set z := (sizeTransform branchOrHalt Q x ()).toReal
  have hzeq : z = x * a * z ^ 2 + x * b := by
    have h := congrArg ENNReal.toReal (sizeTransform_branchOrHalt hQ x)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx.le,
      ENNReal.toReal_ofReal (hQ () 0), ENNReal.toReal_ofReal (hQ () 1), hQ0, hQ1] at h
    exact h
  nlinarith [sq_nonneg (2 * a * x * z - 1), mul_pos ha hx]

/-- **The expected size of a proper subcritical law on "branch or halt"** with branching value `c`
is `1/(1 − 2c)`. -/
theorem tsum_nodeCount_branchOrHalt {P : branchOrHalt.ProdFun} (hP : branchOrHalt.IsProperLaw P)
    (hsub : branchOrHalt.IsSubcriticalLaw P) :
    ∑' τ : branchOrHalt.Derivation (), (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob P) =
      ENNReal.ofReal (1 / (1 - 2 * P () 0)) := by
  rw [tsum_nodeCount_mul_ofReal_prob_eq_expectedCharge hP hsub ()]
  congr 1
  have h := congrFun (ChargedChartBijection.expectedCharge_eq_affine hsub
    branchOrHalt.unitCharge) ()
  set Γ := branchOrHalt.expectedCharge branchOrHalt.unitCharge P with hΓdef
  have hsum : ∑ p : Fin 2, P () p = 1 := hP.2 ()
  have hdc : branchOrHalt.chargePerNode branchOrHalt.unitCharge P () = 1 := by
    rw [chargePerNode_apply, ← hsum]
    exact Finset.sum_congr rfl fun p _ => mul_one _
  have hM : branchOrHalt.meanMatrix P () () = 2 * P () 0 := by
    rw [meanMatrix_apply, Fin.sum_univ_two]
    change P () 0 * ((2 : ℕ) : ℝ) + P () 1 * ((0 : ℕ) : ℝ) = _
    push_cast
    ring
  have hmv : (branchOrHalt.meanMatrix P).mulVec Γ () = branchOrHalt.meanMatrix P () () * Γ () := by
    simp [Matrix.mulVec, dotProduct]
  rw [Pi.add_apply, hdc, hmv, hM] at h
  have hΓ : Γ () * (1 - 2 * P () 0) = 1 := by linarith
  have hne : 1 - 2 * P () 0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hΓ; exact zero_ne_one hΓ
  rw [eq_div_iff hne]
  exact hΓ

/-- "Branch or halt" is preconditioned at its one rule. -/
theorem branchOrHalt_isPreconditioned : branchOrHalt.IsPreconditioned () := fun R => by
  cases R
  exact CountFlow.UsedReaches.refl

/-- **The critical case read below its radius of convergence** (a witness): on "branch or halt" at
the critical even-odds law, `Z^x = (1 − √(1 − x²))/x` up to the radius of convergence `1`; the
expected size at `1` is infinite; at `x = 4/5` the transform is `1/2`, the reading has rows `(1/5,
4/5)`, mean `2/5`, is subcritical with expected size `5/3`, and gives two derivations of one size
the same mass. -/
theorem criticalWitness_sizeTarget :
    (∀ x : ℝ, 0 < x → x ≤ 1 →
      sizeTransform branchOrHalt branchOrHaltLaw x () =
        ENNReal.ofReal ((1 - Real.sqrt (1 - x ^ 2)) / x)) ∧
    branchOrHalt.sizeWall branchOrHaltLaw () = 1 ∧
    branchOrHalt.sizeTiltExpectedSize branchOrHaltLaw 1 () = ⊤ ∧
    sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) () = ENNReal.ofReal (1 / 2) ∧
    branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5) () (0 : Fin 2) = 1 / 5 ∧
    branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5) () (1 : Fin 2) = 4 / 5 ∧
    branchOrHalt.meanMatrix (branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5)) () () = 2 / 5 ∧
    branchOrHalt.IsSubcriticalLaw (branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5)) ∧
    branchOrHalt.sizeTiltExpectedSize branchOrHaltLaw (4 / 5) () = ENNReal.ofReal (5 / 3) ∧
    ∀ τ τ' : branchOrHalt.Derivation (),
      nodeCount τ = nodeCount τ' →
      τ.prob (branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5)) =
        τ'.prob (branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5)) := by
  have hQ0 : branchOrHaltLaw () 0 = 1 / 2 := rfl
  have hQ1 : branchOrHaltLaw () 1 = 1 / 2 := rfl
  have hQ : ∀ R (p : branchOrHalt.Production R), 0 ≤ branchOrHaltLaw R p :=
    fun R p => (isPositiveLaw_branchOrHaltLaw R p).le
  have hZ : ∀ x : ℝ, 0 < x → x ≤ 1 → sizeTransform branchOrHalt branchOrHaltLaw x () =
      ENNReal.ofReal ((1 - Real.sqrt (1 - x ^ 2)) / x) := by
    intro x hx hx1
    rw [sizeTransform_branchOrHalt_eq hQ0 hQ1 (by norm_num) (by norm_num) hx (by nlinarith),
      show 4 * (1 / 2 : ℝ) * (1 / 2) * x ^ 2 = x ^ 2 by ring,
      show 2 * (1 / 2 : ℝ) * x = x by ring]
  have hZ1 : sizeTransform branchOrHalt branchOrHaltLaw 1 () ≠ ⊤ := by
    rw [hZ 1 one_pos le_rfl]
    exact ENNReal.ofReal_ne_top
  have hwall : branchOrHalt.sizeWall branchOrHaltLaw () = 1 := by
    refine le_antisymm (iSup_le fun y => iSup_le fun hy => iSup_le fun hfin => ?_) ?_
    · refine ENNReal.ofReal_le_one.2 (not_lt.1 fun h => hfin ?_)
      exact sizeTransform_branchOrHalt_eq_top hQ0 hQ1 (by norm_num) (by norm_num) hy
        (by nlinarith)
    · have h := ofReal_le_sizeWall (G := branchOrHalt) (s := ()) one_pos hZ1
      rwa [ENNReal.ofReal_one] at h
  have hZ45 : sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) () = ENNReal.ofReal (1 / 2) := by
    rw [hZ (4 / 5) (by norm_num) (by norm_num),
      show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hZr : (sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) ()).toReal = 1 / 2 := by
    rw [hZ45, ENNReal.toReal_ofReal (by norm_num)]
  have hfin : ∀ S, sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) S ≠ ⊤ := fun S => by
    cases S
    rw [hZ45]
    exact ENNReal.ofReal_ne_top
  have hne : ∀ S, sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) S ≠ 0 := fun S => by
    cases S
    rw [hZ45]
    exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hrow0 : branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5) () (0 : Fin 2) = 1 / 5 := by
    rw [sizeTiltRows_apply, Fintype.prod_unique]
    change (1 / 2 : ℝ) * (4 / 5) *
      (sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) ()).toReal ^ 2 /
        (sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) ()).toReal = 1 / 5
    rw [hZr]
    norm_num
  have hrow1 : branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5) () (1 : Fin 2) = 4 / 5 := by
    rw [sizeTiltRows_apply, Fintype.prod_unique]
    change (1 / 2 : ℝ) * (4 / 5) *
      (sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) ()).toReal ^ 0 /
        (sizeTransform branchOrHalt branchOrHaltLaw (4 / 5) ()).toReal = 4 / 5
    rw [hZr]
    norm_num
  have hM : branchOrHalt.meanMatrix (branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5)) () () =
      2 / 5 := by
    rw [meanMatrix_apply, Fin.sum_univ_two, hrow0, hrow1]
    change (1 / 5 : ℝ) * ((2 : ℕ) : ℝ) + 4 / 5 * ((0 : ℕ) : ℝ) = 2 / 5
    norm_num
  have hsub :
      branchOrHalt.IsSubcriticalLaw (branchOrHalt.sizeTiltRows branchOrHaltLaw (4 / 5)) := by
    rw [isSubcriticalLaw_iff_exists_one_add_mulVec_le _
      (sizeTiltRows_nonneg hQ (by norm_num))]
    refine ⟨fun _ => 2, fun _ => by norm_num, fun R => ?_⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_unique]
    rw [show (default : Unit) = () from rfl, show R = () from rfl, hM]
    norm_num
  have hP := isProperLaw_sizeTiltRows hQ (by norm_num : (0 : ℝ) ≤ 4 / 5)
    hfin hne
  have hprob : ∀ τ : branchOrHalt.Derivation (), τ.prob branchOrHaltLaw =
      (1 / 2 : ℝ) ^ nodeCount τ := fun τ => by
    have h : branchOrHaltLaw = fun T q => (1 / 2 : ℝ) * branchOrHalt.unitCharge T q := by
      funext T q
      simp [unitCharge, branchOrHaltLaw]
    rw [h, Derivation.prob_const_mul, Derivation.prob_unitCharge, mul_one]
  refine ⟨hZ, hwall, ?_, hZ45, hrow0, hrow1, hM, hsub, ?_, fun τ τ' h => ?_⟩
  · exact sizeTiltExpectedSize_eq_top_of_sizeWall_eq branchOrHalt_productive
      branchOrHalt_isPreconditioned isPositiveLaw_branchOrHaltLaw one_pos
      (by rw [hwall, ENNReal.ofReal_one]) hZ1
  · rw [sizeTiltExpectedSize_eq_tsum (by norm_num) hfin hne (), tsum_nodeCount_branchOrHalt hP hsub,
      hrow0]
    norm_num
  · rw [prob_sizeTiltRows hfin hne τ, prob_sizeTiltRows hfin hne τ', hprob, hprob, h]

/-- **The supercritical case at `x = 1`** (a witness): on "branch or halt" at the law
`(3/5, 2/5)`, the radius of convergence lies beyond `1`, the expected size at `1` is `5`, and the
reading at `1` is the conditioned law `(2/5, 3/5)`. -/
theorem conditionedWitness_sizeTarget :
    1 < branchOrHalt.sizeWall ConditionedWitness.importLaw () ∧
    branchOrHalt.sizeTiltExpectedSize ConditionedWitness.importLaw 1 () = 5 ∧
    branchOrHalt.sizeTiltRows ConditionedWitness.importLaw 1 () (0 : Fin 2) = 2 / 5 ∧
    branchOrHalt.sizeTiltRows ConditionedWitness.importLaw 1 () (1 : Fin 2) = 3 / 5 ∧
    branchOrHalt.sizeTiltRows ConditionedWitness.importLaw 1 =
      branchOrHalt.extinctionDualRows ConditionedWitness.importLaw := by
  have hQ0 : ConditionedWitness.importLaw () 0 = 3 / 5 := by simp [ConditionedWitness.importLaw]
  have hQ1 : ConditionedWitness.importLaw () 1 = 2 / 5 := by simp [ConditionedWitness.importLaw]
  have hQ := ConditionedWitness.isProperLaw_importLaw
  have hrows := sizeTiltRows_one_eq_extinctionDualRows hQ
  have hZ1 : ∀ S, sizeTransform branchOrHalt ConditionedWitness.importLaw 1 S =
      ENNReal.ofReal (2 / 3) := fun S => by
    cases S
    rw [sizeTransform_one, tsum_ofReal_prob_eq_ofReal_extinctionVector hQ,
      ConditionedWitness.import_extinctionVector]
  have hwall : 1 < branchOrHalt.sizeWall ConditionedWitness.importLaw () := by
    have hfin : sizeTransform branchOrHalt ConditionedWitness.importLaw (101 / 100) () ≠ ⊤ := by
      rw [sizeTransform_branchOrHalt_eq hQ0 hQ1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)]
      exact ENNReal.ofReal_ne_top
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ < ENNReal.ofReal (101 / 100) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
          (by norm_num)
      _ ≤ _ := ofReal_le_sizeWall (by norm_num) hfin
  refine ⟨hwall, ?_, by rw [hrows]; exact ConditionedWitness.import_extinctionDualRows_zero,
    by rw [hrows]; exact ConditionedWitness.import_extinctionDualRows_one, hrows⟩
  rw [sizeTiltExpectedSize_eq_tsum zero_le_one (fun S => by rw [hZ1]; exact ENNReal.ofReal_ne_top)
    (fun S => by rw [hZ1]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne') (), hrows,
    tsum_nodeCount_branchOrHalt ConditionedWitness.import_isProperLaw
      ConditionedWitness.import_isSubcriticalLaw, ConditionedWitness.import_extinctionDualRows_zero]
  norm_num

end SizeTargetWitness

end PricedGrammars

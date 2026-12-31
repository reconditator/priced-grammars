/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.FiniteSkeletonDerivations
public import PricedGrammars.Countable.FlatLaw
public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Countable.ExactDepthLimit
import PricedGrammars.Countable.FiniteSkeletonCensus
import PricedGrammars.Countable.FiniteSkeletonMasses
import PricedGrammars.Countable.GenerationReadings -- shake: keep (example)
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability

/-!
# A finite skeleton as a countable skeleton: size transform, flat law, size-conditioned law

For a finite skeleton and rows `Q ≥ 0`, the size transform `Z^x_R = Σ_τ x^{|τ|}·Q(τ)`
(`BranchingGap.sizeTransform`) is the charge transform of the unit charge of the countable skeleton
(`Skeleton.toCountableSkeleton`) under the rows read in `[0, ∞]`, and the tree total of the table
`Q(p|R)·x`; at the unit rows it is the counting series. At `x ≥ 0`, where the transform is finite at
every rule, the size-tilt rows `Skeleton.sizeTiltRows` are the unit-charge tilt of the countable
skeleton read in `[0, ∞]`, so the flat law of the countable skeleton is the Boltzmann law
`Skeleton.sizeTiltRows G.unitCharge x` of the finite one; at a proper law the conditioned rows
`Skeleton.extinctionDualRows` agree; and the conditional of a law given the size of the derivation
is the countable conditional. On a productive skeleton preconditioned at the start, at a strictly
positive law, a positive parameter below the wall at the start makes the transform positive and
finite at every rule, which is the hypothesis of the countable size-conditional theorem.

## Main results

* `Skeleton.extinctionVector_mul_toCountableSkeleton`,
  `Skeleton.chargeTransform_unitCharge_toCountableSkeleton` — the size transform of rows `Q ≥ 0`
  at any real `x` is the countable tree total of `Q·x` and the unit-charge transform.
* `Skeleton.countingSeries_toCountableSkeleton` — the countable counting series is the size
  transform of the unit charge; any real `x`.
* `Skeleton.exactCount_toCountableSkeleton` — the countable number of derivations of a size is
  the finite one.
* `Skeleton.chargeTiltRows_unitCharge_toCountableSkeleton` — at `Q ≥ 0`, `x ≥ 0`, with the size
  transform finite at every rule, the unit-charge tilt is the size tilt read in `[0, ∞]`.
* `Skeleton.flatLaw_rows_toCountableSkeleton`, `Skeleton.flatLaw_toCountableSkeleton` — the flat law
  of the countable skeleton at `x ≥ 0`, with the counting series positive and finite at every rule,
  is the finite Boltzmann law (in the second where its rows are proper).
* `Skeleton.extinctionDualRows_toCountableSkeleton` — at a proper law, the conditioned rows
  agree.
* `Skeleton.sizeConditional_toCountable` — at `Q ≥ 0`, the conditional mass of a derivation
  given its size is the countable one.
* `Skeleton.chargeTransform_unitCharge_toCountableSkeleton_ne_zero_and_ne_top` — on a productive
  skeleton preconditioned at `s`, at a strictly positive law, `0 < x` below the wall at `s` makes
  the transform positive and finite at every rule.
* An `example` derives the conclusion of
  `Skeleton.withinSize_conditional_sizeTiltRows_and_extinctionDualRows` from
  `CountableSkeleton.sizeConditional_chargeTiltRows_unitCharge_and_extinctionDualRows` on a
  productive skeleton preconditioned at the start, at a strictly positive proper
  law; the finite theorem holds at every proper law (with a positive mass at the size), the
  `example` carries no hypothesis on that mass.

## Modeling decisions

* **Rows and parameters read in `[0, ∞]`.** Real rows and the real parameter enter by
  `ENNReal.ofReal`; a negative parameter reads as `0` on both sides. The size-tilt rows read the
  transforms through `toReal`, so they agree with the countable tilt where the transforms are
  finite; the row identity carries that hypothesis (a junk-value mismatch: an infinite transform
  is `0` after `toReal`).
* **The conditional.** The finite conditional of a table given size `n` is
  `ofReal (τ.prob f) / G.strataSum f s n 1`; the countable one divides the mass by the series of
  the masses of size `n`, as in the countable size-conditional theorem.

## Scope

* The identities for the size-tilt rows assume the size transform finite at every rule; the
  countable flat law is stated at a counting series positive and finite at every rule.
* The finite size-conditional theorem
  (`Skeleton.withinSize_conditional_sizeTiltRows_and_extinctionDualRows`) holds at every proper
  law (with a positive mass at the size); the `example` derives its conclusion only on a productive
  skeleton preconditioned at the start, at a strictly positive law, the hypotheses under which
  it reads the countable size-conditional theorem; at other laws only the finite theorem is
  stated.
* Both the finite and the countable theories stand on their own proofs; this module joins them and
  replaces neither.

## Tags

countable skeleton, finite skeleton, size transform, counting series, flat law, Boltzmann law,
size tilt, size-conditioned law
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The size transform and the counting series -/

/-- **The size transform is a countable tree total**: at rows `Q ≥ 0`, the tree total
of the countable skeleton under the table `Q(p|R)·x` read in `[0, ∞]` is the size transform. -/
theorem extinctionVector_mul_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (x : ℝ) (R : V) :
    (G.toCountableSkeleton).extinctionVector
        (fun R p => ENNReal.ofReal (Q R p) * ENNReal.ofReal x) R =
      BranchingGap.sizeTransform G Q x R := by
  rw [← CountableSkeleton.tsum_derivMass, ← tsum_toCountable, BranchingGap.sizeTransform]
  refine tsum_congr fun τ => ?_
  rw [CountableSkeleton.derivMass_mul (G := G.toCountableSkeleton)
      (fun R p => ENNReal.ofReal (Q R p)) (fun _ _ => ENNReal.ofReal x),
    derivMass_toCountable hQ,
    CountableSkeleton.derivMass_const, nodeCount_toCountable, mul_comm]

/-- **The size transform is the unit-charge transform**: at rows `Q ≥ 0`, the charge transform of
the unit charge of the countable skeleton at `x` read in `[0, ∞]` is the size transform. -/
theorem chargeTransform_unitCharge_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (x : ℝ) (R : V) :
    (G.toCountableSkeleton).chargeTransform (G.toCountableSkeleton).unitCharge
        (fun R p => ENNReal.ofReal (Q R p)) (ENNReal.ofReal x) R =
      BranchingGap.sizeTransform G Q x R := by
  rw [CountableSkeleton.chargeTransform_eq_extinctionVector,
    ← extinctionVector_mul_toCountableSkeleton hQ]
  simp only [CountableSkeleton.unitCharge, NNReal.coe_one, ENNReal.rpow_one]

/-- **The counting series is the size transform of the unit charge**: the countable counting series
at `x` read in `[0, ∞]` is the size transform of the unit rows. -/
theorem countingSeries_toCountableSkeleton (x : ℝ) (R : V) :
    (G.toCountableSkeleton).countingSeries (ENNReal.ofReal x) R =
      BranchingGap.sizeTransform G G.unitCharge x R := by
  rw [← extinctionVector_mul_toCountableSkeleton (Q := G.unitCharge) (fun _ _ => zero_le_one)
    x R]
  simp only [CountableSkeleton.countingSeries, unitCharge, ENNReal.ofReal_one, one_mul]

/-- **The number of derivations of a size is carried**: the countable count of the derivations
from `R` with `n` nodes is the finite count. -/
theorem exactCount_toCountableSkeleton (R : V) (n : ℕ) :
    (G.toCountableSkeleton).exactCount R n = DerivationSizeCount.exactCount G R n := by
  rw [CountableSkeleton.exactCount, ← tsum_toCountable]
  simp_rw [nodeCount_toCountable]
  have h := tsum_subtype {τ : G.Derivation R | DerivationLaw.nodeCount τ = n}
    fun _ => (1 : ℝ≥0∞)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq] at h
  rw [DerivationSizeCount.exactCount, ← h, ENNReal.tsum_one]
  exact congrArg (fun k : ℕ∞ => (k : ℝ≥0∞))
    (ENat.card_eq_coe_natCard {τ : G.Derivation R // DerivationLaw.nodeCount τ = n})

/-! ### The size-tilt rows, the flat law and the conditioned rows -/

/-- **The conditioned rows of the table `Q·x` are the size-tilt rows**: at rows `Q ≥ 0` and
`x ≥ 0`, with the size transform finite at every rule, the conditioned rows of the countable
skeleton under the table `Q(p|R)·x` read in `[0, ∞]` are the size-tilt rows read in `[0, ∞]`. -/
theorem extinctionDualRows_mul_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {x : ℝ} (hx : 0 ≤ x)
    (hfin : ∀ S, BranchingGap.sizeTransform G Q x S ≠ ⊤) (R : V) (p : G.Production R) :
    (G.toCountableSkeleton).extinctionDualRows
        (fun R p => ENNReal.ofReal (Q R p) * ENNReal.ofReal x) R p =
      ENNReal.ofReal (G.sizeTiltRows Q x R p) := by
  by_cases h0 : BranchingGap.sizeTransform G Q x R = 0
  · rw [CountableSkeleton.extinctionDualRows_eq_zero_of_extinctionVector_eq_zero _
      ((extinctionVector_mul_toCountableSkeleton hQ x R).trans h0), sizeTiltRows_apply, h0,
      ENNReal.toReal_zero, div_zero, ENNReal.ofReal_zero]
  have hpos : 0 < (BranchingGap.sizeTransform G Q x R).toReal :=
    ENNReal.toReal_pos h0 (hfin R)
  have hnum : 0 ≤ Q R p * x * ∏ S, (BranchingGap.sizeTransform G Q x S).toReal ^ G.mult R p S :=
    mul_nonneg (mul_nonneg (hQ R p) hx) (Finset.prod_nonneg fun S _ => by positivity)
  rw [CountableSkeleton.extinctionDualRows_apply, sizeTiltRows_apply,
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal (hfin R),
    ENNReal.ofReal_mul (mul_nonneg (hQ R p) hx), ENNReal.ofReal_mul (hQ R p),
    ENNReal.ofReal_prod_of_nonneg fun S _ => by positivity,
    Finsupp.prod_fintype _ _ fun S => pow_zero _]
  simp only [extinctionVector_mul_toCountableSkeleton hQ x]
  congr 2
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin S)]
  rfl

/-- **The unit-charge tilt is the size tilt**: at rows `Q ≥ 0` and `x ≥ 0`, with the size
transform finite at every rule, the unit-charge tilt of the countable skeleton at `x` read in
`[0, ∞]` is the size tilt read in `[0, ∞]`. -/
theorem chargeTiltRows_unitCharge_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {x : ℝ} (hx : 0 ≤ x)
    (hfin : ∀ S, BranchingGap.sizeTransform G Q x S ≠ ⊤) :
    (G.toCountableSkeleton).chargeTiltRows (G.toCountableSkeleton).unitCharge
        (fun R p => ENNReal.ofReal (Q R p)) (ENNReal.ofReal x) =
      fun R p => ENNReal.ofReal (G.sizeTiltRows Q x R p) := by
  rw [CountableSkeleton.chargeTiltRows_eq_extinctionDualRows]
  funext R p
  rw [← extinctionDualRows_mul_toCountableSkeleton hQ hx hfin R p]
  simp only [CountableSkeleton.unitCharge, NNReal.coe_one, ENNReal.rpow_one]

/-- **The flat law is the Boltzmann law**: at `x ≥ 0` with the counting series positive and finite
at every rule, the rows of the flat law of the countable skeleton at `x` read in `[0, ∞]` are the
size-tilt rows of the unit charge read in `[0, ∞]`. -/
theorem flatLaw_rows_toCountableSkeleton {x : ℝ} (hx : 0 ≤ x)
    (h0 : ∀ R, (G.toCountableSkeleton).countingSeries (ENNReal.ofReal x) R ≠ 0)
    (htop : ∀ R, (G.toCountableSkeleton).countingSeries (ENNReal.ofReal x) R ≠ ⊤) :
    ((G.toCountableSkeleton).flatLaw (ENNReal.ofReal x) h0 htop).rows =
      fun R p => ENNReal.ofReal (G.sizeTiltRows G.unitCharge x R p) := by
  funext R p
  have hfin : ∀ S, BranchingGap.sizeTransform G G.unitCharge x S ≠ ⊤ := fun S =>
    countingSeries_toCountableSkeleton x S ▸ htop S
  rw [← extinctionDualRows_mul_toCountableSkeleton (Q := G.unitCharge)
    (fun _ _ => zero_le_one) hx hfin R p]
  simp only [unitCharge, ENNReal.ofReal_one, one_mul]
  rfl

/-- **The flat law is the countable law of the Boltzmann rows**: at `x ≥ 0` with the counting series
positive and finite at every rule, the flat law of the countable skeleton at `x` read in `[0, ∞]` is
the passage of the size-tilt rows of the unit charge, where those rows are a proper law. -/
theorem flatLaw_toCountableSkeleton {x : ℝ} (hx : 0 ≤ x)
    (h0 : ∀ R, (G.toCountableSkeleton).countingSeries (ENNReal.ofReal x) R ≠ 0)
    (htop : ∀ R, (G.toCountableSkeleton).countingSeries (ENNReal.ofReal x) R ≠ ⊤)
    (hP : G.IsProperLaw (G.sizeTiltRows G.unitCharge x)) :
    (G.toCountableSkeleton).flatLaw (ENNReal.ofReal x) h0 htop =
      G.toProperLaw (G.sizeTiltRows G.unitCharge x) hP :=
  CountableSkeleton.ProperLaw.rows_injective (flatLaw_rows_toCountableSkeleton hx h0 htop)

/-- **The conditioned rows agree**: at a proper law `Q`, the conditioned rows of the countable
skeleton under the rows read in `[0, ∞]` are the finite conditioned rows read in `[0, ∞]`. -/
theorem extinctionDualRows_toCountableSkeleton {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (R : V) (p : G.Production R) :
    (G.toCountableSkeleton).extinctionDualRows (fun R p => ENNReal.ofReal (Q R p)) R p =
      ENNReal.ofReal (G.extinctionDualRows Q R p) := by
  have hq := extinctionVector_toCountableSkeleton hQ
  have hI := extinctionVector_mem_Icc hQ
  by_cases h0 : G.extinctionVector Q R = 0
  · rw [CountableSkeleton.extinctionDualRows_eq_zero_of_extinctionVector_eq_zero _
      (by rw [hq]; simp only [h0, ENNReal.ofReal_zero]), extinctionDualRows_apply, h0, div_zero,
      ENNReal.ofReal_zero]
  have hpos : 0 < G.extinctionVector Q R := lt_of_le_of_ne (hI R).1 (Ne.symm h0)
  rw [CountableSkeleton.extinctionDualRows_apply, extinctionDualRows_apply, hq,
    ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_mul (hQ.1 R p), ENNReal.ofReal_prod_of_nonneg fun S _ => by
      have := (hI S).1; positivity,
    Finsupp.prod_fintype _ _ fun S => pow_zero _]
  congr 2
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [ENNReal.ofReal_pow (hI S).1]
  rfl

/-! ### The size-conditioned law -/

/-- **The size-conditioned mass is carried**: at rows `Q ≥ 0`, the conditional mass of a
derivation given its size `n`, `Q(τ)/Q(Der_n(s))`, is the countable conditional mass of its
passage. -/
theorem sizeConditional_toCountable {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {s : V} (n : ℕ) (τ : G.Derivation s) :
    ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1 =
      (G.toCountableSkeleton).derivMass (fun R p => ENNReal.ofReal (Q R p)) (τ.toCountable) /
        ∑' σ : (G.toCountableSkeleton).Derivation s, if σ.nodeCount = n then
          (G.toCountableSkeleton).derivMass (fun R p => ENNReal.ofReal (Q R p)) σ else 0 := by
  rw [derivMass_toCountable hQ, ← strataSum_toCountableSkeleton hQ,
    CountableSkeleton.strataSum]
  simp only [ENNReal.rpow_one]

/-- **Below the wall at the start the transform is positive and finite at every rule**: on a
productive skeleton preconditioned at `s`, at strictly positive rows, a parameter
`0 < x` below the wall at `s` makes the unit-charge transform of the countable skeleton positive
and finite at every rule. -/
theorem chargeTransform_unitCharge_toCountableSkeleton_ne_zero_and_ne_top
    (hprod : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {x : ℝ} (hx : 0 < x) (hxs : ENNReal.ofReal x < G.sizeWall Q s)
    (R : V) :
    (G.toCountableSkeleton).chargeTransform (G.toCountableSkeleton).unitCharge
        (fun R p => ENNReal.ofReal (Q R p)) (ENNReal.ofReal x) R ≠ 0 ∧
      (G.toCountableSkeleton).chargeTransform (G.toCountableSkeleton).unitCharge
        (fun R p => ENNReal.ofReal (Q R p)) (ENNReal.ofReal x) R ≠ ⊤ := by
  rw [chargeTransform_unitCharge_toCountableSkeleton fun R p => (hQ R p).le]
  exact ⟨(BranchingGap.sizeTransform_pos hprod hQ hx R).ne',
    sizeTransform_ne_top_of_lt_sizeWall_of_isPositiveLaw hprod hpre hQ hx hxs R⟩

/-- The size-conditioned law of a finite law, read from the countable theorem: the conclusion of
`Skeleton.withinSize_conditional_sizeTiltRows_and_extinctionDualRows`, adding a productive
skeleton preconditioned at `s` and a strictly positive law: the conditional given
the size is that of the size tilt below the wall at `s` and that of the conditioned rows. -/
example (hprod : G.Productive) {s : V} (hpre : G.IsPreconditioned s)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (n : ℕ) :
    (∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall Q s →
      ∀ τ : G.Derivation s, DerivationLaw.nodeCount τ = n →
        ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1 =
          ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) / G.strataSum (G.sizeTiltRows Q x) s n 1) ∧
    ∀ τ : G.Derivation s, DerivationLaw.nodeCount τ = n →
      ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1 =
        ENNReal.ofReal (τ.prob (G.extinctionDualRows Q)) /
          G.strataSum (G.extinctionDualRows Q) s n 1 := by
  have hc := fun (τ : G.Derivation s) (hτ : DerivationLaw.nodeCount τ = n) =>
    CountableSkeleton.sizeConditional_chargeTiltRows_unitCharge_and_extinctionDualRows
      (G.toProperLaw Q hQ) n (τ := τ.toCountable) (by rw [nodeCount_toCountable, hτ])
  refine ⟨fun x hx hxs τ hτ => ?_, fun τ hτ => ?_⟩
  · have hS := chargeTransform_unitCharge_toCountableSkeleton_ne_zero_and_ne_top hprod hpre
      hQpos hx hxs
    have h := (hc τ hτ).1 _ (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
      (fun S => (hS S).1) (fun S => (hS S).2)
    rw [rows_toProperLaw hQ, chargeTiltRows_unitCharge_toCountableSkeleton hQ.1 hx.le fun S =>
      chargeTransform_unitCharge_toCountableSkeleton hQ.1 x S ▸ (hS S).2] at h
    rw [sizeConditional_toCountable hQ.1, sizeConditional_toCountable
      (sizeTiltRows_nonneg hQ.1 hx.le)]
    exact h
  · have h := (hc τ hτ).2
    rw [rows_toProperLaw hQ, show (G.toCountableSkeleton).extinctionDualRows
      (fun R p => ENNReal.ofReal (Q R p)) = fun R p => ENNReal.ofReal (G.extinctionDualRows Q R p)
      from funext fun R => funext (extinctionDualRows_toCountableSkeleton hQ R)] at h
    have hI := extinctionVector_mem_Icc hQ
    rw [sizeConditional_toCountable hQ.1,
      sizeConditional_toCountable (Q := G.extinctionDualRows Q) fun R p => div_nonneg
        (mul_nonneg (hQ.1 R p) (Finset.prod_nonneg fun S _ => pow_nonneg (hI S).1 _)) (hI R).1]
    exact h

end Skeleton

end PricedGrammars

end

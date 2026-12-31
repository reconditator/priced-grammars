/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm
public import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
public import PricedGrammars.DerivationLaw.Census.CensusJacobianRay
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Pricing.EscortRows
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.ERealExpLog
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.DerivationLaw.Collision.PoweredEscort
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobianInstances
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The dressed matrix of the powered census system

Fix rows `Q` on a skeleton and an order `β ≥ 0`, and give every production the
coefficient `a(p) = Q(p|R)^β`. The powered census system at a size variable `z` is `Z = T_z(Z)` with
`T_z(Z)(R) = Σ_p a(p)·z·Π_S Z(S)^{c_p(S)}` (`Skeleton.tiltOp`); its least solution is the
Kleene limit `Skeleton.tiltStar`, and the **dressed matrix** `D(z)` is the system's Jacobian
there (`Skeleton.tiltJacobian`). This file ties `D(z)` to the pressure `𝒫(β)` of the rows: the
generating series of the stratum sums at `z` is the size transform of `a`, a finite post-fixed
point of `T_z` bounds that series, so `z ≤ e^{−𝒫(β)}`; strictly below `e^{−𝒫(β)}` the series is
finite, its real reading solves the system, and a first-order convexity comparison with a larger
value of the size variable makes `D(z)` subcritical. At an admissible grammar priced by a share
vector the three together give the dressed reading of the census radius.

## Main results

* `Skeleton.tiltStar_eq_toReal_sizeTransform` — at nonnegative coefficients and `z ≥ 0`,
  where the size transform is finite at every rule, the Kleene limit is its real reading.
* `Skeleton.ofReal_le_exp_neg_pressure_of_postfixed` — at nonnegative rows, `β ≥ 0` and
  `z > 0`, a finite nonnegative post-fixed point of the powered census system gives
  `z ≤ e^{−𝒫(β)}`, from any start rule.
* `Skeleton.sizeTransform_ne_top_of_lt_exp_neg_pressure` — at nonnegative rows, `β ≥ 0` and
  `0 < z < e^{−𝒫(β)}`, the size transform of the powered rows is finite at the start.
* `Skeleton.spectralRadius_tiltJacobian_tiltStar_lt_one` — on a productive grammar,
  at strictly positive coefficients, if the size transform at `z'` is finite at every rule,
  then `D(z)` has spectral radius below one for every `0 < z < z'`.
* `Skeleton.spectralRadius_tiltJacobian_eq_iSup_sccClass`,
  `Skeleton.isLUB_exp_neg_pressure_tiltJacobian`,
  `Skeleton.tiltJacobian_mul_poweredSum_eq_escort` — at an admissible grammar, a share vector
  and its solved charges, with `P` the pricing output and `β ≥ 0`: the radius of `D(z)` is the
  supremum of the radii of its strongly connected component blocks (every `z > 0`); `e^{−𝒫(β)}` is
  the least upper bound of the `z > 0` with a finite nonnegative post-fixed point and `ρ(D(z)) < 1`;
  and where the powered sum `Y_β` is finite at the start,
  `D(1)(R,S)·Y_β(S) = Y_β(R)·M_esc(R,S)` for the escort's mean matrix `M_esc`.

## Modeling decisions

* The coefficients are `a = P^β` with `Real.rpow`, the pressure is `Skeleton.pressure` in
  `EReal` and `e^{−𝒫}` is `EReal.exp` in `ℝ≥0∞`; values of the size variable
  enter through `ENNReal.ofReal`. An
  acyclic reach (`𝒫 = ⊥`) makes `e^{−𝒫} = ⊤`, and the least-upper-bound statement then says the
  set is unbounded.
* "The solution is finite at `z`" is read as the existence of a finite nonnegative post-fixed
  point of `T_z`; the Kleene limit `tiltStar` is a real supremum and carries a junk value where
  the iterates are unbounded, which is why the post-fixed point is part of the set.
* The size transform `BranchingGap.sizeTransform` is the bridge between the real system and the
  stratum sums; the tree-sum identities of `TreeTotalReal` and `TreeTotalJacobian` carry the
  size variable as a factor of the coefficients (`tiltOp_mul_one`, `tiltJacobian_mul_one`).
* The component blocks are `Matrix.blockOn` of `Matrix.sccClass`; radii are `spectralRadius ℂ` of
  the complexified matrix.
* The rows are only read: `P` is the pricing output of the charge, the share vector and its
  solved charges.

## Scope

* The pressure bounds hold at nonnegative rows and `β ≥ 0`; the subcriticality of `D(z)` and the
  main theorem use strictly positive coefficients, a productive grammar and (for the
  main theorem) preconditioning at the start, all supplied by admissibility.
* Nothing is claimed at `z = e^{−𝒫(β)}` itself: neither that the series is finite there nor that
  `D(z)` is critical.
* The escort similarity is stated entrywise and only where `Y_β` is finite at the start.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open BranchingGap DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The Kleene limit is the real reading of the size transform** wherever the size transform is
finite at every rule. Here the coefficients `a` and the size variable `z` are nonnegative. -/
theorem tiltStar_eq_toReal_sizeTransform {a : G.ProdFun} (ha : ∀ R p, 0 ≤ a R p) {z : ℝ}
    (hz : 0 ≤ z) (hfin : ∀ S, sizeTransform G a z S ≠ ⊤) (R : V) :
    G.tiltStar a z R = (sizeTransform G a z R).toReal := by
  have hc : ∀ T (p : G.Production T), 0 ≤ z * a T p := fun T p => mul_nonneg hz (ha T p)
  have hfin' : ∀ S, TreeSystem.treeTotal (fun T p => ENNReal.ofReal (z * a T p)) S ≠ ⊤ := by
    intro S
    rw [← TreeSystem.sizeTransform_eq_treeTotal a ha hz]
    exact hfin S
  rw [TreeSystem.sizeTransform_eq_treeTotal a ha hz, TreeSystem.toReal_treeTotal_ofReal _ hc hfin',
    weightedTreeStar_eq_tiltStar_one]
  unfold tiltStar
  rw [tiltOp_mul_one]

/-- **The real reading of a finite size transform solves the tilt system.** Here the coefficients
`a` and the size variable `z` are nonnegative, and the transform is finite at every rule. -/
theorem tiltOp_toReal_sizeTransform {a : G.ProdFun} (ha : ∀ R p, 0 ≤ a R p) {z : ℝ}
    (hz : 0 ≤ z) (hfin : ∀ S, sizeTransform G a z S ≠ ⊤) (R : V) :
    G.tiltOp a z (fun S => (sizeTransform G a z S).toReal) R =
      (sizeTransform G a z R).toReal := by
  have hc : ∀ T (p : G.Production T), 0 ≤ z * a T p := fun T p => mul_nonneg hz (ha T p)
  have hfin' : ∀ S, TreeSystem.treeTotal (fun T p => ENNReal.ofReal (z * a T p)) S ≠ ⊤ := by
    intro S
    rw [← TreeSystem.sizeTransform_eq_treeTotal a ha hz]
    exact hfin S
  have h := TreeSystem.weightedTreeOp_toReal_treeTotal _ (fun T p => ENNReal.ofReal_ne_top) hfin' R
  have hw : (fun T (p : G.Production T) => (ENNReal.ofReal (z * a T p)).toReal) =
      fun T p => z * a T p := by
    funext T p
    exact ENNReal.toReal_ofReal (hc T p)
  simp only [hw, weightedTreeOp_eq_tiltOp_one, tiltOp_mul_one] at h
  simp only [TreeSystem.sizeTransform_eq_treeTotal a ha hz]
  exact h

/-- A finite nonnegative post-fixed point of the tilt system bounds the size transform, which is
therefore finite at every rule. Here the coefficients `a` and the size variable `z` are nonnegative.
-/
theorem sizeTransform_ne_top_of_postfixed {a : G.ProdFun} (ha : ∀ R p, 0 ≤ a R p) {z : ℝ}
    (hz : 0 ≤ z) {Z : V → ℝ} (hZ0 : ∀ S, 0 ≤ Z S) (hZ : ∀ R, G.tiltOp a z Z R ≤ Z R)
    (R : V) : sizeTransform G a z R ≠ ⊤ := by
  have hc : ∀ T (p : G.Production T), 0 ≤ z * a T p := fun T p => mul_nonneg hz (ha T p)
  rw [TreeSystem.sizeTransform_eq_treeTotal a ha hz]
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (TreeSystem.treeTotal_ofReal_le_ofReal_of_postfixed _ hc hZ0 (fun R => ?_) R)
  rw [weightedTreeOp_eq_tiltOp_one, tiltOp_mul_one]
  exact hZ R

/-- **A post-fixed point at `z` puts `z` below the census radius**: at nonnegative rows, a
nonnegative order and `z > 0`, a finite nonnegative post-fixed point of the powered census system
at `z` gives `z ≤ e^{−𝒫(β)}`. -/
theorem ofReal_le_exp_neg_pressure_of_postfixed {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {β : ℝ} (hβ : 0 ≤ β) {z : ℝ} (hz : 0 < z) {Z : V → ℝ} (hZ0 : ∀ S, 0 ≤ Z S)
    (hZ : ∀ R, G.tiltOp (fun R p => Q R p ^ β) z Z R ≤ Z R) (s : V) :
    ENNReal.ofReal z ≤ EReal.exp (-G.pressure Q s β) := by
  have ha : ∀ R (p : G.Production R), 0 ≤ Q R p ^ β := fun R p => Real.rpow_nonneg (hQ R p) β
  have hfin := sizeTransform_ne_top_of_postfixed ha hz.le hZ0 hZ s
  rw [sizeTransform_rpow_eq_tsum_strataSum hQ hβ] at hfin
  have h := ExpGrowth.expGrowthSup_le_zero_of_tsum_ne_top hfin
  rw [ExpGrowth.expGrowthSup_mul_pow (ENNReal.ofReal_pos.2 hz).ne'
    ENNReal.ofReal_ne_top] at h
  exact ENNReal.ofReal_le_exp_neg_of_log_add_nonpos hz h

/-- **Strictly below the census radius the size transform is finite** from the start: at
nonnegative rows, a nonnegative order and `0 < z` with `z < e^{−𝒫(β)}`. -/
theorem sizeTransform_ne_top_of_lt_exp_neg_pressure {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {β : ℝ} (hβ : 0 ≤ β) {z : ℝ} (hz : 0 < z) {s : V}
    (hlt : ENNReal.ofReal z < EReal.exp (-G.pressure Q s β)) :
    sizeTransform G (fun R p => Q R p ^ β) z s ≠ ⊤ := by
  rw [sizeTransform_rpow_eq_tsum_strataSum hQ hβ]
  refine ExpGrowth.tsum_ne_top_of_expGrowthSup_neg (fun n => ENNReal.mul_ne_top
    (strataSum_ne_top_of_nonneg Q s n hβ) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ?_
  rw [ExpGrowth.expGrowthSup_mul_pow (ENNReal.ofReal_pos.2 hz).ne'
    ENNReal.ofReal_ne_top]
  exact ENNReal.log_add_neg_of_lt_exp_neg hz hlt

/-- The tilt Jacobian at the Kleene limit has nonnegative entries, at nonnegative coefficients and
a nonnegative size variable. -/
theorem tiltJacobian_tiltStar_nonneg {a : G.ProdFun} (ha : ∀ R p, 0 ≤ a R p) {z : ℝ}
    (hz : 0 ≤ z) (R S : V) : 0 ≤ Skeleton.tiltJacobian G a z (G.tiltStar a z) R S := by
  rw [← CensusJacobianRay.censusJacobian_eq_tiltJacobian]
  exact Skeleton.censusJacobian_nonneg G ha hz (tiltStar_nonneg_of_nonneg ha hz) R S

/-- On a grammar the tilt operator is linear in the size variable. -/
theorem tiltOp_eq_div_mul_tiltOp (a : G.ProdFun) {z' : ℝ} (hz' : z' ≠ 0)
    (z : ℝ) (Y : V → ℝ) (R : V) : G.tiltOp a z Y R = z / z' * G.tiltOp a z' Y R := by
  unfold tiltOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  field_simp

/-- **Strictly inside a finite size transform the dressed matrix is subcritical.** On a productive
grammar, at strictly positive coefficients, if the size transform at `z'` is finite at
every rule, then for every `0 < z < z'` the tilt Jacobian at the Kleene limit at `z` has spectral
radius below one. The proof is a first-order convexity comparison of the two solutions. -/
theorem spectralRadius_tiltJacobian_tiltStar_lt_one [DecidableEq V] [Nonempty V]
    (hprod : G.Productive) {a : G.ProdFun} (ha : ∀ R p, 0 < a R p) {z z' : ℝ}
    (hz : 0 < z) (hzz : z < z') (hfin : ∀ R, sizeTransform G a z' R ≠ ⊤) :
    spectralRadius ℂ ((Skeleton.tiltJacobian G a z (G.tiltStar a z)).map Complex.ofReal)
      < 1 := by
  have ha0 : ∀ R (p : G.Production R), 0 ≤ a R p := fun R p => (ha R p).le
  have hz' : 0 < z' := hz.trans hzz
  have hfinz : ∀ R, sizeTransform G a z R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (hfin R) (sizeTransform_mono G a hzz.le R)
  set Y' : V → ℝ := fun S => (sizeTransform G a z' S).toReal with hY'
  set Y : V → ℝ := G.tiltStar a z with hYdef
  have hY : ∀ S, Y S = (sizeTransform G a z S).toReal :=
    tiltStar_eq_toReal_sizeTransform ha0 hz.le hfinz
  have hYpos : ∀ S, 0 < Y S := fun S => by
    rw [hY]
    exact ENNReal.toReal_pos (sizeTransform_pos hprod ha hz S).ne' (hfinz S)
  have hYle : ∀ S, Y S ≤ Y' S := fun S => by
    rw [hY]
    exact ENNReal.toReal_mono (hfin S) (sizeTransform_mono G a hzz.le S)
  have hfixY : ∀ R, G.tiltOp a z Y R = Y R := by
    have h := tiltOp_toReal_sizeTransform ha0 hz.le hfinz
    have hfun : Y = fun S => (sizeTransform G a z S).toReal := funext hY
    intro R
    rw [hfun]
    exact h R
  have hfixY' : ∀ R, G.tiltOp a z' Y' R = Y' R := tiltOp_toReal_sizeTransform ha0 hz'.le hfin
  have hc : ∀ T (p : G.Production T), 0 ≤ z * a T p := fun T p => mul_nonneg hz.le (ha0 T p)
  have hw : (fun T (p : G.Production T) => (ENNReal.ofReal (z * a T p)).toReal) =
      fun T p => z * a T p := by
    funext T p
    exact ENNReal.toReal_ofReal (hc T p)
  set D := Skeleton.tiltJacobian G a z Y with hD
  have hJ : TreeSystem.treeJacobian (fun T p => ENNReal.ofReal (z * a T p)) Y = D := by
    rw [← TreeSystem.censusJacobian_toReal_eq_treeJacobian _ hYpos, hw,
      CensusJacobianRay.censusJacobian_eq_tiltJacobian, tiltJacobian_mul_one]
  have hconv : ∀ R, D.mulVec (Y' - Y) R ≤ z / z' * Y' R - Y R := by
    intro R
    have h := TreeSystem.weightedTreeOp_add_treeJacobian_mulVec_le
      (fun T p => ENNReal.ofReal (z * a T p)) (fun S => (hYpos S).le) hYle R
    rw [hw, hJ, weightedTreeOp_eq_tiltOp_one, weightedTreeOp_eq_tiltOp_one, tiltOp_mul_one,
      hfixY, tiltOp_eq_div_mul_tiltOp a hz'.ne' z Y' R, hfixY'] at h
    linarith
  have hDnn : ∀ R S, 0 ≤ D R S := tiltJacobian_tiltStar_nonneg ha0 hz.le
  have hu0 : ∀ R, 0 ≤ (Y' - Y) R := fun R => by
    simp only [Pi.sub_apply]
    linarith [hYle R]
  have hDu0 : ∀ R, 0 ≤ D.mulVec (Y' - Y) R := fun R =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hDnn R S) (hu0 S)
  have hq : 0 < 1 - z / z' := by
    rw [sub_pos, div_lt_one hz']
    exact hzz
  refine (Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt hDnn).2 ⟨Y' - Y, fun R => ?_,
    fun R => ?_⟩
  · have h1 := hconv R
    have h2 := hDu0 R
    have h3 : 0 < Y' R := (hYpos R).trans_le (hYle R)
    simp only [Pi.sub_apply]
    nlinarith
  · have h1 := hconv R
    have h3 : 0 < Y' R := (hYpos R).trans_le (hYle R)
    simp only [Pi.sub_apply] at h1 ⊢
    nlinarith

/-- **The radius of the dressed matrix is that of its component blocks.** At an admissible grammar,
a share vector and its solved charges `Γ`, with `P` the pricing output and `a(p) = P(p|R)^β`: for
every `z > 0` the radius of the Jacobian `D(z)` of the powered census system at its Kleene limit
is the largest radius of its strongly connected component blocks. -/
theorem spectralRadius_tiltJacobian_eq_iSup_sccClass [DecidableEq V] {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (β : ℝ) :
    let a : G.ProdFun := fun R p => G.pricingOutput γ m Γ R p ^ β
    let D : ℝ → Matrix V V ℝ := fun z => Skeleton.tiltJacobian G a z (G.tiltStar a z)
    ∀ z : ℝ, 0 < z → spectralRadius ℂ ((D z).map Complex.ofReal) =
      ⨆ x : V, spectralRadius ℂ (((D z).blockOn ((D z).sccClass x)).map Complex.ofReal) := by
  intro a D z hz
  have hP : ∀ R p, 0 < G.pricingOutput γ m Γ R p :=
    UnnormalizedSharePricing.pricingOutput_pos hadm.charge_pos hm.1 hΓ
  have ha0 : ∀ R p, 0 ≤ a R p := fun R p => (Real.rpow_pos_of_pos (hP R p) β).le
  have : Nonempty V := ⟨s⟩
  exact Matrix.spectralRadius_eq_iSup_sccClass (tiltJacobian_tiltStar_nonneg ha0 hz.le)

/-- **The pressure is read off the dressed matrix.** At an admissible grammar, a share vector and
its solved charges `Γ`, with `P` the pricing output, `a(p) = P(p|R)^β` at an order `β ≥ 0` and
`D(z)` the Jacobian of the powered census system at its Kleene limit: `e^{−𝒫(β)}` is the least
upper bound of the values of the size variable `z > 0` at which the system has a finite nonnegative
post-fixed point and `D(z)` is subcritical. -/
theorem isLUB_exp_neg_pressure_tiltJacobian [DecidableEq V] {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (β : ℝ) (hβ : 0 ≤ β) :
    let a : G.ProdFun := fun R p => G.pricingOutput γ m Γ R p ^ β
    let D : ℝ → Matrix V V ℝ := fun z => Skeleton.tiltJacobian G a z (G.tiltStar a z)
    IsLUB (ENNReal.ofReal '' {z : ℝ | 0 < z ∧
        (∃ Z : V → ℝ, (∀ S, 0 ≤ Z S) ∧ ∀ R, G.tiltOp a z Z R ≤ Z R) ∧
        spectralRadius ℂ ((D z).map Complex.ofReal) < 1})
      (EReal.exp (-G.pressure (G.pricingOutput γ m Γ) s β)) := by
  intro a D
  have hprod := hadm.productive
  have hpre := hadm.preconditioned
  have hP : ∀ R p, 0 < G.pricingOutput γ m Γ R p :=
    UnnormalizedSharePricing.pricingOutput_pos hadm.charge_pos hm.1 hΓ
  have hP0 : ∀ R p, 0 ≤ G.pricingOutput γ m Γ R p := fun R p => (hP R p).le
  have ha : ∀ R p, 0 < a R p := fun R p => Real.rpow_pos_of_pos (hP R p) β
  have ha0 : ∀ R p, 0 ≤ a R p := fun R p => (ha R p).le
  have hlaw : G.IsPositiveLaw a := ha
  have : Nonempty V := ⟨s⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, ⟨hz, ⟨Z, hZ0, hZ⟩, -⟩, rfl⟩
    exact ofReal_le_exp_neg_pressure_of_postfixed hP0 hβ hz hZ0 hZ s
  · intro b hb
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨z, -, hbz, hzE⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    obtain ⟨z', -, hzz', hz'E⟩ := ENNReal.lt_iff_exists_real_btwn.1 hzE
    have hz : 0 < z := ENNReal.ofReal_pos.1 (bot_le.trans_lt hbz)
    have hzz : z < z' := ((ENNReal.ofReal_lt_ofReal_iff').1 hzz').1
    have hz' : 0 < z' := hz.trans hzz
    have hfin : ∀ R, sizeTransform G a z' R ≠ ⊤ :=
      sizeTransform_ne_top_of_start hprod hpre hlaw hz'
        (sizeTransform_ne_top_of_lt_exp_neg_pressure hP0 hβ hz' hz'E)
    have hmem : z ∈ {z : ℝ | 0 < z ∧
        (∃ Z : V → ℝ, (∀ S, 0 ≤ Z S) ∧ ∀ R, G.tiltOp a z Z R ≤ Z R) ∧
        spectralRadius ℂ ((D z).map Complex.ofReal) < 1} := by
      refine ⟨hz, ⟨fun S => (sizeTransform G a z' S).toReal, fun S => ENNReal.toReal_nonneg,
        fun R => ?_⟩, spectralRadius_tiltJacobian_tiltStar_lt_one hprod ha hz hzz hfin⟩
      exact (G.tiltOp_mono_z ha0 (fun S => ENNReal.toReal_nonneg) hzz.le R).trans
        (tiltOp_toReal_sizeTransform ha0 hz'.le hfin R).le
    exact absurd (hb ⟨z, hmem, rfl⟩) (not_le.2 hbz)

/-- **The dressed matrix at `z = 1` is conjugate to the escort's mean matrix.** At an admissible
grammar, a share vector and its solved charges `Γ`, with `P` the pricing output and
`a(p) = P(p|R)^β` at an order `β ≥ 0`: where the powered sum `Y_β` is finite at the start, the
Jacobian `D(1)` of the powered census system at its Kleene limit satisfies
`D(1)(R,S)·Y_β(S) = Y_β(R)·M_esc(R,S)`, with `M_esc` the escort's mean matrix. -/
theorem tiltJacobian_mul_poweredSum_eq_escort {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (β : ℝ) (hβ : 0 ≤ β) :
    let a : G.ProdFun := fun R p => G.pricingOutput γ m Γ R p ^ β
    let D : ℝ → Matrix V V ℝ := fun z => Skeleton.tiltJacobian G a z (G.tiltStar a z)
    G.poweredSum (G.pricingOutput γ m Γ) β s ≠ ⊤ → ∀ R S : V,
      D 1 R S * (G.poweredSum (G.pricingOutput γ m Γ) β S).toReal =
        (G.poweredSum (G.pricingOutput γ m Γ) β R).toReal *
          G.meanMatrix (escortRows G (G.pricingOutput γ m Γ) β) R S := by
  intro a D
  classical
  have hprod := hadm.productive
  have hpre := hadm.preconditioned
  have hP : ∀ R p, 0 < G.pricingOutput γ m Γ R p :=
    UnnormalizedSharePricing.pricingOutput_pos hadm.charge_pos hm.1 hΓ
  have hP0 : ∀ R p, 0 ≤ G.pricingOutput γ m Γ R p := fun R p => (hP R p).le
  have ha : ∀ R p, 0 < a R p := fun R p => Real.rpow_pos_of_pos (hP R p) β
  have ha0 : ∀ R p, 0 ≤ a R p := fun R p => (ha R p).le
  have hlaw : G.IsPositiveLaw a := ha
  intro hs R S
  have hfin : ∀ T, sizeTransform G a 1 T ≠ ⊤ := by
    refine sizeTransform_ne_top_of_start hprod hpre hlaw one_pos ?_
    rw [sizeTransform_rpow_one hP0 hβ]
    exact hs
  have hY : ∀ T, G.tiltStar a 1 T = (G.poweredSum (G.pricingOutput γ m Γ) β T).toReal := by
    intro T
    rw [tiltStar_eq_toReal_sizeTransform ha0 zero_le_one hfin, sizeTransform_rpow_one hP0 hβ]
  have hYpos : ∀ T, 0 < (G.poweredSum (G.pricingOutput γ m Γ) β T).toReal := by
    intro T
    rw [← hY, tiltStar_eq_toReal_sizeTransform ha0 zero_le_one hfin]
    exact ENNReal.toReal_pos (sizeTransform_pos hprod ha one_pos T).ne' (hfin T)
  have hfun : G.tiltStar a 1 = fun T => (G.poweredSum (G.pricingOutput γ m Γ) β T).toReal :=
    funext hY
  change Skeleton.tiltJacobian G a 1 (G.tiltStar a 1) R S * _ = _
  rw [hfun, ← CensusJacobianRay.censusJacobian_eq_tiltJacobian,
    Skeleton.censusJacobian_eq_tiltMean G hYpos R S, escortRows_def]
  have hne := (hYpos S).ne'
  simp only [tiltMean]
  field_simp
  rfl

end Skeleton

end PricedGrammars

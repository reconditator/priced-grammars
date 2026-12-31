/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.DerivationLaw.Moments.ScoreTransform
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges

/-!
# Instances of the tree total

The tree total `Z_w(R) = Σ_τ Π_{u ∈ τ} w(p_u)` of a coefficient table `w`
(`TreeSystem.treeTotal`) is one object behind several series over the derivations of a grammar.
This module identifies it with the counting series, the normaliser of the size tilt, the
weighted series `Σ_τ Π ω` of a weighted grammar, and the finishing probabilities of a proper law; it
also gives the extended tree operator at a finite table and a finite vector as the extension
of its real-arithmetic value, and reads the visitation of a law at a priced grammar whose output
is that law. Every statement holds on every skeleton.

## Main results

* `TreeSystem.treeStep_eq_ofReal` — for a finite table `w` and a finite vector `Y`, the tree
  operator `T_w(Y)` is the extension of the real tree operator at the real parts.
* `TreeSystem.ofReal_prob_eq_derivFactor` — at nonnegative real rows `ω`, the probability of a
  derivation read in `[0, ∞]` is the product of the extended rows over its nodes;
  `TreeSystem.tsum_ofReal_prob_eq_treeTotal` — so `Σ_τ ω(τ)` is the tree total at the extended rows.
* `TreeSystem.sizeTransform_unitCharge_eq_treeTotal` — the counting series `Σ_τ x^{|τ|}` is the tree
  total at the constant table `x`, at every real `x`.
* `TreeSystem.sizeTransform_eq_treeTotal` — at nonnegative rows `P` and `x ≥ 0`, the size transform
  `Σ_τ x^{|τ|} P(τ)` is the tree total at the table `x · P`, in `[0, ∞]`, including beyond the
  radius of convergence of the size series.
* `TreeSystem.sizeTransform_one_eq_treeTotal` — at nonnegative rows `ω`, the weighted series
  `Σ_τ Π_{u ∈ τ} ω(p_u)` is the tree total at `ω`.
* `TreeSystem.finishProb_eq_treeTotal` — at nonnegative rows `Q`, the total probability of the
  finite derivations from `R` is the tree total at `Q`.
* `Skeleton.generatingMap_eq_weightedTreeOp` — the generating map of the rows is the real tree
  operator at the rows.
* `TreeSystem.ofReal_extinctionVector_eq_treeTotal` — for a proper law `Q`, the finishing
  probability `q_R` (the least fixed point of the generating map) is the tree total at `Q`,
  on every skeleton.
* `LawVisitation.toReal_visits_eq_priced_expectedVisits_of_output_eq` — for a priced grammar
  whose output is a law `Q` of spectral radius below one, the real part of the visitation of
  `Q` is the priced grammar's expected visits.

## Modeling decisions

* Real rows enter the tree total through `ENNReal.ofReal` at every production; the identities
  are stated in `[0, ∞]`, where both sides are genuine values (an infinite series is `∞` on
  both sides), so no finiteness hypothesis is needed for the series identities.
* Only nonnegativity of the rows is assumed where the identity reads nothing else: the
  probability of a derivation `Derivation.prob` is the product of the rows over its nodes, and
  `ENNReal.ofReal` is multiplicative on nonnegative reals.
* The finishing-probability identity holds on every skeleton, read through the real tree
  iteration from zero (`TreeSystem.toReal_treeTotal_eq_iSup_iterate`), whose supremum is the
  extinction vector's.
* The priced-grammar reading takes the identification `P.output = Q` as a hypothesis, so the
  law `Q` stays the subject of the statement.

## Scope

* The size-transform identities are stated at a nonnegative size variable; the counting series is
  stated at every real `x`, where `ENNReal.ofReal` reads a negative `x` as `0` on both sides.
* The finishing-probability identity is stated for proper laws only; for rows that are merely
  nonnegative `TreeSystem.finishProb_eq_treeTotal` still holds, but the extinction vector, a real
  supremum, may carry a junk value and is not compared.
* The visitation reading is stated only under spectral radius below one.

## Tags

tree total, counting series, size transform, partition function, finishing probability
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw PricedGrammars.ScoreTransform

namespace PricedGrammars

namespace TreeSystem

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The tree operator at finite data is real arithmetic**: for a finite table and a finite
vector, `T_w(Y)` is the extension of the real tree operator at the real parts. -/
theorem treeStep_eq_ofReal (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤)
    {Y : V → ℝ≥0∞} (hY : ∀ S, Y S ≠ ⊤) (R : V) :
    treeStep w Y R
      = ENNReal.ofReal
          (weightedTreeOp G (fun T p => (w T p).toReal) (fun S => (Y S).toReal) R) := by
  have e1 : (fun T p => ENNReal.ofReal (w T p).toReal) = w := by
    funext T p
    exact ENNReal.ofReal_toReal (hw T p)
  have e2 : (fun S => ENNReal.ofReal (Y S).toReal) = Y := by
    funext S
    exact ENNReal.ofReal_toReal (hY S)
  have h := treeStep_ofReal (fun T p => (w T p).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (b := fun S => (Y S).toReal) (fun _ => ENNReal.toReal_nonneg) R
  rwa [e1, e2] at h

/-- **The probability of a derivation, read in `[0, ∞]`**: at nonnegative rows `ω` it is the
product of the extended rows over the derivation's nodes. -/
theorem ofReal_prob_eq_derivFactor (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) :
    ∀ {R : V} (τ : G.Derivation R),
      ENNReal.ofReal (τ.prob ω) = derivFactor (fun T p => ENNReal.ofReal (ω T p)) τ
  | R, .node p ch => by
      rw [Skeleton.Derivation.prob_node, derivFactor_node, ENNReal.ofReal_mul (hω R p),
        ENNReal.ofReal_prod_of_nonneg fun c _ =>
          Skeleton.Derivation.prob_nonneg hω (ch c.1 c.2)]
      exact congrArg _ (Finset.prod_congr rfl fun c _ => ofReal_prob_eq_derivFactor ω hω _)

/-- **The total probability of the derivations is a tree total**: at nonnegative rows `ω`,
`Σ_τ ω(τ)` over the derivations from `R` is the tree total at the extended rows. -/
theorem tsum_ofReal_prob_eq_treeTotal (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (R : V) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob ω)
      = treeTotal (fun T p => ENNReal.ofReal (ω T p)) R :=
  tsum_congr fun τ => ofReal_prob_eq_derivFactor ω hω τ

/-- **The finishing probability is a tree total**: at nonnegative rows `Q`, the total
probability of the finite derivations from `R` is the tree total at the extended rows. -/
theorem finishProb_eq_treeTotal (Q : G.ProdFun) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) (R : V) :
    LawVisitation.finishProb Q R = treeTotal (fun T p => ENNReal.ofReal (Q T p)) R :=
  tsum_ofReal_prob_eq_treeTotal Q hQ R

/-- **The weighted series is a tree total**: at nonnegative rows `ω`, the size transform at
size variable one, `Σ_τ Π_{u ∈ τ} ω(p_u)`, is the tree total at the extended rows. -/
theorem sizeTransform_one_eq_treeTotal (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (R : V) :
    BranchingGap.sizeTransform G ω 1 R = treeTotal (fun T p => ENNReal.ofReal (ω T p)) R := by
  rw [BranchingGap.sizeTransform_one]
  exact tsum_ofReal_prob_eq_treeTotal ω hω R

/-- **The size transform is a tree total**: at nonnegative rows `P` and a nonnegative
size variable `x`, `Σ_τ x^{|τ|} P(τ)` is the tree total at the table `x · P`, in `[0, ∞]`. -/
theorem sizeTransform_eq_treeTotal (P : G.ProdFun) (hP : ∀ T (p : G.Production T), 0 ≤ P T p) {x :
    ℝ}
    (hx : 0 ≤ x) (R : V) :
    BranchingGap.sizeTransform G P x R
      = treeTotal (fun T p => ENNReal.ofReal (x * P T p)) R := by
  have h := BranchingGap.sizeTransform_const_mul G P hx 1 R
  rw [mul_one] at h
  rw [← h]
  exact sizeTransform_one_eq_treeTotal _ (fun T p => mul_nonneg hx (hP T p)) R

/-- **The counting series is a tree total**: `C_R(x) = Σ_τ x^{|τ|}`, the size transform at the unit
charge, is the tree total at the constant table `x`. -/
theorem sizeTransform_unitCharge_eq_treeTotal (x : ℝ) (R : V) :
    BranchingGap.sizeTransform G G.unitCharge x R
      = treeTotal (G := G) (fun _ _ => ENNReal.ofReal x) R := by
  rw [BranchingGap.sizeTransform_unitCharge]
  exact tsum_congr fun τ => (derivFactor_const _ τ).symm

/-- **The generating map is the tree operator at the rows.** -/
theorem _root_.PricedGrammars.Skeleton.generatingMap_eq_weightedTreeOp (Q : G.ProdFun) :
    G.generatingMap Q = weightedTreeOp G Q := rfl

/-- **The finishing probabilities are a tree total**: for a proper law `Q`, the extinction
vector `q_R` (the least fixed point of the generating map) is the tree total at `Q`, on every
skeleton. -/
theorem ofReal_extinctionVector_eq_treeTotal (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (R : V) :
    ENNReal.ofReal (G.extinctionVector Q R)
      = treeTotal (fun T p => ENNReal.ofReal (Q T p)) R := by
  have hrow : ∀ S, ∑ p : G.Production S, ENNReal.ofReal (Q S p) ≤ 1 := fun S => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => hQ.1 S p, hQ.2 S, ENNReal.ofReal_one]
  have hfin : ∀ S, treeTotal (fun T p => ENNReal.ofReal (Q T p)) S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (treeTotal_le_one_of_sum_le_one _ hrow S)
  have h := toReal_treeTotal_eq_iSup_iterate _ (fun _ _ => ENNReal.ofReal_ne_top) hfin R
  have e : (fun T (p : G.Production T) => (ENNReal.ofReal (Q T p)).toReal) = Q := by
    funext T p
    exact ENNReal.toReal_ofReal (hQ.1 T p)
  rw [e] at h
  rw [Skeleton.extinctionVector_apply,
    Skeleton.generatingMap_eq_weightedTreeOp, ← h, ENNReal.ofReal_toReal (hfin R)]

end TreeSystem

namespace LawVisitation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The visitation of a law at a priced grammar producing it**: if the output of `P` is `Q`
and `Q` has spectral radius below one, the real part of the visitation of `Q` is
`P.expectedVisits`. -/
theorem toReal_visits_eq_priced_expectedVisits_of_output_eq (P : G.PricedGrammar)
    {Q : G.ProdFun} (hP : P.output = Q) (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    (visits Q s R).toReal = P.expectedVisits s R := by
  subst hP
  exact (visits_ne_top_and_toReal_eq_priced_expectedVisits P hsub s R).2

end LawVisitation

end PricedGrammars

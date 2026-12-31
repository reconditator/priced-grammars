/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.Convex.Farkas
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ReferencelessRulePricing
import PricedGrammars.Pricing.ZeroChargeChart

/-!
# Targets as solved charges: the per-rule interval check

A target `E` assigns a positive value to every rule. At a target, every
production carries the production charge `γ_E(p) = γ(p) + Σ_S c_p(S)·E(S)` (`prodChargeFun γ E`).
This file decides which targets are the solved charges of a pricing at a charge `γ` and a share
vector `m`. The equation `Γ̄_{γ,m} = E` splits rule by rule into the hyperplanes
`Σ_{p∈R} m_p / γ_E(p) = n_R / E(R)`, and on a rule's open share simplex (`m > 0`, `Σ m_p = n_R`)
such a hyperplane is met exactly when `E(R)` lies strictly between the least and the largest
`γ_E(p)` of the rule, or equals their common value: a weighted harmonic mean of positive numbers
with positive weights fills exactly that range. Standing assumptions: an admissible grammar
(preconditioned, productive, positive charge on active productions), read on either
arm of the skeleton chosen by the cut flag.

## Main definitions

* `IntervalCheckWitness.graph` — the one-rule skeleton `R → a | b` with terminal productions.

## Main results

* `Skeleton.exists_isShareVector_chargedLfp_eq_iff` — on a productive
  skeleton at a positive charge, a positive target is attained by some share vector iff it passes
  the
  interval check at every rule.
* `Skeleton.cutIf_isNonnegFixedPoint_of_chargedLfp_eq`,
  `Skeleton.targetFiber_output` — at an admissible charge, on either arm: an attained target
  is a fixed point of the charged operator (its fiber is the rule-by-rule hyperplanes,
  `Skeleton.chargedLfp_eq_iff_sum_div_prodChargeFun_eq`), and the production
  charges and drawn rows `m_p·E(R)/(n_R·γ_E(p))` on it (the latter needs no
  admissibility).
* `Skeleton.prodChargeFun_eq_of_n_eq_one` — at an admissible charge, on either arm, a
  one-production rule forces `E(R) = γ_E(p)` at an attained target.
* `Skeleton.exists_isShareVector_chargedLfp_eq_safe` — a positive target passing
  the check is attained at a share vector whose from-zero solves are a fixed point and
  whose drawn rows are proper, strictly positive and subcritical.
* `Skeleton.sum_div_prodChargeFun_ne_of_not_check`,
  `Skeleton.chargedLfp_ne_of_not_check` — at a failing rule every share vector
  misses the rule's hyperplane and the target.
* `Skeleton.lintegral_nodeCount_shareLaw_eq_iff`,
  `Skeleton.exists_lintegral_nodeCount_shareLaw_eq_iff` — targets of expected sizes: the
  expected size from every rule under the law at `(γ, m)` equals a positive `E` iff the drawn rows
  are the unit-charge chart of a share vector `m₁` on `G` with unit-charge solved charges `E`;
  such an `m` exists iff `E` passes the interval check of `G` at the unit charge.
* `IntervalCheckWitness.exists_chargedLfp_eq_iff`,
  `IntervalCheckWitness.setOf_chargedLfp_eq_two`,
  `IntervalCheckWitness.not_exists_chargedLfp_eq_three` — on `R → a | b` at charges
  `1, 3`, on either arm, the attainable targets are exactly `(1, 3)`; the target `2` is attained
  only at `(1/2, 3/2)` and the target `3` is not attained.

## Modeling decisions

* The rule-by-rule split of `Γ̄_{γ,m} = E` into the hyperplanes is
  `Skeleton.chargedLfp_eq_iff_sum_div_prodChargeFun_eq` (in
  `ChargedLfp`).
* The solved charges of a pricing are the from-zero solve `chargedLfp` of the priced
  skeleton `G.cutIf cut` (`G` itself, or the cut skeleton); the productions are those of
  `G`, so share vectors and charges are `G.ProdFun` on both arms, and `γ_E` is read on the priced
  skeleton (on the cut arm it reads the in-component references only).
* Targets are strictly positive (`∀ R, 0 < E R`); share vectors are strictly positive and sum to
  `n_R` per rule (`IsShareVector`), so attainability is asked on the open simplex.
* The interval check is stated as the disjunction "some `γ_E(p) < E(R)` and some
  `γ_E(p) > E(R)`, or every `γ_E(p) = E(R)`", one comparison per production.
* Safety at the attaining share vector is the conjunction of the fixed-point property of the
  from-zero solves with properness, strict positivity and subcriticality of the drawn
  rows.
* The expected size is the lower integral of the node count under the law at `(γ, m)` drawn on
  `G` (`shareLaw`), on both arms; its unit-charge pricing is therefore read on `G` itself.

## Scope

* Attainability is decided rule by rule; which member of a nonempty fiber is closest to a given
  base, and the reading of a target as expected counts, are not addressed here.
* Only strictly positive share vectors and strictly positive targets are considered; closed
  share vectors with zero entries are not.
* The witness is one concrete referenceless skeleton at the literal charges `1, 3`; it
  illustrates the check and proves nothing beyond itself.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **The interval check on a skeleton.** On a productive skeleton at a positive charge, some share
vector prices to the positive target `E` exactly when at every rule `E(R)` lies strictly between two
of the production charges `γ_E(p)` of its productions at `E`, or equals all of them. -/
theorem exists_isShareVector_chargedLfp_eq_iff {H : Skeleton V}
    (hpr : H.Productive) {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) {E : V → ℝ}
    (hE : ∀ R, 0 < E R) :
    (∃ m : H.ProdFun, H.IsShareVector m ∧ H.chargedLfp γ m = E) ↔
      ∀ R, ((∃ p : H.Production R, H.prodChargeFun γ E R p < E R) ∧
          ∃ p : H.Production R, E R < H.prodChargeFun γ E R p) ∨
        ∀ p : H.Production R, H.prodChargeFun γ E R p = E R := by
  have hw : ∀ R (p : H.Production R), 0 < H.prodChargeFun γ E R p := fun R p =>
    ZeroCharge.prodCharge_pos_of_charge_pos (fun S => (hE S).le) (hγ R p)
  constructor
  · rintro ⟨m, hm, hW⟩ R
    have h := (chargedLfp_eq_iff_sum_div_prodChargeFun_eq hpr hγ hm hE).1 hW R
    exact (Finset.exists_pos_sum_div_eq_card_div_iff (H.prodChargeFun γ E R) (hw R)
      (hE R)).1 ⟨m R, hm.1 R, hm.2 R, h⟩
  · intro h
    choose m hm using fun R =>
        (Finset.exists_pos_sum_div_eq_card_div_iff (H.prodChargeFun γ E R) (hw R)
      (hE R)).2 (h R)
    have hsv : H.IsShareVector m := ⟨fun R => (hm R).1, fun R => (hm R).2.1⟩
    exact ⟨m, hsv, (chargedLfp_eq_iff_sum_div_prodChargeFun_eq hpr hγ hsv hE).2
      fun R => (hm R).2.2⟩

section Accepted

variable [DecidableEq V]

/-- **A target attained on the priced skeleton is a fixed point**: at an admissible charge, on
either arm, if a share vector `m` prices to `E` then `E` is a fixed point of the charged operator
at `(γ, m)` on the priced skeleton. -/
theorem cutIf_isNonnegFixedPoint_of_chargedLfp_eq (G : Skeleton V)
    (s : V) {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : V → ℝ}
    {m : G.ProdFun} (hm : G.IsShareVector m)
    (h : (G.cutIf cut).chargedLfp γ m = E) :
    (G.cutIf cut).IsNonnegFixedPoint γ m E := by
  rw [← h]
  exact ChargedLfp.isNonnegFixedPoint_chargedLfp
    hadm.charge_pos hm.1 (G.cutIf_productive cut hadm.productive)

/-- **Production charges and drawn rows on the fiber of a target.** If shares `m`, a share vector or
not, price to `E` on the priced skeleton, the production charges at the solution are those at `E`,
`γ_E(p)`, and the drawn rows are `P(p|R) = m_p·E(R) / (n_R·γ_E(p))`, `n_R` the number of productions
of `R`. -/
theorem targetFiber_output (G : Skeleton V) (γ : G.ProdFun) (cut : Bool) (E : V → ℝ) :
    ∀ m : G.ProdFun, (G.cutIf cut).chargedLfp γ m = E →
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).chargedLfp γ m) =
          (G.cutIf cut).prodChargeFun γ E ∧
        ∀ R (p : G.Production R), G.drawnChart cut γ m R p =
          m R p * E R / ((G.n R : ℝ) * (G.cutIf cut).prodChargeFun γ E R p) := by
  intro m h
  refine ⟨by rw [h], fun R p => ?_⟩
  have hc := congrFun (congrFun ((G.cutIf cut).chart_eq γ m) R) p
  refine hc.trans (((G.cutIf cut).pricingOutput_apply γ m _ R p).trans ?_)
  rw [h]
  rfl

/-- **A one-production rule determines an attained target**: at an admissible charge, on either arm,
if the positive target `E` is attained by some share vector, then at every rule `R` with one
production `p`, `E(R)` is the production charge `γ_E(p)` at `E`. -/
theorem prodChargeFun_eq_of_n_eq_one (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : V → ℝ} (hE : ∀ R, 0 < E R) (R : V)
    (hR : G.n R = 1)
    (hex : ∃ m : G.ProdFun, G.IsShareVector m ∧ (G.cutIf cut).chargedLfp γ m = E)
    (p : G.Production R) : (G.cutIf cut).prodChargeFun γ E R p = E R := by
  have key := exists_isShareVector_chargedLfp_eq_iff
    (G.cutIf_productive cut hadm.productive) hadm.charge_pos hE
  rcases key.1 hex R with ⟨⟨p₁, h₁⟩, ⟨p₂, h₂⟩⟩ | hall
  · have : Subsingleton ((G.cutIf cut).Production R) :=
      Fintype.card_le_one_iff_subsingleton.mp hR.le
    rw [Subsingleton.elim p₁ p₂] at h₁
    exact absurd h₂ (lt_asymm h₁)
  · exact hall p

/-- **A target passing the check is attained safely**: at an admissible charge, on either arm, a
positive target `E` passing the interval check at every rule `R` (`E(R)` lies strictly between two
of the production charges `γ_E(p)` at `E`, or equals all of them) is the solved charges of a share
vector at which the from-zero solves are a fixed point and the drawn rows are proper, strictly
positive and subcritical. -/
theorem exists_isShareVector_chargedLfp_eq_safe (G : Skeleton V) (s : V)
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : V → ℝ}
    (hE : ∀ R, 0 < E R)
    (h : ∀ R, ((∃ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p < E R) ∧
          ∃ p : G.Production R, E R < (G.cutIf cut).prodChargeFun γ E R p) ∨
        ∀ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p = E R) :
    ∃ m : G.ProdFun, G.IsShareVector m ∧ (G.cutIf cut).chargedLfp γ m = E ∧
      ((G.cutIf cut).IsNonnegFixedPoint γ m ((G.cutIf
          cut).chargedLfp γ m) ∧
        G.IsProperLaw (G.drawnChart cut γ m) ∧ G.IsPositiveLaw (G.drawnChart cut γ m) ∧
        G.IsSubcriticalLaw (G.drawnChart cut γ m)) := by
  have hpr := G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  obtain ⟨m, hm, hW⟩ :=
    (exists_isShareVector_chargedLfp_eq_iff hpr hγ hE).2 h
  exact ⟨m, hm, hW,
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr,
    drawnChart_safe hadm cut hm⟩

/-- **A rule failing the check is missed by every share vector**: at an admissible charge, on either
arm, at a rule `R` where the positive target `E` fails the interval check (that `E(R)` lie strictly
between two of the production charges `γ_E(p)` at `E`, or equal all of them), no share vector meets
the rule's hyperplane `Σ_p m_p / γ_E(p) = n_R / E(R)`. -/
theorem sum_div_prodChargeFun_ne_of_not_check (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : V → ℝ} (hE : ∀ R, 0 < E R) (R : V)
    (hR : ¬ (((∃ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p < E R) ∧
          ∃ p : G.Production R, E R < (G.cutIf cut).prodChargeFun γ E R p) ∨
        ∀ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p = E R))
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    ∑ p : G.Production R,
      m R p / (G.cutIf cut).prodChargeFun γ E R p ≠ (G.n R : ℝ) / E R := fun h =>
  hR ((Finset.exists_pos_sum_div_eq_card_div_iff ((G.cutIf cut).prodChargeFun γ E R)
      (fun p => ZeroCharge.prodCharge_pos_of_charge_pos (fun S => (hE S).le)
        (hadm.charge_pos R p))
      (hE R)).1 ⟨m R, hm.1 R, hm.2 R, h⟩)

/-- **A target failing the check at some rule is not attained**: at an admissible charge, on either
arm, if the positive target `E` fails the interval check at some rule `R` (that `E(R)` lie strictly
between two of the production charges `γ_E(p)` at `E`, or equal all of them), no share vector prices
to it. -/
theorem chargedLfp_ne_of_not_check (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : V → ℝ} (hE : ∀ R, 0 < E R) (R : V)
    (hR : ¬ (((∃ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p < E R) ∧
          ∃ p : G.Production R, E R < (G.cutIf cut).prodChargeFun γ E R p) ∨
        ∀ p : G.Production R, (G.cutIf cut).prodChargeFun γ E R p = E R))
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    (G.cutIf cut).chargedLfp γ m ≠ E := fun hW =>
  sum_div_prodChargeFun_ne_of_not_check G s hadm cut hE R hR hm
    ((chargedLfp_eq_iff_sum_div_prodChargeFun_eq
      (G.cutIf_productive cut hadm.productive) hadm.charge_pos hm hE).1 hW R)

/-- **Targets of expected sizes.** At an admissible charge `γ`, on either arm, a share vector `m`
has expected size `E(R)` from every rule `R` (a positive `E`) exactly when its drawn rows are the
unit-charge chart of a share vector `m₁` on `G` with unit-charge solved charges `E`. -/
theorem lintegral_nodeCount_shareLaw_eq_iff (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : V → ℝ} (hE : ∀ R, 0 < E R)
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    (∀ R, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m R =
        ENNReal.ofReal (E R)) ↔
      ∃ m₁ : G.ProdFun, G.IsShareVector m₁ ∧ G.chargedLfp G.unitCharge m₁ = E ∧
        G.drawnChart cut γ m = G.chart G.unitCharge m₁ := by
  have hpr := hadm.productive
  have hu : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  obtain ⟨hp, hpos, hsub⟩ := drawnChart_safe hadm cut hm
  have size : ∀ R, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m R =
      ENNReal.ofReal (G.expectedCharge G.unitCharge (G.drawnChart cut γ m) R) := by
    intro R
    rw [shareLaw_of_isProperLaw G cut γ m R hp]
    exact G.lintegral_nodeCount_eq_expectedCharge_unitCharge hp hsub R
  simp only [size]
  constructor
  · intro h
    have hm₁ := ChargedChartBijection.isShareVector_chartInv hu hp hpos hsub
    have hch := ChargedChartBijection.chart_chartInv hu hp hpos hsub
    have hd : G.expectedCharge G.unitCharge (G.drawnChart cut γ m) =
        G.chargedLfp G.unitCharge (G.chartInv G.unitCharge (G.drawnChart cut γ m)) := by
      rw [← G.expectedCharge_chart hpr hu hm₁, hch]
    refine ⟨_, hm₁, funext fun R => ?_, hch.symm⟩
    have hR := h R
    rw [hd] at hR
    exact (ENNReal.ofReal_eq_ofReal_iff
      ((ChargedLfp.isNonnegFixedPoint_chargedLfp hu
          hm₁.1 hpr).1 R)
      (hE R).le).1 hR
  · rintro ⟨m₁, hm₁, hW, hQ⟩ R
    rw [hQ, G.expectedCharge_chart hpr hu hm₁, hW]

/-- **Which expected sizes are attained.** At an admissible charge `γ`, on either arm, some share
vector has expected size `E(R)` from every rule `R` (a positive `E`) exactly when `E` passes the
interval check of `G` at the unit charge: at every rule, `E(R)` lies strictly between two of the
production charges at the unit charge and `E`, or equals all of them. -/
theorem exists_lintegral_nodeCount_shareLaw_eq_iff (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : V → ℝ} (hE : ∀ R, 0 < E R) :
    (∃ m : G.ProdFun, G.IsShareVector m ∧ ∀ R,
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m R =
          ENNReal.ofReal (E R)) ↔
      ∀ R, ((∃ p : G.Production R, (G.cutIf false).prodChargeFun G.unitCharge E R p <
          E R) ∧
          ∃ p : G.Production R, E R < (G.cutIf false).prodChargeFun G.unitCharge E R p)
              ∨
        ∀ p : G.Production R, (G.cutIf false).prodChargeFun G.unitCharge E R p = E R
            := by
  have hu : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  have key := exists_isShareVector_chargedLfp_eq_iff hadm.productive hu hE
  refine ⟨fun ⟨m, hm, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨m₁, hm₁, hW, -⟩ := (lintegral_nodeCount_shareLaw_eq_iff G s hadm cut hE hm).1 h
    exact key.1 ⟨m₁, hm₁, hW⟩
  · obtain ⟨m₁, hm₁, hW⟩ := key.2 h
    obtain ⟨m, hm, hmQ⟩ := (bijOn_drawnChart hadm cut).surjOn
      (ChargedChartBijection.chart_mem hadm.productive hu hm₁)
    exact ⟨m, hm, (lintegral_nodeCount_shareLaw_eq_iff G s hadm cut hE hm).2 ⟨m₁, hm₁, hW, hmQ⟩⟩

end Accepted

end Skeleton

namespace IntervalCheckWitness

open Skeleton

/-- **The witness skeleton** `R → a | b`: one rule with two terminal productions, `false` is `a`
and `true` is `b`. -/
def graph : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- On the priced skeleton of the witness `R → a | b`, on either arm, at the charges `1, 3`, the
production charge of a production is its own charge, whatever the target. -/
theorem cutIf_prodChargeFun (cut : Bool) (E : Unit → ℝ) (R : Unit)
    (p : (graph.cutIf cut).Production R) :
    (graph.cutIf cut).prodChargeFun (fun _ p => cond (show Bool from p) 3 1) E R p =
      cond (show Bool from p) 3 1 := by
  have hmult : ∀ R (p : (graph.cutIf cut).Production R) S,
      (graph.cutIf cut).mult R p S = 0 :=
    fun _ => cutIf_mult_eq_zero_of_forall graph cut fun _ _ => rfl
  rw [prodChargeFun_apply]
  simp only [hmult, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- The charges `1, 3` on the priced skeleton of the witness `R → a | b` are positive, on either
arm. -/
theorem isPositiveCharge_charge (cut : Bool) :
    (graph.cutIf cut).IsPositiveCharge fun _ p => cond (show Bool from p) 3 1 := by
  intro R p
  change 0 < cond (show Bool from p) (3 : ℝ) 1
  cases (show Bool from p) <;> norm_num

/-- **The attainable targets on `R → a | b` at charges `1, 3` are the interval `(1, 3)`.** On
either arm, a positive target `e` is the solved charge of some share vector exactly when
`1 < e < 3`. -/
theorem exists_chargedLfp_eq_iff (cut : Bool) (e : ℝ) (he : 0 < e) :
    (∃ m : graph.ProdFun, graph.IsShareVector m ∧
        (graph.cutIf cut).chargedLfp
          (fun _ p => cond (show Bool from p) 3 1) m = fun _ => e) ↔
      1 < e ∧ e < 3 := by
  have hpr : (graph.cutIf cut).Productive :=
    graph.cutIf_productive cut fun _ => IsProductive.step false fun _ h => absurd rfl h
  refine (exists_isShareVector_chargedLfp_eq_iff hpr
    (isPositiveCharge_charge cut) (E := fun _ => e) fun _ => he).trans ?_
  simp only [cutIf_prodChargeFun]
  change (∀ _ : Unit, ((∃ p : Bool, cond p (3 : ℝ) 1 < e) ∧ ∃ p : Bool, e < cond p (3 : ℝ) 1) ∨
    ∀ p : Bool, cond p (3 : ℝ) 1 = e) ↔ _
  simp only [Bool.exists_bool, Bool.forall_bool, cond_false, cond_true]
  constructor
  · intro h
    rcases h () with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    · linarith
  · rintro ⟨h1, h2⟩ _
    exact Or.inl ⟨Or.inl h1, Or.inr h2⟩

/-- **The target `2` on `R → a | b` at charges `1, 3` is attained only at the shares `(1/2, 3/2)`**,
on either arm. -/
theorem setOf_chargedLfp_eq_two (cut : Bool) :
    {m : graph.ProdFun | graph.IsShareVector m ∧
        (graph.cutIf cut).chargedLfp
          (fun _ p => cond (show Bool from p) 3 1) m = fun _ => 2} =
      {fun _ p => cond (show Bool from p) (3 / 2) (1 / 2)} := by
  have hpr : (graph.cutIf cut).Productive :=
    graph.cutIf_productive cut fun _ => IsProductive.step false fun _ h => absurd rfl h
  have hfib : ∀ m : (graph.cutIf cut).ProdFun, (graph.cutIf cut).IsShareVector m →
      ((graph.cutIf cut).chargedLfp (fun _ p => cond (show Bool from p) 3 1) m =
          (fun _ => 2) ↔
        m () false + m () true / 3 = 1) := by
    intro m hm
    refine (chargedLfp_eq_iff_sum_div_prodChargeFun_eq hpr
      (isPositiveCharge_charge cut) hm (E := fun _ => 2) fun _ => two_pos).trans ?_
    simp only [cutIf_prodChargeFun]
    change (∀ _ : Unit, ∑ p : Bool, m () p / cond p (3 : ℝ) 1 = (Fintype.card Bool : ℝ) / 2) ↔ _
    simp only [Fintype.sum_bool, cond_true, cond_false, Fintype.card_bool, div_one]
    constructor
    · intro h; have := h (); linarith
    · intro h _; norm_num; linarith
  refine Set.ext fun m => ⟨fun ⟨hm, hW⟩ => ?_, fun hm => ?_⟩
  · have h := (hfib m hm).1 hW
    have hs := hm.2 ()
    change ∑ p : Bool, m () p = (Fintype.card Bool : ℝ) at hs
    have hs2 : m () true + m () false = 2 := by
      rw [← Fintype.sum_bool (fun p => m () p)]
      simpa using hs
    change m = _
    funext R p
    change Bool at p
    cases p
    · change m () false = 1 / 2; linarith
    · change m () true = 3 / 2; linarith
  · have hm' : m = fun _ p => cond (show Bool from p) (3 / 2) (1 / 2) := hm
    subst hm'
    have hsv : (graph.cutIf cut).IsShareVector
        (fun _ p => cond (show Bool from p) (3 / 2 : ℝ) (1 / 2)) := by
      refine ⟨fun R p => ?_, fun R => ?_⟩
      · change 0 < cond (show Bool from p) (3 / 2 : ℝ) (1 / 2)
        cases (show Bool from p) <;> norm_num
      · change ∑ p : Bool, cond p (3 / 2 : ℝ) (1 / 2) = (Fintype.card Bool : ℝ)
        simp only [Fintype.sum_bool, cond_true, cond_false, Fintype.card_bool]
        norm_num
    exact ⟨hsv, (hfib _ hsv).2 (by norm_num)⟩

/-- **The target `3` on `R → a | b` at charges `1, 3` is not attained**, on either arm. -/
theorem not_exists_chargedLfp_eq_three (cut : Bool) :
    ¬ ∃ m : graph.ProdFun, graph.IsShareVector m ∧
        (graph.cutIf cut).chargedLfp
          (fun _ p => cond (show Bool from p) 3 1) m = fun _ => 3 := fun h => by
  linarith [(exists_chargedLfp_eq_iff cut 3 (by norm_num)).1 h]

end IntervalCheckWitness

end PricedGrammars

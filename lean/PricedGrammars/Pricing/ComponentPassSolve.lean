/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Charge.ComponentSupplied.ComponentCharge
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ReachClosedOperator
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Solving component by component, bottom up

`PricedGrammars.Pricing.ComponentSystems` names two passes through the components of the
reference
digraph and leaves every fact about them open. The **component pass** solves, at each stage,
the system on every component (references leaving the component priced in at the previous stage's
state, at a general charge and general shares `m`). The **supplied pass** solves, at
each stage, the cut skeleton at a charge supplied from the previous stage's state by a
supplier that reads only what lies strictly below a rule. This file proves that both passes are the
bottom-up solve: a stage is exact on every rule of condensation rank below it, so stage `|V|` is the
assembled result, and identifies that result.

## Main results

* `Skeleton.componentSystemChargedLfp_componentRule_eq`,
  `Skeleton.componentPassStage_eq_of_componentRank_lt`,
  `Skeleton.componentPassChargedLfp_eq_of_isNonnegFixedPoint` — at a positive
  charge and unnormalised shares, the system on a component solved at a state exact below
  the component returns the fixed point at its rules; the component pass is exact at every rule from
  stage `rank + 1` on, and its stage `|V|` is the fixed point.
* `Skeleton.cutGraph_chargedLfp_congr` — since reaching in the cut skeleton stays in
  the component, the from-zero solve of the cut skeleton at a rule reads the charge only on the
  component of the rule.
* `Skeleton.suppliedPassStage_eq_of_componentRank_lt`,
  `Skeleton.suppliedPassStage_eq_suppliedChargedLfp` — for a supplier that reads below,
  the supplied pass is frozen at every rule from stage `rank + 1` on, hence from stage `|V|` on.
* `Skeleton.isNonnegFixedPoint_suppliedChargedLfp` — on a productive skeleton, at
  a positive assembled charge and unnormalised shares, the assembled result is the fixed
  point of the cut skeleton at the assembled charge.
* `Skeleton.isSubcriticalLaw_of_sum_mul_cutProdCharge_eq` — a proper law whose
  in-component accumulated-charge equation
  `Σ_p Q(p|R)·(γ(p) + Σ_{S ∈ class of R} c_p(S)·y(S)) = y(R)`, at a positive charge, has a
  nonnegative solution is subcritical on the whole skeleton.
* `Skeleton.CutPricing.isSubcriticalLaw_drawnRows` — the output of every cut pricing, read
  as rows on the whole skeleton (references leaving the components included), is subcritical.
* `Skeleton.isSubcriticalLaw_of_pricingOutput_or_drawnRows` — the two arms together: a law
  that is the output of a priced grammar or the rows a cut pricing draws is subcritical.
* `Skeleton.isPositiveLaw_suppliedPricingOutput`, `Skeleton.isSubcriticalLaw_suppliedPricingOutput`
  — on a productive skeleton, at a share vector and a supplier that reads below with a positive
  assembled charge, the pricing output of the supplied pass is strictly positive and, read on the
  whole skeleton, subcritical.
* `Skeleton.IsDrawnRows`, `Skeleton.isSubcriticalLaw_of_isDrawnRows`,
  `BatchCollision.isSubcritical_rowsLaw` — the same disjunction named as a predicate on a row
  assignment, its subcriticality, and the subcriticality of the offspring law of those rows.
* `BatchCollision.derivationMeasure_apply_singleton`,
  `BatchCollision.isProbabilityMeasure_derivationMeasure` — at priced rows the
  derivation law gives a derivation the weight its tree carries, and is a probability measure
  rather than the junk zero measure.
* `Skeleton.isDrawnRows_of_laws` — proper, strictly positive, subcritical rows are the
  rows of a priced law.
* `Skeleton.CutPricing.isProbabilityMeasure_drawnRows` — under the drawn rows of a cut pricing
  the derivation law is a probability measure.
* `Skeleton.componentPassStage_componentRank_succ`,
  `Skeleton.le_effectiveCharge_of_isNonnegFixedPoint` — the component pass at the
  stage one past a rule's rank, and the effective charge of a component.

## Modeling decisions

* **Exactness is proved by rank, not by an order of the components.** Both passes are lagged
  (every component at every stage). The induction is on the stage: if a stage is exact at every rule
  of rank below `n`, the next stage is exact at every rule of rank at most `n`, because the
  system on a component reads the state only strictly below it, where ranks are smaller
  (`Condensation.componentRank_lt_of_strictlyBelow`). Ranks are below `|V|`, so stage `|V|`
  closes both passes.
* **Uniqueness, not a limit, identifies a component solve.** The system on a component at a
  state exact below it is solved by the restriction of the fixed point; the from-zero solve of
  that system is its unique nonnegative fixed point at a positive charge and positive unnormalised
  shares (`ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint`). The
  effective charge is positive because the priced-in state is nonnegative.
* **Locality of the cut solve is read through the iterates.** The from-zero solve is the
  supremum of the iterates from `0`, and each iterate of the cut skeleton's operator at a rule
  reads only rules reachable in the cut skeleton, which stay in the component
  (`Skeleton.chargedPhiAtShares_congr_of_reach`). No positivity is used there, so the supplied
  pass is frozen from stage `|V|` on for every supplier that reads below, at any shares.
* **Subcriticality on the whole skeleton by a weighted test vector.** For a cut pricing with
  output `Q`, charge `γ` and solved charges `Γ̄`, the vector `x(S) = K^(rank S + 1)·Γ̄(S)`
  satisfies `Σ_p Q(p|R)·(γ(p) + Σ_S c_p(S)·x(S)) ≤ x(R)` once `K ≥ 1` absorbs, at every rule, the
  references leaving its component relative to the positive charge per node; the subcriticality
  criterion `Skeleton.isSubcriticalLaw_of_sum_mul_prodChargeFun_le` then gives `ρ < 1`.
  No spectral decomposition is used and no probability row is formed: `Q` is the pricing output.

## Scope

The component pass is identified at a positive charge and positive unnormalised shares, the supplied
pass's assembled result at a positive assembled charge, unnormalised shares and a productive
skeleton, and the subcriticality of drawn rows on a skeleton. Nothing here says how fast the passes
are computed, bounds the stage at which a component is exact by anything finer than its rank, treats
a supplier that reads its own component, or identifies the assembled supplied result with a fixed
point of the whole skeleton at any charge. Of the derivation law of drawn rows only the mass of a
single derivation and the fact that it is a probability measure are read; no batch statistic is
measured here.

## Tags

component, condensation, bottom-up solve, cut skeleton, cut pricing, subcriticality
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The component pass -/

variable {G}

/-- **A component solved at a state exact below it returns the fixed point**: at a positive
charge and unnormalised shares, if `u` agrees with the fixed point `Γ` at every rule strictly below
`R`, the solution of the system on the component of `R` with `u` priced in is `Γ` at `R`. -/
theorem componentSystemChargedLfp_componentRule_eq {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {u : V
        → ℝ} {R : V}
    (hu : ∀ S, Condensation.StrictlyBelow G S R → u S = Γ S) :
    G.componentSystemChargedLfp γ m u (Condensation.component G R) (G.componentRule R) = Γ R
        := by
  have hcharge : G.layerCharge (Condensation.component G R)ᶜ γ u =
      G.layerCharge (Condensation.component G R)ᶜ γ Γ := by
    funext T p
    simp only [layerCharge_apply]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    by_cases hp : G.mult T.1 p S = 0
    · simp [hp]
    · rw [hu S (Condensation.strictlyBelow_of_mult_ne_zero G (Finset.notMem_compl.1 T.2) hp
        (Finset.mem_compl.1 hS))]
  have hγC : (G.componentSkeleton (Condensation.component G R)).IsPositiveCharge
      (G.layerCharge (Condensation.component G R)ᶜ γ Γ) := fun T p =>
    add_pos_of_pos_of_nonneg (hγ T.1 p)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓ.1 S))
  have hmC : (G.componentSkeleton (Condensation.component G R)).IsUnnormalizedShares
      (G.layerShares (Condensation.component G R)ᶜ m) := fun T p => hm T.1 p
  rw [componentSystemChargedLfp_eq, hcharge,
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγC hmC
      (G.isComponentSystemSolution_of_isNonnegFixedPoint hΓ _)]
  rfl

/-- **The component pass is exact below its stage**: at a positive charge and unnormalised shares,
stage `n` of the component pass is the fixed point at every rule of condensation rank below `n`. -/
theorem componentPassStage_eq_of_componentRank_lt {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (n : ℕ) :
    ∀ R, Condensation.componentRank G R < n → G.componentPassStage γ m n R = Γ R := by
  induction n with
  | zero => exact fun R h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro R h
    rw [componentPassStage_succ]
    exact componentSystemChargedLfp_componentRule_eq hγ hm hΓ fun S hS =>
      ih S ((Condensation.componentRank_lt_of_strictlyBelow G hS).trans_le (Nat.lt_succ_iff.1 h))

/-- **The assembled component solve is the fixed point**, at a positive charge and
unnormalised shares. -/
theorem componentPassChargedLfp_eq_of_isNonnegFixedPoint {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : G.componentPassChargedLfp γ m = Γ :=
  funext fun R => componentPassStage_eq_of_componentRank_lt hγ hm hΓ _ R
    (Condensation.componentRank_lt_card G R)

variable (G)

/-! ### The cut skeleton reads only the component -/

/-- **The cut solve at a rule reads the charge only on its component**: two charges agreeing on the
productions of every rule of the component of `R` give the same from-zero solve of the cut
skeleton at `R`, at any shares. -/
theorem cutGraph_chargedLfp_congr {γ γ' : G.ProdFun} (m : G.ProdFun) {R : V}
    (h : ∀ T ∈ Condensation.component G R, ∀ p : G.Production T, γ' T p = γ T p) :
    (Condensation.cutGraph G).chargedLfp γ m R
        = (Condensation.cutGraph G).chargedLfp γ' m R := by
  have key : ∀ k, ∀ T, (Condensation.cutGraph G).Reach R T →
      ((Condensation.cutGraph G).chargedPhiAtShares γ m)^[k] 0 T =
        ((Condensation.cutGraph G).chargedPhiAtShares γ' m)^[k] 0 T := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro T hT
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (Condensation.cutGraph G).chargedPhiAtShares_congr_of_reach R m
        (fun T hT p => h T (G.mem_component_of_cutGraph_reach hT) p) ih hT
  exact iSup_congr fun k => key k R .refl

/-! ### The supplied pass -/

/-- **The supplied pass is frozen below its stage**: for a supplier that reads below, stage `j`
of the supplied pass agrees with stage `n` at every rule of rank below `n`, for every `j ≥ n`. -/
theorem suppliedPassStage_eq_of_componentRank_lt {supply : (V → ℝ) → G.ProdFun} (m : G.ProdFun)
    (hsup : G.ReadsBelow (X := fun _ => ℝ) supply) (n : ℕ) :
    ∀ R, Condensation.componentRank G R < n → ∀ j, n ≤ j →
      G.suppliedPassStage supply m j R = G.suppliedPassStage supply m n R := by
  induction n with
  | zero => exact fun R h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro R h j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [suppliedPassStage_succ, suppliedPassStage_succ]
    refine G.cutGraph_chargedLfp_congr m fun T hT p => hsup _ _ T (fun S hS => ?_) p
    exact (ih S ((Condensation.componentRank_lt_of_strictlyBelow G
      ((Condensation.strictlyBelow_iff_of_mem_component G hT S).1 hS)).trans_le
        (Nat.lt_succ_iff.1 h)) j (by omega)).symm

/-- **The supplied pass is frozen from stage `|V|` on**, for a supplier that reads below. -/
theorem suppliedPassStage_eq_suppliedChargedLfp {supply : (V → ℝ) → G.ProdFun} (m : G.ProdFun)
    (hsup : G.ReadsBelow (X := fun _ => ℝ) supply) {k : ℕ} (hk : Fintype.card V ≤ k) :
    G.suppliedPassStage supply m k = G.suppliedChargedLfp supply m :=
  funext fun R => G.suppliedPassStage_eq_of_componentRank_lt m hsup _ R
    (Condensation.componentRank_lt_card G R) k hk

/-- **The assembled result is the fixed point of the cut skeleton at the assembled
charge**: on a productive skeleton, for a supplier that reads below, at unnormalised shares and a
positive assembled charge. -/
theorem isNonnegFixedPoint_suppliedChargedLfp (hG : G.Productive) {supply : (V → ℝ)
    → G.ProdFun}
    {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (hsup : G.ReadsBelow (X := fun _ => ℝ) supply)
    (hpos : G.IsPositiveCharge (G.suppliedCharge supply m)) :
    (Condensation.cutGraph G).IsNonnegFixedPoint (G.suppliedCharge supply m) m
      (G.suppliedChargedLfp supply m) := by
  have heq : G.suppliedChargedLfp supply m =
      (Condensation.cutGraph G).chargedLfp (G.suppliedCharge supply m) m :=
    (G.suppliedPassStage_eq_suppliedChargedLfp m hsup (Nat.le_succ _)).symm
  rw [heq]
  exact ChargedLfp.isNonnegFixedPoint_chargedLfp hpos hm
    (Condensation.cutGraph_productive G hG)

/-! ### Drawn rows are subcritical on the whole skeleton -/

variable {G} in
/-- **A law coherent on the cut skeleton is subcritical on the whole skeleton.** On a skeleton, let
`Q` be a proper law, `γ` a positive charge and `y` a nonnegative vector whose in-component
accumulated-charge equation holds at every rule, `Σ_p Q(p|R)·(γ(p) + Σ_{S ∈ class of R} c_p(S)·y(S))
= y(R)`. Then the mean matrix of `Q` on the whole skeleton, references leaving the components
included, has spectral radius below one. -/
theorem isSubcriticalLaw_of_sum_mul_cutProdCharge_eq {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S)
    (hcoh : ∀ R, ∑ p : G.Production R,
      Q R p * (γ R p + ∑ S ∈ Condensation.component G R, (G.mult R p S : ℝ) * y S) = y R) :
    G.IsSubcriticalLaw Q := by
  let d : V → ℝ := fun R => ∑ p : G.Production R, Q R p * γ R p
  let I : V → ℝ := fun R => ∑ p : G.Production R,
    Q R p * ∑ S ∈ Condensation.component G R, (G.mult R p S : ℝ) * y S
  let B : V → ℝ := fun R => ∑ p : G.Production R,
    Q R p * ∑ S ∈ (Condensation.component G R)ᶜ, (G.mult R p S : ℝ) * y S
  have hd : ∀ R, 0 < d R := chargePerNode_pos G hγ hQ
  have hB : ∀ R, 0 ≤ B R := fun R => Finset.sum_nonneg fun p _ =>
    mul_nonneg (hQ.1 R p) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy S))
  have hdI : ∀ R, d R + I R = y R := by
    intro R
    rw [← hcoh R]
    simp only [d, I, ← Finset.sum_add_distrib, mul_add]
  let K : ℝ := 1 + ∑ R, B R / d R
  have hK1 : 1 ≤ K :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun R _ => div_nonneg (hB R) (hd R).le)
  have hK : ∀ R, d R + B R ≤ K * d R := by
    intro R
    have hle : B R / d R ≤ ∑ R, B R / d R :=
      Finset.single_le_sum (f := fun R => B R / d R)
        (fun R _ => div_nonneg (hB R) (hd R).le) (Finset.mem_univ R)
    have hBd : B R / d R * d R = B R := div_mul_cancel₀ _ (hd R).ne'
    calc d R + B R = d R + B R / d R * d R := by rw [hBd]
      _ ≤ d R + (∑ R, B R / d R) * d R := by gcongr; exact (hd R).le
      _ = K * d R := by ring
  let x : V → ℝ := fun S => K ^ (Condensation.componentRank G S + 1) * y S
  refine isSubcriticalLaw_of_sum_mul_prodChargeFun_le G hγ hQ (x := x)
    (fun S => mul_nonneg (pow_nonneg (by linarith) _) (hy S)) fun R => ?_
  set a := K ^ Condensation.componentRank G R with ha_def
  have ha : 1 ≤ a := one_le_pow₀ hK1
  have hrefs : ∀ p : G.Production R, ∑ S, (G.mult R p S : ℝ) * x S ≤
      a * K * ∑ S ∈ Condensation.component G R, (G.mult R p S : ℝ) * y S +
      a * ∑ S ∈ (Condensation.component G R)ᶜ, (G.mult R p S : ℝ) * y S := by
    intro p
    rw [← Finset.sum_add_sum_compl (Condensation.component G R), Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun S hS => ?_))
      (Finset.sum_le_sum fun S hS => ?_)
    · simp only [x, Condensation.componentRank_eq_of_mem_component G hS, ha_def, pow_succ]
      ring
    · by_cases hp : G.mult R p S = 0
      · simp [hp]
      · have hlt := Condensation.componentRank_lt_of_strictlyBelow G
          (Condensation.strictlyBelow_of_mult_ne_zero G (Condensation.mem_component_self G R) hp
            (Finset.mem_compl.1 hS))
        have hpow : K ^ (Condensation.componentRank G S + 1) ≤ a := pow_le_pow_right₀ hK1 hlt
        have hcy : 0 ≤ (G.mult R p S : ℝ) * y S := mul_nonneg (Nat.cast_nonneg _) (hy S)
        calc (G.mult R p S : ℝ) * x S
            = K ^ (Condensation.componentRank G S + 1) * ((G.mult R p S : ℝ) * y S) := by
              simp only [x]; ring
          _ ≤ a * ((G.mult R p S : ℝ) * y S) := mul_le_mul_of_nonneg_right hpow hcy
  have hsum : ∑ p : G.Production R,
      Q R p * G.prodChargeFun γ x R p ≤ d R + a * K * I R + a * B R := by
    calc ∑ p : G.Production R, Q R p * G.prodChargeFun γ x R p
        ≤ ∑ p : G.Production R, Q R p * (γ R p +
            (a * K * ∑ S ∈ Condensation.component G R, (G.mult R p S : ℝ) * y S +
            a * ∑ S ∈ (Condensation.component G R)ᶜ, (G.mult R p S : ℝ) * y S)) :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (hrefs p)) (hQ.1 R p)
      _ = ∑ p : G.Production R, (Q R p * γ R p +
            a * K * (Q R p * ∑ S ∈ Condensation.component G R, (G.mult R p S : ℝ) * y S) +
            a * (Q R p * ∑ S ∈ (Condensation.component G R)ᶜ, (G.mult R p S : ℝ) * y S)) :=
          Finset.sum_congr rfl fun p _ => by ring
      _ = d R + a * K * I R + a * B R := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hxR : x R = a * K * (d R + I R) := by
    simp only [x, hdI R, ha_def, pow_succ]
  rw [hxR]
  have h1 : a * (d R + B R) ≤ a * (K * d R) := mul_le_mul_of_nonneg_left (hK R) (by linarith)
  have h2 : d R ≤ a * d R := le_mul_of_one_le_left (hd R).le ha
  nlinarith [hsum, h1, h2]

namespace CutPricing

variable {G}

/-- **The drawn rows of a cut pricing are subcritical on the whole skeleton**: on a skeleton, the
mean matrix on `G` of the output of any cut pricing, with the references leaving the components
included, has spectral radius below one. -/
theorem isSubcriticalLaw_drawnRows (cp : G.CutPricing) :
    G.IsSubcriticalLaw cp.drawnRows := by
  refine isSubcriticalLaw_of_sum_mul_cutProdCharge_eq (G := G) (γ := fun R p => cp.charge R p)
    cp.charge_pos cp.drawnRows_isProperLaw cp.solvedCharge_nonneg fun R => ?_
  have h :=
      cp.isChargedCoherent_output.expect_prodCharge R
  refine (Finset.sum_congr rfl fun p _ => ?_).trans h
  exact congrArg (fun y => cp.output R p * y)
    (Condensation.prodCharge_cut_eq G (fun R p => cp.charge R p) cp.solvedCharge R p).symm

end CutPricing

/-- **The pricing output of the supplied pass is strictly positive.** On a productive skeleton, at a
share vector `m` and for a supplier that reads below with a positive assembled charge, the pricing
output of the cut skeleton at the assembled charge, `m` and the assembled result is strictly
positive. -/
theorem isPositiveLaw_suppliedPricingOutput (hG : G.Productive) (m : G.ProdFun)
    (hm : G.IsShareVector m) (supply : (V → ℝ) → G.ProdFun)
    (hsup : G.ReadsBelow (X := fun _ => ℝ) supply)
    (hpos : G.IsPositiveCharge (G.suppliedCharge supply m)) :
    G.IsPositiveLaw ((Condensation.cutGraph G).pricingOutput (G.suppliedCharge supply m) m
      (G.suppliedChargedLfp supply m)) := by
  let cp : G.CutPricing :=
    { charge := G.suppliedCharge supply m
      shares := m
      solvedCharge := G.suppliedChargedLfp supply m
      charge_pos := hpos
      isShareVector := hm
      isFixedPoint := G.isNonnegFixedPoint_suppliedChargedLfp hG hm.1 hsup hpos }
  exact fun R p => cp.output_pos R p

/-- **The pricing output of the supplied pass is subcritical on the whole skeleton.** On a
productive skeleton, at a share vector `m` and for a supplier that reads below with a positive
assembled charge, the pricing output of the cut skeleton at the assembled charge, `m` and the
assembled result, read as rows on the whole skeleton (references leaving the components included),
is subcritical. -/
theorem isSubcriticalLaw_suppliedPricingOutput (hG : G.Productive)
    (m : G.ProdFun) (hm : G.IsShareVector m) (supply : (V → ℝ) → G.ProdFun)
    (hsup : G.ReadsBelow (X := fun _ => ℝ) supply)
    (hpos : G.IsPositiveCharge (G.suppliedCharge supply m)) :
    G.IsSubcriticalLaw ((Condensation.cutGraph G).pricingOutput (G.suppliedCharge supply m) m
      (G.suppliedChargedLfp supply m)) := by
  let cp : G.CutPricing :=
    { charge := G.suppliedCharge supply m
      shares := m
      solvedCharge := G.suppliedChargedLfp supply m
      charge_pos := hpos
      isShareVector := hm
      isFixedPoint := G.isNonnegFixedPoint_suppliedChargedLfp hG hm.1 hsup hpos }
  exact CutPricing.isSubcriticalLaw_drawnRows cp

end Skeleton

/-! ### The drawn assignments -/

namespace Skeleton

/-- **The priced rows are subcritical.** On a skeleton, the output rows of a priced grammar and the
rows a cut pricing draws both have a subcritical mean matrix. -/
theorem isSubcriticalLaw_of_pricingOutput_or_drawnRows {V : Type*} [Fintype V]
    {G : Skeleton V} [DecidableEq V] (Q : G.ProdFun)
    (hQ : (∃ P : G.PricedGrammar, P.output = Q) ∨ ∃ cp : G.CutPricing, cp.drawnRows = Q) :
    G.IsSubcriticalLaw Q := by
  rcases hQ with ⟨P, rfl⟩ | ⟨cp, rfl⟩
  · exact P.isSubcriticalLaw_output
  · exact CutPricing.isSubcriticalLaw_drawnRows cp

end Skeleton

/-! ### The priced rows, and their derivation law -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The rows of a priced law.** A row assignment is drawn when it is the pricing
output of a priced grammar, or the rows a cut pricing draws on the skeleton. -/
def IsDrawnRows (G : Skeleton V) (Q : G.ProdFun) : Prop :=
  (∃ P : G.PricedGrammar, P.output = Q) ∨ ∃ cp : G.CutPricing, cp.drawnRows = Q

/-- **A priced law has a subcritical mean matrix**, on a skeleton. -/
theorem isSubcriticalLaw_of_isDrawnRows {Q : G.ProdFun}
    (hQ : IsDrawnRows G Q) : G.IsSubcriticalLaw Q := by
  rcases hQ with ⟨P, rfl⟩ | ⟨cp, rfl⟩
  · exact P.isSubcriticalLaw_output
  · exact Skeleton.CutPricing.isSubcriticalLaw_drawnRows cp

/-- **The rows of a priced law are a probability law on every rule.** -/
theorem isProperLaw_of_isDrawnRows {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {Q : G.ProdFun}
    (hQ : IsDrawnRows G Q) : G.IsProperLaw Q := by
  rcases hQ with ⟨P, rfl⟩ | ⟨cp, rfl⟩
  · exact P.output_isProperLaw
  · exact cp.drawnRows_isProperLaw

/-- **The rows of a priced law are strictly positive**, on a skeleton. -/
theorem isPositiveLaw_of_isDrawnRows {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    {Q : G.ProdFun} (hQ : IsDrawnRows G Q) : G.IsPositiveLaw Q := by
  rcases hQ with ⟨P, rfl⟩ | ⟨cp, rfl⟩
  · exact P.output_pos
  · intro R p
    rw [Skeleton.CutPricing.drawnRows_apply cp R p]
    exact cp.output_pos R p

end Skeleton

namespace BatchCollision

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The offspring law of the rows of a priced law is subcritical**, on a skeleton: the expected
generation-`n` population founded by any rule tends to zero. -/
theorem isSubcritical_rowsLaw {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) : DerivationLaw.IsSubcritical (G.rowsLaw Q hQp) :=
  DerivationLaw.isSubcritical_ofAssignment hQp.1 hQp.2
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)

section Derivation

variable {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q)

include hQ

/-- **The mass the derivation law gives one derivation** is the weight its tree carries under the
offspring law of the rows. Here `Q` are the rows of a priced law, and they are proper. -/
theorem derivationMeasure_apply_singleton (s : V) (τ : G.Derivation s) :
    G.derivationMeasure Q hQp s {τ} = DerivationLaw.derivMass (G.rowsLaw Q hQp) τ := by
  rw [G.derivationMeasure_of_isSubcritical Q hQp s (isSubcritical_rowsLaw hQ hQp),
    PMF.toMeasure_apply_singleton _ τ (MeasurableSet.singleton τ),
    DerivationLaw.derivPMF_apply]

/-- **The derivation law of priced rows is a probability measure**, on a skeleton: the derivation
from a rule is finite almost surely. -/
theorem isProbabilityMeasure_derivationMeasure (s : V) :
    IsProbabilityMeasure (G.derivationMeasure Q hQp s) := by
  rw [G.derivationMeasure_of_isSubcritical Q hQp s (isSubcritical_rowsLaw hQ hQp)]
  infer_instance

end Derivation

end BatchCollision

open scoped BigOperators Topology ENNReal in
open Matrix in
open PricedGrammars.Skeleton in
/-- **The cut mean matrix is at most the mean matrix of the drawn rows on the whole skeleton, entry
by entry.** Every reference the cut skeleton keeps the full skeleton keeps too. -/
lemma CutDrawnComparison.meanMat_le_drawnMean {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (cp : G.CutPricing) (T S : V) :
    PricedGrammars.Skeleton.PricedGrammar.meanMat cp T S ≤ cp.drawnMean T S := by
  refine Finset.sum_le_sum fun p _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (cp.output_isProperLaw.1 T p)
  have hle : (Condensation.cutGraph G).mult T p S ≤ G.mult T p S := by
    by_cases h : S ∈ Condensation.component G T
    · exact le_of_eq (Condensation.cutGraph_mult_of_mem G p h)
    · rw [Condensation.cutGraph_mult_of_not_mem G p h]
      exact Nat.zero_le _
  exact_mod_cast hle

/-- **The cut solve at a rule reads the charge and the shares only on its component**: two charges
and two share functions agreeing on the productions of every rule of the component of `R` give the
same from-zero solve of the cut skeleton at `R`. -/
theorem Skeleton.cutGraph_chargedLfp_congr_charge_shares {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) {γ γ' m m' : G.ProdFun} {R : V}
    (hγ : ∀ T ∈ PricedGrammars.Condensation.component G R, ∀ (p : G.Production T), γ T p
        = γ' T
        p)
    (hm : ∀ T ∈ PricedGrammars.Condensation.component G R, ∀ (p : G.Production T), m T p
        = m' T
        p) :
    (PricedGrammars.Condensation.cutGraph G).chargedLfp γ m R =
    (PricedGrammars.Condensation.cutGraph G).chargedLfp γ' m' R := by
  have key : ∀ k, ∀ T, (Condensation.cutGraph G).Reach R T →
      ((Condensation.cutGraph G).chargedPhiAtShares γ m)^[k] 0 T =
        ((Condensation.cutGraph G).chargedPhiAtShares γ' m')^[k] 0 T := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro T hT
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hmT : m T = m' T := funext (hm T (G.mem_component_of_cutGraph_reach hT))
      rw [(Condensation.cutGraph G).chargedPhiAtShares_congr_of_reach R m
        (fun T hT p => (hγ T (G.mem_component_of_cutGraph_reach hT) p).symm) ih hT]
      unfold chargedPhiAtShares
      rw [hmT]
  exact iSup_congr fun k => key k R .refl

section

open PricedGrammars.Skeleton Matrix
open scoped ENNReal
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The row of a drawn triple** is `m_p·Γ(R)/(n_R·Γp(p))`: the output of a priced grammar with its
shares, solved charges and solved charges through the productions, or the drawn rows of a cut
pricing with its cut triple. -/
theorem Skeleton.eq_div_of_drawnTriple {Q m : G.ProdFun} {Γ : V → ℝ} {Γp : G.ProdFun}
    (h : (∃ P : G.PricedGrammar,
        P.output = Q ∧ P.shares = m ∧ P.solvedCharge = Γ ∧ P.prodSolvedCharge = Γp) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = Γp)
    (R : V) (p : G.Production R) : Q R p = m R p * Γ R / ((G.n R : ℝ) * Γp R p) := by
  rcases h with ⟨P, rfl, rfl, rfl, rfl⟩ | ⟨cp, rfl, rfl, rfl, rfl⟩
  · rfl
  · rfl

/-- The rows of a drawn triple are priced rows. -/
theorem Skeleton.isDrawnRows_of_drawnTriple {Q m : G.ProdFun} {Γ : V → ℝ} {Γp : G.ProdFun}
    (h : (∃ P : G.PricedGrammar,
        P.output = Q ∧ P.shares = m ∧ P.solvedCharge = Γ ∧ P.prodSolvedCharge = Γp) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = Γp) :
    Skeleton.IsDrawnRows G Q :=
  h.imp (fun ⟨P, hP, _⟩ => ⟨P, hP⟩) fun ⟨cp, hcp, _⟩ => ⟨cp, hcp⟩

/-- **Proper, strictly positive, subcritical rows are the rows of a priced law**: such rows force
the skeleton to be productive (`ImportedLaw.productive_of_importable`), and then they are the output
of a priced grammar at every positive charge (`Skeleton.exists_pricedGrammar_charge_output`). -/
theorem Skeleton.isDrawnRows_of_laws {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) : Skeleton.IsDrawnRows G Q := by
  have hγ : G.IsPositiveCharge (fun _ _ => (1 : ℝ)) := fun _ _ => one_pos
  obtain ⟨hfp, hout⟩ := ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge hγ hQ hsub
  exact Or.inl ⟨⟨_, G.chartInv _ Q, G.expectedCharge _ Q, hγ,
    ChargedChartBijection.isShareVector_chartInv hγ hQ hpos hsub, hfp⟩, hout⟩

open MeasureTheory PricedGrammars.BatchCollision in
/-- On a skeleton the derivation law of the drawn rows of a cut pricing is a
probability measure from every rule. -/
theorem Skeleton.CutPricing.isProbabilityMeasure_drawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (cp : G.CutPricing) (R : V) : MeasureTheory.IsProbabilityMeasure (G.derivationMeasure
    cp.drawnRows (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) R) :=
  ⟨G.derivationMeasure_univ_of_isSubcriticalLaw cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) R⟩

open MeasureTheory in
/-- At a positive charge and unnormalised shares, the component pass reaches the value of the
fixed point `Γ` at a rule at the stage one past the rank of its component. -/
theorem Skeleton.componentPassStage_componentRank_succ {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    G.componentPassStage γ m (PricedGrammars.Condensation.componentRank G R + (1 : ℕ)) R =
    Γ R :=
  componentPassStage_eq_of_componentRank_lt hγ hm hΓ _ R (Nat.lt_succ_self _)

open MeasureTheory in
/-- At a nonnegative fixed point the effective charge of a rule's component dominates the
charge. -/
theorem Skeleton.le_effectiveCharge_of_isNonnegFixedPoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) (p : G.Production R) : γ R p ≤
    G.effectiveCharge γ Γ (PricedGrammars.Condensation.component G R) R p :=
  Condensation.le_componentCharge G γ (fun S _ => hΓ.1 S) p

end

end PricedGrammars

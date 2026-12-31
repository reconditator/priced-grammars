/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CodeLengthCharge
public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances

/-!
# Joint block/child moments and the code-length charge on a general charge

Two named objects on the rows of a grammar skeleton.

The **joint moments** of a block quantity `y` and the child counts: at a rule `R`, under rows `Q`,
`𝒯_{a,d}[R; S_1,…,S_d] = ⟨y^a · c(S_1)⋯c(S_d)⟩_R`, the row mean of the `a`-th power of `y` times
the product of the multiplicities of `S_1,…,S_d` among the children of the production. At `a = 0`
it is the visit tensor `𝒯_d`.

The **code-length charge on a charge** `γ`: `γ + γ^code_{Q′}`, where `γ^code_{Q′}(p) = −ln Q′(p|R)`
is the code-length statistic of rows `Q′`. At the unit charge it is the code-length charge
`1 + γ^code_{Q′}`.

## Main definitions

- `Skeleton.jointVisitTensor`: the joint moment `⟨y^a · c(S_1)⋯c(S_d)⟩_R` under rows `Q`.

The code-length charge on a charge, `Skeleton.codeLengthChargeOn` (the charge
`γ + codeStat Q′`), is defined in `CodeLengthCharge` and read here.

## Main results

- `Skeleton.jointVisitTensor_apply`: the joint moment unfolds to the row mean
  `pricedAvg Q R (fun p => y R p ^ a * ∏ i, mult R p (S i))`.
- `Skeleton.jointVisitTensor_zero`: at `a = 0` the joint moment is the visit tensor
  `Skeleton.visitTensor`, for every rows `Q`, block quantity `y`, order `d` and arguments.
- `Skeleton.codeLengthCharge_eq_codeLengthChargeOn_unitCharge`: the code-length charge
  `Skeleton.codeLengthCharge` is the code-length charge on the unit charge.
- `Skeleton.isPositiveCharge_codeLengthChargeOn`: for a positive charge `γ` and proper rows
  `Q′`, the code-length charge on `γ` is a positive charge.

## Modeling decisions

- Rows `Q` and the block quantity `y` are arbitrary functions on productions (`ProdFun`); the row
  mean is the `Skeleton.pricedAvg`, so the joint moment is defined at every row
  assignment, proper or not, and at every block quantity. The child multiplicities are the natural
  numbers `mult R p S`, cast to `ℝ`.
- The code-length statistic is the `Skeleton.codeStat`, with value `0` at a
  production of zero row (`ln 0 = 0`); the charge `γ` is any function on productions, positivity
  being a separate hypothesis where it is needed.

## Scope

- The file defines the two objects and proves their unfolding, the reduction of the joint moment at
  `a = 0` to the visit tensor, the identification of the unit-charge case with the code-length
  charge, positivity of the code-length charge on a positive charge at proper rows `Q′`, and two
  readings of divergences through the code-length charge
  (`LawVisitation.rowKL_eq_pricedAvg_codeLengthChargeOn_sub`,
  `LawVisitation.treeDivergence_eq_sum_visits_codeLengthChargeOn`). It proves no property of the
  joint moments beyond these (no factorisation or cumulant identity).
- Positivity uses properness of `Q′` (so that `−ln Q′(p|R) ≥ 0`); without it the code-length
  statistic can be negative and positivity is not claimed.
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The joint block/child moment** `𝒯_{a,d}[R; S_1,…,S_d] = ⟨y^a · c(S_1)⋯c(S_d)⟩_R`: under rows
`Q` at the rule `R`, the row mean of the `a`-th power of the block quantity `y` times the product of
the multiplicities of `S_1,…,S_d` among the children of the production. -/
def jointVisitTensor (Q y : G.ProdFun) (a d : ℕ) (R : V) (S : Fin d → V) : ℝ :=
  G.pricedAvg Q R (fun p => y R p ^ a * ∏ i, (G.mult R p (S i) : ℝ))

/-- The joint moment unfolds to its row mean. -/
lemma jointVisitTensor_apply (Q y : G.ProdFun) (a d : ℕ) (R : V) (S : Fin d → V) :
    G.jointVisitTensor Q y a d R S =
      G.pricedAvg Q R (fun p => y R p ^ a * ∏ i, (G.mult R p (S i) : ℝ)) := rfl

/-- At power zero of the block quantity the joint moment is the visit tensor. -/
@[simp]
lemma jointVisitTensor_zero (Q y : G.ProdFun) (d : ℕ) (R : V) (S : Fin d → V) :
    G.jointVisitTensor Q y 0 d R S = G.visitTensor Q d R S := by
  simp [jointVisitTensor, visitTensor]

/-- The code-length charge `1 + γ^code_{Q′}` is the code-length charge on the unit charge. -/
lemma codeLengthCharge_eq_codeLengthChargeOn_unitCharge (Q' : G.ProdFun) :
    G.codeLengthCharge Q' = G.codeLengthChargeOn G.unitCharge Q' := rfl

/-- On a positive charge, the code-length charge of proper rows `Q′` is a positive charge. -/
theorem isPositiveCharge_codeLengthChargeOn {γ Q' : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ' : G.IsProperLaw Q') : G.IsPositiveCharge (G.codeLengthChargeOn γ Q') :=
  fun R p => add_pos_of_pos_of_nonneg (hγ R p) (LawVisitation.codeStat_nonneg hQ' R p)

end Skeleton

open PricedGrammars.Skeleton in
open scoped BigOperators ENNReal in
/-- Read on the productions the first law uses, the row divergence from a strictly positive law
`Q′` is the row mean of the code-length charge on `γ`, less the row mean of `γ`, less the row
mean of the code-length statistic of the first law; `γ` is any real production function. -/
theorem LawVisitation.rowKL_eq_pricedAvg_codeLengthChargeOn_sub {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q' : G.ProdFun} (hQ' : G.IsPositiveLaw Q')
    (Q γ : G.ProdFun) (R : V) : PricedGrammars.VisitKL.rowKL G Q Q' R = G.pricedAvg Q R
    (G.codeLengthChargeOn γ Q' R) - G.pricedAvg Q R (γ R) - G.pricedAvg Q R (G.codeStat Q R) := by
  rw [rowKL_eq_pricedAvg_logRatioStat]
  simp only [pricedAvg_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : Q R p = 0
  · simp [h]
  · rw [logRatioStat_apply, codeLengthChargeOn_apply, codeStat_apply, codeStat_apply,
      Real.log_div h (hQ' R p).ne']
    ring

open PricedGrammars.Skeleton in
open scoped BigOperators ENNReal in
/-- **The code length on a general charge is visit-weighted.** At proper subcritical rows `Q`,
strictly positive rows `Q′`, every real production function `γ` and every start `s`: `v^Q_s` is
finite, the expected charge at `γ + ℓ_{Q′}` is `Σ_R v_s(R)·⟨γ + ℓ_{Q′}⟩_R`, and
`KL_s(Q ‖ Q′) = Σ_R v_s(R)·(⟨γ + ℓ_{Q′}⟩_R − ⟨γ⟩_R − ⟨cl⟩_R)`, with `ℓ_{Q′}` and `cl` the
code-length statistics of `Q′` and of `Q`. -/
theorem LawVisitation.treeDivergence_eq_sum_visits_codeLengthChargeOn {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {Q' : G.ProdFun} (hQ' : G.IsPositiveLaw Q')
    (γ : G.ProdFun) (s : V) : (∀ (R : V), PricedGrammars.LawVisitation.visits Q s R ≠ ⊤) ∧
    G.expectedCharge (G.codeLengthChargeOn γ Q') Q s = ∑ R,
    (PricedGrammars.LawVisitation.visits Q s R).toReal * G.pricedAvg Q R
    (G.codeLengthChargeOn γ Q' R) ∧ PricedGrammars.VisitKL.treeDivergence G s Q Q' = ∑ R,
    (PricedGrammars.LawVisitation.visits Q s R).toReal * (G.pricedAvg Q R
    (G.codeLengthChargeOn γ Q' R) - G.pricedAvg Q R (γ R) - G.pricedAvg Q R (G.codeStat Q R)) :=
    by
  refine ⟨visits_ne_top hQ hsub s, expectedCharge_eq_sum_visits_pricedAvg hQ hsub _ s, ?_⟩
  rw [(treeDivergence_eq_sum_visits_rowKL hQ hsub hQ' s).2.2.2]
  exact Finset.sum_congr rfl fun R _ => by
    rw [rowKL_eq_pricedAvg_codeLengthChargeOn_sub hQ' Q γ]

end PricedGrammars

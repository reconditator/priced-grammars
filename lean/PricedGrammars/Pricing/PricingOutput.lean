/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ImpliedCharge
public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.ChargedOperator.RowNormalizedLaw
public import PricedGrammars.Classical.InformationTheory.ItakuraSaitoDivergence
public import PricedGrammars.Classical.NonnegMatrix.Basic
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.Skeleton.OneReferenceClass
public import PricedGrammars.Skeleton.RefSetWithCost
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The pricing output, priced grammars, external laws, the chart and the import readings

At a charge `γ`, shares `m` and a state `x`, the pricing reads off the production charges
`γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` (where `c_p(S)` counts the references of `p` to `S` and `n_R` is
the number of productions of `R`), the output `P(p|R) = m_p·x(R)/(n_R·γ_x(p))`, the mean matrix
`M(R,S) = Σ_p P(p|R)·c_p(S)` and the charge per node `d(R) = Σ_p P(p|R)·γ(p)`. This file names these
objects at a general charge and general shares, bundles a fixed point into a priced grammar, names
the share-accounted triples, the objects read from an external law by the chart (its mean matrix,
charge vector, expected charge and the production charges at it), the chart in its two directions
(it prices shares to a law and reads shares off a law), the readings of an external law (exact and
at a stated horizon) and the share-weighted Itakura–Saito objective.

## Main definitions

* `Skeleton.prodChargeFun`, `Skeleton.pricingOutput`, `Skeleton.meanMat`,
  `Skeleton.chargePerNodeOfOutput` — `γ_{Γ̄}`, `P`, `M`, `d` at `(γ, m, Γ̄)`.
* `Skeleton.PricedGrammar` — a positive charge, a share vector and a fixed point of the
  charged operator, with its output, mean matrix, charge per node and own chart.
* `Skeleton.IsShareAccounted` — a triple `(Γ̄, Γ̄(·), m)` whose implied charge is positive.
* `Skeleton.IsProperLaw`, `Skeleton.IsPositiveLaw`, `Skeleton.IsSubcriticalLaw`
  — an external law read by the chart: proper rows, strictly positive rows, mean matrix of spectral
  radius below one; `Skeleton.IsSafeLaw` — the three together.
* `Skeleton.expectedCharge`, `Skeleton.prodChargeAtExpected` —
  `Γ̄^γ_Q = Σ_k M_Q^k d^γ_Q` and `Γ̄^γ_Q(p)`, read with the mean matrix `Skeleton.meanMatrix`
  (`M_Q`) and the charge per node `Skeleton.chargePerNode` (`d^γ_Q`).
* `Skeleton.chart`, `Skeleton.chartInv`, `Skeleton.rechartShares`,
  `Skeleton.unitCharge`, `Skeleton.equalShares`, `Skeleton.unitChart` — the chart
  pricing `m ↦ P_{γ,m}`, the chart reading off `Q ↦ n_R·Q·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)`, the change of chart,
  the unit charge, the equal shares and the unit chart.
* `Skeleton.IsProperLaw.support` — the support of a proper law as a kept set
  (`Skeleton.IsProperLaw.isKeptSet_supportMask`).
* `Skeleton.supportRestrict` — restriction of a production function to the support of a law
  (the exact import of a law is the share vector the chart reads off it on that support
  preconditioned at the start).
* `Skeleton.horizonExpectedCharge`, `Skeleton.prodChargeAtHorizon`,
  `Skeleton.horizonShares`, `Skeleton.normalizeRows` — the horizon-`K` reading and the
  row normalisation of external positive weights.
* `Skeleton.shareISObjective` — `y ↦ Σ_p m_p·IS(y, Γ̄(p))` at a rule.
* `Skeleton.normalCost`, `Skeleton.normalFormGraph` — the normal form of a positive
  charge, `γ = γ_min·(1 + cost)`, carried as a cost field.
* `Skeleton.rescaledCost`, `Skeleton.rescaledGraph` — for a floor `0 < a ≤ γ`, the
  cost `γ/a − 1` and the skeleton carrying it, whose step charge is `γ/a`.

## Main results

Mostly definitional lemmas: unfolding equations of every object, the vanishing of the horizon-`0`
accumulated charge, and the fields read through a priced grammar. Besides those:

* `Skeleton.rescaledCost_nonneg` — the rescaled cost is nonnegative at a floor
  `0 < a ≤ γ`.
* `Skeleton.chart_eq_of_equiv` — two rules whose productions correspond with equal charges,
  shares and numbers of references have corresponding chart rows.
* `Skeleton.prodChargeFun_pos_of_nonneg` — the production
  charges `γ_x(p)` are positive at a positive charge and a nonnegative state.
* `Skeleton.chargedPhiAtShares_le_div_mul_prodChargeFun` — the ceiling of the charged
  operator at shares: at positive unnormalised shares and positive production charges it is at most
  `(n_R / m_q)·γ_x(q)` for every production `q` of `R`.
* `Skeleton.chargedPhiAtShares_orderProperties` — the order properties of the charged operator at
  shares on a skeleton, bundled.
* `UnnormalizedSharePricing.isProperLaw_pricingOutput` — at a nonnegative fixed point, a positive
  charge and positive unnormalised shares the pricing output is a proper law, whatever the shares
  sum to.
* `UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec`,
  `UnnormalizedSharePricing.chargePerNode_add_meanMatrix_mulVec_le` — the average production charge
  of the output read as a law is `(Σ_p m_p / n_R)·Γ̄(R)`, hence at most `Γ̄(R)` when `Σ_p m_p ≤
  n_R`.
* `Skeleton.PricedGrammar.prodCharge_charge_solvedCharge_pos` — the solved charges through
  the productions of a priced grammar are positive.
* `Skeleton.PricedGrammar.solvedCharge_pos`, `Skeleton.PricedGrammar.output_pos`,
  `Skeleton.PricedGrammar.chargePerNode_pos` — on a skeleton, `Γ̄ > 0`, `P > 0` and `d > 0`.
* `Skeleton.impliedCharge_prodChargeFun`,
  `Skeleton.prodChargeFun_impliedCharge` — the two round trips between a charge and the
  production charges it prices at a state.
* `Skeleton.isShareAccounted_prodChargeFun`, `Skeleton.IsShareAccounted.isNonnegFixedPoint`,
  `Skeleton.shareAccounted_pricingData_correspondence` — on a skeleton, the pricing data of a
  positive charge and a share vector at a nonnegative fixed point are share-accounted, every
  share-accounted triple is the pricing data of its implied charge, and the two together.
* `Skeleton.prod_rpow_mem_Icc_of_isProperLaw` — for proper rows `Q` on a skeleton
  and nonnegative exponents `c`, `0 ≤ Π_R Π_p Q(p)^{c(p)} ≤ 1`.
* `Skeleton.chargePerNode_pos` — on a skeleton, a charge positive on every
  production and a proper law give a positive charge vector at every rule.
* `Skeleton.chargePerNode_add_mulVec_le_of_sum_mul_prodChargeFun_le` — the accumulated-charge
  inequality `Σ_p Q(p|R)·γ_x(p) ≤ x(R)` gives the affine supersolution inequality
  `d^γ_Q + M_Q·x ≤ x`.
* `Skeleton.charge_le_prodChargeFun_of_nonneg`,
  `Skeleton.add_le_prodChargeFun_of_mult_ne_zero` — at a nonnegative
  state the production charge is at least its charge, plus the state's value
  at any rule it references.
* `Skeleton.structuralBound_le_maxCharge_mul`, `Skeleton.structuralBound_pos_le_smul`
  — at nonnegative unnormalised shares the structural bound `B_{γ,m}` is at most `γ_max·B_{γ_u,m}`;
  on a productive skeleton at a positive charge and positive unnormalised shares it is
  also positive at every rule and scales with every positive factor on the charge.
* `MaskChargeRadius.meanMat_eq_sum_refSet` — on a one-reference skeleton, a mean
  matrix entry `M(R, S)` is a sum over the productions of `R` that reference `S`.

## Modeling decisions

* **The charge is a separate argument.** Every object takes `γ` and `m` as production functions;
  the skeleton's `cost` field is read only by `normalFormGraph`, which WRITES the normal-form cost
  of a charge into a copy of the skeleton, never reads a charge from it.
* **Probabilities are outputs.** `pricingOutput γ m x` is the `chargedPAtShares`, a function
  of the charge, the shares and the state. An external law `Q` is only read, by the chart: every
  object reading it takes `Q` as an argument and returns expected charges, matrices or shares; no
  object here forms a law from another law.
* **A priced grammar carries its fixed point as a proof.** `PricedGrammar` has fields for `γ`, `m`,
  `Γ̄`, positivity of `γ` on every production, `m` a share vector, and `Γ̄` a nonnegative fixed
  point. On an admissible skeleton (preconditioned at its start) every production is active, so the
  positivity field is the admissibility charge clause. Existence and uniqueness of the fixed point
  are theorems, not part of the object.
* **Share-accounted triples.** The harmonic equation
  `Γ̄(R) = n_R / Σ_p m_p/Γ̄(p)` is required at every rule.
* **Subcriticality of an external law** is `spectralRadius ℂ (M_Q.map ofReal) < 1`, the extended
  real radius, so no `toReal` junk enters the predicate.
* **The accumulated charge of an external law** is the `Matrix.neumannSolve`, the coordinatewise
  sum `Σ' k, (M_Q^k *ᵥ d^γ_Q) R`. JUNK VALUE: `0` at every coordinate where the series is not
  summable (Lean's `tsum`); it is the true sum whenever it converges, in particular when `Q` is
  subcritical (a theorem).
* **Division conventions.** `chartInv`, `horizonShares` and `normalizeRows` divide by a rule's
  accumulated charge or row sum; Lean's `a / 0 = 0` makes the value `0` where that divisor
  vanishes.
* **The chart reads the from-zero solve.**
  `chart γ m := pricingOutput γ m (chargedLfp γ m)` inherits `chargedLfp`'s junk
  value `0` at unbounded coordinates.
* **Change of chart is a composition.** `rechartShares γ γ' m := chartInv γ' (chart γ m)`; its
  closed form `m_p·(Γ̄'(p)/Γ̄(p))·(Γ̄(R)/Γ̄'(R))` is a theorem.
* **Horizons.** `horizonExpectedCharge γ Q K = Σ_{k<K} M_Q^k d^γ_Q` (`= 0` at `K = 0`),
  `prodChargeAtHorizon γ Q K` reads the horizon `K − 1` (natural subtraction: at `K = 0` it
  reads horizon `0`, the same as `K = 1`), and `horizonShares` divides by
  `horizonExpectedCharge γ Q K`.
* **Readings on a support.** The skeleton restricted to the `supportMask Q` (the
  productions with `Q > 0`) carries `γ` and `Q` restricted by `supportRestrict`; it is formed
  only from a proof that the support keeps a production at every rule (true of
  a proper law, `IsProperLaw.isKeptSet_supportMask`). Horizon readings on a support are the
  horizon objects of that restricted skeleton.
* **Normal form.** `normalCost γ = γ/γ_min − 1` with `γ_min` the `leastCharge` (over all
  productions, hence the `Nonempty` instance); `normalFormGraph` stores it in the
  `Skeleton.withCost`, which needs positivity of `γ` to make the cost nonnegative.
* **Rows of external weights.** `normalizeRows Q`, the name here of `Skeleton.rowNormalizedLaw`,
  divides each row of a positive weighted input by its sum: a reading of the input law, never an
  operation on a pricing output.

## Scope

Objects, their definitional lemmas, and the algebraic identities and positivity statements that read
straight off them. Nothing here proves that a priced grammar exists or is unique, that the mean
matrix of a priced grammar is subcritical, that its output finishes almost surely or that its fixed
point is the expected charge of its output, that the chart is a bijection or that its read-off
`chartInv` inverts its pricing `chart`, that the law's expected charge solves
`y = d + M·y` or is bounded by a supersolution, that horizon shares are share vectors or converge,
or that the Itakura–Saito objective is minimised at the solved charge.

## Tags

pricing, priced grammar, output, mean matrix, external law, chart, import, horizon
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The pricing output at `(γ, m, Γ̄)` -/

/-- **Production charges** `γ_Γ(p) = γ(p) + Σ_S c_p(S)·Γ(S)` at a charge `γ` and a state `Γ`:
`prodCharge γ Γ` as a production function. Here `c_p(S)` counts the references of `p` to `S`. -/
noncomputable def prodChargeFun (γ : G.ProdFun) (Γ : V → ℝ) : G.ProdFun :=
  fun _ p => G.prodCharge γ Γ p

/-- Unfolding the production charges. -/
@[simp]
lemma prodChargeFun_apply (γ : G.ProdFun) (Γ : V → ℝ) (R : V) (p : G.Production R) :
    G.prodChargeFun γ Γ R p = γ R p + ∑ S, (G.mult R p S : ℝ) * Γ S := rfl

/-- **The pricing output** `P(p|R) = m_p·x(R)/(n_R·γ_x(p))` at a charge `γ`, shares `m` and a state
`x`: the `chargedPAtShares`, as a production function. JUNK VALUE: `0` where `n_R·γ_x(p) = 0`
(Lean's `a / 0 = 0`). Here `n_R` is the number of productions of `R` and `γ_x(p)` the production
charge at `x`. -/
noncomputable def pricingOutput (γ m : G.ProdFun) (x : V → ℝ) : G.ProdFun :=
  fun _ p => G.chargedPAtShares γ m x p

/-- Unfolding the pricing output. -/
@[simp]
lemma pricingOutput_apply (γ m : G.ProdFun) (x : V → ℝ) (R : V) (p : G.Production R) :
    G.pricingOutput γ m x R p = m R p * x R / ((G.n R : ℝ) * G.prodCharge γ x p) := rfl

/-- **The mean matrix** `M(R,S) = Σ_p P(p|R)·c_p(S)` of the pricing output at `(γ, m, x)`. Here
`c_p(S)` counts the references of `p` to `S`. -/
noncomputable def meanMat (γ m : G.ProdFun) (x : V → ℝ) : Matrix V V ℝ :=
  G.meanMatrix (G.pricingOutput γ m x)

/-- The entries of the mean matrix. -/
@[simp]
lemma meanMat_apply (γ m : G.ProdFun) (x : V → ℝ) (R S : V) :
    G.meanMat γ m x R S = ∑ p : G.Production R, G.pricingOutput γ m x R p * (G.mult R p S : ℝ)
        := rfl

/-- **The charge per node** `d(R) = Σ_p P(p|R)·γ(p)` of the pricing output at
`(γ, m, x)`. -/
noncomputable def chargePerNodeOfOutput (γ m : G.ProdFun) (x : V → ℝ) : V → ℝ :=
  G.chargePerNode γ (G.pricingOutput γ m x)

/-- Unfolding the charge per node. -/
@[simp]
lemma chargePerNodeOfOutput_apply (γ m : G.ProdFun) (x : V → ℝ) (R : V) :
    G.chargePerNodeOfOutput γ m x R = ∑ p : G.Production R, G.pricingOutput γ m x R p * γ R p := rfl

/-! ### Priced grammars -/

/-- A **priced grammar** on the skeleton `G`: a charge positive on every production, a share
vector, and a nonnegative fixed point of the charged operator at that charge and those shares.
Its solved charges through the productions, output, mean matrix and charge per node are read by
`PricedGrammar.prodSolvedCharge`, `PricedGrammar.output`, `PricedGrammar.meanMat` and
`PricedGrammar.chargePerNode`. -/
structure PricedGrammar where
  /-- The charge `γ`. -/
  charge : G.ProdFun
  /-- The shares `m`. -/
  shares : G.ProdFun
  /-- The solved charges `Γ̄`. -/
  solvedCharge : V → ℝ
  /-- The charge is positive on every production. -/
  charge_pos : G.IsPositiveCharge charge
  /-- The shares form a share vector. -/
  isShareVector : G.IsShareVector shares
  /-- The solved charges are a nonnegative fixed point of `Φ_{γ,m}`. -/
  isFixedPoint : G.IsNonnegFixedPoint charge shares solvedCharge

namespace PricedGrammar

variable {G}

/-- The **solved charges through the productions** `Γ̄(p)` of a priced grammar. -/
noncomputable def prodSolvedCharge (P : G.PricedGrammar) : G.ProdFun :=
  G.prodChargeFun P.charge P.solvedCharge

/-- The **output** `P(p|R)` of a priced grammar. -/
noncomputable def output (P : G.PricedGrammar) : G.ProdFun :=
  G.pricingOutput P.charge P.shares P.solvedCharge

/-- The **mean matrix** of a priced grammar. -/
noncomputable def meanMat (P : G.PricedGrammar) : Matrix V V ℝ :=
  G.meanMat P.charge P.shares P.solvedCharge

/-- The **charge per node** of a priced grammar. -/
noncomputable def chargePerNode (P : G.PricedGrammar) : V → ℝ :=
  G.chargePerNodeOfOutput P.charge P.shares P.solvedCharge

/-- The solved charges through the productions of a priced grammar unfold. -/
@[simp]
lemma prodSolvedCharge_eq (P : G.PricedGrammar) : P.prodSolvedCharge
    = G.prodChargeFun P.charge P.solvedCharge := rfl

/-- The output of a priced grammar unfolds. -/
@[simp]
lemma output_eq (P : G.PricedGrammar) :
    P.output = G.pricingOutput P.charge P.shares P.solvedCharge := rfl

/-- The mean matrix of a priced grammar unfolds. -/
@[simp]
lemma meanMat_eq (P : G.PricedGrammar) : P.meanMat
    = G.meanMat P.charge P.shares P.solvedCharge := rfl

/-- The charge per node of a priced grammar unfolds. -/
@[simp]
lemma chargePerNode_eq (P : G.PricedGrammar) :
    P.chargePerNode = G.chargePerNodeOfOutput P.charge P.shares P.solvedCharge := rfl

/-- The solved charges of a priced grammar are nonnegative. -/
lemma solvedCharge_nonneg (P : G.PricedGrammar) (R : V) : 0 ≤ P.solvedCharge R :=
  P.isFixedPoint.1 R

/-- The solved charges of a priced grammar are fixed by the charged operator. -/
lemma chargedPhiAtShares_solvedCharge (P : G.PricedGrammar) (R : V) :
    G.chargedPhiAtShares P.charge P.shares P.solvedCharge R = P.solvedCharge R :=
  P.isFixedPoint.2 R

/-- The solved charges `Γ̄(p) = γ(p) + Σ_S c_p(S)·Γ̄(S)` through the productions of a priced grammar
are positive. Here `c_p(S)` counts the references of `p` to `S`. -/
theorem prodCharge_charge_solvedCharge_pos (P : G.PricedGrammar) {R : V} (p : G.Production R) :
    0 < G.prodCharge P.charge P.solvedCharge p :=
  add_pos_of_pos_of_nonneg (P.charge_pos R p)
    (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (P.solvedCharge_nonneg S))

/-- On a skeleton, the solved charge of a priced grammar is positive. -/
theorem solvedCharge_pos (P : G.PricedGrammar) (R : V) : 0
    < P.solvedCharge R := by
  rw [← P.chargedPhiAtShares_solvedCharge R]
  exact chargedPhiAtShares_pos P.isShareVector.1 fun p =>
      P.prodCharge_charge_solvedCharge_pos p

/-- On a skeleton, the output of a priced grammar is positive. -/
theorem output_pos (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    0 < P.output R p := by
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  exact div_pos (mul_pos (P.isShareVector.1 R p) (P.solvedCharge_pos R))
    (mul_pos hn (P.prodCharge_charge_solvedCharge_pos p))

/-- On a skeleton, the charge per node of a priced grammar is positive. -/
theorem chargePerNode_pos (P : G.PricedGrammar) (R : V) :
    0 < P.chargePerNode R := by
  have hne : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
  exact Finset.sum_pos (fun p _ => mul_pos (P.output_pos R p) (P.charge_pos R p))
    Finset.univ_nonempty

end PricedGrammar

/-! ### Share-accounted triples -/

/-- A **share-accounted** triple `(Γ, Γp, m)`: `Γ > 0` on rules, `Γp > 0` on productions, `m` a
share vector, the harmonic equation `Γ(R) = n_R / Σ_p m_p/Γp(p)` at every rule, and the implied
charge `γ_imp(p) = Γp(p) − Σ_S c_p(S)·Γ(S)` (the `impliedCharge`) positive. Here `n_R` is the
production count of `R` and `c_p(S)` the number of references of `p` to `S`. -/
structure IsShareAccounted (Γ : V → ℝ) (Γp m : G.ProdFun) : Prop where
  /-- The values `Γ` at the rules are positive. -/
  solvedCharge_pos : ∀ R, 0 < Γ R
  /-- The values `Γp` through the productions are positive. -/
  prodSolvedCharge_pos : ∀ R (p : G.Production R), 0 < Γp R p
  /-- The shares form a share vector. -/
  isShareVector : G.IsShareVector m
  /-- The value at a rule is the share-weighted harmonic mean of the values through its
  productions. -/
  harmonic : ∀ R, Γ R = (G.n R : ℝ) / ∑ p : G.Production R, m R p / Γp R p
  /-- The implied charge is positive. -/
  impliedCharge_pos : ∀ R (p : G.Production R), 0 < G.impliedCharge Γ Γp R p

/-- **Round trip on charges.** The implied charge at `Γ` of the values through the productions of
`γ` at `Γ` is `γ`. -/
theorem impliedCharge_prodChargeFun (γ : G.ProdFun) (Γ : V → ℝ) :
    G.impliedCharge Γ (G.prodChargeFun γ Γ) = γ :=
  G.impliedCharge_prodCharge γ Γ

/-- **Round trip on production values.** The values through the productions at `Γ` of the implied
charge of `Γp` at `Γ` are `Γp`. -/
theorem prodChargeFun_impliedCharge (Γ : V → ℝ) (Γp : G.ProdFun) :
    G.prodChargeFun (G.impliedCharge Γ Γp) Γ = Γp := by
  funext R p
  exact G.prodCharge_impliedCharge Γ Γp p

/-- **Pricing data are share-accounted.** On a skeleton, a charge positive on every production, a
share vector `m` and a nonnegative fixed point `Γ` of `Φ_{γ,m}` make `(Γ, w, m)` share-accounted,
with `w` the values through the productions of `γ` at `Γ`. -/
theorem isShareAccounted_prodChargeFun {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : G.IsShareAccounted Γ (G.prodChargeFun
        γ Γ) m := by
  have hw : ∀ R (p : G.Production R), 0 < G.prodChargeFun γ Γ R p := fun R p => by
    rw [prodChargeFun_apply]
    exact add_pos_of_pos_of_nonneg (hγ R p)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓ.1 S))
  have hn : ∀ R, G.n R ≠ 0 := G.n_ne_zero
  have hharm : ∀ R, Γ R = (G.n R : ℝ) / ∑ p : G.Production R,
      m R p / G.prodChargeFun γ Γ R p := fun R => by
    have h := hΓ.2 R
    unfold chargedPhiAtShares at h
    rw [← h]
    simp only [prodChargeFun, div_eq_mul_inv]
  refine ⟨fun R => ?_, hw, hm, hharm, fun R p => ?_⟩
  · rw [hharm R]
    have hne : Nonempty (G.Production R) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (hn R))
    refine div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn R))) ?_
    exact Finset.sum_pos (fun p _ => div_pos (hm.1 R p) (hw R p)) Finset.univ_nonempty
  · rw [impliedCharge_prodChargeFun]
    exact hγ R p

/-- **Share-accounted triples are fixed points.** A share-accounted triple `(Γ, Γp, m)` has `Γ` a
fixed point of the charged operator at the implied charge of `Γp` at `Γ` and the shares `m`. -/
theorem IsShareAccounted.isNonnegFixedPoint {Γ : V → ℝ} {Γp m : G.ProdFun}
    (h : G.IsShareAccounted Γ Γp m) : G.IsNonnegFixedPoint (G.impliedCharge Γ Γp) m Γ := by
  refine ⟨fun R => (h.solvedCharge_pos R).le, fun R => ?_⟩
  unfold chargedPhiAtShares
  rw [h.harmonic R]
  simp only [prodCharge_impliedCharge, div_eq_mul_inv]

/-- **Pricing data and share-accounted triples.** On a skeleton: the pricing data
of a positive charge and a share vector at a fixed point are share-accounted, with implied charge
the charge back; and every share-accounted triple has a positive implied charge, at which its
`Γ` is a fixed point for its shares, with values through the productions the prescribed ones. -/
theorem shareAccounted_pricingData_correspondence :
    (∀ γ m : G.ProdFun, G.IsPositiveCharge γ → G.IsShareVector m →
      ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ m Γ →
        G.IsShareAccounted Γ (G.prodChargeFun γ Γ) m
            ∧ G.impliedCharge Γ (G.prodChargeFun γ Γ) = γ) ∧
    (∀ (Γ : V → ℝ) (Γp m : G.ProdFun), G.IsShareAccounted Γ Γp m →
      G.IsPositiveCharge (G.impliedCharge Γ Γp) ∧
      G.IsNonnegFixedPoint (G.impliedCharge Γ Γp) m Γ ∧
      G.prodChargeFun (G.impliedCharge Γ Γp) Γ = Γp) :=
  ⟨fun _ _ hγ hm _ hΓ =>
      ⟨G.isShareAccounted_prodChargeFun hγ hm hΓ, G.impliedCharge_prodChargeFun _ _⟩,
    fun Γ Γp _ h =>
      ⟨h.impliedCharge_pos, IsShareAccounted.isNonnegFixedPoint G h,
        G.prodChargeFun_impliedCharge Γ Γp⟩⟩

/-! ### External laws read by the chart -/

/-- An assignment `Q` is a **proper law**: nonnegative, with rows summing to one at every rule. -/
def IsProperLaw (Q : G.ProdFun) : Prop :=
  (∀ R (p : G.Production R), 0 ≤ Q R p) ∧ ∀ R, ∑ p : G.Production R, Q R p = 1

/-- An assignment `Q` is **strictly positive** on every production. -/
def IsPositiveLaw (Q : G.ProdFun) : Prop := ∀ R (p : G.Production R), 0 < Q R p

variable {G} in
/-- **The prior factor of proper rows lies in `[0, 1]`**: for proper rows `Q` on a
skeleton and nonnegative exponents `c`, `0 ≤ Π_R Π_p Q(p)^{c(p)} ≤ 1`. -/
theorem prod_rpow_mem_Icc_of_isProperLaw {Q c : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hc : ∀ R (p : G.Production R), 0 ≤ c R p) :
    0 ≤ ∏ R, ∏ p : G.Production R, Q R p ^ c R p ∧
      ∏ R, ∏ p : G.Production R, Q R p ^ c R p ≤ 1 := by
  refine ⟨Finset.prod_nonneg fun R _ => Finset.prod_nonneg fun p _ =>
    Real.rpow_nonneg (hQ.1 R p) _, Finset.prod_le_one (fun R _ => Finset.prod_nonneg fun p _ =>
    Real.rpow_nonneg (hQ.1 R p) _) fun R _ => Finset.prod_le_one (fun p _ =>
    Real.rpow_nonneg (hQ.1 R p) _) fun p _ => Real.rpow_le_one (hQ.1 R p) ?_ (hc R p)⟩
  exact (Finset.single_le_sum (fun p _ => hQ.1 R p) (Finset.mem_univ p)).trans_eq (hQ.2 R)

/-- Unfolding the law's charge vector `d^γ_Q`. -/
@[simp]
lemma chargePerNode_apply (γ Q : G.ProdFun) (R : V) :
    G.chargePerNode γ Q R = ∑ p : G.Production R, Q R p * γ R p := rfl

/-- On a skeleton, a charge positive on every production and a proper law give a
positive charge vector `d^γ_Q(R) = Σ_p Q(p|R)·γ(p)` at every rule. -/
theorem chargePerNode_pos {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (R : V) : 0 < G.chargePerNode γ Q R := by
  have hex : ∃ p : G.Production R, 0 < Q R p := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h1 := hQ.2 R
    have h2 : ∑ p : G.Production R, Q R p ≤ 0 := Finset.sum_nonpos fun p _ => h p
    linarith
  obtain ⟨p, hp⟩ := hex
  rw [chargePerNode_apply]
  exact Finset.sum_pos' (fun q _ => mul_nonneg (hQ.1 R q) (hγ R q).le)
    ⟨p, Finset.mem_univ p, mul_pos hp (hγ R p)⟩

/-- **The accumulated-charge inequality gives the affine supersolution inequality**: if
`Σ_p Q(p|R)·γ_x(p) ≤ x(R)` at every rule, then `d^γ_Q + M_Q·x ≤ x` at every rule. Here `γ_x(p)` is
the production charge at `x`, `d^γ_Q` the charge vector and `M_Q` the mean matrix of `Q`. -/
theorem chargePerNode_add_mulVec_le_of_sum_mul_prodChargeFun_le {γ Q : G.ProdFun} {x : V → ℝ}
    (h : ∀ R, ∑ p : G.Production R, Q R p * G.prodChargeFun γ x R p ≤ x R) (R : V) :
    (G.chargePerNode γ Q + G.meanMatrix Q *ᵥ x) R ≤ x R := by
  have hR := h R
  simp only [prodChargeFun] at hR
  rw [sum_mul_prodCharge] at hR
  exact hR

section ExpectedCharge

variable [DecidableEq V]

/-- An assignment `Q` is **subcritical**: the spectral radius of its mean matrix, read through
the complexification, is below one. -/
def IsSubcriticalLaw (Q : G.ProdFun) : Prop :=
  spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1

/-- **A safe law**: an assignment whose rows are proper (nonnegative with sum one), strictly
positive and subcritical. -/
abbrev IsSafeLaw (Q : G.ProdFun) : Prop :=
  G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q

/-- On an empty rule type every law is subcritical: the mean matrix has empty spectrum. -/
theorem isSubcriticalLaw_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) [IsEmpty V] (Q : G.ProdFun) : G.IsSubcriticalLaw Q := by
  have h0 : (G.meanMatrix Q).map Complex.ofReal = (0 : Matrix V V ℝ).map Complex.ofReal :=
    Subsingleton.elim _ _
  unfold IsSubcriticalLaw
  rw [h0, Matrix.spectralRadius_zero_map_ofReal]
  exact zero_lt_one

/-- **The expected charge of a law** `Γ̄^γ_Q := Σ_{k≥0} M_Q^k d^γ_Q`, the `Matrix.neumannSolve`.
JUNK VALUE: `0` at every coordinate whose series is not summable. Here `M_Q` is the mean matrix of
`Q` and `d^γ_Q` its charge vector. -/
noncomputable def expectedCharge (γ Q : G.ProdFun) : V → ℝ :=
  (G.meanMatrix Q).neumannSolve (G.chargePerNode γ Q)

/-- **The expected charge is the mean vector** of `PricedGrammars.ChargedOperator.Moments` with the
charge as the statistic, by definition. The mean vector is the name at any real statistic. -/
lemma expectedCharge_eq_meanVector (γ Q : G.ProdFun) : G.expectedCharge γ Q = G.meanVector Q γ :=
  rfl

/-- Unfolding the law's expected charge `Γ̄^γ_Q`. -/
lemma expectedCharge_apply (γ Q : G.ProdFun) (R : V) :
    G.expectedCharge γ Q R = ∑' k, ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q) R := rfl

/-- **The production charges at the expected charge of a law**
`Γ̄^γ_Q(p) := γ(p) + Σ_S c_p(S)·Γ̄^γ_Q(S)`. Inherits the junk value `0` of `Skeleton.expectedCharge`
at the rules where its series is not summable. Here `c_p(S)` counts the references of `p` to `S`. -/
noncomputable def prodChargeAtExpected (γ Q : G.ProdFun) : G.ProdFun :=
  G.prodChargeFun γ (G.expectedCharge γ Q)

/-- Unfolding the law's expected charges `Γ̄^γ_Q(p)` through the productions. -/
@[simp]
lemma prodChargeAtExpected_apply (γ Q : G.ProdFun) (R : V) (p : G.Production R) :
    G.prodChargeAtExpected γ Q R p = γ R p + ∑ S,
        (G.mult R p S : ℝ) * G.expectedCharge γ Q S := rfl

/-! ### The chart -/

/-- **The chart reading off a law** at a charge `γ`, law to shares:
`m_p := n_R·Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)`. JUNK VALUE: `0` where `Γ̄^γ_Q(R) = 0`, and it inherits the
junk value of `expectedCharge`. -/
noncomputable def chartInv (γ Q : G.ProdFun) : G.ProdFun :=
  fun R p => (G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ Q R p / G.expectedCharge γ Q R

/-- Unfolding the chart's read-off. -/
@[simp]
lemma chartInv_apply (γ Q : G.ProdFun) (R : V) (p : G.Production R) :
    G.chartInv γ Q R p = (G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ Q R p
        / G.expectedCharge γ Q R :=
  rfl

variable {G} in
/-- The share identity at the shares the chart reads off: `n_R·Q(p|R)·Γ̄^γ_Q(p) = m_p·Γ̄^γ_Q(R)`
with `m = chartInv γ Q`, wherever `Γ̄^γ_Q(R) ≠ 0`. Here `n_R` is the number of productions of `R`.
-/
theorem mul_prodChargeAtExpected_eq {γ Q : G.ProdFun} {R : V} (hE :
    G.expectedCharge γ Q R ≠ 0)
    (p : G.Production R) :
    (G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ Q R p = G.chartInv γ Q R p
        * G.expectedCharge γ Q R := by
  rw [chartInv_apply, div_mul_cancel₀ _ hE]

end ExpectedCharge

/-- **The chart pricing shares** at a charge `γ`, shares to law: `m ↦ P_{γ,m}`, the pricing output
at the from-zero solve `chargedLfp γ m`. It inherits the junk value of
`chargedLfp`. -/
noncomputable def chart (γ m : G.ProdFun) : G.ProdFun :=
  G.pricingOutput γ m (G.chargedLfp γ m)

/-- Unfolding the chart. -/
lemma chart_eq (γ m : G.ProdFun) : G.chart γ m
    = G.pricingOutput γ m (G.chargedLfp γ m) := rfl

section SameLocalData

variable {W : Type*} [Fintype W] {H : Skeleton W}

/-- Two rules whose productions correspond along a bijection with equal charges, equal shares and
equal numbers of references have charts that agree along it. -/
theorem chart_eq_of_equiv (γ m : H.ProdFun) {R₁ R₂ : W}
    (e : H.Production R₁ ≃ H.Production R₂) (hγ : ∀ p, γ R₁ p = γ R₂ (e p))
    (hm : ∀ p, m R₁ p = m R₂ (e p)) (hmult : ∀ p S, H.mult R₁ p S = H.mult R₂ (e p) S)
    (p : H.Production R₁) : H.chart γ m R₁ p = H.chart γ m R₂ (e p) := by
  have hn : H.n R₁ = H.n R₂ := Fintype.card_congr e
  have hs := chargedLfp_eq_of_equiv γ m e hγ hm hmult
  simp only [chart, pricingOutput, chargedPAtShares, prodCharge, hn, hs, hγ, hm, hmult]

end SameLocalData

/-- **The unit charge** `γ ≡ 1`. -/
def unitCharge : G.ProdFun := fun _ _ => 1

/-- **The equal shares** `m ≡ 1`: every production gets share one. As a function on
productions it is the unit charge. -/
def equalShares : G.ProdFun := G.unitCharge

variable {G} in
/-- The equal shares form a share vector. -/
theorem isShareVector_equalShares : G.IsShareVector G.equalShares :=
  ⟨fun _ _ => one_pos, G.isShareNormalized_one⟩

/-- **The unit chart**: the chart at the unit charge. -/
noncomputable def unitChart (m : G.ProdFun) : G.ProdFun := G.chart G.unitCharge m

/-- The **own chart** of a priced grammar: the chart at its own charge. -/
noncomputable def PricedGrammar.ownChart {G : Skeleton V} (P : G.PricedGrammar) :
    G.ProdFun → G.ProdFun :=
  G.chart P.charge

section Rechart

variable [DecidableEq V]

/-- **Change of chart**: the shares the chart at charge `γ'` reads off the law the chart at `γ`
prices from the shares `m`, i.e. `chartInv γ' (chart γ m)`. -/
noncomputable def rechartShares (γ γ' m : G.ProdFun) : G.ProdFun :=
  G.chartInv γ' (G.chart γ m)

/-- Unfolding the change of chart. -/
lemma rechartShares_eq (γ γ' m : G.ProdFun) :
    G.rechartShares γ γ' m = G.chartInv γ' (G.chart γ m) := rfl

end Rechart

/-! ### Import readings -/

variable {G} in
/-- **The support of a proper law keeps a production at every rule**: its row
sums to one there, so not every value can vanish. -/
theorem IsProperLaw.isKeptSet_supportMask {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    G.IsKeptSet (G.supportMask Q) := by
  intro R
  have hsum : ∑ _p : G.Production R, (0 : ℝ) < ∑ p : G.Production R, Q R p := by
    rw [hQ.2 R, Finset.sum_const_zero]; exact one_pos
  obtain ⟨p, -, hp⟩ := Finset.exists_lt_of_sum_lt hsum
  exact ⟨p, (G.mem_supportMask Q p).2 hp⟩

variable {G} in
/-- **The support of a proper law, as a kept set**: the productions of positive value. -/
noncomputable abbrev IsProperLaw.support {Q : G.ProdFun} (hQ : G.IsProperLaw Q) : G.KeptSet :=
  G.supportOf Q hQ.isKeptSet_supportMask

/-- The **restriction to the support** of a law `Q`: a production function `f` read on the
skeleton `G.maskSub (G.supportOf Q hA)`, whose productions at `R` are those with `Q(p|R) > 0`;
`hA` says that this support keeps a production at every rule. -/
def supportRestrict (Q f : G.ProdFun) (hA : G.IsKeptSet (G.supportMask Q)) :
    (G.maskSub (G.supportOf Q hA)).ProdFun :=
  fun _ p => f _ p.1

/-- Unfolding the restriction to the support. -/
@[simp]
lemma supportRestrict_apply (Q f : G.ProdFun) (hA : G.IsKeptSet (G.supportMask Q)) (R : V)
    (p : (G.maskSub (G.supportOf Q hA)).Production R) :
    G.supportRestrict Q f hA R p = f R p.1 := rfl

/-- **Rows of external positive weights, normalised**: `Q(p|R) / Σ_q Q(q|R)`, the name for an input
law of `Skeleton.rowNormalizedLaw`. JUNK VALUE: `0` on a row whose sum is `0`. -/
noncomputable abbrev normalizeRows (Q : G.ProdFun) : G.ProdFun :=
  G.rowNormalizedLaw Q

/-- Unfolding the row normalisation. -/
@[simp]
lemma normalizeRows_apply (Q : G.ProdFun) (R : V) (p : G.Production R) :
    G.normalizeRows Q R p = Q R p / ∑ q : G.Production R, Q R q := rfl

section Import

variable [DecidableEq V]

/-- **The accumulated charge at horizon `K`** `Γ̄^K := Σ_{k<K} M_Q^k d^γ_Q` (`Γ̄^0 = 0`). Here `M_Q`
is the mean matrix of the law `Q` and `d^γ_Q` its charge vector. -/
noncomputable def horizonExpectedCharge (γ Q : G.ProdFun) (K : ℕ) : V → ℝ :=
  ∑ k ∈ Finset.range K, (G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q

/-- The horizon-`0` accumulated charge vanishes. -/
@[simp]
lemma horizonExpectedCharge_zero (γ Q : G.ProdFun) : G.horizonExpectedCharge γ Q 0 = 0 := by
  simp [horizonExpectedCharge]

/-- **The production charges at horizon `K`** `Γ̄^K(p) := γ(p) + Σ_S c_p(S)·Γ̄^{K−1}(S)`. At `K = 0`
(natural subtraction) it reads horizon `0`, as at `K = 1`. Here `c_p(S)` counts the references of
`p` to `S` and `Γ̄^{K−1}` is the accumulated charge of the law `Q` at horizon `K − 1`. -/
noncomputable def prodChargeAtHorizon (γ Q : G.ProdFun) (K : ℕ) : G.ProdFun :=
  G.prodChargeFun γ (G.horizonExpectedCharge γ Q (K - 1))

/-- Unfolding the horizon production charges. -/
@[simp]
lemma prodChargeAtHorizon_apply (γ Q : G.ProdFun) (K : ℕ) (R : V) (p : G.Production R) :
    G.prodChargeAtHorizon γ Q K R p =
      γ R p + ∑ S, (G.mult R p S : ℝ) * G.horizonExpectedCharge γ Q (K - 1) S := rfl

/-- **The horizon-`K` reading** of a law `Q` at a charge `γ`: `m^K_p := n_R·Q(p|R)·Γ̄^K(p)/Γ̄^K(R)`.
JUNK VALUE: `0` where `Γ̄^K(R) = 0` (in particular everywhere at `K = 0`). Here `n_R` is the number
of productions of `R`, `Γ̄^K(R)` the accumulated charge at horizon `K` and `Γ̄^K(p)` the production
charge at that horizon. -/
noncomputable def horizonShares (γ Q : G.ProdFun) (K : ℕ) : G.ProdFun :=
  fun R p =>
      (G.n R : ℝ) * Q R p * G.prodChargeAtHorizon γ Q K R p / G.horizonExpectedCharge γ Q K R

/-- Unfolding the horizon reading. -/
@[simp]
lemma horizonShares_apply (γ Q : G.ProdFun) (K : ℕ) (R : V) (p : G.Production R) :
    G.horizonShares γ Q K R p =
      (G.n R : ℝ) * Q R p * G.prodChargeAtHorizon γ Q K R p
          / G.horizonExpectedCharge γ Q K R := rfl

end Import

/-! ### The Itakura–Saito objective -/

/-- **The share-weighted Itakura–Saito objective** at a rule `R`: `y ↦ Σ_p m_p·IS(y, w(p))`,
`IS(a, b) = a/b − log(a/b) − 1` (the `InformationTheory.ISdiv`). It is the Itakura–Saito objective
where `y` and the `w(p)` are positive; elsewhere the formula takes Lean's values of division and
logarithm.
-/
noncomputable def shareISObjective (m w : G.ProdFun) (R : V) (y : ℝ) : ℝ :=
  ∑ p : G.Production R, m R p * InformationTheory.ISdiv y (w R p)

/-- Unfolding the Itakura–Saito objective. -/
@[simp]
lemma shareISObjective_apply (m w : G.ProdFun) (R : V) (y : ℝ) :
    G.shareISObjective m w R y = ∑ p : G.Production R, m R p * InformationTheory.ISdiv y (w R p)
        := rfl

/-! ### The normal form of a charge -/

section NormalForm

variable [Nonempty ((R : V) × G.Production R)]

/-- **The normal-form cost** of a charge: `γ(p)/γ_min − 1`, with `γ_min` the least charge over all
productions, so that `γ = γ_min·(1 + cost)` whenever `γ_min ≠ 0`. JUNK VALUE: `−1` at every
production when `γ_min = 0`. -/
noncomputable def normalCost (γ : G.ProdFun) : G.ProdFun :=
  fun R p => γ R p / G.leastCharge γ - 1

/-- Unfolding the normal-form cost. -/
@[simp]
lemma normalCost_apply (γ : G.ProdFun) (R : V) (p : G.Production R) :
    G.normalCost γ R p = γ R p / G.leastCharge γ - 1 := rfl

/-- The normal-form cost of a positive charge is nonnegative. -/
lemma normalCost_nonneg {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (R : V) (p : G.Production R) :
    0 ≤ G.normalCost γ R p :=
  sub_nonneg.2 ((one_le_div ((leastCharge_pos_iff γ).2 hγ)).2 (leastCharge_le γ R p))

/-- **The normal-form skeleton** of a positive charge: the same combinatorics carrying the
normal-form cost `γ/γ_min − 1` in its `cost` field (the `Skeleton.withCost`). -/
noncomputable def normalFormGraph {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) : Skeleton V :=
  Skeleton.withCost G (G.normalCost γ) (G.normalCost_nonneg hγ)

end NormalForm

/-! ### The rescaled skeleton of a charge at a floor -/

section Rescale

/-- **The rescaled cost** `γ/a − 1` of a charge `γ` at a scale `a`: the step charge `1 + cost` of
a skeleton carrying it is `γ/a`. JUNK VALUE: `-1` at `a = 0`. -/
noncomputable def rescaledCost (γ : ∀ R, G.Production R → ℝ) (a : ℝ) : ∀ R, G.Production R → ℝ :=
  fun R p => γ R p / a - 1

/-- The rescaled cost is nonnegative at a floor `0 < a ≤ γ`. -/
theorem rescaledCost_nonneg {γ : ∀ R, G.Production R → ℝ} {a : ℝ} (ha : 0 < a)
    (hγa : ∀ R p, a ≤ γ R p) (R : V) (p : G.Production R) : 0 ≤ rescaledCost G γ a R p := by
  unfold rescaledCost
  rw [sub_nonneg, le_div_iff₀ ha, one_mul]
  exact hγa R p

/-- **The rescaled skeleton** of a charge `γ` at a floor `0 < a ≤ γ`: the same productions and
multiplicities, with the cost `γ/a − 1`, so that its step charge is `γ/a`. -/
noncomputable def rescaledGraph (γ : ∀ R, G.Production R → ℝ) {a : ℝ} (ha : 0 < a)
    (hγa : ∀ R p, a ≤ γ R p) : Skeleton V :=
  Skeleton.withCost G (rescaledCost G γ a) (rescaledCost_nonneg G ha hγa)

end Rescale

/-! ### Order structure of the operator against the production charges -/

section Order

variable {G} {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ}

/-- **The ceiling.** At positive unnormalised shares and positive production charges, for every
production `q` of `R`, `Φ_{γ,m}(x)(R) ≤ (n_R / m_q)·γ_x(q)`. Here `n_R` is the number of productions
of `R` and `γ_x(q)` the production charge at `x`. -/
theorem chargedPhiAtShares_le_div_mul_prodChargeFun (hm : ∀ R p, 0 < m R p)
    (hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ x p) {R : V} (q : G.Production R) :
    G.chargedPhiAtShares γ m x R ≤ (G.n R : ℝ) / m R q * G.prodChargeFun γ x R q := by
  have hq : 0 < m R q * (G.prodCharge γ x q)⁻¹ := mul_pos (hm R q) (inv_pos.mpr (hw R q))
  have hterm : m R q * (G.prodCharge γ x q)⁻¹ ≤ ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      :=
    Finset.single_le_sum (f := fun p => m R p * (G.prodCharge γ x p)⁻¹)
      (fun p _ => (mul_pos (hm R p) (inv_pos.mpr (hw R p))).le) (Finset.mem_univ q)
  rw [chargedPhiAtShares_apply]
  calc (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      ≤ (G.n R : ℝ) / (m R q * (G.prodCharge γ x q)⁻¹) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq hterm
    _ = (G.n R : ℝ) / m R q * G.prodChargeFun γ x R q := by
        rw [div_mul_eq_div_div, div_inv_eq_mul]
        rfl

/-- **Order properties of the charged operator at shares.** On a skeleton, at a positive charge `γ`
and positive unnormalised shares `m`, on the nonnegative orthant: the operator is monotone in the
state; it lies between `n_R·γ_min / Σ_p m_p` (with `γ_min` the least charge) and `(n_R /
m_q)·γ_x(q)` for every production `q` of `R`; at a share vector it is at least `γ_min`; it is
concave through the origin; it is positive at the origin; it is jointly homogeneous in the charge
and the state; and it is nondecreasing in the charge.

Kept, though the proof does not read it: `0 < a` and `x ≥ 0`, in the homogeneity. The operator acts
on states, which are `≥ 0`, at a charge, and a multiple of a charge is one only at a positive
factor. Here `n_R` is the number of productions of `R` and `γ_x(q)` the production charge at `x`. -/
theorem chargedPhiAtShares_orderProperties [Nonempty ((R : V) × G.Production R)]
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∀ x y : V → ℝ, 0 ≤ x → x ≤ y → G.chargedPhiAtShares γ m x ≤ G.chargedPhiAtShares γ m y) ∧
    (∀ x : V → ℝ, 0 ≤ x → ∀ R,
      (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) ≤ G.chargedPhiAtShares γ m x R ∧
      ∀ q : G.Production R,
        G.chargedPhiAtShares γ m x R ≤ (G.n R : ℝ) / m R q * G.prodChargeFun γ x R q) ∧
    (G.IsShareVector m → ∀ x : V → ℝ, 0 ≤ x → ∀ R, G.leastCharge γ ≤ G.chargedPhiAtShares γ m x R) ∧
    (∀ x : V → ℝ, 0 ≤ x → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a • G.chargedPhiAtShares γ m x + (1 - a) • G.chargedPhiAtShares γ m 0
          ≤ G.chargedPhiAtShares γ m (a • x)) ∧
    (∀ R, 0 < G.chargedPhiAtShares γ m 0 R) ∧
    (∀ a : ℝ, 0 < a → ∀ x : V → ℝ, 0 ≤ x →
      G.chargedPhiAtShares (a • γ) m (a • x) = a • G.chargedPhiAtShares γ m x) ∧
    (∀ γ' : G.ProdFun, γ ≤ γ' → ∀ x : V → ℝ, 0 ≤ x →
      G.chargedPhiAtShares γ m x ≤ G.chargedPhiAtShares γ' m x) := by
  refine ⟨fun x y hx hxy R => chargedPhiAtShares_mono_of_nonneg hγ hm hx hxy R,
    fun x hx R => ⟨mul_leastCharge_div_sum_le_chargedPhiAtShares hγ hm hx R, fun q =>
      chargedPhiAtShares_le_div_mul_prodChargeFun hm (fun _ p =>
          prodCharge_pos_of_pos_charge hγ hx p) q⟩,
    fun hsv x hx R => leastCharge_le_chargedPhiAtShares hγ hsv hx,
    fun x hx a ha0 ha1 R => ?_,
    fun R => chargedPhiAtShares_zero_pos hγ hm,
    fun a _ x _ => chargedPhiAtShares_smul_smul a,
    fun γ' hγγ' x hx R =>
      chargedPhiAtShares_mono_charge hm hγγ' (fun _ p => prodCharge_pos_of_pos_charge hγ hx p) R⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    chargedPhiAtShares_smul_concave hγ hm hx ha0 ha1 R

end Order

/-! ### The structural bound against the unit charge -/

/-- **Comparison with the unit charge**: `B_{γ,m} ≤ γ_max · B_{γ_u,m}` at every rule, for every
charge `γ` and nonnegative unnormalised shares `m`. Here `B` is the structural bound, `γ_max` the
largest charge and `γ_u` the unit charge. -/
theorem structuralBound_le_maxCharge_mul {γ m : G.ProdFun} (hm : ∀ R p, 0 ≤ m R p) (R : V) :
    G.structuralBound γ m R ≤ G.maxCharge γ * G.structuralBound G.unitCharge m R := by
  induction R using (measure G.depth).wf.induction with
  | _ R ih =>
    by_cases h : G.IsProductive R
    · rw [G.structuralBound_eq_of_live γ m h, G.structuralBound_eq_of_live G.unitCharge m h]
      have hnm : 0 ≤ (G.n R : ℝ) / m R (G.exists_witness_production h).choose :=
        div_nonneg (Nat.cast_nonneg _) (hm _ _)
      calc _ ≤ (G.n R : ℝ) / m R (G.exists_witness_production h).choose *
              (G.maxCharge γ + ∑ S, G.maxCharge γ *
                ((G.mult R (G.exists_witness_production h).choose S : ℝ) *
                  G.structuralBound G.unitCharge m S)) := by
            refine mul_le_mul_of_nonneg_left
              (add_le_add (G.le_maxCharge γ R _) (Finset.sum_le_sum fun S _ => ?_)) hnm
            by_cases hS : G.mult R (G.exists_witness_production h).choose S = 0
            · simp [hS]
            · rw [mul_left_comm]
              exact mul_le_mul_of_nonneg_left
                (ih S ((G.exists_witness_production h).choose_spec S hS)) (Nat.cast_nonneg _)
        _ = _ := by
            rw [← Finset.mul_sum]
            simp only [unitCharge]
            ring
    · rw [G.structuralBound_of_not_live γ m h, G.structuralBound_of_not_live _ m h, mul_zero]

/-- **The laws of the structural bound** on a productive skeleton, at a positive charge
`γ` and positive unnormalised shares `m`: the bound is positive at every rule, it is at most
`γ_max · B_{γ_u,m}`, and it scales with every positive factor on the charge.

Kept, though the proof does not read it: `0 < a`. The clause scales a charge, and the multiple of a
charge is a charge only at a positive factor. Here `B` is the structural bound, `γ_u` the unit
charge and `γ_max` the largest charge. -/
theorem structuralBound_pos_le_smul (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∀ R, 0 < G.structuralBound γ m R) ∧
    (∀ R, G.structuralBound γ m R ≤ G.maxCharge γ * G.structuralBound G.unitCharge m R) ∧
    ∀ a : ℝ, 0 < a → G.structuralBound (a • γ) m = a • G.structuralBound γ m :=
  ⟨fun R => G.structuralBound_pos hγ hm (hG R),
    G.structuralBound_le_maxCharge_mul fun R p => (hm R p).le,
    fun a _ => G.structuralBound_smul γ m a⟩

end Skeleton

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **Production charges are positive**: `γ_x(p) > 0` at a positive charge and a nonnegative
state. -/
theorem prodChargeFun_pos_of_nonneg (H : Skeleton V) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) {x : V → ℝ} (hx : 0 ≤ x) (R : V) (p : H.Production R) :
    0 < H.prodChargeFun γ x R p := by
  rw [prodChargeFun_apply]
  exact add_pos_of_pos_of_nonneg (hγ R p)
    (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))

end Skeleton

namespace UnnormalizedSharePricing

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun} {Γ : V → ℝ}

/-- **The output is a proper law at every unnormalised share family**: at a nonnegative fixed
point, a positive charge and positive unnormalised shares, the pricing output is nonnegative and
sums to one at every rule. -/
theorem isProperLaw_pricingOutput (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : G.IsProperLaw (G.pricingOutput γ m Γ) :=
  ⟨fun _ p => chargedPAtShares_nonneg (fun R p => (hm R p).le) hΓ.1
      (fun _ q => (prodCharge_pos_of_pos_charge hγ hΓ.1 q).le) p,
    fun _ => sum_chargedPAtShares hm hΓ.2 (fun _ q => prodCharge_pos_of_pos_charge hγ hΓ.1 q)⟩

/-- **The average production charge of the output keeps the share sum as a factor**: at a
nonnegative fixed point and a positive charge, `d(R) + (M·Γ)(R) = (Σ_p m_p / n_R)·Γ(R)`, with `d`
the charge vector and `M` the mean matrix of the output read as a law. Here `Γ` is the fixed point,
`m` the shares and `n_R` the number of productions of `R`. -/
theorem chargePerNode_add_meanMatrix_mulVec (hγ : G.IsPositiveCharge γ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    G.chargePerNode γ (G.pricingOutput γ m Γ) R + (G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ) R
      = (∑ p : G.Production R, m R p) / (G.n R : ℝ) * Γ R := by
  rw [← sum_chargedPAtShares_mul_prodCharge fun p => (prodCharge_pos_of_pos_charge hγ hΓ.1 p).ne']
  exact (sum_mul_prodCharge (G.pricingOutput γ m Γ) γ Γ R).symm

/-- Under `Σ_p m_p ≤ n_R`, the average production charge of the output is at most `Γ(R)`. Here `Γ`
is a nonnegative fixed point of the charged operator at `γ` and `m` and `γ` is a positive charge. -/
theorem chargePerNode_add_meanMatrix_mulVec_le (hγ : G.IsPositiveCharge γ)
    (hsub : ∀ R, ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) (hΓ : G.IsNonnegFixedPoint γ m
        Γ)
    (R : V) :
    G.chargePerNode γ (G.pricingOutput γ m Γ) R + (G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ) R
      ≤ Γ R := by
  rw [chargePerNode_add_meanMatrix_mulVec hγ hΓ R]
  exact mul_le_of_le_one_left (hΓ.1 R) (div_le_one_of_le₀ (hsub R) (Nat.cast_nonneg _))

end UnnormalizedSharePricing

open scoped BigOperators ENNReal in
open Skeleton in
/-- **A row entry of a probability law is at most one.** -/
theorem PoweredComponent.apply_le_one {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q) {R : V}
    (p : G.Production R) : Q R p ≤ (1 : ℝ) := by
  rw [← hQp.2 R]
  exact Finset.single_le_sum (fun q _ => hQp.1 R q) (Finset.mem_univ p)

open Filter Topology in
/-- **On a one-reference skeleton the production charge of a production that references a rule**
is the charge plus the multiplicity of that rule times its value `x(S)`. -/
theorem MaskChargeRadius.prodCharge_eq_of_oneReference {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V}
    (hone : PricedGrammars.Skeleton.OneReference G) (γ' : G.ProdFun) (x : V → ℝ)
    {R S : V} (p : G.Production R) (hp : G.mult R p S ≠ (0 : ℕ)) : G.prodCharge γ' x p = γ' R p
        + (↑(G.mult
    R p S) : ℝ) * x S := by
  have hsum : ∑ T : V, (G.mult R p T : ℝ) * x T = (G.mult R p S : ℝ) * x S := by
    refine Finset.sum_eq_single_of_mem S (Finset.mem_univ S) fun T _ hT => ?_
    have h0 : G.mult R p T = 0 := by
      by_contra hT0
      exact hT (hone R p T S hT0 hp)
    rw [h0]
    norm_num
  change γ' R p + ∑ T : V, (G.mult R p T : ℝ) * x T = _
  rw [hsum]

open Filter Topology in
/-- **The mean matrix entry as a sum over the productions that reference the column**, on a
one-reference skeleton. -/
theorem MaskChargeRadius.meanMat_eq_sum_refSet {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {m : G.ProdFun}
    (hone : PricedGrammars.Skeleton.OneReference G) (γ' : G.ProdFun) (x : V → ℝ)
    (R S : V) : G.meanMat γ' m x R S = ∑ p ∈ PricedGrammars.Skeleton.refSet G R S, m
    R p * x R * (↑(G.mult R p S) : ℝ) / ((↑(G.n R) : ℝ) * (γ' R p + (↑(G.mult R p S) : ℝ) * x S)) :=
    by
  have hsub : ∑ p ∈ Skeleton.refSet G R S,
      G.pricingOutput γ' m x R p * (G.mult R p S : ℝ)
      = ∑ p : G.Production R, G.pricingOutput γ' m x R p * (G.mult R p S : ℝ) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    have h0 : G.mult R p S = 0 := by
      by_contra h
      exact hp (Finset.mem_filter.2 ⟨Finset.mem_univ p, h⟩)
    rw [h0]
    norm_num
  rw [Skeleton.meanMat_apply, ← hsub]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmult : G.mult R p S ≠ 0 := (Finset.mem_filter.1 hp).2
  rw [Skeleton.pricingOutput_apply, prodCharge_eq_of_oneReference hone γ' x p hmult]
  ring

open Filter Topology in
/-- **An entry `M(T, S)` of the mean matrix is at least the probability of every production of `T`
that references `S`**: `Q(p|T) ≤ M(T, S)` when `Q` is proper and `p` has `S` among its references.
Here `M` is the mean matrix of `Q`. -/
theorem DiversityDivergence.le_meanMatrix {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {T S : V}
    (p : G.Production T) (hp : (1 : ℕ) ≤ G.mult T p S) : Q T p ≤ G.meanMatrix Q T S := by
  rw [Skeleton.meanMatrix_apply]
  calc Q T p ≤ Q T p * (G.mult T p S : ℝ) :=
        le_mul_of_one_le_right (hQ.1 T p) (by exact_mod_cast hp)
    _ ≤ _ := Finset.single_le_sum (f := fun q => Q T q * (G.mult T q S : ℝ))
        (fun q _ => mul_nonneg (hQ.1 T q) (Nat.cast_nonneg _)) (Finset.mem_univ p)

open Filter MeasureTheory PricedGrammars.Skeleton
  PricedGrammars.ShareCeilingFence in
open scoped ENNReal Topology in
/-- **The charge comparison on a closed set of rules.** On a set `C` of rules closed under the
references of their productions, with unnormalised shares `μ ≥ 0` and a charge at most `g` on `C`,
`B_{γ,μ} ≤ g·B_{γ_u,μ}` at every rule of `C`. Here `B` is the structural bound and `γ_u` the unit
charge. -/
theorem ShrinkMargins.structuralBound_le_mul_unitCharge_of_closed {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {C : Finset V}
    (hC : ∀ T ∈ C, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ (0 : ℕ) → S ∈ C) {γ μ : G.ProdFun}
    (hμ : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ μ R p) {g : ℝ}
    (hγ : ∀ T ∈ C, ∀ (p : G.Production T), γ T p ≤ g) (T : V) (hT : T ∈ C) : G.structuralBound γ μ T
        ≤ g *
    G.structuralBound G.unitCharge μ T := by
  induction T using (measure G.depth).wf.induction with
  | _ T ih =>
    by_cases h : G.IsProductive T
    · rw [G.structuralBound_eq_of_live γ μ h, G.structuralBound_eq_of_live G.unitCharge μ h]
      set p := (G.exists_witness_production h).choose
      have hnm : 0 ≤ (G.n T : ℝ) / μ T p := div_nonneg (Nat.cast_nonneg _) (hμ _ _)
      calc _ ≤ (G.n T : ℝ) / μ T p *
              (g + ∑ S, g * ((G.mult T p S : ℝ) * G.structuralBound G.unitCharge μ S)) := by
            refine mul_le_mul_of_nonneg_left
              (add_le_add (hγ T hT p) (Finset.sum_le_sum fun S _ => ?_)) hnm
            by_cases hS : G.mult T p S = 0
            · simp [hS]
            · rw [mul_left_comm]
              exact mul_le_mul_of_nonneg_left
                (ih S ((G.exists_witness_production h).choose_spec S hS) (hC T hT p S hS))
                (Nat.cast_nonneg _)
        _ = _ := by
            rw [← Finset.mul_sum]
            simp only [unitCharge]
            ring
    · rw [G.structuralBound_of_not_live γ μ h, G.structuralBound_of_not_live _ μ h, mul_zero]

/-- **The production charge is at least its charge plus the state's value at a
referenced rule**, at a nonnegative state. -/
theorem Skeleton.add_le_prodChargeFun_of_mult_ne_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun} {Γ : V → ℝ}
    (hΓ : ∀ (S : V), (0 : ℝ) ≤ Γ S) {R : V} {p : G.Production R} {S : V} (hS : G.mult R p S ≠ (0 :
        ℕ)) : γ
    R p + Γ S ≤ G.prodChargeFun γ Γ R p := by
  rw [prodChargeFun_apply]
  have h1 : (1 : ℝ) ≤ (G.mult R p S : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
  have h2 : Γ S ≤ (G.mult R p S : ℝ) * Γ S := le_mul_of_one_le_left (hΓ S) h1
  have h3 : (G.mult R p S : ℝ) * Γ S ≤ ∑ S', (G.mult R p S' : ℝ) * Γ S' :=
    Finset.single_le_sum (f := fun S' => (G.mult R p S' : ℝ) * Γ S')
      (fun S' _ => mul_nonneg (Nat.cast_nonneg _) (hΓ S')) (Finset.mem_univ S)
  linarith

/-- **The production charge is at least its charge** at a nonnegative
state. -/
theorem Skeleton.charge_le_prodChargeFun_of_nonneg {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun} {Γ : V → ℝ}
    (hΓ : ∀ (S : V),
        (0 : ℝ) ≤ Γ S) {R : V} (p : G.Production R) : γ R p ≤ G.prodChargeFun γ Γ R p := by
  rw [prodChargeFun_apply]
  have := Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) =>
    mul_nonneg (Nat.cast_nonneg (G.mult R p S)) (hΓ S)
  linarith

open Filter Topology in
/-- **The pricing output at a fixed point** is the share over the production charge, normalized over
the rule: `m_p Γ̄(p)⁻¹ / Σ_q m_q Γ̄(q)⁻¹`, at a rule. -/
theorem Skeleton.pricingOutput_eq_div_sum {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} {γ m : H.ProdFun} {Γ : V → ℝ} {y : V}
    (hfix : H.chargedPhiAtShares γ m Γ y = Γ y) (e : H.Production y) :
    H.pricingOutput γ m Γ y e = m y e * (H.prodChargeFun γ Γ y e)⁻¹ / ∑ q, m y q *
    (H.prodChargeFun γ Γ y q)⁻¹ := by
  rw [pricingOutput_apply, ← hfix, chargedPhiAtShares_apply]
  have hn : (H.n y : ℝ) ≠ 0 := by exact_mod_cast (H.n_ne_zero y)
  change m y e * ((H.n y : ℝ) / ∑ p, m y p * (H.prodChargeFun γ Γ y p)⁻¹) /
      ((H.n y : ℝ) * H.prodChargeFun γ Γ y e) = _
  have hnn : (H.n y : ℝ) * (H.n y : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (m y e * (∑ p, m y p * (H.prodChargeFun γ Γ y p)⁻¹)⁻¹ *
    (H.prodChargeFun γ Γ y e)⁻¹) * hnn

end PricedGrammars

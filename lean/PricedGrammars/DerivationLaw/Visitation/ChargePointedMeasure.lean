/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.MarkedDerivation
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Visitation.ChargePointedSpine

/-!
# The charge-pointed measure on marked derivations

Given a measure `μ` on the derivations from a rule `s` and a charge `γ`, the *charge-pointed
measure* on the marked derivations from `s` (`Skeleton.MarkedDerivation`) gives the derivation
`τ` marked at the node `u` the mass `μ{τ}·γ(p_u)`, `p_u` the production applied at `u`.
At a priced grammar, with `μ` the derivation law of its output, the mass is
`P(τ)·γ(p_u)`, the total mass is the solved charge `Γ̄(s)`, the expected charge of a derivation from
`s`, and the normalised measure, the *charge-pointed law*, is a probability measure.
The charge-pointed law is a measurement of the pricing output: it
is read off the derivation law and the charge, and nothing is drawn from it or installed.

## Main definitions

* `Skeleton.MarkedDerivation.markCharge` — the charge `γ(p_u)` of the production at the mark.
* `Skeleton.chargePointedMeasure` — the charge-pointed measure of a measure on derivations and a
  charge.
* `Skeleton.PricedGrammar.chargePointedMeasure` — the charge-pointed measure of a priced grammar,
  unnormalised.
* `Skeleton.PricedGrammar.chargePointedLaw` — the same divided by `Γ̄(s)`.

## Main results

* `Skeleton.chargePointedMeasure_apply`, `Skeleton.chargePointedMeasure_univ`,
  `Skeleton.chargePointedMeasure_singleton` — for every measure on derivations and every charge:
  the mass of a set of marked derivations is the lower integral of the charge summed over the
  marked nodes in the set; the total mass is `∫⁻ τ, Σ_u γ(p_u) dμ`; one marked derivation has
  mass `μ{τ}·γ(p_u)`.
* `Skeleton.PricedGrammar.chargePointedMeasure_singleton` — at every priced grammar, the marked
  derivation `(τ, u)` has mass `P(τ)·γ(p_u)`.
* `Skeleton.PricedGrammar.chargePointedMeasure_univ` — on a skeleton, the total mass is `Γ̄(s)`
  (from `Skeleton.PricedGrammar.lintegral_tsum_node_charge`).
* `Skeleton.PricedGrammar.isProbabilityMeasure_chargePointedLaw`,
  `Skeleton.PricedGrammar.chargePointedLaw_singleton` — on a skeleton, the charge-pointed law is a
  probability measure; at every priced grammar it gives `(τ, u)` the mass `P(τ)·γ(p_u)/Γ̄(s)`.

## Modeling decisions

* **A sum of point masses read through the derivation measure.** The charge-pointed measure is the
  bind of `μ` with the kernel sending `τ` to `Σ_u γ(p_u)·δ_{(τ, u)}`, so its masses are exactly the
  lower integrals of node sums against `μ` used in
  `PricedGrammars.DerivationLaw.Visitation.ChargePointedSpine`.
* **Generality.** `Skeleton.chargePointedMeasure` takes any measure on derivations and any real
  function in place of the charge (`ENNReal.ofReal` of it is used, so a negative entry counts as
  `0`); the priced-grammar version takes the derivation measure of the output and the grammar's own
  positive charge.
* **Normalisation.** `PricedGrammar.chargePointedLaw` multiplies by `Γ̄(s)⁻¹` in `[0, ∞]`; `Γ̄(s)`
  is a real number, so it is finite, and it is positive on a skeleton.
* **Measurement, not generation.** Nothing in this module draws from the charge-pointed measure or
  installs it; it is a reading of the pricing output and the charge.

## Scope

* Productivity is not assumed for the total mass `Γ̄(s)` or for the probability-measure
  property.
* No law of the split along the path to the mark (`Skeleton.SpineSplit`) is computed here: the
  path law, the independence of the off-path derivations and the depth law are not stated.

## Tags

charge-pointed measure, marked derivation, size-biased law, spine, expected charge
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}

/-- **The charge at the mark**: the charge of the production applied at the marked node, read as `0`
where it is negative. -/
noncomputable def MarkedDerivation.markCharge (γ : G.ProdFun) (x : G.MarkedDerivation s) : ℝ≥0∞ :=
  x.mark.prod.elim 0 fun e => ENNReal.ofReal (γ e.1 e.2)

/-- **The charge-pointed measure** of a measure `μ` on the derivations from `s` and a charge `γ`:
the derivation `τ` marked at `u` carries the mass `μ{τ}·γ(p_u)`, a negative charge counting as `0`.
-/
noncomputable def chargePointedMeasure (μ : Measure (G.Derivation s)) (γ : G.ProdFun) :
    Measure (G.MarkedDerivation s) :=
  μ.bind fun τ => Measure.sum fun u : Node τ =>
    MarkedDerivation.markCharge γ ⟨τ, u⟩ • Measure.dirac (⟨τ, u⟩ : G.MarkedDerivation s)

/-- **The mass of a set of marked derivations** is the lower integral, against `μ`, of the
charge summed over the marked nodes in the set. -/
theorem chargePointedMeasure_apply (μ : Measure (G.Derivation s)) (γ : G.ProdFun)
    (A : Set (G.MarkedDerivation s)) :
    G.chargePointedMeasure μ γ A =
      ∫⁻ τ, ∑' u : Node τ, A.indicator (MarkedDerivation.markCharge γ) ⟨τ, u⟩ ∂μ := by
  rw [chargePointedMeasure, Measure.bind_apply MeasurableSet.of_discrete
    Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun τ => ?_
  rw [Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun u => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul,
    ← Set.indicator_mul_right]
  simp only [Pi.one_apply, mul_one]

/-- **The total charge-pointed mass** is `∫⁻ τ, Σ_u γ(p_u) dμ`, a negative charge counting as `0`.
-/
theorem chargePointedMeasure_univ (μ : Measure (G.Derivation s)) (γ : G.ProdFun) :
    G.chargePointedMeasure μ γ Set.univ =
      ∫⁻ τ, ∑' u : Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) ∂μ := by
  rw [chargePointedMeasure_apply]
  simp only [Set.indicator_univ]
  rfl

/-- **The mass of one marked derivation** `(τ, u)` is `μ{τ}·γ(p_u)`, a negative charge counting as
`0`. -/
theorem chargePointedMeasure_singleton (μ : Measure (G.Derivation s)) (γ : G.ProdFun)
    (x : G.MarkedDerivation s) :
    G.chargePointedMeasure μ γ {x} = μ {x.tree} * MarkedDerivation.markCharge γ x := by
  obtain ⟨τ₀, u₀⟩ := x
  rw [chargePointedMeasure_apply, mul_comm, ← lintegral_indicator_const MeasurableSet.of_discrete]
  refine lintegral_congr fun τ => ?_
  by_cases hτ : τ = τ₀
  · subst hτ
    rw [Set.indicator_of_mem (Set.mem_singleton _)]
    refine (tsum_eq_single u₀ fun u hu => Set.indicator_of_notMem ?_ _).trans
      (Set.indicator_of_mem (Set.mem_singleton _) _)
    intro h
    exact hu (eq_of_heq (MarkedDerivation.mk.inj h).2)
  · rw [Set.indicator_of_notMem (show τ ∉ ({τ₀} : Set (G.Derivation s)) from hτ)]
    refine ENNReal.tsum_eq_zero.mpr fun u => Set.indicator_of_notMem ?_ _
    intro h
    exact hτ (MarkedDerivation.mk.inj h).1

namespace PricedGrammar

variable [DecidableEq V]

/-- **The charge-pointed measure of a priced grammar** on the marked derivations from `s`:
`(τ, u)` carries `P(τ)·γ(p_u)`, `P` the output and `γ` the charge. Unnormalised. -/
noncomputable def chargePointedMeasure (P : G.PricedGrammar) (s : V) :
    Measure (G.MarkedDerivation s) :=
  G.chargePointedMeasure (P.derivationMeasure s) P.charge

/-- **The charge-pointed law of a priced grammar**: the charge-pointed measure divided by the
solved charge `Γ̄(s)`. -/
noncomputable def chargePointedLaw (P : G.PricedGrammar) (s : V) :
    Measure (G.MarkedDerivation s) :=
  (ENNReal.ofReal (P.solvedCharge s))⁻¹ • P.chargePointedMeasure s

/-- **One marked derivation `(τ, u)` has charge-pointed mass `P(τ)·γ(p_u)`.** Here `P(τ)` is the
probability of `τ` under the output of the priced grammar and `γ` its charge. -/
theorem chargePointedMeasure_singleton (P : G.PricedGrammar) (s : V)
    (x : G.MarkedDerivation s) :
    P.chargePointedMeasure s {x} =
      ENNReal.ofReal (x.tree.prob P.output) * MarkedDerivation.markCharge P.charge x := by
  rw [chargePointedMeasure, Skeleton.chargePointedMeasure_singleton, derivationMeasure,
    RootConditioning.derivationMeasure_singleton G P.output_isProperLaw P.isSubcriticalLaw_output]

/-- **The total charge-pointed mass of a priced grammar from `s` is the solved charge** `Γ̄(s)`, on
a skeleton. -/
theorem chargePointedMeasure_univ (P : G.PricedGrammar) (s : V) :
    P.chargePointedMeasure s Set.univ = ENNReal.ofReal (P.solvedCharge s) :=
  (Skeleton.chargePointedMeasure_univ _ _).trans (P.lintegral_tsum_node_charge s)

/-- **The charge-pointed law gives `(τ, u)` the mass `P(τ)·γ(p_u)/Γ̄(s)`.** Here the law is that of
a priced grammar from `s`, `P(τ)` the probability of `τ` under its output, `γ` its charge and
`Γ̄(s)` its solved charge. -/
theorem chargePointedLaw_singleton (P : G.PricedGrammar) (s : V) (x : G.MarkedDerivation s) :
    P.chargePointedLaw s {x} =
      ENNReal.ofReal (x.tree.prob P.output) * MarkedDerivation.markCharge P.charge x /
        ENNReal.ofReal (P.solvedCharge s) := by
  rw [chargePointedLaw, Measure.smul_apply, chargePointedMeasure_singleton, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

/-- **The charge-pointed law of a priced grammar is a probability measure** on a skeleton. -/
theorem isProbabilityMeasure_chargePointedLaw (P : G.PricedGrammar) (s : V) :
    IsProbabilityMeasure (P.chargePointedLaw s) := by
  constructor
  rw [chargePointedLaw, Measure.smul_apply, chargePointedMeasure_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (P.solvedCharge_pos s)).ne' ENNReal.ofReal_ne_top

end PricedGrammar

end Skeleton

end PricedGrammars

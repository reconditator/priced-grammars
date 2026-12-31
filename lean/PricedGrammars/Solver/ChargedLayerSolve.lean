/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Epochs
public import PricedGrammars.Pricing.ComponentSystems
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedRate
import PricedGrammars.ChargedOperator.ChargedSolveBracket
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive

/-!
# The layer over a set of rules: standing hypotheses, its fixed point and rate, and how inaccurate
  supplied values and charges move it

Fix a skeleton `G`, a charge `γ`, unnormalised shares `m`, and a set `Vsol` of rules held fixed at
values `u`. The layer `G.layerSkeleton Vsol` keeps the rules off `Vsol` with their productions,
deletes every reference into `Vsol`, and pays it through the layer charge
`γ^u_p = γ_p + Σ_{S ∈ Vsol} c_p(S)·u(S)`. That the layer is again a skeleton of the kind the solver
theory is stated for, and that a fixed point of the whole skeleton restricts to the fixed point of
the layer priced in at itself, are other modules' lemmas (`ResolveChange`, `ComponentSystems`). The
statements below on the floor modulus, the bands and the rows are at a positive charge, a share
vector and a nonnegative fixed point `Γ̄` of the whole skeleton; those that give existence, compare
the floor modulus with a least charge, or follow a chain of layers also ask for a productive
skeleton. This module shows three things about the layer:

* the geometric rate theory transfers to the layer, with a floor modulus at least the ambient one
  read on the layer's rules;
* wrong priced-in values move the layer's fixed point by the same relative factor and by no more
  (propagation constant one, no spectral hypothesis), so along a chain of layers cut by a level
  function the errors compose as a product;
* the same holds when the layer's charge itself is supplied only up to a relative error, and the
  layer's pricing output (its rows) then lies within the ratio of the error bounds of the exact
  rows: a factor common to all the supplied data moves no row.

The reason for the second and third is homogeneity — scaling the charge and the state together
scales the operator — together with monotonicity in the charge: a relative band on `u` (or on the
supplied charge) becomes the same relative band on the layer charge, and the scaled restrictions
of the ambient fixed point are then a subsolution and a supersolution of the layer at the
perturbed charge.

## Main results

### The rate theory on the layer

* `ChargedLayer.iInf_div_le_layer_chargedFloorModulus` — the layer's floor modulus is at least
  the ambient ratio `Φ_{γ,m}(0)(R)/Γ̄(R)` minimised over the layer's rules: pricing in
  nonnegative values can only raise the floor.
* `ChargedLayer.layer_floorModulus_bounds`, `ChargedLayer.layer_warmStart_envelopes`,
  `ChargedLayer.layer_rate` — the floor modulus of the layer lies in `(0, 1]` and is at least the
  layer's least charge divided by the largest entry of the layer's fixed point, and at least that
  charge divided by the largest entry of the layer's structural bound; the two-sided geometric
  envelope per epoch holds on the layer from any trial state at most `a ≥ 1` times its fixed point;
  `layer_rate` is the bundle, together with the comparison with the ambient ratio and the exactness
  clause.
* `ChargedLayer.effectiveCharge_iInf_div_le_componentFloorModulus` — on the system carried by
  the component of a rule (the layer over the complement of the component), the floor modulus is at
  least the least effective charge divided by the largest solved charge of the component.

### Tolerance to wrong priced-in values

* `ChargedLayer.isNonnegFixedPoint_smul_layerRestrict` — a scaled restriction of the
  ambient fixed point solves the layer at the correspondingly scaled layer charge.
* `ChargedLayer.smul_le_of_layer_isNonnegFixedPoint`,
  `ChargedLayer.layer_isNonnegFixedPoint_le_smul` — the two halves of the band, in asymmetric form:
  if `a·Γ̄ ≤ u` on the priced-in rules with `0 < a ≤ 1` then `a·Γ̄ ≤ Γ̄_layer`, and if
  `0 ≤ u ≤ b·Γ̄` there with `1 ≤ b` then `Γ̄_layer ≤ b·Γ̄`; both for EVERY fixed point of the layer.
* `ChargedLayer.layer_band` — the symmetric statement: at relative accuracy `ε < 1` on the
  priced-in rules, the layer has a fixed point and every fixed point lies in `(1 ± ε)·Γ̄` off the
  priced-in rules. The propagation constant is one.
* `ChargedLayer.chain_band` — along a chain of layers cut by a level function, the computed
  values at a rule of level `k` lie in `∏_{i ≤ k}(1 ± ε_i)` of the ambient fixed point; and if
  every level is solved below its layer's fixed point, the computed values lie below the ambient
  fixed point.

### A supplied charge known up to a relative error

* `ChargedLayer.smul_layerCharge_le_layerCharge`, `ChargedLayer.layerCharge_le_smul_layerCharge`
  — the layer charge is monotone and homogeneous jointly in the charge and the priced-in values.
* The comparison of fixed points at two charges on a reference-closed set of rules, which the
  band statements below rest on, is in
  `PricedGrammars.ChargedOperator.ChargedSolveBracket`
  (`ChargedSolveBracket.smul_le_of_isNonnegFixedPoint_of_refClosed`,
  `ChargedSolveBracket.le_smul_of_isNonnegFixedPoint_of_refClosed`).
* `ChargedLayer.exists_layer_isNonnegFixedPoint_of_pos_off` — a layer has a fixed point
  when its charge is positive on the rules off the priced-in set and the priced-in values are
  nonnegative, on a productive skeleton at a share vector.
* `ChargedLayer.layer_band_of_supplied` — if the supplied charge off `Vsol` and the priced-in
  values on `Vsol` lie in `[a, b]` times the exact ones (`0 < a ≤ b`), every fixed point of the
  layer lies in `[a, b]` times the exact fixed point `Γ̄`, at a positive charge, a share vector
  and a fixed point `Γ̄` of the whole skeleton.
* `ChargedLayer.layer_band_supplied` — the symmetric form at relative accuracy `ε < 1`, with
  existence of the layer's fixed point (productive skeleton).
* `ChargedLayer.layer_rows_of_supplied`, `ChargedLayer.layer_rows_supplied` — the layer's rows at
  any of its fixed points lie within the factor `(1+ε)/(1−ε)` of the exact rows, and within `κ`
  when all supplied data lie in `[a, a·κ]` times the exact data.
* `ChargedLayer.chain_band_supplied` — along a chain of layers cut by a level function along
  which references never go up, with the charge supplied within `1 ± η_i` on the rules of level
  `i` and level `i` solved to relative accuracy `ε_i`, the computed values at a rule of level `k`
  lie in `∏_{i ≤ k}(1 ± η_i)(1 ± ε_i)` times `Γ̄`; and below `Γ̄` when the supplied charge is
  nowhere above `γ` and every level is solved below its layer's fixed point.

## Modeling decisions

* **No closure hypothesis is needed for the rate theory and the exact-charge band.** These hold
  for an arbitrary set `Vsol`: the layer operator is the ambient operator at the extended state,
  which is what drives the proofs, and that identity is available for every `Vsol`. In particular
  the restricted fixed point is the layer's fixed point whether or not `Vsol` is closed under
  references; closure is what makes the priced-in values available in the first place, not what
  makes the layer exact.
* **Priced-in values are read only on `Vsol`.** Hypotheses on `u` are stated as
  `∀ S ∈ Vsol, 0 ≤ u S` (and likewise for the bands), since the layer charge sums over `Vsol`.
  **The supplied charge is read only where the layer reads it**: on the productions of rules off
  `Vsol`. Its values on `Vsol` are free, so the ambient positivity of the supplied charge is never
  assumed in the one-layer statements.
* **The rate theory is instantiated, not redone.** The floor-modulus bounds and the epoch
  envelopes are the general ones at a charge and share vector, applied to the layer skeleton at
  the layer charge, the layer's unnormalised shares and the restricted fixed point.
* **The layer's standing hypotheses and its exactness are other modules' lemmas, used here.** That
  the layer is productive and carries a positive charge, a share vector and a least
  charge at least the ambient one is `ResolveChange`'s
  (`ChargedLayer.layerCharge_isPositiveCharge`, `ChargedLayer.layer_standing`); that a fixed point
  of the whole skeleton restricts to the layer's fixed point priced in at itself is
  `ChargedLayer.isNonnegFixedPoint_layerRestrict` of `ComponentSystems`; that a layer at
  nonnegative priced-in values has a fixed point is
  `ChargedLayer.exists_layer_isNonnegFixedPoint` of `ComponentSystems`; and that one
  application of the layer operator is exact when no layer rule references a layer rule is
  `ChargedLayer.layerPhiAtShares_eq_of_hasNoInLayerRef` of `ResolveChange`.
* **The component system is the layer over the complement of the component.** Its charge is the
  effective charge, so the least charge of the system is the least effective charge over the
  productions of the component, as a real infimum over a nonempty finite family.
* **Bands are stated for every fixed point**, not for a chosen solution: the hypothesis is that
  the computed vector is within the relative accuracy of some (equivalently, by uniqueness, of
  every) fixed point of the layer, and the conclusion bounds every fixed point. Existence is a
  separate statement, so no clause is vacuous.
* **Asymmetric halves first.** The halves take independent factors `a ≤ 1 ≤ b`; the symmetric
  band is the case `a = 1 − ε`, `b = 1 + ε`. The chains need the asymmetric form, since the
  accumulated factors are products.
* **Levels cut the chain.** Level `k`'s layer prices in exactly the rules of level `< k`. At the
  exact charge (`chain_band`) no monotonicity of levels along references is used: the induction is
  on the level alone. At a supplied charge (`chain_band_supplied`) references must not go up in
  level: a layer at level `k` also contains rules of higher level, whose charge errors are those
  of their own level, and the bound at level `k` comes from a comparison on the rules of level `k`,
  which are closed under references in the layer because references never go up.
* **Rows are pricing outputs**: the exact rows are the pricing output of the whole skeleton at
  `(γ, m, Γ̄)`, the supplied rows the pricing output of the layer at its supplied charge, the
  layer shares and any of its fixed points. "Within a factor `κ`" is two-sided and written
  without division.

## Scope

* Nothing here computes the layer's fixed point from below, or states a rate in terms of the
  ambient modulus alone: only the comparison `δ ≤ δ_layer` on the layer's rules is proved.
* The exactness clause assumes literally that no production of a rule off `Vsol` references a
  rule off `Vsol`; nothing weaker is claimed.
* The band and row statements are about fixed points and their pricing output, not about the
  iterations that compute them; nothing is said about how many epochs it takes to land inside a
  band. The propagation constant one and the factors are proved, not shown optimal.
* The chain statements take the solver's accuracy at every level as a hypothesis on its output,
  not something proved here.
* The rows clause is two-sided within the factor `κ`; "only the spread moves a row" means the
  spread over all supplied data together, not over one rule's productions.
* No probability row is formed or edited: the rows compared are pricing outputs.

## Tags

layer, effective charge, fixed point, floor modulus, epoch, geometric rate, supplied charge,
relative accuracy, homogeneity, monotonicity in the charge, error propagation, pricing output
-/

@[expose] public section
section LayerRate

open scoped BigOperators

namespace PricedGrammars

namespace ChargedLayer

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The operator reads the state through the production charges only -/

/-! ### The layer inherits the standing hypotheses -/

/-! ### The restricted fixed point solves the layer -/

/-! ### The rate theory on the layer -/

/-- **Pricing in nonnegative values cannot lower the floor modulus.** The floor modulus of the layer
at the priced-in fixed point is at least the ambient ratio `Φ_{γ,m}(0)(R)/Γ(R)` minimised over the
rules off `Vsol`. Here `γ` is a positive charge, `m` is a share vector and the fixed point `Γ` is
nonnegative. -/
theorem iInf_div_le_layer_chargedFloorModulus (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V)
    [Nonempty ((R : {R : V // R ∉ Vsol}) × (G.layerSkeleton Vsol).Production R)] :
    (⨅ R : {R : V // R ∉ Vsol}, G.chargedPhiAtShares γ m 0 R.1 / Γ R.1) ≤
      (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
        (G.layerShares Vsol m) (layerRestrict Vsol Γ) := by
  have hne : Nonempty {R : V // R ∉ Vsol} :=
    ⟨(Classical.arbitrary ((R : {R : V // R ∉ Vsol}) × (G.layerSkeleton Vsol).Production R)).1⟩
  have hext : ∀ S, (0 : ℝ) ≤ layerExtend Vsol Γ 0 S := by
    intro S
    by_cases hS : S ∈ Vsol
    · rw [layerExtend_of_mem _ _ hS]
      exact hΓ.1 S
    · rw [layerExtend_of_not_mem _ _ hS]
      exact le_rfl
  rw [chargedFloorModulus_eq]
  refine le_ciInf fun R => ?_
  refine (ciInf_le (Set.finite_range _).bddBelow R).trans ?_
  have heq : (G.layerSkeleton Vsol).chargedPhiAtShares (G.layerCharge Vsol γ Γ)
      (G.layerShares Vsol m) 0 R = G.chargedPhiAtShares γ m (layerExtend Vsol Γ 0) R.1 :=
    G.layerPhiAtShares_apply Vsol γ m Γ 0 R
  have hΓpos : 0 < Γ R.1 := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hΓ R.1
  rw [layerRestrict_apply, heq]
  exact div_le_div_of_nonneg_right
    (chargedPhiAtShares_mono_of_nonneg hγ hm.1 (fun _ => le_rfl) hext R.1) hΓpos.le

/-- **The floor modulus of the layer.** At the priced-in fixed point it lies in `(0, 1]`, is at
least the layer's least charge divided by the largest restricted solved charge, and is at least the
layer's least charge divided by the largest entry of the layer's structural bound. Here `G` is
productive, `γ` is a positive charge, `m` is a share vector and the fixed point `Γ` is nonnegative.
-/
theorem layer_floorModulus_bounds (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V)
    [Nonempty ((R : {R : V // R ∉ Vsol}) × (G.layerSkeleton Vsol).Production R)] :
    0 < (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
        (G.layerShares Vsol m) (layerRestrict Vsol Γ) ∧
      (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
        (G.layerShares Vsol m) (layerRestrict Vsol Γ) ≤ 1 ∧
      (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ Γ) /
          Real.vectorMax (layerRestrict Vsol Γ) ≤
        (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
          (G.layerShares Vsol m) (layerRestrict Vsol Γ) ∧
      (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ Γ) /
          Real.vectorMax ((G.layerSkeleton Vsol).structuralBound (G.layerCharge Vsol γ Γ)
            (G.layerShares Vsol m)) ≤
        (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
          (G.layerShares Vsol m) (layerRestrict Vsol Γ) :=
  ChargedRate.floorModulus_bounds (G.layerSkeleton Vsol)
    (G.layerSkeleton_productive hG Vsol) _ _
    (layerCharge_isPositiveCharge hγ Vsol fun S _ => hΓ.1 S) (layerShares_isShareVector hm Vsol)
    _ (isNonnegFixedPoint_layerRestrict hΓ Vsol)

/-- **The two-sided envelope per epoch, on the layer.** From any trial state below `a` times the
restricted fixed point (`a ≥ 1`), along any sequence of consecutive epochs of any schedule, the
error of the scheduled run of the layer priced in at the values of `Γ` after `j` blocks is between
`−(1−δ)^j·Γ` and `(1−δ)^j·(a−1)·Γ` at every layer rule, with `δ` the layer's floor modulus. Here `γ`
is a positive charge, `m` is a share vector and the fixed point `Γ` is nonnegative. -/
theorem layer_warmStart_envelopes (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V) :
    ∀ (x₀ : {R : V // R ∉ Vsol} → ℝ) (a : ℝ), 1 ≤ a → IsTrialState x₀ →
      (∀ R, x₀ R ≤ a * layerRestrict Vsol Γ R) →
      ∀ U : ℕ → Finset {R : V // R ∉ Vsol}, ∀ b : ℕ → ℕ,
        (∀ j, Epochs.IsEpoch (G.layerSkeleton Vsol) U (b j) (b (j + 1))) →
        ∀ (j : ℕ) (R : {R : V // R ∉ Vsol}),
          -((1 - (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
                (G.layerShares Vsol m) (layerRestrict Vsol Γ)) ^ j * Γ R.1) ≤
            (G.layerSkeleton Vsol).chargedIter (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
              U x₀ (b j) R - Γ R.1 ∧
          (G.layerSkeleton Vsol).chargedIter (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
              U x₀ (b j) R - Γ R.1 ≤
            (1 - (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
                (G.layerShares Vsol m) (layerRestrict Vsol Γ)) ^ j * (a - 1) * Γ R.1 :=
  ChargedRate.warmStart_envelopes (G.layerSkeleton Vsol) _ _
    (layerCharge_isPositiveCharge hγ Vsol fun S _ => hΓ.1 S) (layerShares_isShareVector hm Vsol)
    _ (isNonnegFixedPoint_layerRestrict hΓ Vsol)

/-- **The rate of the layer's solve, in one bundle.** The layer's floor modulus dominates the
ambient ratio read on the layer's rules, lies in `(0, 1]`, is at least the layer's least charge over
the largest restricted solved charge and over the largest entry of the layer's structural bound, and
controls the two-sided envelope per epoch from any trial state; and a layer with no in-layer
reference is solved by one evaluation. Here `G` is productive, `γ` is a positive charge, `m` is a
share vector and the fixed point `Γ` is nonnegative. -/
theorem layer_rate (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V)
    [Nonempty ((R : {R : V // R ∉ Vsol}) × (G.layerSkeleton Vsol).Production R)] :
    (⨅ R : {R : V // R ∉ Vsol}, G.chargedPhiAtShares γ m 0 R.1 / Γ R.1) ≤
      (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
        (G.layerShares Vsol m) (layerRestrict Vsol Γ) ∧
    0 < (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
        (G.layerShares Vsol m) (layerRestrict Vsol Γ) ∧
    (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
        (layerRestrict Vsol Γ) ≤ 1 ∧
    (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ Γ) / Real.vectorMax
        (layerRestrict
        Vsol Γ) ≤
      (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
        (layerRestrict Vsol Γ) ∧
    (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ Γ) /
        Real.vectorMax ((G.layerSkeleton Vsol).structuralBound (G.layerCharge Vsol γ Γ)
          (G.layerShares Vsol m)) ≤
      (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
        (layerRestrict Vsol Γ) ∧
    (∀ (x₀ : {R : V // R ∉ Vsol} → ℝ) (a : ℝ), 1 ≤ a → IsTrialState x₀ →
      (∀ R, x₀ R ≤ a * layerRestrict Vsol Γ R) →
      ∀ U : ℕ → Finset {R : V // R ∉ Vsol}, ∀ b : ℕ → ℕ,
        (∀ j, Epochs.IsEpoch (G.layerSkeleton Vsol) U (b j) (b (j + 1))) →
        ∀ (j : ℕ) (R : {R : V // R ∉ Vsol}),
          -((1 - (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
                (G.layerShares Vsol m) (layerRestrict Vsol Γ)) ^ j * Γ R.1) ≤
            (G.layerSkeleton Vsol).chargedIter (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
              U x₀ (b j) R - Γ R.1 ∧
          (G.layerSkeleton Vsol).chargedIter (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
              U x₀ (b j) R - Γ R.1 ≤
            (1 - (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
                (G.layerShares Vsol m) (layerRestrict Vsol Γ)) ^ j * (a - 1) * Γ R.1) ∧
    (G.HasNoInLayerRef Vsol → ∀ x : {R : V // R ∉ Vsol} → ℝ,
      G.layerPhiAtShares Vsol γ m Γ x = layerRestrict Vsol Γ) :=
  ⟨iInf_div_le_layer_chargedFloorModulus γ m hγ hm hΓ Vsol,
    (layer_floorModulus_bounds hG γ m hγ hm hΓ Vsol).1,
    (layer_floorModulus_bounds hG γ m hγ hm hΓ Vsol).2.1,
    (layer_floorModulus_bounds hG γ m hγ hm hΓ Vsol).2.2.1,
    (layer_floorModulus_bounds hG γ m hγ hm hΓ Vsol).2.2.2,
    layer_warmStart_envelopes γ m hγ hm hΓ Vsol,
    fun href => layerPhiAtShares_eq_of_hasNoInLayerRef hΓ href⟩

/-! ### The system carried by the component of a rule -/

/-- **The floor modulus of a component system.** The system carried by the component of a rule is
the layer over the complement of the component, and its charge is the effective charge; its floor
modulus against the restricted fixed point is at least the least effective charge over the
productions of the component, divided by the largest solved charge of the component. Here `G` is
productive, `γ` is a positive charge, `m` is a share vector and the fixed point `Γ` is nonnegative.
-/
theorem effectiveCharge_iInf_div_le_componentFloorModulus (hG : G.Productive)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R₀ : V) :
    (⨅ q : (R : {R : V // R ∉ (Condensation.component G R₀)ᶜ}) ×
          (G.componentSkeleton (Condensation.component G R₀)).Production R,
        G.effectiveCharge γ Γ (Condensation.component G R₀) q.1.1 q.2) /
      (⨆ R : {R : V // R ∉ (Condensation.component G R₀)ᶜ}, Γ R.1) ≤
    (G.componentSkeleton (Condensation.component G R₀)).chargedFloorModulus
      (G.layerCharge (Condensation.component G R₀)ᶜ γ Γ) (G.layerShares (Condensation.component G
          R₀)ᶜ m)
      (layerRestrict (Condensation.component G R₀)ᶜ Γ) := by
  classical
  have hedge : Nonempty (G.Production R₀) :=
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R₀))
  have : Nonempty ((R : {R : V // R ∉ (Condensation.component G R₀)ᶜ}) ×
      (G.componentSkeleton (Condensation.component G R₀)).Production R) :=
    ⟨⟨G.componentRule R₀, Classical.arbitrary (G.Production R₀)⟩⟩
  have hleast : (G.componentSkeleton (Condensation.component G R₀)).leastCharge
      (G.layerCharge (Condensation.component G R₀)ᶜ γ Γ) =
      ⨅ q : (R : {R : V // R ∉ (Condensation.component G R₀)ᶜ}) ×
          (G.componentSkeleton (Condensation.component G R₀)).Production R,
        G.effectiveCharge γ Γ (Condensation.component G R₀) q.1.1 q.2 := by
    rw [leastCharge, Finset.inf'_univ_eq_ciInf]
    rfl
  rw [← hleast]
  exact (layer_floorModulus_bounds hG γ m hγ hm hΓ _).2.2.1

end ChargedLayer

end PricedGrammars

end LayerRate

section LayerTolerance

open scoped BigOperators

namespace PricedGrammars

namespace ChargedLayer

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Existence of the layer's fixed point -/

/-! ### A scaled restriction of the ambient fixed point solves a scaled layer charge -/

/-- Scaling by the same nonnegative factor the layer charge priced in at a nonnegative fixed point
`Γ` of the whole skeleton, and the restriction of `Γ` to the layer's rules, gives again a fixed
point of the layer: the operator is homogeneous in the charge and the state jointly. -/
theorem isNonnegFixedPoint_smul_layerRestrict {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V) {c : ℝ} (hc : 0 ≤ c) :
    (G.layerSkeleton Vsol).IsNonnegFixedPoint (c • G.layerCharge Vsol γ Γ)
      (G.layerShares Vsol m) (c • layerRestrict Vsol Γ) := by
  have hfp := isNonnegFixedPoint_layerRestrict hΓ Vsol
  refine ⟨fun R => ?_, fun R => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hfp.1 R)
  · rw [ChargedSolveBracket.chargedPhiAtShares_smul, hfp.2 R, Pi.smul_apply, smul_eq_mul]

/-! ### The two halves of the band -/

/-- **Under-pricing cannot push the layer's fixed point below the same factor.** If the priced-in
values are at least `a·Γ` on the priced-in rules, with `0 < a ≤ 1` and `Γ` a fixed point of the
whole skeleton, then every fixed point of the layer is at least `a·Γ`. Here `γ` is a positive
charge, `m` a share vector, and `Γ` and the fixed point of the layer are nonnegative. -/
theorem smul_le_of_layer_isNonnegFixedPoint {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {Vsol : Finset V}
    {u : V → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hu : ∀ S ∈ Vsol, a * Γ S ≤ u S)
    {Γl : {R : V // R ∉ Vsol} → ℝ}
    (hΓl : (G.layerSkeleton Vsol).IsNonnegFixedPoint (G.layerCharge Vsol γ u)
      (G.layerShares Vsol m) Γl) (R : {R : V // R ∉ Vsol}) : a * Γ R.1 ≤ Γl R := by
  have hu0 : ∀ S ∈ Vsol, 0 ≤ u S := fun S hS =>
    le_trans (mul_nonneg ha0.le (hΓ.1 S)) (hu S hS)
  have hmL := (layerShares_isShareVector hm Vsol).1
  have hγu := layerCharge_isPositiveCharge hγ Vsol hu0
  have hγW := layerCharge_isPositiveCharge hγ Vsol (fun S _ => hΓ.1 S)
  have hscale := isNonnegFixedPoint_smul_layerRestrict hΓ Vsol ha0.le
  have hγa : (G.layerSkeleton Vsol).IsPositiveCharge (a • G.layerCharge Vsol γ Γ) := by
    intro S p
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos ha0 (hγW S p)
  have hle : (a • G.layerCharge Vsol γ Γ) ≤ G.layerCharge Vsol γ u := by
    intro S p
    have h1 : a * γ S.1 p ≤ γ S.1 p := by nlinarith [hγ S.1 p]
    have h2 : a * ∑ T ∈ Vsol, (G.mult S.1 p T : ℝ) * Γ T
        ≤ ∑ T ∈ Vsol, (G.mult S.1 p T : ℝ) * u T := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun T hT => ?_
      calc a * ((G.mult S.1 p T : ℝ) * Γ T) = (G.mult S.1 p T : ℝ) * (a * Γ T) := by ring
        _ ≤ (G.mult S.1 p T : ℝ) * u T :=
            mul_le_mul_of_nonneg_left (hu T hT) (Nat.cast_nonneg _)
    simp only [Pi.smul_apply, smul_eq_mul, layerCharge_apply]
    linarith
  have hsub := ChargedSolveBracket.isSubsolution_of_charge_le hγa hmL hle hscale.isSubsolution
  have h := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγu hmL hsub
    hΓl.isSupersolution R
  rwa [Pi.smul_apply, smul_eq_mul, layerRestrict_apply] at h

/-- **Over-pricing cannot push the layer's fixed point above the same factor.** If the priced-in
values are nonnegative and at most `b·Γ` on the priced-in rules, with `1 ≤ b` and `Γ` a fixed point
of the whole skeleton, then every fixed point of the layer is at most `b·Γ`. Here `γ` is a positive
charge, `m` a share vector, and `Γ` and the fixed point of the layer are nonnegative. -/
theorem layer_isNonnegFixedPoint_le_smul {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {Vsol : Finset V}
    {u : V → ℝ} {b : ℝ} (hb : 1 ≤ b) (hu0 : ∀ S ∈ Vsol, 0 ≤ u S)
    (hu : ∀ S ∈ Vsol, u S ≤ b * Γ S) {Γl : {R : V // R ∉ Vsol} → ℝ}
    (hΓl : (G.layerSkeleton Vsol).IsNonnegFixedPoint (G.layerCharge Vsol γ u)
      (G.layerShares Vsol m) Γl) (R : {R : V // R ∉ Vsol}) : Γl R ≤ b * Γ R.1 := by
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le one_pos hb
  have hmL := (layerShares_isShareVector hm Vsol).1
  have hγu := layerCharge_isPositiveCharge hγ Vsol hu0
  have hscale := isNonnegFixedPoint_smul_layerRestrict hΓ Vsol hb0.le
  have hle : G.layerCharge Vsol γ u ≤ (b • G.layerCharge Vsol γ Γ) := by
    intro S p
    have h1 : γ S.1 p ≤ b * γ S.1 p := by nlinarith [hγ S.1 p]
    have h2 : ∑ T ∈ Vsol, (G.mult S.1 p T : ℝ) * u T
        ≤ b * ∑ T ∈ Vsol, (G.mult S.1 p T : ℝ) * Γ T := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun T hT => ?_
      calc (G.mult S.1 p T : ℝ) * u T ≤ (G.mult S.1 p T : ℝ) * (b * Γ T) :=
            mul_le_mul_of_nonneg_left (hu T hT) (Nat.cast_nonneg _)
        _ = b * ((G.mult S.1 p T : ℝ) * Γ T) := by ring
    simp only [Pi.smul_apply, smul_eq_mul, layerCharge_apply]
    linarith
  have hsup := ChargedSolveBracket.isSupersolution_of_charge_le hγu hmL hle
    hscale.isSupersolution
  have h := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγu hmL
    hΓl.isSubsolution hsup R
  rwa [Pi.smul_apply, smul_eq_mul, layerRestrict_apply] at h

/-! ### The band of one layer -/

/-- **Relative accuracy propagates with constant one.** If the priced-in values are within a
relative `ε < 1` of a fixed point `Γ` of the whole skeleton on the priced-in rules, then the layer
at those values has a fixed point, and EVERY fixed point of the layer lies within the same relative
`ε` of `Γ` on the rules that are left. No spectral condition is used. Here `G` is productive, `γ` a
positive charge, `m` a share vector, `ε` at least zero and every fixed point nonnegative. -/
theorem layer_band (hG : G.Productive) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V)
    (u : V → ℝ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hu : ∀ S ∈ Vsol, (1 - ε) * Γ S ≤ u S ∧ u S ≤ (1 + ε) * Γ S) :
    (∃ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
      (G.layerCharge Vsol γ u) (G.layerShares Vsol m) Γl) ∧
    ∀ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
        (G.layerCharge Vsol γ u) (G.layerShares Vsol m) Γl →
      ∀ R, (1 - ε) * Γ R.1 ≤ Γl R ∧ Γl R ≤ (1 + ε) * Γ R.1 := by
  have ha0 : (0 : ℝ) < 1 - ε := by linarith
  have hu0 : ∀ S ∈ Vsol, 0 ≤ u S := fun S hS =>
    le_trans (mul_nonneg ha0.le (hΓ.1 S)) (hu S hS).1
  refine ⟨exists_layer_isNonnegFixedPoint hG hγ hm Vsol hu0, fun Γl hΓl R => ⟨?_, ?_⟩⟩
  · exact smul_le_of_layer_isNonnegFixedPoint hγ hm hΓ ha0 (by linarith)
      (fun S hS => (hu S hS).1) hΓl R
  · exact layer_isNonnegFixedPoint_le_smul hγ hm hΓ (by linarith) hu0
      (fun S hS => (hu S hS).2) hΓl R

/-! ### Chains of layers -/

/-- **Errors compose as a product along a chain of layers.** Cut the rules by a level function and
let level `k`'s layer price in exactly the rules of level `< k` at the computed values `x`. If at
every level the computed values lie within a relative `ε_k < 1` of that layer's fixed point, then at
a rule of level `k` the computed value lies within `∏_{i ≤ k}(1 ± ε_i)` of a fixed point `Γ` of the
whole skeleton; and if moreover the computed values lie below their layer's fixed point at every
level, they lie below `Γ` everywhere. Here `G` is productive, `γ` a positive charge, `m` a share
vector, every `ε_k` at least zero and every fixed point nonnegative. -/
theorem chain_band (hG : G.Productive) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (lev : V → ℕ)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i ∧ ε i < 1) (x : V → ℝ)
    (hx : ∀ (k : ℕ) (Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ),
      (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
        (G.layerCharge (Finset.univ.filter fun S => lev S < k) γ x)
        (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl →
      ∀ R, lev R.1 = k → (1 - ε k) * Γl R ≤ x R.1 ∧ x R.1 ≤ (1 + ε k) * Γl R) :
    (∀ R : V, (∏ i ∈ Finset.range (lev R + 1), (1 - ε i)) * Γ R ≤ x R ∧
      x R ≤ (∏ i ∈ Finset.range (lev R + 1), (1 + ε i)) * Γ R) ∧
    ((∀ (k : ℕ) (Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ),
      (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
        (G.layerCharge (Finset.univ.filter fun S => lev S < k) γ x)
        (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl →
      ∀ R, lev R.1 = k → x R.1 ≤ Γl R) → ∀ R : V, x R ≤ Γ R) := by
  classical
  have hApos : ∀ k : ℕ, (0 : ℝ) < ∏ i ∈ Finset.range k, (1 - ε i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ]
        have := (hε k).2
        positivity
  have hA1 : ∀ k : ℕ, (∏ i ∈ Finset.range k, (1 - ε i)) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ]
        nlinarith [hApos k, (hε k).1, (hε k).2]
  have hB1 : ∀ k : ℕ, (1 : ℝ) ≤ ∏ i ∈ Finset.range k, (1 + ε i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ]
        nlinarith [(hε k).1]
  have hAanti : Antitone fun k => ∏ i ∈ Finset.range k, (1 - ε i) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [Finset.prod_range_succ]
    nlinarith [hApos k, (hε k).1]
  have hBmono : Monotone fun k => ∏ i ∈ Finset.range k, (1 + ε i) := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [Finset.prod_range_succ]
    nlinarith [hB1 k, (hε k).1]
  have key : ∀ k : ℕ, ∀ R : V, lev R = k →
      (∏ i ∈ Finset.range (k + 1), (1 - ε i)) * Γ R ≤ x R ∧
        x R ≤ (∏ i ∈ Finset.range (k + 1), (1 + ε i)) * Γ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R hR
      have hlow : ∀ S ∈ Finset.univ.filter (fun S => lev S < k),
          (∏ i ∈ Finset.range k, (1 - ε i)) * Γ S ≤ x S := by
        intro S hS
        have hlt : lev S < k := (Finset.mem_filter.1 hS).2
        refine le_trans (mul_le_mul_of_nonneg_right (hAanti hlt) (hΓ.1 S)) ?_
        exact (ih (lev S) hlt S rfl).1
      have hhigh : ∀ S ∈ Finset.univ.filter (fun S => lev S < k),
          x S ≤ (∏ i ∈ Finset.range k, (1 + ε i)) * Γ S := by
        intro S hS
        have hlt : lev S < k := (Finset.mem_filter.1 hS).2
        refine le_trans (ih (lev S) hlt S rfl).2 ?_
        exact mul_le_mul_of_nonneg_right (hBmono hlt) (hΓ.1 S)
      have hu0 : ∀ S ∈ Finset.univ.filter (fun S => lev S < k), 0 ≤ x S := fun S hS =>
        le_trans (mul_nonneg (hApos k).le (hΓ.1 S)) (hlow S hS)
      obtain ⟨Γl, hΓl⟩ := exists_layer_isNonnegFixedPoint hG hγ hm
        (Finset.univ.filter fun S => lev S < k) hu0
      have hRmem : R ∉ Finset.univ.filter (fun S => lev S < k) := by
        simp [hR]
      have hlowR : (∏ i ∈ Finset.range k, (1 - ε i)) * Γ R ≤ Γl ⟨R, hRmem⟩ :=
        smul_le_of_layer_isNonnegFixedPoint hγ hm hΓ (hApos k) (hA1 k) hlow hΓl ⟨R, hRmem⟩
      have hhighR : Γl ⟨R, hRmem⟩ ≤ (∏ i ∈ Finset.range k, (1 + ε i)) * Γ R :=
        layer_isNonnegFixedPoint_le_smul hγ hm hΓ (hB1 k) hu0 hhigh hΓl ⟨R, hRmem⟩
      obtain ⟨hx1, hx2⟩ := hx k Γl hΓl ⟨R, hRmem⟩ hR
      have hx1' : (1 - ε k) * Γl ⟨R, hRmem⟩ ≤ x R := hx1
      have hx2' : x R ≤ (1 + ε k) * Γl ⟨R, hRmem⟩ := hx2
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      constructor
      · have hnn : (0 : ℝ) ≤ 1 - ε k := by linarith [(hε k).2]
        calc (∏ i ∈ Finset.range k, (1 - ε i)) * (1 - ε k) * Γ R
            = (1 - ε k) * ((∏ i ∈ Finset.range k, (1 - ε i)) * Γ R) := by ring
          _ ≤ (1 - ε k) * Γl ⟨R, hRmem⟩ := mul_le_mul_of_nonneg_left hlowR hnn
          _ ≤ x R := hx1'
      · have hnn : (0 : ℝ) ≤ 1 + ε k := by linarith [(hε k).1]
        calc x R ≤ (1 + ε k) * Γl ⟨R, hRmem⟩ := hx2'
          _ ≤ (1 + ε k) * ((∏ i ∈ Finset.range k, (1 + ε i)) * Γ R) :=
              mul_le_mul_of_nonneg_left hhighR hnn
          _ = (∏ i ∈ Finset.range k, (1 + ε i)) * (1 + ε k) * Γ R := by ring
  have hband : ∀ R : V, (∏ i ∈ Finset.range (lev R + 1), (1 - ε i)) * Γ R ≤ x R ∧
      x R ≤ (∏ i ∈ Finset.range (lev R + 1), (1 + ε i)) * Γ R := fun R => key (lev R) R rfl
  have hxnonneg : ∀ S : V, 0 ≤ x S := fun S =>
    le_trans (mul_nonneg (hApos (lev S + 1)).le (hΓ.1 S)) (hband S).1
  refine ⟨hband, fun hle => ?_⟩
  have key2 : ∀ k : ℕ, ∀ R : V, lev R = k → x R ≤ Γ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R hR
      have hub : ∀ S ∈ Finset.univ.filter (fun S => lev S < k), x S ≤ 1 * Γ S := by
        intro S hS
        rw [one_mul]
        exact ih (lev S) (Finset.mem_filter.1 hS).2 S rfl
      obtain ⟨Γl, hΓl⟩ := exists_layer_isNonnegFixedPoint hG hγ hm
        (Finset.univ.filter fun S => lev S < k) fun S _ => hxnonneg S
      have hRmem : R ∉ Finset.univ.filter (fun S => lev S < k) := by
        simp [hR]
      have hupper : Γl ⟨R, hRmem⟩ ≤ 1 * Γ R :=
        layer_isNonnegFixedPoint_le_smul hγ hm hΓ le_rfl (fun S _ => hxnonneg S) hub hΓl
          ⟨R, hRmem⟩
      rw [one_mul] at hupper
      exact le_trans (hle k Γl hΓl ⟨R, hRmem⟩ hR) hupper
  exact fun R => key2 (lev R) R rfl

end ChargedLayer

end PricedGrammars

end LayerTolerance

section LayerSuppliedCharge

open scoped BigOperators

namespace PricedGrammars

namespace ChargedLayer

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The layer charge is monotone and homogeneous in the charge and the priced-in values -/

/-- A lower bound `a·γ₀ ≤ γ₁` at a production of a layer rule and `a·u₀ ≤ u₁` on the priced-in rules
make `a` times the layer charge at `(γ₀, u₀)` at most the layer charge at `(γ₁, u₁)` at that
production. -/
theorem smul_layerCharge_le_layerCharge {Vsol : Finset V} {γ₀ γ₁ : G.ProdFun} {u₀ u₁ : V → ℝ}
    {a : ℝ} (R : {R : V // R ∉ Vsol}) (p : (G.layerSkeleton Vsol).Production R)
    (hγ : a * γ₀ R.1 p ≤ γ₁ R.1 p) (hu : ∀ S ∈ Vsol, a * u₀ S ≤ u₁ S) :
    a * G.layerCharge Vsol γ₀ u₀ R p ≤ G.layerCharge Vsol γ₁ u₁ R p := by
  rw [layerCharge_apply, layerCharge_apply, mul_add, Finset.mul_sum]
  refine add_le_add hγ (Finset.sum_le_sum fun S hS => ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu S hS) (Nat.cast_nonneg _)

/-- An upper bound `γ₁ ≤ b·γ₀` at a production of a layer rule and `u₁ ≤ b·u₀` on the priced-in
rules make the layer charge at `(γ₁, u₁)` at most `b` times the layer charge at `(γ₀, u₀)` at that
production. -/
theorem layerCharge_le_smul_layerCharge {Vsol : Finset V} {γ₀ γ₁ : G.ProdFun} {u₀ u₁ : V → ℝ}
    {b : ℝ} (R : {R : V // R ∉ Vsol}) (p : (G.layerSkeleton Vsol).Production R)
    (hγ : γ₁ R.1 p ≤ b * γ₀ R.1 p) (hu : ∀ S ∈ Vsol, u₁ S ≤ b * u₀ S) :
    G.layerCharge Vsol γ₁ u₁ R p ≤ b * G.layerCharge Vsol γ₀ u₀ R p := by
  rw [layerCharge_apply, layerCharge_apply, mul_add, Finset.mul_sum]
  refine add_le_add hγ (Finset.sum_le_sum fun S hS => ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu S hS) (Nat.cast_nonneg _)

/-! ### Existence and the band of one layer -/

/-- **A layer has a fixed point when its charge is positive off the priced-in rules**, at
nonnegative priced-in values, on a productive skeleton at a share vector. The charge is read only
on the rules off `Vsol`, so nothing is assumed of it on `Vsol`. -/
theorem exists_layer_isNonnegFixedPoint_of_pos_off (hG : G.Productive) {m : G.ProdFun}
    (hm : G.IsShareVector m) (Vsol : Finset V) {γh : G.ProdFun} {u : V → ℝ}
    (hγh : ∀ R, R ∉ Vsol → ∀ p : G.Production R, 0 < γh R p) (hu : ∀ S ∈ Vsol, 0 ≤ u S) :
    ∃ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
      (G.layerCharge Vsol γh u) (G.layerShares Vsol m) Γl := by
  let γ' : G.ProdFun := fun R p => if R ∈ Vsol then 1 else γh R p
  have hγ' : G.IsPositiveCharge γ' := fun R p => by
    by_cases hR : R ∈ Vsol
    · simp only [γ', if_pos hR, zero_lt_one]
    · simp only [γ', if_neg hR]; exact hγh R hR p
  have heq : G.layerCharge Vsol γ' u = G.layerCharge Vsol γh u := by
    funext R p
    simp only [layerCharge_apply, γ', if_neg R.2]
  obtain ⟨Γl, hΓl⟩ := exists_layer_isNonnegFixedPoint hG hγ' hm Vsol hu
  exact ⟨Γl, heq ▸ hΓl⟩

/-- **The band of a layer at supplied data.** If the supplied charge on the productions of the rules
off `Vsol` and the priced-in values on `Vsol` lie in `[a, b]` times the exact charge and the exact
fixed point `Γ` (`0 < a ≤ b`), then every fixed point of the layer lies in `[a, b]` times `Γ`. Here
`γ` is a positive charge, `m` a share vector, and `Γ` and the fixed point of the layer are
nonnegative. -/
theorem layer_band_of_supplied {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {Vsol : Finset V} {γh : G.ProdFun} {u : V → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hγh : ∀ R, R ∉ Vsol → ∀ p : G.Production R, a * γ R p ≤ γh R p ∧ γh R p ≤ b * γ R p)
    (hu : ∀ S ∈ Vsol, a * Γ S ≤ u S ∧ u S ≤ b * Γ S) {Γl : {R : V // R ∉ Vsol} → ℝ}
    (hΓl : (G.layerSkeleton Vsol).IsNonnegFixedPoint (G.layerCharge Vsol γh u)
      (G.layerShares Vsol m) Γl) (R : {R : V // R ∉ Vsol}) :
    a * Γ R.1 ≤ Γl R ∧ Γl R ≤ b * Γ R.1 := by
  have hc₀ := layerCharge_isPositiveCharge hγ Vsol (u := Γ) (fun S _ => hΓ.1 S)
  have hmL := (layerShares_isShareVector hm Vsol).1
  have hw₀ := isNonnegFixedPoint_layerRestrict hΓ Vsol
  have hlo : ∀ (R : {R : V // R ∉ Vsol}) (p : (G.layerSkeleton Vsol).Production R),
      a * G.layerCharge Vsol γ Γ R p ≤ G.layerCharge Vsol γh u R p := fun R p =>
    smul_layerCharge_le_layerCharge R p (hγh R.1 R.2 p).1 fun S hS => (hu S hS).1
  have hhi : ∀ (R : {R : V // R ∉ Vsol}) (p : (G.layerSkeleton Vsol).Production R),
      G.layerCharge Vsol γh u R p ≤ b * G.layerCharge Vsol γ Γ R p := fun R p =>
    layerCharge_le_smul_layerCharge R p (hγh R.1 R.2 p).2 fun S hS => (hu S hS).2
  have hc : (G.layerSkeleton Vsol).IsPositiveCharge (G.layerCharge Vsol γh u) := fun R p =>
    lt_of_lt_of_le (mul_pos ha (hc₀ R p)) (hlo R p)
  exact ⟨ChargedSolveBracket.smul_le_of_isNonnegFixedPoint_of_refClosed hmL hc₀ hc hw₀
      hΓl (T := fun _ => True) (fun _ _ _ _ _ => trivial) ha (fun R _ p => hlo R p) R trivial,
    ChargedSolveBracket.le_smul_of_isNonnegFixedPoint_of_refClosed hmL hc hw₀ hΓl
      (T := fun _ => True) (fun _ _ _ _ _ => trivial) (lt_of_lt_of_le ha hab) le_rfl
      (fun R _ p => hhi R p) hhi R trivial⟩

/-- **A supplied charge moves the layer's fixed point by its relative error.** If the supplied
charge on the productions of the rules off `Vsol` and the priced-in values on `Vsol` are within a
relative `ε < 1` of the exact charge and the exact fixed point `Γ`, the layer has a fixed point and
every fixed point lies within the relative `ε` of `Γ`, on a productive skeleton at a positive charge
and a share vector. Here every fixed point is nonnegative. -/
theorem layer_band_supplied (hG : G.Productive) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (Vsol : Finset V) (γh : G.ProdFun) (u : V → ℝ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hγh : ∀ (R : V), R ∉ Vsol → ∀ p : G.Production R,
      (1 - ε) * γ R p ≤ γh R p ∧ γh R p ≤ (1 + ε) * γ R p)
    (hu : ∀ S ∈ Vsol, (1 - ε) * Γ S ≤ u S ∧ u S ≤ (1 + ε) * Γ S) :
    (∃ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
      (G.layerCharge Vsol γh u) (G.layerShares Vsol m) Γl) ∧
    ∀ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
        (G.layerCharge Vsol γh u) (G.layerShares Vsol m) Γl →
      ∀ R, (1 - ε) * Γ R.1 ≤ Γl R ∧ Γl R ≤ (1 + ε) * Γ R.1 := by
  have ha : (0 : ℝ) < 1 - ε := by linarith
  refine ⟨exists_layer_isNonnegFixedPoint_of_pos_off hG hm Vsol
      (fun R hR p => lt_of_lt_of_le (mul_pos ha (hγ R p)) (hγh R hR p).1)
      (fun S hS => le_trans (mul_nonneg ha.le (hΓ.1 S)) (hu S hS).1),
    fun Γl hΓl R => layer_band_of_supplied hγ hm hΓ ha (by linarith) hγh hu hΓl R⟩

/-! ### The rows of one layer -/

/-- **Rows within the factor `κ`.** If the supplied charge on the productions of the rules off
`Vsol` and the priced-in values on `Vsol` lie in `[a, a·κ]` times the exact charge and the exact
fixed point `Γ` (`a > 0`, `κ ≥ 1`), the pricing output of the layer at any of its fixed points lies
within the factor `κ` of the pricing output of the whole skeleton at `(γ, m, Γ)`, at a positive
charge `γ` and a share vector `m`. Here every fixed point is nonnegative. -/
theorem layer_rows_of_supplied {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {Vsol : Finset V} {a κ : ℝ} (ha : 0 < a) (hκ : 1 ≤ κ) {γt : G.ProdFun} {ut : V → ℝ}
    (hγt : ∀ (R : V), R ∉ Vsol → ∀ p : G.Production R, a * γ R p ≤ γt R p ∧ γt R p ≤ a * κ * γ R p)
    (hut : ∀ S ∈ Vsol, a * Γ S ≤ ut S ∧ ut S ≤ a * κ * Γ S) {Γl : {R : V // R ∉ Vsol} → ℝ}
    (hΓl : (G.layerSkeleton Vsol).IsNonnegFixedPoint (G.layerCharge Vsol γt ut)
      (G.layerShares Vsol m) Γl) (R : {R : V // R ∉ Vsol}) (p : G.Production R.1) :
    G.pricingOutput γ m Γ R.1 p ≤
        κ * (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γt ut)
          (G.layerShares Vsol m) Γl R p ∧
      (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γt ut)
          (G.layerShares Vsol m) Γl R p ≤
        κ * G.pricingOutput γ m Γ R.1 p := by
  set L := G.layerSkeleton Vsol
  have hab : a ≤ a * κ := le_mul_of_one_le_right ha.le hκ
  have hband := fun S => layer_band_of_supplied hγ hm hΓ ha hab hγt hut hΓl S
  have hc₀ := layerCharge_isPositiveCharge hγ Vsol (u := Γ) (fun S _ => hΓ.1 S)
  have hpay₀ : 0 < L.prodCharge (G.layerCharge Vsol γ Γ) (layerRestrict Vsol Γ) p :=
    prodCharge_pos_of_pos_charge hc₀ (fun S => hΓ.1 S.1) p
  have hlo : a * L.prodCharge (G.layerCharge Vsol γ Γ) (layerRestrict Vsol Γ) p ≤
      L.prodCharge (G.layerCharge Vsol γt ut) Γl p := by
    simp only [prodCharge, mul_add, Finset.mul_sum]
    refine add_le_add (smul_layerCharge_le_layerCharge R p (hγt R.1 R.2 p).1
      fun S hS => (hut S hS).1) (Finset.sum_le_sum fun S _ => ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hband S).1 (Nat.cast_nonneg _)
  have hhi : L.prodCharge (G.layerCharge Vsol γt ut) Γl p ≤
      a * κ * L.prodCharge (G.layerCharge Vsol γ Γ) (layerRestrict Vsol Γ) p := by
    simp only [prodCharge, mul_add, Finset.mul_sum]
    refine add_le_add (layerCharge_le_smul_layerCharge R p (hγt R.1 R.2 p).2
      fun S hS => (hut S hS).2) (Finset.sum_le_sum fun S _ => ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hband S).2 (Nat.cast_nonneg _)
  have hn : (0 : ℝ) < L.n R := by
    have : 0 < L.n R := Fintype.card_pos_iff.mpr ⟨p⟩
    exact_mod_cast this
  rw [← layer_pricingOutput_layerRestrict G Vsol γ m Γ R p]
  have hmR : 0 < G.layerShares Vsol m R p := hm.1 R.1 p
  have hD' : 0 < L.prodCharge (G.layerCharge Vsol γt ut) Γl p :=
    lt_of_lt_of_le (mul_pos ha hpay₀) hlo
  have hw0 : 0 ≤ layerRestrict Vsol Γ R := hΓ.1 R.1
  obtain ⟨hΓlo, hΓhi⟩ := hband R
  change a * layerRestrict Vsol Γ R ≤ Γl R at hΓlo
  change Γl R ≤ a * κ * layerRestrict Vsol Γ R at hΓhi
  change G.layerShares Vsol m R p * layerRestrict Vsol Γ R /
        ((L.n R : ℝ) * L.prodCharge (G.layerCharge Vsol γ Γ) (layerRestrict Vsol Γ) p) ≤
      κ * (G.layerShares Vsol m R p * Γl R /
        ((L.n R : ℝ) * L.prodCharge (G.layerCharge Vsol γt ut) Γl p)) ∧
    G.layerShares Vsol m R p * Γl R /
        ((L.n R : ℝ) * L.prodCharge (G.layerCharge Vsol γt ut) Γl p) ≤
      κ * (G.layerShares Vsol m R p * layerRestrict Vsol Γ R /
        ((L.n R : ℝ) * L.prodCharge (G.layerCharge Vsol γ Γ) (layerRestrict Vsol Γ) p))
  set D := L.prodCharge (G.layerCharge Vsol γ Γ) (layerRestrict Vsol Γ) p
  set D' := L.prodCharge (G.layerCharge Vsol γt ut) Γl p
  set A := layerRestrict Vsol Γ R
  set M := G.layerShares Vsol m R p
  set N : ℝ := (L.n R : ℝ)
  constructor
  · rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hn hpay₀) (mul_pos hn hD')]
    have h1 : M * A * (N * D') ≤ M * A * (N * (a * κ * D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi hn.le)
        (mul_nonneg hmR.le hw0)
    have h2 : κ * (M * (a * A)) * (N * D) ≤ κ * (M * Γl R) * (N * D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hΓlo hmR.le) (by linarith))
        (mul_nonneg hn.le hpay₀.le)
    nlinarith [h1, h2]
  · rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hn hD') (mul_pos hn hpay₀)]
    have h1 : M * Γl R * (N * D) ≤ M * (a * κ * A) * (N * D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓhi hmR.le)
        (mul_nonneg hn.le hpay₀.le)
    have h2 : κ * (M * A) * (N * (a * D)) ≤ κ * (M * A) * (N * D') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hn.le)
        (mul_nonneg (by linarith) (mul_nonneg hmR.le hw0))
    nlinarith [h1, h2]

/-- **The rows of a layer at a supplied charge.** If the supplied charge on the productions of the
rules off `Vsol` and the priced-in values on `Vsol` are within a relative `ε < 1` of the exact
charge `γ` and the exact fixed point `Γ`, the pricing output of the layer at any of its fixed points
lies within the factor `(1+ε)/(1−ε)` of the pricing output of the whole skeleton at `(γ, m, Γ)`; and
when the supplied charge and the priced-in values lie in `[a, a·κ]` times the exact ones (`a > 0`,
`κ ≥ 1`), within the factor `κ`, so a factor common to all supplied data moves no row. Here `γ` is a
positive charge, `m` a share vector and every fixed point nonnegative. -/
theorem layer_rows_supplied (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (Vsol : Finset V) (γh : G.ProdFun) (u : V → ℝ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hγh : ∀ (R : V), R ∉ Vsol → ∀ p : G.Production R,
      (1 - ε) * γ R p ≤ γh R p ∧ γh R p ≤ (1 + ε) * γ R p)
    (hu : ∀ S ∈ Vsol, (1 - ε) * Γ S ≤ u S ∧ u S ≤ (1 + ε) * Γ S) :
    (∀ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
        (G.layerCharge Vsol γh u) (G.layerShares Vsol m) Γl →
      ∀ (R : {R : V // R ∉ Vsol}) (p : G.Production R.1),
        (1 - ε) * G.pricingOutput γ m Γ R.1 p ≤
            (1 + ε) * (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γh u)
              (G.layerShares Vsol m) Γl R p ∧
          (1 - ε) * (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γh u)
              (G.layerShares Vsol m) Γl R p ≤
            (1 + ε) * G.pricingOutput γ m Γ R.1 p) ∧
    ∀ (a κ : ℝ), 0 < a → 1 ≤ κ → ∀ (γt : G.ProdFun) (ut : V → ℝ),
      (∀ (R : V), R ∉ Vsol → ∀ p : G.Production R, a * γ R p ≤ γt R p ∧ γt R p ≤ a * κ * γ R p) →
      (∀ S ∈ Vsol, a * Γ S ≤ ut S ∧ ut S ≤ a * κ * Γ S) →
      ∀ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
          (G.layerCharge Vsol γt ut) (G.layerShares Vsol m) Γl →
        ∀ (R : {R : V // R ∉ Vsol}) (p : G.Production R.1),
          G.pricingOutput γ m Γ R.1 p ≤
              κ * (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γt ut)
                (G.layerShares Vsol m) Γl R p ∧
            (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γt ut)
                (G.layerShares Vsol m) Γl R p ≤
              κ * G.pricingOutput γ m Γ R.1 p := by
  have ha : (0 : ℝ) < 1 - ε := by linarith
  have hak : (1 - ε) * ((1 + ε) / (1 - ε)) = 1 + ε := by field_simp
  have hκ : 1 ≤ (1 + ε) / (1 - ε) := by rw [le_div_iff₀ ha]; linarith
  refine ⟨fun Γl hΓl R p => ?_, fun a κ ha hκ γt ut hγt hut Γl hΓl R p =>
    layer_rows_of_supplied hγ hm hΓ ha hκ hγt hut hΓl R p⟩
  obtain ⟨h1, h2⟩ := layer_rows_of_supplied hγ hm hΓ ha hκ (γt := γh) (ut := u)
    (fun R hR p => by rw [hak]; exact hγh R hR p) (fun S hS => by rw [hak]; exact hu S hS) hΓl R p
  constructor
  · calc (1 - ε) * G.pricingOutput γ m Γ R.1 p
          ≤ (1 - ε) * ((1 + ε) / (1 - ε) * (G.layerSkeleton Vsol).pricingOutput
            (G.layerCharge Vsol γh u) (G.layerShares Vsol m) Γl R p) :=
          mul_le_mul_of_nonneg_left h1 ha.le
      _ = _ := by rw [← mul_assoc, hak]
  · calc (1 - ε) * (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γh u)
            (G.layerShares Vsol m) Γl R p
          ≤ (1 - ε) * ((1 + ε) / (1 - ε) * G.pricingOutput γ m Γ R.1 p) :=
          mul_le_mul_of_nonneg_left h2 ha.le
      _ = _ := by rw [← mul_assoc, hak]

/-! ### Chains of layers at a supplied charge -/

/-- **A band below a level gives a band for the layer above it.** Cut the rules by a level function
along which references never go up, and let the layer above the rules of level `< k` price these in
at the values `x`, at a positive supplied charge `γh`. Suppose `x` lies between `A·Γ` and `B·Γ` at
the rules of level `< k`, with `0 < A ≤ 1 ≤ B` and `Γ` a fixed point of the whole skeleton, and
that `γh` lies within `1 ± η` of `γ` at the rules of level `k`, `0 ≤ η < 1`. Then the layer has a
fixed point `Γl` with `A(1−η)·Γ ≤ Γl ≤ B(1+η)·Γ` at the rules of level `k`. Here `G` is
productive, `γ` a positive charge and `m` a share vector. -/
private theorem exists_layer_isNonnegFixedPoint_band_of_band_below (hG : G.Productive)
    {γ m γh : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {lev : V → ℕ}
    (hlev : ∀ (R : V) (p : G.Production R) (S : V), G.mult R p S ≠ 0 → lev S ≤ lev R)
    (hγhpos : G.IsPositiveCharge γh) {k : ℕ} {A B η : ℝ} (hA : 0 < A) (hA1 : A ≤ 1)
    (hB1 : 1 ≤ B) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hγh : ∀ (R : V) (p : G.Production R), lev R = k →
      (1 - η) * γ R p ≤ γh R p ∧ γh R p ≤ (1 + η) * γ R p)
    (hlow : ∀ S ∈ Finset.univ.filter (fun S => lev S < k), A * Γ S ≤ x S)
    (hhigh : ∀ S ∈ Finset.univ.filter (fun S => lev S < k), x S ≤ B * Γ S) :
    ∃ Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ,
      (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
        (G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x)
        (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl ∧
      ∀ R : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)}, lev R.1 = k →
        A * (1 - η) * Γ R.1 ≤ Γl R ∧ Γl R ≤ B * (1 + η) * Γ R.1 := by
  have hx0 : ∀ S ∈ Finset.univ.filter (fun S => lev S < k), 0 ≤ x S := fun S hS =>
    le_trans (mul_nonneg hA.le (hΓ.1 S)) (hlow S hS)
  obtain ⟨Γl, hΓl⟩ := exists_layer_isNonnegFixedPoint hG hγhpos hm
    (Finset.univ.filter fun S => lev S < k) hx0
  refine ⟨Γl, hΓl, fun R hR => ?_⟩
  have hc₀ := layerCharge_isPositiveCharge hγ (Finset.univ.filter fun S => lev S < k)
    (u := Γ) (fun S _ => hΓ.1 S)
  have hc := layerCharge_isPositiveCharge hγhpos (Finset.univ.filter fun S => lev S < k) hx0
  have hmL := (layerShares_isShareVector hm (Finset.univ.filter fun S => lev S < k)).1
  have hw₀ := isNonnegFixedPoint_layerRestrict hΓ
    (Finset.univ.filter fun S => lev S < k)
  have hT : ∀ (R' : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)})
      (p : (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).Production R')
      (S : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)}),
      lev R'.1 = k →
      (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).mult R' p S ≠ 0 →
      lev S.1 = k := by
    intro R' p S hTR hS
    have h1 := hlev R'.1 p S.1 hS
    have h2 : ¬ lev S.1 < k := by simpa using S.2
    omega
  -- the lower comparison on the rules of level `k`
  have ha' : 0 < A * (1 - η) := mul_pos hA (by linarith)
  have hlo : ∀ (R' : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)}), lev R'.1 = k →
      ∀ p, A * (1 - η) * G.layerCharge (Finset.univ.filter fun S => lev S < k) γ Γ R' p ≤
        G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x R' p := by
    intro R' hR' p
    refine smul_layerCharge_le_layerCharge R' p ?_ fun S hS => ?_
    · have h := (hγh R'.1 p hR').1
      have hγ0 := (hγ R'.1 p).le
      nlinarith [mul_nonneg (sub_nonneg.2 hA1) (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - η) hγ0)]
    · have h := hlow S hS
      have hΓ0 := hΓ.1 S
      nlinarith [mul_nonneg (mul_nonneg hA.le hη0) hΓ0]
  have hlower := ChargedSolveBracket.smul_le_of_isNonnegFixedPoint_of_refClosed hmL
    hc₀ hc hw₀ hΓl hT ha' hlo R hR
  -- the upper comparison on the rules of level `k`
  have hb' : 0 < B * (1 + η) := mul_pos (by linarith) (by linarith)
  have hhi : ∀ (R' : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)}), lev R'.1 = k →
      ∀ p, G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x R' p ≤
        B * (1 + η) * G.layerCharge (Finset.univ.filter fun S => lev S < k) γ Γ R' p := by
    intro R' hR' p
    refine layerCharge_le_smul_layerCharge R' p ?_ fun S hS => ?_
    · have h := (hγh R'.1 p hR').2
      have hγ0 := (hγ R'.1 p).le
      nlinarith [mul_nonneg (sub_nonneg.2 hB1) (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + η) hγ0)]
    · have h := hhigh S hS
      have hΓ0 := hΓ.1 S
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ B) hη0) hΓ0]
  -- finitely many productions: some constant bounds every ratio of the two layer charges
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Σ R' : {R : V // R ∉ Finset.univ.filter
      (fun S => lev S < k)},
        (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).Production R' =>
    G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x q.1 q.2 /
      G.layerCharge (Finset.univ.filter fun S => lev S < k) γ Γ q.1 q.2).bddAbove
  have hhiC : ∀ (R' : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)}) p,
      G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x R' p ≤
        max (B * (1 + η)) K * G.layerCharge (Finset.univ.filter fun S => lev S < k) γ Γ R' p :=
    fun R' p => (div_le_iff₀ (hc₀ R' p)).1
      ((hK (Set.mem_range_self (⟨R', p⟩ : Σ _, _))).trans (le_max_right _ _))
  have hupper := ChargedSolveBracket.le_smul_of_isNonnegFixedPoint_of_refClosed hmL
    hc hw₀ hΓl hT hb' (le_max_left _ _) hhi hhiC R hR
  exact ⟨hlower, hupper⟩

/-- **Charge errors and solve errors compose as a product along a chain of layers.** Cut the rules
by a level function along which references never go up, and let level `k`'s layer price in exactly
the rules of level `< k` at the computed values `x`, at a supplied charge `γh` within `1 ± η_i` of
`γ` on the productions of the rules of level `i`. If at every level the computed values lie within a
relative `ε_k < 1` of every fixed point of that layer, then at a rule of level `k` the computed
value lies within `∏_{i ≤ k}(1 ± η_i)(1 ± ε_i)` of a fixed point `Γ` of the whole skeleton; and if
moreover the supplied charge is nowhere above `γ` and the computed values lie below their layer's
fixed points at every level, they lie below `Γ` everywhere. Here `G` is productive, `γ` a positive
charge, `m` a share vector, every `η_i` at least zero and below one, every `ε_k` at least zero and
every fixed point nonnegative. -/
theorem chain_band_supplied (hG : G.Productive) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (lev : V → ℕ) (hlev : ∀ (R : V) (p : G.Production R) (S : V), G.mult R p S ≠ 0 → lev S ≤ lev R)
    (γh : G.ProdFun) (η : ℕ → ℝ) (hη : ∀ i, 0 ≤ η i ∧ η i < 1)
    (hγh : ∀ (R : V) (p : G.Production R),
      (1 - η (lev R)) * γ R p ≤ γh R p ∧ γh R p ≤ (1 + η (lev R)) * γ R p)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i ∧ ε i < 1) (x : V → ℝ)
    (hx : ∀ (k : ℕ) (Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ),
      (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
        (G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x)
        (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl →
      ∀ R, lev R.1 = k → (1 - ε k) * Γl R ≤ x R.1 ∧ x R.1 ≤ (1 + ε k) * Γl R) :
    (∀ R : V, (∏ i ∈ Finset.range (lev R + 1), (1 - η i) * (1 - ε i)) * Γ R ≤ x R ∧
      x R ≤ (∏ i ∈ Finset.range (lev R + 1), (1 + η i) * (1 + ε i)) * Γ R) ∧
    ((∀ (R : V) (p : G.Production R), γh R p ≤ γ R p) →
      (∀ (k : ℕ) (Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ),
        (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
          (G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x)
          (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl →
        ∀ R, lev R.1 = k → x R.1 ≤ Γl R) → ∀ R : V, x R ≤ Γ R) := by
  classical
  let A : ℕ → ℝ := fun k => ∏ i ∈ Finset.range k, (1 - η i) * (1 - ε i)
  let B : ℕ → ℝ := fun k => ∏ i ∈ Finset.range k, (1 + η i) * (1 + ε i)
  have hAs : ∀ k, A (k + 1) = A k * ((1 - η k) * (1 - ε k)) := fun k =>
    Finset.prod_range_succ _ k
  have hBs : ∀ k, B (k + 1) = B k * ((1 + η k) * (1 + ε k)) := fun k =>
    Finset.prod_range_succ _ k
  have hfa : ∀ i, 0 < (1 - η i) * (1 - ε i) := fun i =>
    mul_pos (by linarith [(hη i).2]) (by linarith [(hε i).2])
  have hfa1 : ∀ i, (1 - η i) * (1 - ε i) ≤ 1 := fun i => by
    nlinarith [(hη i).1, (hη i).2, (hε i).1, (hε i).2]
  have hfb : ∀ i, 1 ≤ (1 + η i) * (1 + ε i) := fun i => by
    nlinarith [(hη i).1, (hε i).1]
  have hApos : ∀ k, 0 < A k := by
    intro k
    induction k with
    | zero => exact zero_lt_one
    | succ k ih => rw [hAs]; exact mul_pos ih (hfa k)
  have hA1 : ∀ k, A k ≤ 1 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [hAs]; exact mul_le_one₀ ih (hfa k).le (hfa1 k)
  have hB1 : ∀ k, 1 ≤ B k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [hBs]; exact one_le_mul_of_one_le_of_one_le ih (hfb k)
  have hAanti : Antitone A := antitone_nat_of_succ_le fun k => by
    rw [hAs]; exact mul_le_of_le_one_right (hApos k).le (hfa1 k)
  have hBmono : Monotone B := monotone_nat_of_le_succ fun k => by
    rw [hBs]; exact le_mul_of_one_le_right (by linarith [hB1 k]) (hfb k)
  have hγhpos : G.IsPositiveCharge γh := fun R p =>
    lt_of_lt_of_le (mul_pos (by linarith [(hη (lev R)).2]) (hγ R p)) (hγh R p).1
  have key : ∀ k : ℕ, ∀ R : V, lev R = k → A (k + 1) * Γ R ≤ x R ∧ x R ≤ B (k + 1) * Γ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R hR
      have hlow : ∀ S ∈ Finset.univ.filter (fun S => lev S < k), A k * Γ S ≤ x S := by
        intro S hS
        have hlt : lev S < k := (Finset.mem_filter.1 hS).2
        exact le_trans (mul_le_mul_of_nonneg_right (hAanti hlt) (hΓ.1 S)) (ih (lev S) hlt S rfl).1
      have hhigh : ∀ S ∈ Finset.univ.filter (fun S => lev S < k), x S ≤ B k * Γ S := by
        intro S hS
        have hlt : lev S < k := (Finset.mem_filter.1 hS).2
        exact le_trans (ih (lev S) hlt S rfl).2 (mul_le_mul_of_nonneg_right (hBmono hlt) (hΓ.1 S))
      obtain ⟨Γl, hΓl, hΓlband⟩ := exists_layer_isNonnegFixedPoint_band_of_band_below hG hγ hm
        hΓ hlev hγhpos (hApos k) (hA1 k) (hB1 k) (hη k).1 (hη k).2
        (fun R p (hR : lev R = k) => hR ▸ hγh R p) hlow hhigh
      have hRmem : R ∉ Finset.univ.filter (fun S => lev S < k) := by simp [hR]
      obtain ⟨hlower, hupper⟩ := hΓlband ⟨R, hRmem⟩ hR
      obtain ⟨hx1, hx2⟩ := hx k Γl hΓl ⟨R, hRmem⟩ hR
      change (1 - ε k) * Γl ⟨R, hRmem⟩ ≤ x R at hx1
      change x R ≤ (1 + ε k) * Γl ⟨R, hRmem⟩ at hx2
      rw [hAs, hBs]
      have hεk0 := (hε k).1
      have hεk1 := (hε k).2
      constructor
      · calc A k * ((1 - η k) * (1 - ε k)) * Γ R = (1 - ε k) * (A k * (1 - η k) * Γ R) := by ring
          _ ≤ (1 - ε k) * Γl ⟨R, hRmem⟩ := mul_le_mul_of_nonneg_left hlower (by linarith)
          _ ≤ x R := hx1
      · calc x R ≤ (1 + ε k) * Γl ⟨R, hRmem⟩ := hx2
          _ ≤ (1 + ε k) * (B k * (1 + η k) * Γ R) := mul_le_mul_of_nonneg_left hupper (by linarith)
          _ = B k * ((1 + η k) * (1 + ε k)) * Γ R := by ring
  have hband : ∀ R : V, A (lev R + 1) * Γ R ≤ x R ∧ x R ≤ B (lev R + 1) * Γ R := fun R =>
    key (lev R) R rfl
  have hxnonneg : ∀ S : V, 0 ≤ x S := fun S =>
    le_trans (mul_nonneg (hApos (lev S + 1)).le (hΓ.1 S)) (hband S).1
  refine ⟨hband, fun hγle hle => ?_⟩
  have key2 : ∀ k : ℕ, ∀ R : V, lev R = k → x R ≤ Γ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R hR
      obtain ⟨Γl, hΓl⟩ := exists_layer_isNonnegFixedPoint hG hγhpos hm
        (Finset.univ.filter fun S => lev S < k) fun S _ => hxnonneg S
      have hRmem : R ∉ Finset.univ.filter (fun S => lev S < k) := by simp [hR]
      have hc := layerCharge_isPositiveCharge hγhpos (Finset.univ.filter fun S => lev S < k)
        (u := x) fun S _ => hxnonneg S
      have hmL := (layerShares_isShareVector hm (Finset.univ.filter fun S => lev S < k)).1
      have hw₀ := isNonnegFixedPoint_layerRestrict hΓ
        (Finset.univ.filter fun S => lev S < k)
      have hhi : ∀ (R' : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)}) p,
          G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x R' p ≤
            1 * G.layerCharge (Finset.univ.filter fun S => lev S < k) γ Γ R' p := by
        intro R' p
        refine layerCharge_le_smul_layerCharge R' p ?_ fun S hS => ?_
        · rw [one_mul]; exact hγle R'.1 p
        · rw [one_mul]; exact ih (lev S) (Finset.mem_filter.1 hS).2 S rfl
      have hupper := ChargedSolveBracket.le_smul_of_isNonnegFixedPoint_of_refClosed hmL
        hc hw₀ hΓl (T := fun _ => True) (fun _ _ _ _ _ => trivial) one_pos le_rfl
        (fun R' _ p => hhi R' p) hhi ⟨R, hRmem⟩ trivial
      change Γl ⟨R, hRmem⟩ ≤ 1 * Γ R at hupper
      rw [one_mul] at hupper
      exact le_trans (hle k Γl hΓl ⟨R, hRmem⟩ hR) hupper
  exact fun R => key2 (lev R) R rfl

end ChargedLayer

end PricedGrammars

end LayerSuppliedCharge

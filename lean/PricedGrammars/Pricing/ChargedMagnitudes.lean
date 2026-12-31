/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.Condensation
import Mathlib.Algebra.Order.Star.Real

/-!
# Sibling stays: the in-component continuation and the base production charge

In the charged base, the base production charge of a production is its charge plus its in-component
continuation `Σ_{S ∈ C(R)} c_p(S)·x(S)`, and the charge is the reciprocal of the count below.
Two productions of one rule with equal in-component continuations (for instance, two that reference
the same multiset of in-component references) therefore differ only in what lies *below* them: the
one with the larger count below has the strictly smaller base production charge. This file records
that decomposition, the comparison, and the elementary properties of the in-component continuation.

## Main definitions

* `Condensation.inSum` — the in-component continuation `Σ_{S ∈ C(R)} c_p(S)·x(S)` of
  a production, the summand of `Condensation.baseProdCharge` that the charge is added to.

## Main results

* `Condensation.baseProdCharge_eq_charge_add_inSum` — the base production charge is the
  charge plus the in-component continuation (definitional).
* `Condensation.below_mul_baseProdCharge` — with a strictly positive export vector,
  `below · baseProdCharge = 1 + below · inSum`.
* `Condensation.baseProdCharge_lt_baseProdCharge_of_below_lt` — with a strictly
  positive export vector, of two productions of one rule with equal in-component continuations, the
  one with the strictly larger count below has the strictly smaller base production charge.
* `Condensation.inSum_nonneg`, `DiversityEnclosure.inSum_nonneg_of_mem`,
  `DiversityEnclosure.inSum_le_inSum_of_mem`, `DiversityEnclosure.tendsto_inSum` — the in-component
  continuation is nonnegative at nonnegative values, monotone and continuous in the values on
  the component.

## Modeling decisions

* **The objects are the charged base's.** A grammar is a `Skeleton` over a finite rule
  type; the export vector `pool` is strictly positive where the statements need it, and the
  charge of a production is the reciprocal of its count below, `Condensation.charge`.
* **Any state.** The statements are read at an arbitrary state `x` or `Γ` (nonnegative where
  stated), not only at the fixed point `Condensation.baseChargedLfp`, so they hold there in
  particular.
* **Sibling stays share a continuation.** The comparison concerns two productions of one rule
  whose in-component continuations `Condensation.inSum` are equal, as a hypothesis.

## Scope

Per-production identities, one strict comparison between two productions of one rule, and
facts about the in-component continuation alone, which involve no charge or export vector. Nothing
is said about productions with different in-component continuations, nor about the assignment or its
derivation law. The results concern the one charge the charged base uses, the reciprocal of the
count below; they are not stated for an arbitrary positive charge.

## Tags

charged base, sibling stay, charge, export vector, in-component continuation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (pool : V → ℝ)

/-- The **in-component continuation** of a production: the part of its base
production charge that the charge is added to. -/
noncomputable def inSum (x : V → ℝ) (R : V) (p : G.Production R) : ℝ :=
  ∑ S ∈ component G R, (G.mult R p S : ℝ) * x S

/-- The base production charge is the charge plus the in-component continuation. -/
theorem baseProdCharge_eq_charge_add_inSum (x : V → ℝ) (R : V) (p : G.Production R) :
    baseProdCharge G pool x R p = charge G pool R p + inSum G x R p := rfl

/-- The in-component continuation is nonnegative at a nonnegative state. -/
theorem inSum_nonneg {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) (p : G.Production R) :
    0 ≤ inSum G x R p :=
  Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S)

/-- The base production charge, in terms of the count below rather than the charge. Here `pool` is
strictly positive. -/
theorem below_mul_baseProdCharge (hpool : ∀ S,
    0 < pool S) (x : V → ℝ) (R : V) (p : G.Production R) :
    below G pool R p * baseProdCharge G pool x R p = 1 + below G pool R p
        * inSum G x R p := by
  have hb : below G pool R p ≠ 0 := ne_of_gt (below_pos G pool hpool R p)
  rw [baseProdCharge_eq_charge_add_inSum, charge, mul_add, mul_inv_cancel₀ hb]

/-- A larger count below means a strictly smaller base production charge, at a common in-component
continuation. Here `pool` is strictly positive and the two productions are of one rule. -/
theorem baseProdCharge_lt_baseProdCharge_of_below_lt (hpool : ∀ S,
    0 < pool S) {Γ : V → ℝ} {R : V}
    (p q : G.Production R) (h : inSum G Γ R p = inSum G Γ R q)
    (hb : below G pool R q < below G pool R p) :
    baseProdCharge G pool Γ R p < baseProdCharge G pool Γ R q := by
  have hp := below_mul_baseProdCharge G pool hpool Γ R p
  have hq := below_mul_baseProdCharge G pool hpool Γ R q
  have hbp := below_pos G pool hpool R p
  have hbq := below_pos G pool hpool R q
  rw [h] at hp
  have key : below G pool R p * below G pool R q
      * (baseProdCharge G pool Γ R q - baseProdCharge G pool Γ R p)
          = below G pool R p - below G pool R q := by
    linear_combination (below G pool R p) * hq - (below G pool R q) * hp
  nlinarith [key, mul_pos hbp hbq, hb]

end Condensation

open Filter Topology in
open scoped Matrix in
/-- The in-component continuation at a rule of a component is monotone in the state on the
component. -/
theorem DiversityEnclosure.inSum_le_inSum_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R₀ R : V}
    (hR : R ∈ PricedGrammars.Condensation.component G R₀) {x x' : V → ℝ}
    (hxx : ∀ S ∈ PricedGrammars.Condensation.component G R₀, x S ≤ x' S) (p : G.Production
        R) :
    PricedGrammars.Condensation.inSum G x R p ≤ PricedGrammars.Condensation.inSum
        G
    x' R p := by
  unfold Condensation.inSum
  rw [Condensation.component_eq_of_mem G hR]
  exact Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hxx S hS) (Nat.cast_nonneg _)

open Filter Topology in
open scoped Matrix in
/-- The in-component continuation at a rule of a component is continuous in the state on the
component. -/
theorem DiversityEnclosure.tendsto_inSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R₀ R : V}
    (hR : R ∈ PricedGrammars.Condensation.component G R₀) {u : ℕ → V → ℝ} {ustar : V → ℝ}
    (hu : ∀ S ∈ PricedGrammars.Condensation.component G R₀, Filter.Tendsto (fun k ↦ u k S)
    Filter.atTop (nhds (ustar S)))
    (p : G.Production R) : Filter.Tendsto (fun k ↦ PricedGrammars.Condensation.inSum G (u
        k) R p)
    Filter.atTop (nhds (PricedGrammars.Condensation.inSum G ustar R p)) := by
  unfold Condensation.inSum
  rw [Condensation.component_eq_of_mem G hR]
  exact tendsto_finsetSum _ fun S hS => (hu S hS).const_mul _

open Filter Topology in
open scoped Matrix in
/-- The in-component continuation is nonnegative at a rule of a component where the state is. -/
theorem DiversityEnclosure.inSum_nonneg_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R₀ R : V}
    (hR : R ∈ PricedGrammars.Condensation.component G R₀) {x : V → ℝ}
    (hx : ∀ S ∈ PricedGrammars.Condensation.component G R₀, (0 : ℝ) ≤ x S) (p :
        G.Production R)
        : (0 :
    ℝ) ≤ PricedGrammars.Condensation.inSum G x R p := by
  unfold Condensation.inSum
  rw [Condensation.component_eq_of_mem G hR]
  exact Finset.sum_nonneg fun S hS => mul_nonneg (Nat.cast_nonneg _) (hx S hS)

end PricedGrammars

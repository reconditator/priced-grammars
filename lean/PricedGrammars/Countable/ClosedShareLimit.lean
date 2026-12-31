/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.Metrizable.Real
import PricedGrammars.Countable.ZeroShareDeletion

/-!
# The least fixed point on the closed share simplex

On finitely many rules with finitely many productions at a positive charge, the least fixed point of
the charged operator is continuous into `[0, ∞]^V` as shares tend to shares with zeros. Along any
shares converging, production by production, to finite shares with a production of positive share at
every rule and share scale at most one, every choice of fixed points — in particular the least fixed
points — converges at every rule to the least fixed point at the limit. That limit is `∞` exactly at
the rules that are not productive in the skeleton of the limit's productions of positive share, and
elsewhere it is the least fixed point of that skeleton's productive restriction at the limit's
shares, not renormalised (`CountableSkeleton.eq_chargedLfp_of_isFixedPt_of_support_of_finite`). At
the rules where it is finite the pricing output converges at every production, to the pricing output
at the limit, which is zero at a production of share zero and at a production that references a rule
where the limit is `∞`.

## Main results

* `CountableSkeleton.tendsto_chargedPhiAtShares_of_tendsto` — the charged operator is jointly
  continuous along converging charges with values in `(0, ∞]`, finite shares and vectors, on
  finitely many productions; and `CountableSkeleton.tendsto_pricingOutput_of_tendsto` — so is the
  pricing output at a rule where the limit vector is finite.
* `CountableSkeleton.tendsto_of_isFixedPt_of_tendsto_shares_of_finite` — fixed points along
  converging shares converge to the least fixed point at the limit shares.
* `CountableSkeleton.tendsto_chargedLfp_of_tendsto_shares_of_finite` — the least fixed points
  along converging shares converge at every rule to the least fixed point at the limit.
* `CountableSkeleton.tendsto_pricingOutput_chargedLfp_of_tendsto_shares_of_finite` — at every
  rule where the limit is finite, the pricing output at the least fixed point converges at every
  production to the pricing output at the limit.
* `CountableSkeleton.sum_eq_one_of_tendsto_pricingOutput` — at a rule with finitely many
  productions, along fixed points positive and finite there, where the rows of the pricing output
  converge, the limits sum to one.

## Modeling decisions

* Convergence is pointwise: for every rule and production along `t → ∞` in `ℕ`; in `[0, ∞]^V`
  (finitely many rules) this is convergence in the product topology, which is compact.
* No hypothesis is put on the approximating shares: the least fixed point is a fixed point of the
  charged operator at any shares. The hypotheses are on the limit: finite, a production of positive
  share at every rule, share scale at most one at every rule. A closed share vector (shares adding
  to one, zeros allowed) satisfies them.
* The limit of the charged operator along converging charges is written with the limiting charge
  in `(0, ∞]`; a limiting charge `∞` silences a production exactly as a share zero does.
* At a fixed charge the pricing output's continuity is
  `CountableSkeleton.tendsto_pricingOutput_of_ne_top` and the production charge's is
  `CountableSkeleton.tendsto_prodCharge`; the statements here let the charge move as well.

## Scope

* At the rules where the limit is `∞` (the rules that are not productive in the limit's support)
  whether the rows converge is not treated here; where they do do, at a rule with finitely many
  productions and fixed points positive and finite there, the limits sum to one, while the row at
  the limit is zero.
* Finitely many rules with finitely many productions; the joint continuity uses finite sums.
* Uniqueness at the limit reads the share scale at most one at every rule; without it at a rule
  that is not productive the fixed point at the limit is not unique
  (`PricedGrammars.Witness.CountableFixedPointUniquenessWitness`).

## Tags

countable skeleton, closed share simplex, least fixed point, continuity, pricing output, support
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Joint continuity of the charged operator -/

/-- The references' part of the production charge is continuous in the vector. -/
theorem tendsto_sum_mult_mul_of_tendsto {ι : Type*} {l : Filter ι} {x : ι → V → ℝ≥0∞}
    {L : V → ℝ≥0∞} (hx : Tendsto x l (𝓝 L)) {R : V} (p : G.Production R) :
    Tendsto (fun t ↦ ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x t S) l
      (𝓝 (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * L S)) :=
  tendsto_finsetSum _ fun S _ ↦
    ENNReal.Tendsto.const_mul (tendsto_pi_nhds.1 hx S) (Or.inr (ENNReal.natCast_ne_top _))

/-- **The harmonic term of a production is jointly continuous** in the share, the charge (with
values in `(0, ∞]`) and the vector, at a finite limiting share. -/
theorem tendsto_div_prodCharge_of_tendsto {ι : Type*} {l : Filter ι}
    {γt : ι → ∀ R, G.Production R → ℝ≥0} {g : ∀ R, G.Production R → ℝ≥0∞}
    {mt : ι → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : ι → V → ℝ≥0∞} {L : V → ℝ≥0∞} {R : V} (p : G.Production R)
    (hγ : Tendsto (fun t ↦ (γt t R p : ℝ≥0∞)) l (𝓝 (g R p))) (hg : g R p ≠ 0)
    (hm : Tendsto (fun t ↦ mt t R p) l (𝓝 (m R p))) (hmf : m R p ≠ ⊤)
    (hx : Tendsto x l (𝓝 L)) :
    Tendsto (fun t ↦ mt t R p / G.prodCharge (γt t) (x t) p) l
      (𝓝 (m R p / (g R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * L S))) := by
  have hc : Tendsto (fun t ↦ G.prodCharge (γt t) (x t) p) l
      (𝓝 (g R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * L S)) :=
    hγ.add (tendsto_sum_mult_mul_of_tendsto hx p)
  have hci := hc.inv
  have hne : (g R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * L S)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr fun h ↦ hg (le_antisymm (h ▸ le_self_add) bot_le)
  simp only [div_eq_mul_inv]
  exact ENNReal.Tendsto.mul hm (Or.inr hne) hci (Or.inr hmf)

/-- **The charged operator is jointly continuous** on finitely many productions: along charges
converging in `(0, ∞]`, shares converging to finite shares and vectors converging in `[0, ∞]^V`,
the charged operator at every rule converges to the harmonic mean at the limits. -/
theorem tendsto_chargedPhiAtShares_of_tendsto (hrow : G.HasFiniteProductions) {ι : Type*}
    {l : Filter ι} {γt : ι → ∀ R, G.Production R → ℝ≥0} {g : ∀ R, G.Production R → ℝ≥0∞}
    {mt : ι → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : ι → V → ℝ≥0∞} {L : V → ℝ≥0∞} (R : V)
    (hγ : ∀ p, Tendsto (fun t ↦ (γt t R p : ℝ≥0∞)) l (𝓝 (g R p))) (hg : ∀ p, g R p ≠ 0)
    (hm : ∀ p, Tendsto (fun t ↦ mt t R p) l (𝓝 (m R p))) (hmf : ∀ p, m R p ≠ ⊤)
    (hx : Tendsto x l (𝓝 L)) :
    Tendsto (fun t ↦ G.chargedPhiAtShares (γt t) (mt t) (x t) R) l
      (𝓝 (∑' p, m R p / (g R p + ∑ S ∈ (G.mult R p).support,
        (G.mult R p S : ℝ≥0∞) * L S))⁻¹) := by
  have := hrow R
  have := Fintype.ofFinite (G.Production R)
  simp only [chargedPhiAtShares_apply, tsum_fintype]
  exact (tendsto_finsetSum _ fun p _ ↦
    tendsto_div_prodCharge_of_tendsto p (hγ p) (hg p) (hm p) (hmf p) hx).inv

/-- **The pricing output is jointly continuous at a rule where the limit vector is finite**: along
charges converging in `(0, ∞]`, shares converging to finite shares and vectors converging in
`[0, ∞]^V`, at every production. -/
theorem tendsto_pricingOutput_of_tendsto {ι : Type*} {l : Filter ι}
    {γt : ι → ∀ R, G.Production R → ℝ≥0} {g : ∀ R, G.Production R → ℝ≥0∞}
    {mt : ι → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : ι → V → ℝ≥0∞} {L : V → ℝ≥0∞} {R : V} (p : G.Production R)
    (hγ : Tendsto (fun t ↦ (γt t R p : ℝ≥0∞)) l (𝓝 (g R p))) (hg : g R p ≠ 0)
    (hm : Tendsto (fun t ↦ mt t R p) l (𝓝 (m R p))) (hmf : m R p ≠ ⊤)
    (hx : Tendsto x l (𝓝 L)) (hL : L R ≠ ⊤) :
    Tendsto (fun t ↦ G.pricingOutput (γt t) (mt t) (x t) R p) l
      (𝓝 (m R p * L R /
        (g R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * L S))) := by
  have hc : Tendsto (fun t ↦ G.prodCharge (γt t) (x t) p) l
      (𝓝 (g R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * L S)) :=
    hγ.add (tendsto_sum_mult_mul_of_tendsto hx p)
  have hci := hc.inv
  have hne : (g R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * L S)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr fun h ↦ hg (le_antisymm (h ▸ le_self_add) bot_le)
  have hmx : Tendsto (fun t ↦ mt t R p * x t R) l (𝓝 (m R p * L R)) :=
    ENNReal.Tendsto.mul hm (Or.inr hL) (tendsto_pi_nhds.1 hx R) (Or.inr hmf)
  simp only [pricingOutput, div_eq_mul_inv]
  exact ENNReal.Tendsto.mul hmx (Or.inr hne) hci (Or.inr (ENNReal.mul_ne_top hmf hL))

/-! ### Fixed points along converging shares -/

/-- **Fixed points along converging shares converge to the least fixed point at the limit**: on
finitely many rules with finitely many productions at a positive charge, if shares `m_t` converge
at every production to finite shares `m` with a production of positive share at every rule and
share scale at most one at every rule, then any fixed points `x_t` of the charged operators at
`m_t` converge in `[0, ∞]^V` to the least fixed point at `m`. -/
theorem tendsto_of_isFixedPt_of_tendsto_shares_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {mt : ℕ → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : ∀ R p, Tendsto (fun t ↦ mt t R p) atTop (𝓝 (m R p))) (hfin : ∀ R p, m R p ≠ ⊤)
    (hne : ∀ R, ({p | m R p ≠ 0} : Set (G.Production R)).Nonempty)
    (hms : ∀ R, G.shareScale m R ≤ 1) {x : ℕ → V → ℝ≥0∞}
    (hx : ∀ t, G.chargedPhiAtShares γ (mt t) (x t) = x t) :
    Tendsto x atTop (𝓝 (G.chargedLfp γ m)) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun y hy ↦ ?_
  obtain ⟨ψ, hψ, hxψ⟩ := hy.tendsto_subseq
  have hfix : G.chargedPhiAtShares γ m y = y := by
    funext R
    have h1 := tendsto_chargedPhiAtShares_of_tendsto (l := atTop) (γt := fun _ ↦ γ)
      (g := fun R p ↦ (γ R p : ℝ≥0∞)) (mt := fun t ↦ mt (ψ t)) (x := x ∘ ψ) hrow R
      (fun _ ↦ tendsto_const_nhds) (fun p ↦ ENNReal.coe_ne_zero.mpr (hγ R p).ne')
      (fun p ↦ (hm R p).comp hψ.tendsto_atTop) (hfin R) hxψ
    have h2 : Tendsto (fun t ↦ G.chargedPhiAtShares γ (mt (ψ t)) ((x ∘ ψ) t) R) atTop
        (𝓝 (y R)) := by
      simp only [Function.comp_apply, hx]
      exact tendsto_pi_nhds.1 hxψ R
    exact tendsto_nhds_unique h1 h2
  exact (eq_chargedLfp_of_isFixedPt_of_support_of_finite hrow hγ hfin hne hms hfix).1

/-- **The least fixed point is continuous on the closed share simplex**: on finitely many rules with
finitely many productions at a positive charge, along shares converging at every production to
finite shares with a production of positive share at every rule and share scale at most one, the
least fixed points converge at every rule, in `[0, ∞]`, to the least fixed point at the limit. -/
theorem tendsto_chargedLfp_of_tendsto_shares_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {mt : ℕ → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : ∀ R p, Tendsto (fun t ↦ mt t R p) atTop (𝓝 (m R p))) (hfin : ∀ R p, m R p ≠ ⊤)
    (hne : ∀ R, ({p | m R p ≠ 0} : Set (G.Production R)).Nonempty)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    Tendsto (fun t ↦ G.chargedLfp γ (mt t) R) atTop (𝓝 (G.chargedLfp γ m R)) :=
  tendsto_pi_nhds.1 (tendsto_of_isFixedPt_of_tendsto_shares_of_finite hrow hγ hm hfin hne hms
    fun t ↦ chargedPhiAtShares_chargedLfp γ (mt t)) R

/-- **The pricing output converges where the limit is finite**: on finitely many rules with finitely
many productions at a positive charge, along shares converging at every production to finite shares
with a production of positive share at every rule and share scale at most one, at every rule where
the least fixed point at the limit is finite (the rules productive in the limit's support), the
pricing output at the least fixed point converges at every production to the pricing output at the
limit. -/
theorem tendsto_pricingOutput_chargedLfp_of_tendsto_shares_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {mt : ℕ → ∀ R, G.Production R → ℝ≥0∞} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : ∀ R p, Tendsto (fun t ↦ mt t R p) atTop (𝓝 (m R p))) (hfin : ∀ R p, m R p ≠ ⊤)
    (hne : ∀ R, ({p | m R p ≠ 0} : Set (G.Production R)).Nonempty)
    (hms : ∀ R, G.shareScale m R ≤ 1) {R : V} (hR : G.chargedLfp γ m R ≠ ⊤)
    (p : G.Production R) :
    Tendsto (fun t ↦ G.pricingOutput γ (mt t) (G.chargedLfp γ (mt t)) R p) atTop
      (𝓝 (G.pricingOutput γ m (G.chargedLfp γ m) R p)) :=
  tendsto_pricingOutput_of_tendsto (γt := fun _ ↦ γ) (g := fun R p ↦ (γ R p : ℝ≥0∞)) p
    tendsto_const_nhds (ENNReal.coe_ne_zero.mpr (hγ R p).ne') (hm R p) (hfin R p)
    (tendsto_of_isFixedPt_of_tendsto_shares_of_finite hrow hγ hm hfin hne hms
      fun t ↦ chargedPhiAtShares_chargedLfp γ (mt t)) hR

/-- **A limit of pricing outputs at a rule with finitely many productions sums to one.** Along any
charges, shares and vectors fixed, positive and finite at the rule `R`, if the pricing output
converges at every production of `R`, the limits sum to one; in particular they are not all zero, as
the row of the pricing output is at a rule of infinite value. -/
theorem sum_eq_one_of_tendsto_pricingOutput {R : V} [Fintype (G.Production R)] {ι : Type*}
    {l : Filter ι} [l.NeBot] {γ : ι → ∀ R, G.Production R → ℝ≥0}
    {m : ι → ∀ R, G.Production R → ℝ≥0∞} {x : ι → V → ℝ≥0∞} (hpos : ∀ i, 0 < x i R)
    (hfin : ∀ i, x i R ≠ ⊤) (hfix : ∀ i, G.chargedPhiAtShares (γ i) (m i) (x i) R = x i R)
    {P : G.Production R → ℝ≥0∞}
    (hP : ∀ p, Tendsto (fun i => G.pricingOutput (γ i) (m i) (x i) R p) l (𝓝 (P p))) :
    ∑ p, P p = 1 := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun p _ => hP p) ?_
  refine tendsto_const_nhds.congr fun i => ?_
  exact (tsum_pricingOutput (hpos i) (hfin i) (hfix i)).symm.trans (tsum_fintype _)

end CountableSkeleton

end PricedGrammars

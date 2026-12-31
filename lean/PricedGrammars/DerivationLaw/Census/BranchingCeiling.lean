/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
import PricedGrammars.DerivationLaw.Collision.PoweredEscort
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# Branching components: the ceiling, and the discovery exponent strictly above the component order

Take a family `Y` of values in `[0, ∞]`, one per rule, every value at least one, that is a
supersolution of a product system on a cyclic component `C`: for every rule `R` of `C` and every
production `p` of `R`, `c(p) · Π_S Y(S)^{c_p(S)} ≤ Y(R)`, where `c(p)` is a coefficient that is
nonzero on every production of `C` referencing `C`. Two things follow, with constants that depend
on the skeleton, the component and the coefficients but never on `Y`.

* Comparability: along every reference path inside `C`, `a · Y(j) ≤ Y(i)` for a constant `a ≠ 0`,
  so `Y` is finite at one rule of `C` exactly when it is finite at all of them.
* The ceiling: when `C` is branching (some production of a rule of `C` references `C` at least
  twice), a production keeping two occurrences in the component gives `Y(S₀) ≥ c · Y(S₁) · Y(S₂)`,
  and comparability turns that into `Y(S₀) ≥ x · Y(S₀)²`; wherever `Y` is finite on `C` it is
  therefore at most a fixed constant `K < ∞` on all of `C`.

The module applies the ceiling to the powered sums `Y_β(R) = Σ_τ P(τ)^β`, which total the `β`-th
powers of the likelihoods of the complete derivations from `R` at drawn rows `Q`. On a
cyclic component `C` reachable from the start, the component order `β_C` is the order in `[0, 1]`
where the powered transfer matrix has radius one on `C`, and the discovery exponent `β*` is at least
`β_C` (`PoweredDivergence.le_discoveryExponent_of_one_le_componentRadius`, module
`PoweredDivergenceRoot`). The inequality is strict as soon as `C` is branching. The route: below
order one the powered sums are at least one and satisfy their system, so with the coefficients
`Q(p)` (a lower bound for `Q(p)^β` at every order in `[0, 1]`) they are supersolutions of a product
system on `C`, and the ceiling bounds them on `C` by one finite constant at every order where they
are finite on `C`. Were `β*` equal to `β_C`, the sums would be finite on `C` at every order in
`(β_C, 1)`, hence bounded there by that constant; a Fatou bound in the order
(`BranchingCeiling.tsum_le_of_continuousWithinAt`, module `GradedMass`) carries the bound down to
`β_C`, where the radius-one criterion makes the sum infinite.

## Main results

### The ceiling of a product system on a cyclic component

* `BranchingCeiling.exists_mul_le_of_reach` — comparability along the references inside a cyclic
  component, for every supersolution at least one, with a constant in `(0, ∞)` chosen before `Y`.
* `BranchingCeiling.exists_ceiling` — on a branching cyclic component, one finite constant bounds
  every supersolution at least one that is finite at some rule of the component, at every rule of
  the component.

### The discovery exponent of a branching component

* `PoweredDivergence.exists_poweredSum_ceiling` — at drawn rows on a skeleton, a
  branching cyclic component has one finite constant bounding the powered sum at every rule of the
  component, at every order in `[0, 1]` where the sum is finite at some rule of the component.
* `PoweredDivergence.lt_discoveryExponent_of_isBranchingComponent` — at drawn rows on a
  skeleton, for a cyclic component reachable from the start some production of which references the
  component at least twice, every order `β_C ∈ [0, 1]` where the block radius is one lies strictly
  below the discovery exponent of the start.

## Modeling decisions

* The supersolution inequality and the floor `1 ≤ Y` are the only properties of `Y` the ceiling
  uses; the family need not solve the system, so the lemmas apply to any solution of a product
  system whose values are at least one; `PoweredDivergence.exists_poweredSum_ceiling` is the
  instance at the powered sums below order one.
* The coefficients are a function `c` of the production, required nonzero only on the productions
  of the component that reference the component; their values elsewhere are irrelevant. The
  constants returned are chosen before `Y` is given, which is what makes them uniform in any
  parameter `Y` depends on.
* Values live in `ℝ≥0∞`, so `Y = ⊤` is allowed; the ceiling speaks only where `Y` is finite on
  the component.
* Rows are a priced law (`Skeleton.IsDrawnRows`), the pricing output of a charge
  and a share vector or of a cut pricing; nothing here edits a row.
* "Reachable" is membership of some rule of the component in `Condensation.downClosure G s`;
  "branching" is `Condensation.IsBranchingComponent` at a rule of the component; the block radius is
  `Matrix.componentRadius` of `poweredMatrix Q β` on the component.
* The component order is taken as any `β_C ∈ [0, 1]` with block radius one; it is unique
  (`PoweredComponent.componentRadius_strictAnti`), but uniqueness is not used.

## Scope

* The ceiling and the strict inequality are proved only at branching components. On a component
  where every production keeps at most one occurrence in the component the strict inequality can
  fail: on the path class the discovery exponent equals a component order
  (`PoweredDivergence.exists_componentOrder_eq_discoveryExponent`).
* The constants are existential: no explicit formula in the coefficients or the size of the
  skeleton is stated.
* No quantitative gap `β* − β_C` is given; the result is the strict inequality only.

## Tags

branching component, supersolution, product system, ceiling, powered sum, discovery exponent,
component order

-/

@[expose] public section
noncomputable section ProductSystemCeiling

open scoped ENNReal
open Filter Topology

namespace PricedGrammars.BranchingCeiling

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- A product of powers of values at least one dominates the value at any reference. -/
theorem le_prod_pow_mult {Y : V → ℝ≥0∞} (hY : ∀ S, 1 ≤ Y S) {R : V} (p : G.Production R) {S : V}
    (hS : G.mult R p S ≠ 0) : Y S ≤ ∏ T, Y T ^ G.mult R p T :=
  calc Y S ≤ Y S ^ G.mult R p S := le_self_pow₀ (hY S) hS
    _ ≤ ∏ T, Y T ^ G.mult R p T :=
      Finset.single_le_prod' (fun T _ => one_le_pow₀ (hY T)) (Finset.mem_univ S)

/-- **Comparability along the references inside a cyclic component.** For rules `i`, `j` of a cyclic
component `C` there is a constant `a ∈ (0, ∞)`, chosen before the family, with `a · Y(j) ≤ Y(i)` for
every family `Y ≥ 1` that is a supersolution of the product system with coefficients `c` on `C`.
Here `c` is nonzero on every production of a rule of `C` that references `C`. -/
theorem exists_mul_le_of_reach {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    {c : (R : V) → G.Production R → ℝ≥0∞}
    (hc : ∀ R ∈ C, ∀ p : G.Production R, ∀ S ∈ C, G.mult R p S ≠ 0 → c R p ≠ 0)
    {i j : V} (hi : i ∈ C) (hj : j ∈ C) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ⊤ ∧ ∀ Y : V → ℝ≥0∞, (∀ S, 1 ≤ Y S) →
      (∀ R ∈ C, ∀ p : G.Production R, c R p * ∏ S, Y S ^ G.mult R p S ≤ Y R) → a * Y j ≤ Y i := by
  have hreach := PoweredComponent.reach_of_mem_cycComponents hC hi hj
  obtain ⟨T, -, rfl⟩ := (Condensation.mem_cycComponents G C).1 hC
  -- one reference `i → k` inside the component
  have hstep : ∀ {i k : V}, i ∈ Condensation.component G T → k ∈ Condensation.component G T →
      Condensation.Refs G i k → ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ⊤ ∧ ∀ Y : V → ℝ≥0∞, (∀ S, 1 ≤ Y S) →
        (∀ R ∈ Condensation.component G T, ∀ p : G.Production R, c R p * ∏ S, Y S ^ G.mult R p S ≤ Y
            R) →
          a * Y k ≤ Y i := by
    intro i k hi hk ⟨p, hp⟩
    refine ⟨min (c i p) 1, (lt_min (pos_iff_ne_zero.2 (hc i hi p k hk hp)) one_pos).ne',
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _), fun Y h1 hsup => ?_⟩
    calc min (c i p) 1 * Y k ≤ c i p * ∏ S, Y S ^ G.mult i p S :=
          mul_le_mul' (min_le_left _ _) (le_prod_pow_mult h1 p hp)
      _ ≤ Y i := hsup i hi p
  induction hreach using Relation.TransGen.head_induction_on with
  | single h => exact hstep hi hj h
  | head hik hkj ih =>
    rename_i i' k
    have hk : k ∈ Condensation.component G T :=
      Condensation.mem_component_of_reach_of_reach G hi hj (Relation.TransGen.single hik) hkj
    obtain ⟨a, ha0, hat, ha⟩ := ih hk
    obtain ⟨b, hb0, hbt, hb⟩ := hstep hi hk hik
    refine ⟨b * a, mul_ne_zero hb0 ha0, ENNReal.mul_ne_top hbt hat, fun Y h1 hsup => ?_⟩
    calc b * a * Y j = b * (a * Y j) := mul_assoc _ _ _
      _ ≤ b * Y k := mul_le_mul' le_rfl (ha Y h1 hsup)
      _ ≤ Y i' := hb Y h1 hsup

/-- **The ceiling on a branching component.** On a cyclic component `C` some production of which
references `C` at least twice, there is one finite constant `K` such that every family `Y ≥ 1` that
is a supersolution of the product system with coefficients `c` on `C`, and is finite at some rule of
`C`, is at most `K` at every rule of `C`. Here `c` is nonzero on every production of a rule of `C`
that references `C`. -/
theorem exists_ceiling {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hbr : ∃ R ∈ C, Condensation.IsBranchingComponent G R) {c : (R : V) → G.Production R → ℝ≥0∞}
    (hc : ∀ R ∈ C, ∀ p : G.Production R, ∀ S ∈ C, G.mult R p S ≠ 0 → c R p ≠ 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ Y : V → ℝ≥0∞, (∀ S, 1 ≤ Y S) →
      (∀ R ∈ C, ∀ p : G.Production R, c R p * ∏ S, Y S ^ G.mult R p S ≤ Y R) →
      (∃ T ∈ C, Y T ≠ ⊤) → ∀ T ∈ C, Y T ≤ K := by
  obtain ⟨R, hRC, S₀, hS₀, p₀, h2⟩ := hbr
  rw [CensusShape.component_eq_of_mem_cycComponents hC hRC] at hS₀
  rw [Condensation.stayMult, CensusShape.component_eq_of_mem_cycComponents hC hS₀] at h2
  obtain ⟨S₁, hS₁, S₂, hS₂, href⟩ := Finset.exists_twoSlot_le (G.mult S₀ p₀) C h2
  have hm₁ : G.mult S₀ p₀ S₁ ≠ 0 := by
    have := href S₁
    simp only [Finset.twoSlot, if_true] at this
    omega
  set c₀ : ℝ≥0∞ := min (c S₀ p₀) 1 with hc₀
  have hc₀0 : c₀ ≠ 0 := (lt_min (pos_iff_ne_zero.2 (hc S₀ hS₀ p₀ S₁ hS₁ hm₁)) one_pos).ne'
  have hc₀t : c₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨a₁, ha₁0, ha₁t, ha₁⟩ := exists_mul_le_of_reach hC hc hS₁ hS₀
  obtain ⟨a₂, ha₂0, ha₂t, ha₂⟩ := exists_mul_le_of_reach hC hc hS₂ hS₀
  have hb : ∀ T, ∃ b : ℝ≥0∞, T ∈ C → b ≠ 0 ∧ b ≠ ⊤ ∧ ∀ Y : V → ℝ≥0∞, (∀ S, 1 ≤ Y S) →
      (∀ R ∈ C, ∀ p : G.Production R, c R p * ∏ S, Y S ^ G.mult R p S ≤ Y R) → b * Y T ≤ Y S₀ := by
    intro T
    by_cases hT : T ∈ C
    · obtain ⟨b, hb⟩ := exists_mul_le_of_reach hC hc hS₀ hT
      exact ⟨b, fun _ => hb⟩
    · exact ⟨1, fun h => absurd h hT⟩
  have hd : ∀ T, ∃ d : ℝ≥0∞, T ∈ C → d ≠ 0 ∧ ∀ Y : V → ℝ≥0∞, (∀ S, 1 ≤ Y S) →
      (∀ R ∈ C, ∀ p : G.Production R, c R p * ∏ S, Y S ^ G.mult R p S ≤ Y R) → d * Y S₀ ≤ Y T := by
    intro T
    by_cases hT : T ∈ C
    · obtain ⟨d, hd0, -, hd⟩ := exists_mul_le_of_reach hC hc hT hS₀
      exact ⟨d, fun _ => ⟨hd0, hd⟩⟩
    · exact ⟨1, fun h => absurd h hT⟩
  choose b hb using hb
  choose d hd using hd
  set x : ℝ≥0∞ := c₀ * a₁ * a₂ with hx
  have hx0 : x ≠ 0 := mul_ne_zero (mul_ne_zero hc₀0 ha₁0) ha₂0
  refine ⟨∑ T ∈ C, (b T)⁻¹ * x⁻¹, ENNReal.sum_ne_top.2 fun T hT =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (hb T hT).1) (ENNReal.inv_ne_top.2 hx0), ?_⟩
  intro Y h1 hsup ⟨T₀, hT₀, hfin⟩
  -- finiteness at `S₀`
  have hS₀fin : Y S₀ ≠ ⊤ := by
    intro htop
    have := (hd T₀ hT₀).2 Y h1 hsup
    rw [htop, ENNReal.mul_top (hd T₀ hT₀).1] at this
    exact hfin (top_le_iff.1 this)
  have hS₀ne : Y S₀ ≠ 0 := (lt_of_lt_of_le one_pos (h1 S₀)).ne'
  -- the squared inequality at `S₀`
  have hsq : x * Y S₀ * Y S₀ ≤ 1 * Y S₀ :=
    calc x * Y S₀ * Y S₀ = c₀ * ((a₁ * Y S₀) * (a₂ * Y S₀)) := by rw [hx]; ring
      _ ≤ c₀ * (Y S₁ * Y S₂) :=
          mul_le_mul' le_rfl (mul_le_mul' (ha₁ Y h1 hsup) (ha₂ Y h1 hsup))
      _ ≤ c S₀ p₀ * ∏ S, Y S ^ G.mult S₀ p₀ S := by
          refine mul_le_mul' (min_le_left _ _) ?_
          calc Y S₁ * Y S₂ = ∏ S, Y S ^ Finset.twoSlot S₁ S₂ S := by
                simp only [Finset.twoSlot, pow_add, Finset.prod_mul_distrib, pow_ite,
                  pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true]
            _ ≤ ∏ S, Y S ^ G.mult S₀ p₀ S :=
                Finset.prod_le_prod' fun S _ => pow_le_pow_right₀ (h1 S) (href S)
      _ ≤ Y S₀ := hsup S₀ hS₀ p₀
      _ = 1 * Y S₀ := (one_mul _).symm
  have hle : Y S₀ ≤ x⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact (ENNReal.mul_le_mul_iff_left hS₀ne hS₀fin).1 hsq
  intro T hT
  obtain ⟨hbT0, hbTt, hbT⟩ := hb T hT
  calc Y T = (b T)⁻¹ * (b T * Y T) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hbT0 hbTt, one_mul]
    _ ≤ (b T)⁻¹ * x⁻¹ := mul_le_mul' le_rfl ((hbT Y h1 hsup).trans hle)
    _ ≤ ∑ T ∈ C, (b T)⁻¹ * x⁻¹ :=
        Finset.single_le_sum (f := fun T => (b T)⁻¹ * x⁻¹) (fun _ _ => bot_le) hT

end PricedGrammars.BranchingCeiling

end ProductSystemCeiling

noncomputable section DiscoveryGap

open scoped ENNReal
open Filter Topology

namespace PricedGrammars.PoweredDivergence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The ceiling of the powered sums on a branching component.** At drawn rows on a
skeleton, a cyclic component some production of which references the component at least twice
carries one finite constant `K` such that, at every order `β ∈ [0, 1]` where the powered sum is
finite at some rule of the component, it is at most `K` at every rule of the component. -/
theorem exists_poweredSum_ceiling {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hbr : ∃ R ∈ C, Condensation.IsBranchingComponent G R) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ β ∈ Set.Icc (0 : ℝ) 1, (∃ T ∈ C, G.poweredSum Q β T ≠ ⊤) →
      ∀ T ∈ C, G.poweredSum Q β T ≤ K := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  obtain ⟨K, hK, hceil⟩ := BranchingCeiling.exists_ceiling hC hbr
    (c := fun R p => ENNReal.ofReal (Q R p)) fun R _ p _ _ _ =>
      (ENNReal.ofReal_pos.2 (hQpos R p)).ne'
  refine ⟨K, hK, fun β hβ hfin => hceil _ (PoweredDivergence.one_le_poweredSum hQ hβ.2)
    (fun R _ p => ?_) hfin⟩
  have hQ1 : Q R p ≤ 1 := by
    rw [← hQp.2 R]
    exact Finset.single_le_sum (f := Q R) (fun q _ => hQp.1 R q) (Finset.mem_univ p)
  have hpow : ENNReal.ofReal (Q R p) ≤ ENNReal.ofReal (Q R p) ^ β := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hQp.1 R p) hβ.1]
    exact ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_le_one (hQp.1 R p) hQ1 hβ.2)
  calc ENNReal.ofReal (Q R p) * ∏ S, G.poweredSum Q β S ^ G.mult R p S
      ≤ ENNReal.ofReal (Q R p) ^ β * ∏ S, G.poweredSum Q β S ^ G.mult R p S :=
        mul_le_mul' hpow le_rfl
    _ ≤ ∑ q, ENNReal.ofReal (Q R q) ^ β * ∏ S, G.poweredSum Q β S ^ G.mult R q S :=
        Finset.single_le_sum (f := fun q => ENNReal.ofReal (Q R q) ^ β *
          ∏ S, G.poweredSum Q β S ^ G.mult R q S) (fun _ _ => bot_le) (Finset.mem_univ p)
    _ = G.poweredSum Q β R := by
        rw [← Skeleton.poweredStep_apply G Q β _,
          BatchCollision.poweredStep_poweredSum Q hQp hβ.1]

/-- **The criterion is strict at a branching component.** At drawn rows on a skeleton, let
`C` be a cyclic component reachable from the start `s` some production of which references `C` at
least twice. Every order `β_C ∈ [0, 1]` at which the powered transfer matrix has radius one on `C`
lies strictly below the discovery exponent of `s`. Proved by the ceiling of the powered sums on
`C` and a Fatou bound in the order. -/
theorem lt_discoveryExponent_of_isBranchingComponent {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {s : V} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hCs : ∃ R ∈ C, R ∈ Condensation.downClosure G s)
    (hbr : ∃ R ∈ C, Condensation.IsBranchingComponent G R) {βC : ℝ} (hβC : βC ∈ Set.Icc (0 : ℝ) 1)
    (hrho : Matrix.componentRadius (G.poweredMatrix Q βC) C = 1) :
    βC < G.discoveryExponent Q s := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hβ1 : βC < 1 := by
    refine lt_of_le_of_ne hβC.2 fun h => ?_
    have := PoweredComponent.componentRadius_one_lt_one hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) C
    rw [h] at hrho
    rw [hrho] at this
    exact lt_irrefl _ this
  obtain ⟨R₀, hR₀C, hR₀s⟩ := hCs
  by_contra hle
  push Not at hle
  obtain ⟨K, hK, hceil⟩ := exists_poweredSum_ceiling hQ hC hbr
  -- above `β_C` the sum is finite on the component, hence below the ceiling
  have hbound : ∀ β ∈ Set.Ioo βC 1, G.poweredSum Q β R₀ ≤ K := by
    intro β hβ
    have hβ0 : 0 ≤ β := hβC.1.trans hβ.1.le
    have hfin : G.poweredSum Q β R₀ ≠ ⊤ := poweredSum_ne_top_of_mem_downClosure hQ hβ0
      (PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ (hle.trans_lt hβ.1)) hR₀s
    exact hceil β ⟨hβ0, hβ.2.le⟩ ⟨R₀, hR₀C, hfin⟩ R₀ hR₀C
  -- the Fatou bound carries the ceiling down to `β_C`
  have hlim : G.poweredSum Q βC R₀ ≤ K := by
    rw [Skeleton.poweredSum_eq]
    refine BranchingCeiling.tsum_le_of_continuousWithinAt
      (f := fun (τ : G.Derivation R₀) β => ENNReal.ofReal (τ.prob Q) ^ β)
      (s := Set.Ioo βC 1) (fun τ => ?_)
      (by rw [closure_Ioo hβ1.ne]; exact ⟨le_rfl, hβ1.le⟩)
      (fun β hβ => by rw [← Skeleton.poweredSum_eq]; exact hbound β hβ)
    have := Skeleton.tendsto_mul_ofReal_prob_rpow (RootConditioning.prob_pos hQpos τ)
      ENNReal.one_ne_top βC
    simp_rw [one_mul] at this
    exact ContinuousAt.continuousWithinAt this
  -- at `β_C` the radius-one criterion makes the sum infinite
  have htop : G.poweredSum Q βC R₀ = ⊤ :=
    poweredSum_eq_top_of_one_le_componentRadius hQ hC
      ⟨R₀, hR₀C, (Condensation.mem_downClosure G R₀ R₀).2 (Or.inl rfl)⟩ hβC.1 hβ1 hrho.ge
  exact hK (top_le_iff.1 (htop ▸ hlim))

end PricedGrammars.PoweredDivergence

end DiscoveryGap

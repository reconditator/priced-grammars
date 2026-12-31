/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityFrozenWitnesses
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.Enumeration.DerivationCardinals
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Pricing.ChargeSelfCompensation
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.SharePolicy

/-!
# Why variety is priced through the charge

The Diversity family prices the variety below a production through its charge. This module proves
three facts about the other ways of pricing it, two of them as witness grammars on fixed skeletons.

* **The unit charge reads size, not variety.** On a family of skeletons indexed by `L ≥ 1`, a rule
  `R → ⟨S₁⟩ | ⟨S₂⟩` has two exits into acyclic-below rules of the same unit-charge solved charge
  (expected size) `L`, with `1` and `2^{L−1}` derivations. The unit charge at equal shares prices
  the two exits equally; the Diversity base prices the second at `2^{L−1}` times the first.
* **Unnormalised shares in place of a charge.** Pricing at the unit charge with the counts below a
  production, `below(p)`, used as unnormalised shares (not a share vector) gives, on a productive
  skeleton and at a positive export vector, a proper, strictly positive, subcritical law whenever
  `Σ_p below(p) ≤ n_R` at every rule. Without that domination subcriticality can fail: on the
  self-tripling grammar `A → a | ⟨T⟩⟨A⟩⟨A⟩`, `T → t₁ | … | t₄`, with `below` read at the frozen
  Diversity export vector (so `Σ_p below(p) = 5 > 2` at `A`), the cut skeleton's own pricing is
  supercritical, the pricing of the grammar itself is exactly critical, and the Diversity base is
  subcritical.
* **Normalised shares instead.** On a productive skeleton and at a positive export vector, rescaling
  `below` to the production count gives a share vector, but at the unit charge two exits are then
  priced in the ratio `(below(p)/below(p'))·(Γ̄(p')/Γ̄(p))`, which is the ratio of the counts below
  exactly when the solved charges through the two productions agree.

## Main definitions

* `VarietyThroughCharge.sizeVarietyGrammar` — the size-versus-variety skeleton of size `L`.
* `VarietyThroughCharge.sizeVarietyLevel` — a level function that every reference of it lowers.

## Main results

* `VarietyThroughCharge.sizeNotVariety` — for every `L ≥ 1`, a productive skeleton with two exits
  into rules of equal unit-charge expected size `L` and derivation counts `1` and `2^{L−1}`, priced
  equally by the unit charge at equal shares, and by the Diversity base the second at `2^{L−1}`
  times the first.
* `VarietyThroughCharge.chart_unitCharge_below_safe` — on a productive skeleton, at a
  positive export vector `pool`, if `Σ_p below(p) ≤ n_R` at every rule then the unit-charge pricing
  at the unnormalised shares `below` is proper, strictly positive and subcritical.
* `VarietyThroughCharge.tripleGrammar_unnormalizedShareRadii` — on the self-tripling grammar, unit
  charge and unnormalised shares `below` at the frozen Diversity export vector: radius
  `(9 − √17)/4 > 1` on the cut skeleton, `1` on the grammar itself; the Diversity base's mean matrix
  has radius `(21 − √185)/16`.
* `VarietyThroughCharge.normalizedBelow_exitRatio` — on a productive skeleton, at a
  positive export vector, the rescaled counts below form a share vector, and at the unit charge
  every pair of productions of a rule is priced in the ratio above, equal to the ratio of the counts
  below iff the solved charges through the two productions agree.

## Modeling decisions

* The unit charge is `Skeleton.unitCharge` (`γ ≡ 1`); at equal shares its solved charges
  are expected sizes. The pricing output is always `Skeleton.chart`, the output at the
  from-zero solve.
* *Unnormalised shares* are a positive production function with no normalisation (a share vector
  also sums to the production count `n_R` at every rule); pricing at unnormalised shares is the same
  chart formula with them in place of shares. The counts below are
  `Condensation.below` at a positive export vector; on the self-tripling grammar the export vector
  is the frozen Diversity export vector `Skeleton.diversityExportVector`, under which `below` is `4`
  on the stay of `A` and `1` elsewhere.
* The radius of a law is `Matrix.realRadius` of its mean matrix `Skeleton.meanMatrix`. The cut
  skeleton's radius is that of its own pricing rows; the Diversity radius is that of the base's mean
  matrix on the grammar itself, `Skeleton.diversityMean` at the frozen export vector and equal
  shares.
* The self-tripling grammar is `FrozenChargeWitness.tripleGrammar`; the size-versus-variety skeleton
  records a production by its multiplicities only.
* Every solved charge on a witness is identified by exhibiting a fixed point of the charged
  operator and invoking the uniqueness of the from-zero solve.

## Scope

* `sizeNotVariety` and `tripleGrammar_unnormalizedShareRadii` are witnesses on fixed skeletons, not
  general statements; they show what fails, not how often.
* `chart_unitCharge_below_safe` is a sufficient condition; the domination hypothesis cannot be
  dropped (the self-tripling witness violates it, and its pricing has radius `1`, so it is not
  subcritical).
* `normalizedBelow_exitRatio` holds at the unit charge only and for any two productions of a rule,
  exits or not. It says when the ratio of the counts below is reproduced, not how far it is missed.

## Tags

Diversity, unit charge, unnormalised shares, share vector, exit balancing, witness, spectral radius
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace VarietyThroughCharge

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unnormalised shares read off the counts below are safe when dominated.** Pricing at the unit
charge with the unnormalised shares `below(p)` (not a share vector) gives a proper, strictly
positive, subcritical law when `Σ_p below(p) ≤ n_R` at every rule. Here `G` is productive and the
vector `pool` at which the counts below are read is strictly positive. -/
theorem chart_unitCharge_below_safe (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (hdom : ∀ R, ∑ p : G.Production R, Condensation.below G pool R p ≤ (G.n R : ℝ)) :
    G.IsProperLaw (G.chart G.unitCharge (Condensation.below G pool)) ∧
    G.IsPositiveLaw (G.chart G.unitCharge (Condensation.below G pool)) ∧
    G.IsSubcriticalLaw (G.chart G.unitCharge (Condensation.below G pool)) := by
  have hγ : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  have hm : G.IsUnnormalizedShares (Condensation.below G pool) := Condensation.below_pos G pool
      hpool
  have hW :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  rw [chart_eq]
  exact ⟨UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hW,
    UnnormalizedSharePricing.pricingOutput_pos hγ hm hW,
    UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ hm hdom hW⟩

/-- **Normalised counts below are a share vector that loses exit balancing.** The shares `m_p =
n_R·below(p)/Σ_q below(q)` form a share vector, and at the unit charge two productions of a rule are
priced in the ratio `(below(p)/below(p'))·(Γ̄(p')/Γ̄(p))`, with `Γ̄(·)` the solved charge through a
production; it equals `below(p)/below(p')` exactly when `Γ̄(p) = Γ̄(p')`. Here `G` is productive and
`pool` is strictly positive. -/
theorem normalizedBelow_exitRatio (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (m : G.ProdFun) (hmdef : ∀ R (p : G.Production R), m R p =
      (G.n R : ℝ) * Condensation.below G pool R p / ∑ q : G.Production R, Condensation.below G pool
          R q) :
    G.IsShareVector m ∧
    ∀ R (p p' : G.Production R),
      G.chart G.unitCharge m R p / G.chart G.unitCharge m R p' =
        (Condensation.below G pool R p / Condensation.below G pool R p') *
          (G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m) R p' /
            G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m) R p) ∧
      (G.chart G.unitCharge m R p / G.chart G.unitCharge m R p' =
          Condensation.below G pool R p / Condensation.below G pool R p' ↔
        G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m) R p =
          G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m) R p') := by
  have hb := Condensation.below_pos G pool hpool
  have hmeq : m = G.rescaleRows (Condensation.below G pool) := by
    funext R p
    rw [hmdef, rescaleRows_apply]
  have hm : G.IsShareVector m := hmeq ▸ isShareVector_rescaleRows hb
  have hγ : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  have hΓ0 : 0 ≤ G.chargedLfp G.unitCharge m :=
    ChargedLfp.chargedLfp_nonneg (fun _ _ => zero_le_one)
      (fun R p => (hm.1 R p).le)
  refine ⟨hm, fun R p p' => ?_⟩
  set Γ := G.chargedLfp G.unitCharge m
  set E := G.prodChargeFun G.unitCharge Γ R
  have hE : ∀ q, 0 < E q := G.prodChargeFun_pos_of_nonneg hγ hΓ0 R
  have hchart : ∀ q, G.chart G.unitCharge m R q = m R q * Γ R / ((G.n R : ℝ) * E q) :=
    fun q => by rw [chart_eq, pricingOutput_apply]; rfl
  have hsum : 0 < ∑ q, Condensation.below G pool R q :=
    Finset.sum_pos (fun q _ => hb R q) ⟨p, Finset.mem_univ _⟩
  have hn : 0 < (G.n R : ℝ) := Nat.cast_pos.2 (G.n_pos R)
  have hΓR : Γ R ≠ 0 := by
    intro h
    have hc := chart_pos_of_isShareVector hG hγ hm R p
    rw [hchart, h, mul_zero, zero_div] at hc
    exact lt_irrefl 0 hc
  have hratio : G.chart G.unitCharge m R p / G.chart G.unitCharge m R p' =
      (Condensation.below G pool R p / Condensation.below G pool R p') * (E p' / E p) := by
    rw [hchart, hchart, hmdef, hmdef]
    have := hE p
    have := hE p'
    have := hb R p'
    have := hsum.ne'
    field_simp
  refine ⟨hratio, ?_⟩
  rw [hratio]
  have hbb : Condensation.below G pool R p / Condensation.below G pool R p' ≠ 0 :=
    (div_pos (hb R p) (hb R p')).ne'
  rw [mul_eq_left₀ hbb, div_eq_one_iff_eq (hE p).ne', eq_comm]

/-- The **size-versus-variety skeleton** of size `L` on five rules: `R = 0`, `S₁ = 1`, `S₂ = 2`,
`U = 3`, `T = 4`, with `R → ⟨S₁⟩ | ⟨S₂⟩`, `S₁ → ⟨U⟩^{L−1}`, `S₂ → ⟨T⟩^{L−1}`, `U → u` and
`T → t₁ | t₂` (exponents are multiplicities, and `L − 1` is read as `0` at `L = 0`). -/
abbrev sizeVarietyGrammar (L : ℕ) : Skeleton (Fin 5) where
  Production := fun R => Fin (if R = 0 ∨ R = 4 then 2 else 1)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 then (if S.val = p.val + 1 then 1 else 0)
    else if (R = 1 ∧ S = 3) ∨ (R = 2 ∧ S = 4) then L - 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The level of a rule of the size-versus-variety skeleton: `2` at `R`, `1` at `S₁, S₂`, `0` at
`U, T`. -/
def sizeVarietyLevel (R : Fin 5) : ℕ := if R = 0 then 2 else if R = 1 ∨ R = 2 then 1 else 0

/-- Every reference of the size-versus-variety skeleton goes down a level. -/
theorem sizeVariety_level_lt_of_refs (L : ℕ) {R S : Fin 5}
    (h : Condensation.Refs (sizeVarietyGrammar L) R S) :
    sizeVarietyLevel S < sizeVarietyLevel R := by
  obtain ⟨p, hp⟩ := h
  have hlt := p.isLt
  fin_cases R <;> fin_cases S <;> simp [sizeVarietyLevel] at hp hlt ⊢

/-- Reachability in the size-versus-variety skeleton goes down a level. -/
theorem sizeVariety_level_lt_of_reach (L : ℕ) {R S : Fin 5}
    (h : Condensation.ReachByStep (sizeVarietyGrammar L) R S) :
    sizeVarietyLevel S < sizeVarietyLevel R := by
  induction h with
  | single h => exact sizeVariety_level_lt_of_refs L h
  | tail _ h ih => exact (sizeVariety_level_lt_of_refs L h).trans ih

/-- Every component of the size-versus-variety skeleton is acyclic. -/
theorem sizeVariety_isAcyclicComponent (L : ℕ) (R : Fin 5) :
    Condensation.IsAcyclicComponent (sizeVarietyGrammar L) R := by
  refine ⟨Finset.ext fun S => ?_, fun h => lt_irrefl _ (sizeVariety_level_lt_of_refs L h)⟩
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  refine ⟨fun h => h.resolve_right fun ⟨h₁, h₂⟩ => ?_, Or.inl⟩
  exact lt_asymm (sizeVariety_level_lt_of_reach L h₁) (sizeVariety_level_lt_of_reach L h₂)

/-- Every rule of the size-versus-variety skeleton is acyclic below. -/
theorem sizeVariety_isAcyclicBelow (L : ℕ) (R : Fin 5) :
    Condensation.IsAcyclicBelow (sizeVarietyGrammar L) R :=
  fun T _ => sizeVariety_isAcyclicComponent L T

/-- Every production of the size-versus-variety skeleton is an exit. -/
theorem sizeVariety_isExit (L : ℕ) (R : Fin 5) (p : (sizeVarietyGrammar L).Production R) :
    Condensation.IsExit (sizeVarietyGrammar L) R p := by
  rintro ⟨S, hS, hp⟩
  rw [(sizeVariety_isAcyclicComponent L R).1, Finset.mem_singleton] at hS
  subst hS
  exact lt_irrefl _ (sizeVariety_level_lt_of_refs L ⟨p, hp⟩)

/-- The size-versus-variety skeleton is productive. -/
theorem sizeVariety_productive (L : ℕ) : (sizeVarietyGrammar L).Productive := by
  have key : ∀ k R, sizeVarietyLevel R ≤ k → (sizeVarietyGrammar L).IsProductive R := by
    intro k
    induction k with
    | zero =>
      intro R hR
      exact .step ⟨0, by split_ifs <;> norm_num⟩ fun S h =>
        absurd (sizeVariety_level_lt_of_refs L ⟨_, h⟩) (by omega)
    | succ k ih =>
      intro R hR
      exact .step ⟨0, by split_ifs <;> norm_num⟩ fun S h =>
        ih S (by have := sizeVariety_level_lt_of_refs L ⟨_, h⟩; omega)
  exact fun R => key _ R le_rfl

/-- The unit-charge equal-share solved charges (expected sizes) of the size-versus-variety skeleton
of size `L ≥ 1`: `L + 1` at `R`, `L` at `S₁` and `S₂`, `1` at `U` and `T`. -/
theorem sizeVariety_solve (L : ℕ) (hL : 1 ≤ L) :
    (sizeVarietyGrammar L).chargedLfp (sizeVarietyGrammar L).unitCharge
        (sizeVarietyGrammar L).equalShares =
      fun R => if R = 0 then (L : ℝ) + 1 else if R = 1 ∨ R = 2 then (L : ℝ) else 1 := by
  have hγ : (sizeVarietyGrammar L).IsPositiveCharge (sizeVarietyGrammar L).unitCharge :=
    fun _ _ => one_pos
  have hm : (sizeVarietyGrammar L).IsUnnormalizedShares (sizeVarietyGrammar L).equalShares :=
    fun _ _ => one_pos
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm
    ⟨fun R => ?_, fun R => ?_⟩
  · dsimp only
    split_ifs <;> positivity
  · fin_cases R <;>
      simp [chargedPhiAtShares, prodCharge, Skeleton.n, unitCharge, equalShares,
        Fin.sum_univ_five, Nat.cast_sub hL]
    field_simp
    ring

/-- The derivation counts of the size-versus-variety skeleton of size `L`: one derivation from `S₁`,
`2^{L−1}` from `S₂`. -/
theorem sizeVariety_card (L : ℕ) :
    Nat.card ((sizeVarietyGrammar L).Derivation 1) = 1 ∧
    Nat.card ((sizeVarietyGrammar L).Derivation 2) = 2 ^ (L - 1) := by
  have : ∀ S, Finite ((sizeVarietyGrammar L).Derivation S) := fun _ =>
    DerivationCount.finite_derivation_of_forall_reach_isAcyclicComponent
      fun T _ => sizeVariety_isAcyclicComponent L T
  have hN := fun R =>
    natCard_derivation (sizeVarietyGrammar L) (R := R)
  have h3 : Nat.card ((sizeVarietyGrammar L).Derivation 3) = 1 := by
    rw [hN]
    simp
  have h4 : Nat.card ((sizeVarietyGrammar L).Derivation 4) = 2 := by
    rw [hN]
    simp
  constructor
  · rw [hN]
    simp [h3]
  · rw [hN]
    simp [h4]

/-- **Size, not variety.** For every `L ≥ 1` there is a productive skeleton with a rule `R` that has
exactly two productions, both exits, the first referencing `S₁` once and the second `S₂` once (a
skeleton where they reference nothing else is given by
`VarietyThroughCharge.sizeNotVariety_exactExits`). The rules `S₁` and `S₂` are acyclic below and
have the same solved charge (expected size) `L` at the unit charge and equal shares, with one
derivation from `S₁` and `2^{L−1}` from `S₂`: the unit charge at equal shares prices the two exits
equally, and the Diversity base prices the second at `2^{L−1}` times the first. -/
theorem sizeNotVariety (L : ℕ) (hL : 1 ≤ L) :
    ∃ (n : ℕ) (G : Skeleton (Fin n)) (R S₁ S₂ : Fin n) (p₁ p₂ : G.Production R),
      G.Productive ∧ p₁ ≠ p₂ ∧ (∀ q : G.Production R, q = p₁ ∨ q = p₂) ∧
      Condensation.IsExit G R p₁ ∧ Condensation.IsExit G R p₂ ∧
      Condensation.IsAcyclicBelow G S₁ ∧ Condensation.IsAcyclicBelow G S₂ ∧
      G.mult R p₁ S₁ = 1 ∧ G.mult R p₂ S₂ = 1 ∧
      G.chargedLfp G.unitCharge G.equalShares S₁ = (L : ℝ) ∧
      G.chargedLfp G.unitCharge G.equalShares S₂ = (L : ℝ) ∧
      Nat.card (G.Derivation S₁) = 1 ∧ Nat.card (G.Derivation S₂) = 2 ^ (L - 1) ∧
      G.chart G.unitCharge G.equalShares R p₁ = G.chart G.unitCharge G.equalShares R p₂ ∧
      G.diversityBase.rows R p₂ / G.diversityBase.rows R p₁ = (2 : ℝ) ^ (L - 1) := by
  have hF : (sizeVarietyGrammar L).diversityExportVector =
      fun S => (Nat.card ((sizeVarietyGrammar L).Derivation S) : ℝ) :=
    funext fun S => diversityExportVector_eq_natCard_of_isAcyclicBelow _ (sizeVariety_productive L)
      (sizeVariety_isAcyclicBelow L S)
  obtain ⟨h1, h2⟩ := sizeVariety_card L
  refine ⟨5, sizeVarietyGrammar L, 0, 1, 2, ⟨0, by decide⟩, ⟨1, by decide⟩,
    sizeVariety_productive L, by simp, fun q => ?_,
    sizeVariety_isExit L _ _, sizeVariety_isExit L _ _, sizeVariety_isAcyclicBelow L 1,
    sizeVariety_isAcyclicBelow L 2, by simp, by simp, by simp [sizeVariety_solve L hL],
    by simp [sizeVariety_solve L hL], h1, h2, ?_, ?_⟩
  · rcases q with ⟨v, hv⟩
    simp only [Fin.ext_iff]
    simp at hv
    omega
  · rw [chart_eq, pricingOutput_apply, pricingOutput_apply, sizeVariety_solve L hL]
    simp [prodCharge, Fin.sum_univ_five, unitCharge, equalShares]
  · rw [diversityBase_rows_div_of_isExit _ (sizeVariety_productive L)
      (sizeVariety_isExit L 0 _) (sizeVariety_isExit L 0 _),
      derivationDiversity_diversityBase_rows, hF]
    simp [Fin.prod_univ_five, h1, h2]

open FrozenChargeWitness

/-- The component of `A` in the self-tripling grammar is `{A}`. -/
theorem tripleGrammar_component_zero : Condensation.component tripleGrammar 0 = {0} := by
  ext S
  fin_cases S
  · simp
  · simpa using tripleGrammar_one_notMem_component

/-- The component of `T` in the self-tripling grammar is `{T}`. -/
theorem tripleGrammar_component_one : Condensation.component tripleGrammar 1 = {1} := by
  ext S
  fin_cases S
  · simp only [Fin.zero_eta, Fin.isValue, Finset.mem_singleton, zero_ne_one, iff_false]
    rw [Condensation.mem_component_iff]
    rintro (h | ⟨h, -⟩)
    · exact absurd h (by decide)
    · obtain ⟨T, ⟨p, hp⟩, -⟩ := Relation.TransGen.head'_iff.1 h
      simp at hp
  · simp

/-- **The radius of a nonnegative row assignment `P` on the self-tripling grammar** (that of its
mean matrix) is the expected number of copies of `A` that `A` makes: `2·P(⟨T⟩⟨A⟩⟨A⟩ | A)`. -/
theorem tripleGrammar_realRadius_meanMatrix {P : ∀ R, tripleGrammar.Production R → ℝ}
    (hP : ∀ R p, 0 ≤ P R p) :
    Matrix.realRadius (tripleGrammar.meanMatrix P) = 2 * P 0 1 := by
  rw [realRadius_meanMatrix_eq_iSup_componentRadius _ hP]
  have hM := tripleGrammar.meanMatrix_nonneg hP
  have h0 : Matrix.componentRadius (tripleGrammar.meanMatrix P) (Condensation.component
      tripleGrammar 0) =
      2 * P 0 1 := by
    rw [tripleGrammar_component_zero, Matrix.componentRadius_singleton hM, meanMatrix_apply]
    simp [Fin.sum_univ_two]
    ring
  have h1 : Matrix.componentRadius (tripleGrammar.meanMatrix P) (Condensation.component
      tripleGrammar 1) =
      0 := by
    rw [tripleGrammar_component_one, Matrix.componentRadius_singleton hM, meanMatrix_apply]
    simp
  refine le_antisymm (ciSup_le fun R => ?_) (le_ciSup_of_le (Set.finite_range _).bddAbove 0 h0.ge)
  fin_cases R
  · exact h0.le
  · rw [Fin.mk_one, h1]
    exact mul_nonneg zero_le_two (hP 0 1)

/-- The unnormalised shares `below` at the frozen Diversity export vector on the self-tripling
grammar: `4` on the stay of `A`, `1` elsewhere. -/
theorem tripleGrammar_below_field (R : Fin 2) (p : tripleGrammar.Production R) :
    Condensation.below tripleGrammar tripleGrammar.diversityExportVector R p =
      if R = 0 ∧ p.val = 1 then 4 else 1 := by
  rw [tripleGrammar_below, tripleGrammar_field_one]

/-- On the self-tripling grammar, at the unit charge and the unnormalised shares `below` read at the
frozen Diversity export vector, the cut operator takes a state `x` at `A` to
`2/(1 + 4/(1 + 2x(A)))`. -/
theorem tripleGrammar_cutPhi_below_zero (x : Fin 2 → ℝ) :
    (Condensation.cutGraph tripleGrammar).chargedPhiAtShares tripleGrammar.unitCharge
      (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) x 0 =
      2 / (1 + 4 * (1 + 2 * x 0)⁻¹) := by
  change (if Fintype.card (Fin 2) = 0 then 0 else (Fintype.card (Fin 2) : ℝ) /
    ∑ p : Fin 2, Condensation.below tripleGrammar tripleGrammar.diversityExportVector 0 p *
      (1 + ∑ S, ((Condensation.cutGraph tripleGrammar).mult 0 p S : ℝ) * x S)⁻¹) = _
  simp [tripleGrammar_cutMult, tripleGrammar_below_field, Fin.sum_univ_two]

/-- On the self-tripling grammar, at the unit charge and the unnormalised shares `below` read at the
frozen Diversity export vector, the cut operator takes every state at `T` to `1`. -/
theorem tripleGrammar_cutPhi_below_one (x : Fin 2 → ℝ) :
    (Condensation.cutGraph tripleGrammar).chargedPhiAtShares tripleGrammar.unitCharge
      (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) x 1 = 1 := by
  change (if Fintype.card (Fin 4) = 0 then 0 else (Fintype.card (Fin 4) : ℝ) /
    ∑ p : Fin 4, Condensation.below tripleGrammar tripleGrammar.diversityExportVector 1 p *
      (1 + ∑ S, ((Condensation.cutGraph tripleGrammar).mult 1 p S : ℝ) * x S)⁻¹) = _
  simp [tripleGrammar_cutMult, tripleGrammar_below_field]

/-- On the self-tripling grammar, at the unit charge and the unnormalised shares `below` read at the
frozen Diversity export vector, the operator of the grammar itself takes a state `x` at `A` to
`2/(1 + 4/(1 + 2x(A) + x(T)))`. -/
theorem tripleGrammar_phi_below_zero (x : Fin 2 → ℝ) :
    tripleGrammar.chargedPhiAtShares tripleGrammar.unitCharge
      (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) x 0 =
      2 / (1 + 4 * (1 + (2 * x 0 + x 1))⁻¹) := by
  change (if Fintype.card (Fin 2) = 0 then 0 else (Fintype.card (Fin 2) : ℝ) /
    ∑ p : Fin 2, Condensation.below tripleGrammar tripleGrammar.diversityExportVector 0 p *
      (1 + ∑ S, (tripleGrammar.mult 0 p S : ℝ) * x S)⁻¹) = _
  simp [tripleGrammar_below_field, Fin.sum_univ_two]

/-- On the self-tripling grammar, at the unit charge and the unnormalised shares `below` read at the
frozen Diversity export vector, the operator of the grammar itself takes every state at `T` to `1`.
-/
theorem tripleGrammar_phi_below_one (x : Fin 2 → ℝ) :
    tripleGrammar.chargedPhiAtShares tripleGrammar.unitCharge
      (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) x 1 = 1 := by
  change (if Fintype.card (Fin 4) = 0 then 0 else (Fintype.card (Fin 4) : ℝ) /
    ∑ p : Fin 4, Condensation.below tripleGrammar tripleGrammar.diversityExportVector 1 p *
      (1 + ∑ S, (tripleGrammar.mult 1 p S : ℝ) * x S)⁻¹) = _
  simp [tripleGrammar_below_field]

/-- The number `(√17 − 1)/4` solves `x = 2/(1 + 4/(1 + 2x))`. -/
theorem sqrt17SolvedCharge_cutFixed :
    2 / (1 + 4 * (1 + 2 * sqrt17SolvedCharge)⁻¹) = sqrt17SolvedCharge := by
  have hq := sqrt17SolvedCharge_sq_add_sub_eq_zero
  have hx := sqrt17SolvedCharge_pos
  have ha : 0 < 1 + 2 * sqrt17SolvedCharge := by positivity
  rw [div_eq_iff (by positivity)]
  field_simp
  nlinarith [hq]

/-- The solved charges of the cut self-tripling grammar at the unit charge and unnormalised shares
`below` read at the frozen Diversity export vector: `(√17 − 1)/4` at `A`, `1` at `T`. -/
theorem tripleGrammar_cut_solve_below :
    (Condensation.cutGraph tripleGrammar).chargedLfp tripleGrammar.unitCharge
        (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) =
      fun R => if R = 0 then sqrt17SolvedCharge else 1 := by
  have hγ : (Condensation.cutGraph tripleGrammar).IsPositiveCharge tripleGrammar.unitCharge :=
    fun _ _ => one_pos
  have hm : (Condensation.cutGraph tripleGrammar).IsUnnormalizedShares
      (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) :=
    Condensation.below_pos tripleGrammar _ tripleGrammar.diversityExportVector_pos
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm
    ⟨fun R => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · dsimp only
    split_ifs
    · exact sqrt17SolvedCharge_pos.le
    · exact zero_le_one
  · rw [tripleGrammar_cutPhi_below_zero]
    simpa using sqrt17SolvedCharge_cutFixed
  · rw [tripleGrammar_cutPhi_below_one]
    simp

/-- The solved charges of the self-tripling grammar itself at the unit charge and unnormalised
shares `below` read at the frozen Diversity export vector: `1` at both rules. -/
theorem tripleGrammar_solve_below :
    tripleGrammar.chargedLfp tripleGrammar.unitCharge
        (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) = fun _ => 1 := by
  have hγ : tripleGrammar.IsPositiveCharge tripleGrammar.unitCharge := fun _ _ => one_pos
  have hm : tripleGrammar.IsUnnormalizedShares
      (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) :=
    Condensation.below_pos tripleGrammar _ tripleGrammar.diversityExportVector_pos
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm
    ⟨fun _ => zero_le_one, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [tripleGrammar_phi_below_zero]
    norm_num
  · exact tripleGrammar_phi_below_one _

/-- On the self-tripling grammar, at the unit charge and the unnormalised shares `below` read at the
frozen Diversity export vector, the stay probability of `A` in the cut pricing is `4x/(2(1 + 2x))`
with `x = (√17 − 1)/4`. -/
theorem tripleGrammar_cutChart_below_stay :
    (Condensation.cutGraph tripleGrammar).chart tripleGrammar.unitCharge
        (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) 0
        (1 : tripleGrammar.Production 0) =
      4 * sqrt17SolvedCharge / (2 * (1 + 2 * sqrt17SolvedCharge)) := by
  erw [chart_eq, pricingOutput_apply, tripleGrammar_cut_solve_below]
  change Condensation.below tripleGrammar tripleGrammar.diversityExportVector 0 1 *
      sqrt17SolvedCharge / ((Fintype.card (Fin 2) : ℝ) * (1 + ∑ S,
        ((Condensation.cutGraph tripleGrammar).mult 0 (1 : tripleGrammar.Production 0) S : ℝ) *
          (if S = 0 then sqrt17SolvedCharge else 1))) = _
  simp [tripleGrammar_cutMult, tripleGrammar_below_field, Fin.sum_univ_two]

/-- On the self-tripling grammar, at the unit charge and the unnormalised shares `below` read at the
frozen Diversity export vector, the stay probability of `A` in the pricing of the grammar itself is
`1/2`. -/
theorem tripleGrammar_chart_below_stay :
    tripleGrammar.chart tripleGrammar.unitCharge
        (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) 0 1 = 1 / 2 := by
  rw [chart_eq, pricingOutput_apply, tripleGrammar_solve_below]
  simp [prodCharge, tripleGrammar_below_field, Fin.sum_univ_two, Skeleton.n, unitCharge]
  norm_num

/-- **Unnormalised shares in place of a charge, on the self-tripling grammar.** Priced at the unit
charge with the unnormalised shares `below` read at the frozen Diversity export vector (`4` on the
stay of `A`, `1` elsewhere), the cut skeleton's own pricing has radius `(9 − √17)/4 > 1`
(supercritical), the pricing of the grammar itself has radius exactly `1` (critical), and the mean
matrix of the Diversity base, at equal shares, has radius `(21 − √185)/16`. -/
theorem tripleGrammar_unnormalizedShareRadii :
    Matrix.realRadius ((Condensation.cutGraph tripleGrammar).meanMatrix
        ((Condensation.cutGraph tripleGrammar).chart tripleGrammar.unitCharge
          (Condensation.below tripleGrammar tripleGrammar.diversityExportVector))) =
      (9 - Real.sqrt 17) / 4 ∧
    1 < (9 - Real.sqrt 17) / 4 ∧
    Matrix.realRadius (tripleGrammar.meanMatrix
        (tripleGrammar.chart tripleGrammar.unitCharge
          (Condensation.below tripleGrammar tripleGrammar.diversityExportVector))) = 1 ∧
    Matrix.realRadius (tripleGrammar.diversityMean tripleGrammar.diversityExportVector
        tripleGrammar.equalShares) = (21 - Real.sqrt 185) / 16 := by
  have hγ : tripleGrammar.IsPositiveCharge tripleGrammar.unitCharge := fun _ _ => one_pos
  have hm : tripleGrammar.IsUnnormalizedShares
      (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) :=
    Condensation.below_pos tripleGrammar _ tripleGrammar.diversityExportVector_pos
  have hγc : (Condensation.cutGraph tripleGrammar).IsPositiveCharge tripleGrammar.unitCharge :=
    fun _ _ => one_pos
  have hmc : (Condensation.cutGraph tripleGrammar).IsUnnormalizedShares
      (Condensation.below tripleGrammar tripleGrammar.diversityExportVector) :=
    Condensation.below_pos tripleGrammar _ tripleGrammar.diversityExportVector_pos
  have hPc : ∀ R (p : tripleGrammar.Production R), 0 ≤ (Condensation.cutGraph tripleGrammar).chart
      tripleGrammar.unitCharge (Condensation.below tripleGrammar
          tripleGrammar.diversityExportVector) R p
          :=
    fun R p => (UnnormalizedSharePricing.pricingOutput_pos hγc hmc
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγc hmc
        (Condensation.cutGraph_productive _ tripleGrammar_productive)) R p).le
  have hP : ∀ R (p : tripleGrammar.Production R), 0 ≤ tripleGrammar.chart
      tripleGrammar.unitCharge (Condensation.below tripleGrammar
          tripleGrammar.diversityExportVector) R p
          :=
    fun R p => (UnnormalizedSharePricing.pricingOutput_pos hγ hm
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm
        tripleGrammar_productive) R p).le
  have hD : ∀ R (p : tripleGrammar.Production R),
      0 ≤ tripleGrammar.diversityRows tripleGrammar.diversityExportVector tripleGrammar.equalShares
          R p :=
    fun R p => ((diversityRows_isProperLaw_and_summable tripleGrammar tripleGrammar_productive
      tripleGrammar.diversityExportVector_pos isShareVector_equalShares).2.1 R
          p).le
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h17l : 4 < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h17u : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h185 : Real.sqrt 185 ^ 2 = 185 := Real.sq_sqrt (by norm_num)
  have h185l : 0 < Real.sqrt 185 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, by linarith, ?_, ?_⟩
  · refine (realRadius_meanMatrix_cutGraph_eq tripleGrammar hPc).symm.trans ?_
    rw [tripleGrammar_realRadius_meanMatrix hPc, tripleGrammar_cutChart_below_stay]
    unfold sqrt17SolvedCharge
    have hd : 0 < 2 * (1 + 2 * ((Real.sqrt 17 - 1) / 4)) := by linarith
    rw [mul_div_assoc', div_eq_div_iff hd.ne' (by norm_num)]
    linear_combination h17
  · rw [tripleGrammar_realRadius_meanMatrix hP, tripleGrammar_chart_below_stay]
    norm_num
  · change Matrix.realRadius (tripleGrammar.meanMatrix
      (tripleGrammar.diversityRows tripleGrammar.diversityExportVector tripleGrammar.equalShares))
          = _
    rw [tripleGrammar_realRadius_meanMatrix hD, ← diversityBase_rows, tripleGrammar_baseRow]
    unfold cutRoot
    have hd : 0 < 2 * (1 / 4 + 2 * ((11 + Real.sqrt 185) / 16)) := by positivity
    field_simp
    nlinarith

/-- **Size, not variety, with exact exits.** For every `L ≥ 1` there is a productive skeleton with a
rule `R` that has exactly two productions, `R → ⟨S₁⟩` and `R → ⟨S₂⟩`, each referencing its target
once and nothing else, into acyclic-below rules of the same solved charge `L` at the unit charge and
equal shares, with one derivation from `S₁` and `2^{L−1}` from `S₂`: the unit charge at equal shares
prices the two exits equally, and the Diversity base prices the second at `2^{L−1}` times the first.
-/
theorem sizeNotVariety_exactExits (L : ℕ) (hL : (1 : ℕ) ≤ L) : ∃ n G R S₁ S₂ p₁ p₂, G.Productive ∧
    p₁ ≠ p₂ ∧ (∀ (q : G.Production R), q = p₁ ∨ q = p₂) ∧
    PricedGrammars.Condensation.IsExit G R p₁ ∧ PricedGrammars.Condensation.IsExit
        G
    R p₂ ∧ PricedGrammars.Condensation.IsAcyclicBelow G S₁ ∧
    PricedGrammars.Condensation.IsAcyclicBelow G S₂ ∧ (∀ (S : Fin n), G.mult R p₁ S = if S
        =
    S₁ then (1 : ℕ) else (0 : ℕ)) ∧ (∀ (S : Fin n), G.mult R p₂ S = if S = S₂ then (1 : ℕ) else (0 :
    ℕ)) ∧ G.chargedLfp G.unitCharge G.equalShares S₁ = (↑L : ℝ) ∧ G.chargedLfp
    G.unitCharge G.equalShares S₂ = (↑L : ℝ) ∧ Nat.card (G.Derivation S₁) = (1 : ℕ) ∧ Nat.card
    (G.Derivation S₂) = (2 : ℕ) ^ (L - (1 : ℕ)) ∧ G.chart G.unitCharge G.equalShares R p₁ =
    G.chart G.unitCharge G.equalShares R p₂ ∧ G.diversityBase.rows R p₂ / G.diversityBase.rows R p₁
    = (2 : ℝ) ^ (L - (1 : ℕ)) := by
  have hF : (sizeVarietyGrammar L).diversityExportVector =
      fun S => (Nat.card ((sizeVarietyGrammar L).Derivation S) : ℝ) :=
    funext fun S => diversityExportVector_eq_natCard_of_isAcyclicBelow _ (sizeVariety_productive L)
      (sizeVariety_isAcyclicBelow L S)
  obtain ⟨h1, h2⟩ := sizeVariety_card L
  refine ⟨5, sizeVarietyGrammar L, 0, 1, 2, ⟨0, by decide⟩, ⟨1, by decide⟩,
    sizeVariety_productive L, by simp, fun q => ?_,
    sizeVariety_isExit L _ _, sizeVariety_isExit L _ _, sizeVariety_isAcyclicBelow L 1,
    sizeVariety_isAcyclicBelow L 2, fun S => ?_, fun S => ?_, by simp [sizeVariety_solve L hL],
    by simp [sizeVariety_solve L hL], h1, h2, ?_, ?_⟩
  · rcases q with ⟨v, hv⟩
    simp only [Fin.ext_iff]
    simp at hv
    omega
  · fin_cases S <;> simp
  · fin_cases S <;> simp
  · rw [chart_eq, pricingOutput_apply, pricingOutput_apply, sizeVariety_solve L hL]
    simp [prodCharge, Fin.sum_univ_five, unitCharge, equalShares]
  · rw [diversityBase_rows_div_of_isExit _ (sizeVariety_productive L)
      (sizeVariety_isExit L 0 _) (sizeVariety_isExit L 0 _),
      derivationDiversity_diversityBase_rows, hF]
    simp [Fin.prod_univ_five, h1, h2]

end VarietyThroughCharge

end PricedGrammars

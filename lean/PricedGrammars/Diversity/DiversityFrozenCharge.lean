/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Diversity.DiversityDecoupling
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.StructureChange.LiftLaw

/-!
# Pricing at the frozen Diversity charge

The Diversity charge `γ_D = G.diversityCharge` is solved once per skeleton, at equal shares, and
then held fixed. This file collects what a solve at that frozen charge guarantees for an
arbitrary share vector `m`, what a re-charge of it keeps, and what the frozen field charges on a
lifted skeleton.

## Main results

* `Skeleton.diversityFrozen_contract` — on a productive skeleton, at every share vector `m`: `γ_D`
  is a positive charge on the cut skeleton; the drawn rows at the Diversity export vector `eff_D`
  and `m` are proper, strictly positive and subcritical; two exits stand in the share ratio times
  the ratio of their frontier products of base diversities; and the base solved charge bounds the
  solved charge at `m` from above (resp. below) as soon as it is a supersolution (resp. subsolution)
  of the cut operator at `(γ_D, m)`.
* `Skeleton.diversityFrozen_local` — at the frozen charge, the from-zero solve, the drawn
  rows, the block radius and the block occupancy of a component read only the shares on that
  component.
* `Skeleton.diversityFrozen_recharge` — `γ_D · e^h`, for any production function `h`, and `γ_D + δ`,
  for any nonnegative production function `δ`, are positive charges on the cut skeleton.
* `BlockLift.diversityFrozen_lift` — the lift of a productive skeleton `G` is productive, the charge
  formula read at the frozen field of `G` lies in `(0, 1]` on every production of the lift, and two
  exits of the lift stand in the share ratio times the ratio of their `below` values.

## Modeling decisions

* The frozen field is `G.diversityExportVector` throughout; nothing here recomputes a field from the
  shares a share step installs.
* On a lifted skeleton the charge is `Condensation.charge (liftGraph G ℬ) G.diversityExportVector`:
  the Diversity charge formula at the field of the base skeleton.

## Scope

The contract and the lift are stated on productive skeletons (the lift only for rules
in `Type`), the contract at a share vector; the bracket clauses of the contract assume a super- or
subsolution, and the additive re-charge assumes `δ ≥ 0`. The results are assembled from the
Diversity pricing certificate, the exit balancing identities, the component decoupling of the
Diversity pricing and the lift law.

## Tags

Diversity, frozen charge, share vector, certified start, re-charge, lift
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The frozen-charge contract.** At every share vector `m`, the frozen Diversity charge is a
positive charge on the cut skeleton; the drawn rows at `(eff_D, m)` are proper, strictly positive
and subcritical; the ratio of two exits is the share ratio times the ratio of the frontier products
of base diversities; and the base solved charge is an upper (resp. lower) bound of the solved charge
at `m` when it is a supersolution (resp. subsolution) of the cut operator at `(γ_D, m)`. Here `G` is
productive. -/
theorem diversityFrozen_contract (G : Skeleton V) (hG : G.Productive)
    (m : G.ProdFun) (hm : G.IsShareVector m) :
    (Condensation.cutGraph G).IsPositiveCharge G.diversityCharge ∧
    G.IsProperLaw (G.diversityRows G.diversityExportVector m) ∧
    G.IsPositiveLaw (G.diversityRows G.diversityExportVector m) ∧
    G.IsSubcriticalLaw (G.diversityRows G.diversityExportVector m) ∧
    (∀ R (p p' : G.Production R), Condensation.IsExit G R p → Condensation.IsExit G R p' →
      G.diversityRows G.diversityExportVector m R p / G.diversityRows G.diversityExportVector m R p'
          =
        (m R p / m R p') *
          ((∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p S) /
            ∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p' S)) ∧
    ((Condensation.cutGraph G).IsSupersolution G.diversityCharge m G.diversityBase.solvedCharge →
      ∀ R, G.diversityChargedLfp G.diversityExportVector m R ≤ G.diversityBase.solvedCharge R)
          ∧
    ((Condensation.cutGraph G).IsSubsolution G.diversityCharge m G.diversityBase.solvedCharge →
      ∀ R, G.diversityBase.solvedCharge R ≤ G.diversityChargedLfp G.diversityExportVector m R)
          := by
  obtain ⟨-, -, -, hW, -, -, hP, hPpos, -, -, -, -, -, hsub, -⟩ :=
    G.diversityPricing_certificate hG G.diversityExportVector G.diversityExportVector_pos m hm
  have hγ : (Condensation.cutGraph G).IsPositiveCharge G.diversityCharge :=
    fun R p => G.diversityCharge_pos R p
  have hmc : (Condensation.cutGraph G).IsUnnormalizedShares m := hm.1
  refine ⟨hγ, hP, hPpos, hsub, fun R p p' hp hp' =>
    G.diversityRows_div_of_isExit_eq_share_mul_prod hG hm.1 hp hp', ?_, ?_⟩
  · intro hsup R
    rw [diversityChargedLfp_eq, ← diversityCharge_eq]
    exact ChargedLfp.chargedLfp_le_of_isSupersolution hγ hmc hsup R
  · intro hsb R
    rw [← diversityCharge_eq] at hW
    exact ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hmc hsb
      hW.isSupersolution R

/-- **Locality at the frozen charge.** Two share vectors agreeing on the productions of the
component `C(R)` give the same from-zero solve and drawn rows on `C(R)`, and the same block radius
and block occupancy of `C(R)`.

Kept, though the proof does not read it: that the rule lies in the component, in the clause on the
block occupancy. The occupancy of a component is read at its rules, as the solve and the drawn rows
are here. -/
theorem diversityFrozen_local (G : Skeleton V) (m m' : G.ProdFun) (R : V)
    (hmC : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S, m S q = m' S q) :
    (∀ S ∈ Condensation.component G R,
      G.diversityChargedLfp G.diversityExportVector m S
          = G.diversityChargedLfp G.diversityExportVector m' S) ∧
    (∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      G.diversityRows G.diversityExportVector m S q = G.diversityRows G.diversityExportVector m' S
          q) ∧
    Matrix.componentRadius (G.diversityMean G.diversityExportVector m) (Condensation.component G R)
        =
      Matrix.componentRadius (G.diversityMean G.diversityExportVector m') (Condensation.component G
          R) ∧
    ∀ S ∈ Condensation.component G R,
      componentOccupancy (G.diversityMean G.diversityExportVector m) (Condensation.component G R) S
          =
        componentOccupancy (G.diversityMean G.diversityExportVector m') (Condensation.component G R)
            S
            := by
  obtain ⟨hW, hP, hM⟩ :=
    G.diversityPricing_congr_on_component (pool := G.diversityExportVector) (pool'
        := G.diversityExportVector)
      (fun _ _ _ => rfl) hmC
  have hblock : (G.diversityMean G.diversityExportVector m).blockOn (Condensation.component G R :
      Set V) =
      (G.diversityMean G.diversityExportVector m').blockOn (Condensation.component G R : Set V)
          := by
    ext i j
    simp only [Matrix.blockOn, Matrix.of_apply, Finset.mem_coe]
    split_ifs with h
    · exact hM i h.1 j
    · rfl
  refine ⟨hW, hP, ?_, fun S _ => ?_⟩
  · rw [Matrix.componentRadius, Matrix.componentRadius, hblock]
  · rw [componentOccupancy, componentOccupancy, hblock]

/-- **Re-charges of the frozen charge stay positive.** For every production function `h`,
`γ_D · e^h` is a positive charge on the cut skeleton, and so is `γ_D + δ` for every nonnegative
production function `δ`. -/
theorem diversityFrozen_recharge (G : Skeleton V) :
    (∀ h : G.ProdFun, (Condensation.cutGraph G).IsPositiveCharge
      (fun R p => G.diversityCharge R p * Real.exp (h R p))) ∧
    ∀ δ : G.ProdFun, (∀ R (p : G.Production R), 0 ≤ δ R p) →
      (Condensation.cutGraph G).IsPositiveCharge (fun R p => G.diversityCharge R p + δ R p) := by
  have hγ : (Condensation.cutGraph G).IsPositiveCharge G.diversityCharge :=
    fun R p => G.diversityCharge_pos R p
  exact ⟨fun h => hγ.mul_exp h, fun δ hδ R p => add_pos_of_pos_of_nonneg (hγ R p) (hδ R p)⟩

end Skeleton

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The frozen Diversity charge on a lifted skeleton.** The lift of a productive
skeleton is productive; the Diversity charge formula read at the frozen field of
the base lies in `(0, 1]` on every production of the lift; and at every share vector two exits of
the lift stand in the share ratio times the ratio of their `below` values at that field. -/
theorem diversityFrozen_lift (G : Skeleton V) (hG : G.Productive)
    (ℬ : BlockSet G) :
    (liftGraph G ℬ).Productive ∧
    (∀ R (p : (liftGraph G ℬ).Production R),
      0 < Condensation.charge (liftGraph G ℬ) G.diversityExportVector R p ∧
      Condensation.charge (liftGraph G ℬ) G.diversityExportVector R p ≤ 1) ∧
    ∀ m : (liftGraph G ℬ).ProdFun, (liftGraph G ℬ).IsShareVector m →
      ∀ R (p p' : (liftGraph G ℬ).Production R),
        Condensation.IsExit (liftGraph G ℬ) R p →
        Condensation.IsExit (liftGraph G ℬ) R p' →
        (liftGraph G ℬ).diversityRows G.diversityExportVector m R p /
            (liftGraph G ℬ).diversityRows G.diversityExportVector m R p' =
          (m R p / m R p') *
            (Condensation.below (liftGraph G ℬ) G.diversityExportVector R p /
              Condensation.below (liftGraph G ℬ) G.diversityExportVector R p') := by
  have hG' := liftGraph_productive G ℬ hG
  exact ⟨hG', fun R p => Condensation.charge_pos_and_le_one (liftGraph G ℬ)
      (fun S _ _ => G.one_le_diversityExportVector hG S),
    fun m hm R p p' hp hp' => (liftGraph G ℬ).diversityRows_div_diversityRows_of_isExit hG'
      G.diversityExportVector_pos hm.1 hp hp'⟩

end BlockLift

end PricedGrammars

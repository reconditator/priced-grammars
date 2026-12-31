/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.ChargeTiltClasses
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.Finishing

/-!
# The expected charge of the piece as the block law's expected charge

The expected charge of the piece `d^{V₀}(R)` at a core rule `R` is the expected charge of the killed
region (the rules outside `V₀`, references into `V₀` cut) from `R`
(`CountableSkeleton.pieceExpectedCharge_eq_expectedCharge`). Where the block law has full mass at
`R` (`rm_{V₀}(R) = 1`, the killed region finishes from `R`), it is the block law's expected charge
`Σ_blk Q^{V₀}(𝔟|R)·Γ(𝔟)` (`CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_eq`). Under a
charge floor a block that does not finish carries infinite expected charge: where the unfinished
mass is positive the expected charge of the piece is infinite
(`CountableSkeleton.extinctionVector_eq_one_of_expectedCharge_ne_top`).

## Main results

* `CountableSkeleton.pieceExpectedCharge_eq_tsum_blockLaw_mul_and_eq_top` — at `rm_{V₀}(R) = 1` the
  expected charge of the piece is the block law's accumulated charge; under a charge floor and
  `em_{V₀}(R) > 0` the expected charge of the piece is `∞`.

## Modeling decisions

* The killed region's law is `CountableSkeleton.ProperLaw.toKilledRegion` (the same rows); the
  block law is its derivation mass (`CountableSkeleton.blockLaw`).

## Scope

* Any proper law and any set `V₀`; the infinite expected charge of the piece needs the charge floor.

## Tags

countable skeleton, core rule set, block law, charge per node, charge floor
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The expected charge of the piece through the block law.** At every core rule `R` with
`rm_{V₀}(R) = 1` the expected charge of the piece is `Σ_blk Q^{V₀}(𝔟|R)·Γ(𝔟)`, the block law's
expected charge; under a charge floor, at every core rule with positive unfinished mass, the
expected charge of the piece is infinite. -/
theorem pieceExpectedCharge_eq_tsum_blockLaw_mul_and_eq_top (Q : G.ProperLaw)
    (γ : ∀ R, G.Production R → ℝ≥0) (V₀ : Set V) :
    (∀ R : V₀, G.rowMass Q.rows V₀ R = 1 →
      G.pieceExpectedCharge γ Q.rows V₀ R =
        ∑' blk : G.Block V₀ R, G.blockLaw Q.rows V₀ R blk *
          Derivation.accumulatedCharge (G := G.killedRegion V₀) γ blk) ∧
    (G.HasChargeFloor γ → ∀ R : V₀, G.unfinishedMass Q.rows V₀ R ≠ 0 →
      G.pieceExpectedCharge γ Q.rows V₀ R = ⊤) := by
  have hrows := ProperLaw.toKilledRegion_rows Q V₀
  refine ⟨fun R hR => ?_, fun hfl R hR => ?_⟩
  · rw [pieceExpectedCharge_eq_expectedCharge]
    have h1 : (G.killedRegion V₀).extinctionVector (Q.toKilledRegion V₀).rows R = 1 := by
      rw [hrows, ← rowMass_eq_extinctionVector]; exact hR
    have := tsum_derivMass_mul_accumulatedCharge_eq (G := G.killedRegion V₀) γ
      (Q.toKilledRegion V₀) h1
    rw [hrows] at this
    exact this.symm
  · rw [pieceExpectedCharge_eq_expectedCharge]
    by_contra hne
    have hfl' : (G.killedRegion V₀).HasChargeFloor γ := hfl
    have h1 := extinctionVector_eq_one_of_expectedCharge_ne_top hfl' (Q.toKilledRegion V₀)
      (R := (R : V)) (by rw [hrows]; exact hne)
    rw [hrows, ← rowMass_eq_extinctionVector] at h1
    exact hR ((rowMass_eq_one_iff_unfinishedMass_eq_zero Q V₀ R).1 h1)

end CountableSkeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Escort
public import PricedGrammars.Countable.GeometricMixture
public import PricedGrammars.Countable.LawFamily
public import PricedGrammars.Witness.CountableNonProductiveFixedPointWitness
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.ProductiveRestrictionDerivations

/-!
# Without a charge floor a law of finite expected charge need not finish

Under a charge floor a law of finite expected charge has finite expected size, hence finishes, and
so lives on a productive skeleton. Without a floor this fails. The bare chain
`R_n → ⟨R_{n+1}⟩` (`n ≥ 0`), charged `2^{−n}` at `R_n`
(`CountableSkeleton.NonProductiveFixedPointWitness.passOnly` at `halvingCharge`), has no
productive rule and no finite derivation, yet its only law (every row puts `1` on the one
production), the pricing output at the solved charge `2^{1−n}`, has expected charge `2^{1−n}` at
`R_n`: finite at every rule.

On this skeleton nothing finishes, and every sum over the finite derivations from a rule is empty.
So the statements that build laws of finite expected charge out of given ones by sums over finite
derivations — the geometric mixture of two laws, with its normaliser `Z^{(α)}`, and the escort of
one law, with its normaliser `Y_β` — fail without a productive skeleton: the normalisers vanish and
the mixture and escort rows do not finish.

## Main results

* `CountableSkeleton.BareChainFiniteChargeWitness.witness_passOnly_lawsOfFiniteExpectedCharge` —
  no charge floor, a positive charge, no productive rule, a law of finite expected charge, and no
  row function that finishes.
* `CountableSkeleton.BareChainFiniteChargeWitness.witness_passOnly_geometricMixture_fails` — two
  laws of finite expected charge (the one law twice) whose geometric mixture at every order has
  normaliser `0` and rows that do not finish, and of which no law of finite expected charge has the
  rows (their sums vanish).
* `CountableSkeleton.BareChainFiniteChargeWitness.witness_passOnly_escort_fails` — the same for
  the escort at every order.

## Modeling decisions

* The law is `IsSolvedCharge.pricedLaw` of the solved charge
  `NonProductiveFixedPointWitness.fixedPoint 0` at the share profile `unitShares`: the pricing
  output of the bare chain, not a hand-made row.
* The normalisers are `CountableSkeleton.twoLawPoweredSum` and `CountableSkeleton.poweredSum`,
  sums over `CountableSkeleton.Derivation`, the finite derivations; on a skeleton with no
  productive rule that type is empty (`CountableSkeleton.nonempty_derivation_iff`).

## Scope

A witness: one skeleton, one charge, one law. It bounds the closure of the laws of finite expected
charge under geometric mixture and escorts, which is stated on productive skeletons; it says nothing
about a skeleton with a charge floor, where a law of finite expected charge forces a productive
skeleton (`CountableSkeleton.productive_of_mem_lawsOfFiniteExpectedCharge`).

## Tags

witness, countable skeleton, chain grammar, charge floor, productive, finite expected charge,
geometric mixture, escort
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BareChainFiniteChargeWitness

open NonProductiveFixedPointWitness

/-- The solved charge `2^{1−n}` of the bare chain at the halving charge. -/
theorem isSolvedCharge_fixedPoint_zero :
    passOnly.IsSolvedCharge halvingCharge unitShares (fixedPoint 0) :=
  isSolvedCharge_fixedPoint ENNReal.zero_ne_top

/-- **The bare chain's law**: the pricing output at the solved charge `2^{1−n}`. -/
def halvingChainLaw : passOnly.ProperLaw := isSolvedCharge_fixedPoint_zero.pricedLaw

/-- The bare chain's law has finite expected charge at the halving charge. -/
theorem halvingChainLaw_mem_lawsOfFiniteExpectedCharge :
    halvingChainLaw ∈ passOnly.lawsOfFiniteExpectedCharge halvingCharge := by
  have hx := isSolvedCharge_fixedPoint_zero
  refine ⟨hx.isPositiveLaw_pricedLaw isShareProfile_unitShares.1, fun n => ?_⟩
  rw [halvingChainLaw, hx.pricedLaw_rows]
  exact ne_top_of_le_ne_top (hx.ne_top n)
    (hx.expectedCharge_pricingOutput_le (fun R => (isShareProfile_unitShares.2 R).le) n)

/-- **No row function finishes on the bare chain.** -/
theorem not_isFinishing (Q : ∀ n, passOnly.Production n → ℝ≥0∞) : ¬ passOnly.IsFinishing Q :=
  fun h => by
    have h0 := congrFun h 0
    rw [extinctionVector_eq_zero_of_not_isProductive Q (not_isProductive 0)] at h0
    exact zero_ne_one h0

/-- The bare chain has no finite derivation. -/
theorem isEmpty_derivation (n : ℕ) : IsEmpty (passOnly.Derivation n) :=
  not_nonempty_iff.1 fun h => not_isProductive n ((nonempty_derivation_iff _ n).1 h)

/-- The two-law powered sums vanish on the bare chain. -/
theorem twoLawPoweredSum_eq_zero (P Q : ∀ n, passOnly.Production n → ℝ≥0∞) (α : ℝ) (n : ℕ) :
    passOnly.twoLawPoweredSum P Q α n = 0 := by
  have := isEmpty_derivation n
  simp [twoLawPoweredSum]

/-- The powered sums vanish on the bare chain. -/
theorem poweredSum_eq_zero (P : ∀ n, passOnly.Production n → ℝ≥0∞) (β : ℝ) (n : ℕ) :
    passOnly.poweredSum P β n = 0 := by
  have := isEmpty_derivation n
  simp [poweredSum]

/-- Rows whose sum at some rule is not one are the rows of no law. -/
theorem not_exists_rows_eq_of_tsum_ne_one {Q : ∀ n, passOnly.Production n → ℝ≥0∞} {n : ℕ}
    (h : ∑' p, Q n p ≠ 1) : ¬ ∃ L : passOnly.ProperLaw, L.rows = Q := by
  rintro ⟨L, rfl⟩
  exact h (L.productionLaw n).tsum_coe

/-- The rows of the geometric mixture vanish on the bare chain. -/
theorem geometricMixtureRows_eq_zero (P Q : ∀ n, passOnly.Production n → ℝ≥0∞) (α : ℝ) :
    passOnly.geometricMixtureRows P Q α = 0 := by
  funext n p
  simp [geometricMixtureRows, twoLawPoweredSum_eq_zero, Finsupp.prod]

/-- The rows of the escort vanish on the bare chain. -/
theorem escortRows_eq_zero (P : ∀ n, passOnly.Production n → ℝ≥0∞) (β : ℝ) :
    passOnly.escortRows P β = 0 := by
  funext n p
  simp [escortRows, poweredSum_eq_zero, Finsupp.prod]

/-- **Without a charge floor a law of finite expected charge lives off a productive skeleton.** On
the bare chain at the halving charge: the charge is positive with no floor, no rule is productive,
some law has finite expected charge, and no row function finishes. -/
theorem witness_passOnly_lawsOfFiniteExpectedCharge :
    passOnly.IsPositiveCharge halvingCharge ∧ ¬ passOnly.HasChargeFloor halvingCharge ∧
      (∀ n, ¬ passOnly.IsProductive n) ∧
      halvingChainLaw ∈ passOnly.lawsOfFiniteExpectedCharge halvingCharge ∧
      ∀ Q : ∀ n, passOnly.Production n → ℝ≥0∞, ¬ passOnly.IsFinishing Q :=
  ⟨isPositiveCharge_halvingCharge, not_hasChargeFloor, not_isProductive,
    halvingChainLaw_mem_lawsOfFiniteExpectedCharge, not_isFinishing⟩

/-- **The geometric mixture needs a productive skeleton.** On the bare chain, with no productive
rule, the law `halvingChainLaw` taken twice lies in the laws of finite expected charge at the
halving charge; at every order `α` the normaliser `Z^{(α)}` is `0` at every rule, the mixture rows
do not finish, and no law (of finite expected charge or not) has them as rows. -/
theorem witness_passOnly_geometricMixture_fails :
    (∀ n, ¬ passOnly.IsProductive n) ∧
      halvingChainLaw ∈ passOnly.lawsOfFiniteExpectedCharge halvingCharge ∧
      ∀ α : ℝ, (∀ n, passOnly.twoLawPoweredSum halvingChainLaw.rows halvingChainLaw.rows α n = 0) ∧
        ¬ passOnly.IsFinishing
          (passOnly.geometricMixtureRows halvingChainLaw.rows halvingChainLaw.rows α) ∧
        ¬ ∃ L : passOnly.ProperLaw,
          L.rows = passOnly.geometricMixtureRows halvingChainLaw.rows halvingChainLaw.rows α := by
  refine ⟨not_isProductive, halvingChainLaw_mem_lawsOfFiniteExpectedCharge, fun α => ⟨
    twoLawPoweredSum_eq_zero _ _ α, not_isFinishing _, not_exists_rows_eq_of_tsum_ne_one
      (n := 0) ?_⟩⟩
  rw [geometricMixtureRows_eq_zero]
  simp

/-- **The escort needs a productive skeleton.** On the bare chain, with no productive rule, the law
`halvingChainLaw` lies in the laws of finite expected charge at the halving charge; at every order
`β` the normaliser `Y_β` is `0` at every rule, the escort rows do not finish, and no law has them as
rows. -/
theorem witness_passOnly_escort_fails :
    (∀ n, ¬ passOnly.IsProductive n) ∧
      halvingChainLaw ∈ passOnly.lawsOfFiniteExpectedCharge halvingCharge ∧
      ∀ β : ℝ, (∀ n, passOnly.poweredSum halvingChainLaw.rows β n = 0) ∧
        ¬ passOnly.IsFinishing (passOnly.escortRows halvingChainLaw.rows β) ∧
        ¬ ∃ L : passOnly.ProperLaw, L.rows = passOnly.escortRows halvingChainLaw.rows β := by
  refine ⟨not_isProductive, halvingChainLaw_mem_lawsOfFiniteExpectedCharge, fun β => ⟨
    poweredSum_eq_zero _ β, not_isFinishing _, not_exists_rows_eq_of_tsum_ne_one (n := 0) ?_⟩⟩
  rw [escortRows_eq_zero]
  simp

end BareChainFiniteChargeWitness

end CountableSkeleton

end PricedGrammars

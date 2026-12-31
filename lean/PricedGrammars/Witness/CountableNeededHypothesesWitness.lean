/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
public import PricedGrammars.Countable.RuleTruncationRescaled
public import PricedGrammars.Witness.CountableComputablePresentationWitness
public import PricedGrammars.Witness.CountableNonProductiveFixedPointWitness
public import PricedGrammars.Witness.CountablePopulationCertificateWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ExactnessReadings
import PricedGrammars.Countable.ExpectedChargeModulus
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.RuleTruncationKeptEmpty
import PricedGrammars.Witness.CountableLoopMartinReferenceWitness
import PricedGrammars.Witness.CountableSolvedChargesNotCompactWitness

/-!
# Small witnesses that a hypothesis is needed

Witness grammars, each with finitely many productions at every rule, showing that one named
hypothesis of a statement on countable skeletons cannot be dropped.

## Main results

* `CountableSkeleton.LoopModulusWitness.expectedCharge_loopLaw_eq_top_and_no_modulus` — the law
  that puts probability one on the loop of `R → a | ⟨R⟩` has the constant expected charge `⊤` at
  every positive charge, and neither its partial sums nor its stage approximants have a modulus,
  computable or not.
* `CountableSkeleton.DoubleShareSplitWitness.witness_terminalRule_doubleShare_split_fails` —
  on `R → a` at the unit charge and share two the least fixed point is `1/2`, the expected charge of
  the output `1`, so the first is no sum of the second and a nonnegative remainder.
* `CountableSkeleton.PassOnlyTruncationWitness.witness_passOnly_truncationKept` — on the pass-only
  chain at charges with no floor the least fixed points of the rule truncation at its kept
  productions, rescaled or not, are `⊤` at `R_0` at every level, and the least fixed point is `2`.
* `CountableSkeleton.FreeLoopFaceWitness.witness_freeLoop_face` — on `R → a | ⟨R⟩` with the loop
  charged zero, the least fixed point is `0` at every profile of positive loop share and `1` at the
  closed profile `(1, 0)` they tend to.
* `CountableSkeleton.SolvedChargeContinuumWitness.exists_isSolvedCharge_ne_chargedLfp` — without a
  charge floor a finite positive fixed point of a profile need not be its least fixed point.
* `CountableSkeleton.SolvedChargeContinuumWitness.exact_and_mean_accumulatedCharge_lt` — without a
  charge floor the least fixed point of an exact profile can exceed the mean charge of the finite
  derivations.

## Modeling decisions

* **The production of a pass rule** is a Boolean: `false` the terminal production, `true` the
  reference.

## Scope

* Each witness decides one hypothesis of one statement.

## Tags

countable skeleton, witness grammar, modulus, share scale, rule truncation, closed share profile
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### A computable infinite expected charge with no modulus -/

namespace LoopModulusWitness

open MergeWitness (passRule)

open PopulationLoopWitness (loopLaw not_hasFiniteExpectedCharge_loopLaw)

/-- The affine map of the loop law keeps a finite vector finite, at kept shares too. Here the
skeleton is `R → a | ⟨R⟩`, the loop law puts probability one on `⟨R⟩`, and the charge and the kept
set are arbitrary. -/
theorem affine_keptShares_ne_top (γ : ∀ R, passRule.Production R → ℝ≥0)
    (A : ∀ R, Set (passRule.Production R)) {x : Unit → ℝ≥0∞} (hx : ∀ R, x R ≠ ⊤) (R : Unit) :
    (passRule.chargePerNode γ (passRule.keptShares loopLaw.rows A) +
      passRule.meanMatrix (passRule.keptShares loopLaw.rows A) • x) R ≠ ⊤ := by
  classical
  have hp : ∀ p : Bool, passRule.prodCharge γ x (R := R) p ≠ ⊤ := fun p =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, by
      exact ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)⟩
  have hk : ∀ p : Bool, passRule.keptShares loopLaw.rows A R p ≠ ⊤ := fun p => by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans ?_
      ((loopLaw.productionLaw R).coe_le_one p))
    exact Set.indicator_le_self _ _ _
  rw [chargePerNode_add_meanMatrix_smul_apply]
  change ∑' p : Bool, _ ≠ ⊤
  rw [tsum_bool]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (hk _) (hp _), ENNReal.mul_ne_top (hk _) (hp _)⟩

/-- The iterates from `0` of the affine map of the loop law, at kept shares too, are finite. Here
the skeleton is `R → a | ⟨R⟩`, the loop law puts probability one on `⟨R⟩`, and the charge and the
kept set are arbitrary. -/
theorem iterate_affine_keptShares_ne_top (γ : ∀ R, passRule.Production R → ℝ≥0)
    (A : ∀ R, Set (passRule.Production R)) (n : ℕ) (R : Unit) :
    (NonnegKernel.affineOrderHom (passRule.meanMatrix (passRule.keptShares loopLaw.rows A))
      (passRule.chargePerNode γ (passRule.keptShares loopLaw.rows A)))^[n] 0 R ≠ ⊤ := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', NonnegKernel.affineOrderHom_apply]
    exact affine_keptShares_ne_top γ A ih R

/-- **A constant expected charge `⊤` with no modulus**: on `R → a | ⟨R⟩` at every positive charge,
the law with probability one on the loop has expected charge `⊤` at the rule, one computable value,
while no number of terms brings the partial sums of its series within one of it, and on every
enumerated presentation of the constant family no stage brings the stage approximants within one of
it. So a finite expected charge is needed where a computable expected charge is asked to have a
modulus. -/
theorem expectedCharge_loopLaw_eq_top_and_no_modulus {γ : ∀ R, passRule.Production R → ℝ≥0}
    (hγ : passRule.IsPositiveCharge γ) :
    passRule.expectedCharge γ loopLaw.rows = ⊤ ∧
      (∀ n : ℕ, ¬ passRule.expectedCharge γ loopLaw.rows () ≤
        (∑ j ∈ Finset.range n, passRule.meanMatrix loopLaw.rows ^ j •
          passRule.chargePerNode γ loopLaw.rows) () + 1) ∧
      ∀ {α : Type*} [Primcodable α] (E : EnumeratedPresentation fun _ : α => passRule) (a : α)
        (t : Unit → ℕ → ℕ),
        ¬ E.IsExpectedChargeStageModulus (fun _ => γ) (fun _ => loopLaw.rows) a t := by
  classical
  have htop : passRule.expectedCharge γ loopLaw.rows () = ⊤ := by
    by_contra h
    exact not_hasFiniteExpectedCharge_loopLaw hγ fun R => h
  have hkept : passRule.keptShares loopLaw.rows (fun _ => Set.univ) = loopLaw.rows := by
    funext R p
    exact congrFun (Set.indicator_univ _) p
  refine ⟨funext fun _ => htop, fun n hn => ?_, fun E a t ht => ?_⟩
  · rw [htop, ← NonnegKernel.iterate_affineOrderHom_zero, top_le_iff] at hn
    have h := iterate_affine_keptShares_ne_top γ (fun _ => Set.univ) n ()
    rw [hkept] at h
    exact ENNReal.add_ne_top.mpr ⟨h, ENNReal.one_ne_top⟩ hn
  · have h0 := ht () 0
    have h := congrFun (E.expectedChargeStage_eq_iterate (fun _ => γ) (fun _ => loopLaw.rows) a
      (t () 0)) ()
    rw [htop, h, pow_zero, top_le_iff] at h0
    exact ENNReal.add_ne_top.mpr ⟨iterate_affine_keptShares_ne_top γ _ _ (), ENNReal.one_ne_top⟩ h0

end LoopModulusWitness

/-! ### A share scale above one breaks the split -/

namespace DoubleShareSplitWitness

open ComputablePresentationWitness

/-- **The share `2`** on the one-rule grammar `R → a`. -/
def doubleShare : ∀ R, terminalRule.Production R → ℝ≥0∞ := fun _ _ => 2

/-- **At share scale two on `R → a` the solved charge is less than the output's expected charge.**
On `R → a` at the unit charge (a charge floor) and the unnormalised share `2`, share scale `2`: the
least fixed point is `1/2` and the expected charge of the pricing output `1`, so the least fixed
point is not the expected charge plus any nonnegative remainder. -/
theorem witness_terminalRule_doubleShare_split_fails :
    terminalRule.HasChargeFloor terminalRule.unitCharge ∧
      terminalRule.IsUnnormalizedShares doubleShare ∧ terminalRule.shareScale doubleShare () = 2 ∧
      terminalRule.chargedLfp terminalRule.unitCharge doubleShare () = 2⁻¹ ∧
      terminalRule.expectedCharge terminalRule.unitCharge
        (terminalRule.pricingOutput terminalRule.unitCharge doubleShare
          (terminalRule.chargedLfp terminalRule.unitCharge doubleShare)) () = 1 ∧
      ∀ z : ℝ≥0∞, terminalRule.chargedLfp terminalRule.unitCharge doubleShare () ≠
        terminalRule.expectedCharge terminalRule.unitCharge
          (terminalRule.pricingOutput terminalRule.unitCharge doubleShare
            (terminalRule.chargedLfp terminalRule.unitCharge doubleShare)) () + z := by
  have hpc : ∀ (x : Unit → ℝ≥0∞) (R p : Unit),
      terminalRule.prodCharge terminalRule.unitCharge x (R := R) p = 1 := fun x R p => by
    simp [prodCharge, unitCharge]
  have hx : terminalRule.chargedLfp terminalRule.unitCharge doubleShare () = 2⁻¹ := by
    rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
    change (∑' p : Unit, _)⁻¹ = _
    rw [tsum_fintype, Fintype.sum_unique, hpc, div_one]
    rfl
  have hout : ∀ R p, terminalRule.pricingOutput terminalRule.unitCharge doubleShare
      (terminalRule.chargedLfp terminalRule.unitCharge doubleShare) R p = 1 := fun R p => by
    rw [pricingOutput_apply, hpc, div_one, hx]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hy : terminalRule.expectedCharge terminalRule.unitCharge
        (terminalRule.pricingOutput terminalRule.unitCharge doubleShare
          (terminalRule.chargedLfp terminalRule.unitCharge doubleShare)) () = 1 := by
    rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
    change ∑' p : Unit, _ = _
    rw [tsum_fintype, Fintype.sum_unique, hpc, hout, mul_one]
  refine ⟨⟨1, one_pos, fun _ _ => le_rfl⟩, fun _ _ => ⟨two_pos, ENNReal.ofNat_ne_top⟩,
    ?_, hx, hy, fun z hz => ?_⟩
  · rw [shareScale_apply]
    change ∑' p : Unit, _ = _
    rw [tsum_fintype, Fintype.sum_unique]
    rfl
  · rw [hx, hy] at hz
    have h1 : (1 : ℝ≥0∞) ≤ 2⁻¹ := hz ▸ le_self_add
    exact absurd h1 (not_le.mpr (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two))

end DoubleShareSplitWitness

/-! ### The productive rule truncation off a productive skeleton, without a floor -/

namespace PassOnlyTruncationWitness

open NonProductiveFixedPointWitness

/-- **The kept shares of the productive rule truncation** at level `N` on the pass-only chain. -/
def truncatedShares (N : ℕ) : ∀ n, passOnly.Production n → ℝ≥0∞ :=
  passOnly.keptShares unitShares (passOnly.truncationKept (fun n => n) N)

/-- At every level the productive rule truncation of the pass-only chain, its rules `R_n` indexed by
`n`, keeps no production of `R_0`. -/
theorem notMem_truncationKept (N : ℕ) (p : passOnly.Production 0) :
    p ∉ passOnly.truncationKept (fun n => n) N 0 :=
  passOnly.notMem_truncationKept_of_not_isProductiveWithin (e := fun n => n) (Nat.zero_le N)
    (fun h => not_isProductive 0 h.isProductive) p

/-- The kept shares `truncatedShares N` of the pass-only chain are zero at `R_0`, at every level
`N`. -/
theorem truncatedShares_zero (N : ℕ) (p : passOnly.Production 0) : truncatedShares N 0 p = 0 :=
  Set.indicator_of_notMem (notMem_truncationKept N p) _

/-- At shares that vanish at a rule of the pass-only chain the least fixed point at the charges
`2^{−n}` is `⊤` there. -/
theorem chargedLfp_eq_top_of_forall_eq_zero {m : ∀ n, passOnly.Production n → ℝ≥0∞} {n : ℕ}
    (hm : ∀ p, m n p = 0) : passOnly.chargedLfp halvingCharge m n = ⊤ := by
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  refine ENNReal.inv_eq_top.mpr (ENNReal.tsum_eq_zero.mpr fun p => ?_)
  rw [hm p, ENNReal.zero_div]

/-- **Without a charge floor the productive rule truncation misses a finite solved charge at a rule
that is not productive.** On the pass-only chain `R_n → ⟨R_{n+1}⟩` at the charges `2^{−n}` and share
one — a positive charge with no floor, a share profile, no productive rule — the least fixed point
at `R_0` is `2`, while at every level `N` the least fixed points at the kept shares of the
productive rule truncation, and at those shares divided by their share scale, are `⊤` there. -/
theorem witness_passOnly_truncationKept :
    passOnly.IsPositiveCharge halvingCharge ∧ ¬ passOnly.HasChargeFloor halvingCharge ∧
      passOnly.IsShareProfile unitShares ∧ (∀ n, ¬ passOnly.IsProductive n) ∧
      passOnly.chargedLfp halvingCharge unitShares 0 = 2 ∧
      ∀ N : ℕ, passOnly.chargedLfp halvingCharge (truncatedShares N) 0 = ⊤ ∧
        passOnly.chargedLfp halvingCharge (fun R p =>
          truncatedShares N R p / passOnly.shareScale (truncatedShares N) R) 0 = ⊤ := by
  refine ⟨isPositiveCharge_halvingCharge, not_hasChargeFloor, isShareProfile_unitShares,
    not_isProductive, ?_, fun N => ⟨?_, ?_⟩⟩
  · rw [SolvedChargesNotCompactWitness.chargedLfp_eq, fixedPoint, pow_zero, mul_one, add_zero]
  · exact chargedLfp_eq_top_of_forall_eq_zero (truncatedShares_zero N)
  · refine chargedLfp_eq_top_of_forall_eq_zero fun p => ?_
    rw [truncatedShares_zero, ENNReal.zero_div]

end PassOnlyTruncationWitness

/-! ### The closed simplex at a charge with a zero -/

namespace FreeLoopFaceWitness

open MergeWitness (passRule)

/-- **The charge of the free loop**: `1` on the terminal production, `0` on the reference. -/
def freeLoopCharge : ∀ R, passRule.Production R → ℝ≥0 := fun _ b => if b then 0 else 1

/-- **The shares** `(1 − r, r)`, `r` on the reference; `1 − r` is `0` for `r ≥ 1`. -/
def loopShares (r : ℝ≥0∞) : ∀ R, passRule.Production R → ℝ≥0∞ := fun _ b => if b then r else 1 - r

/-- The charged operator on `R → a | ⟨R⟩` with the loop charged zero and the terminal production
`1`, at the shares `(1 − r, r)`. -/
theorem chargedPhiAtShares_loopShares (r : ℝ≥0∞) (x : Unit → ℝ≥0∞) :
    passRule.chargedPhiAtShares freeLoopCharge (loopShares r) x () = (1 - r + r / x ())⁻¹ := by
  have h1 : passRule.prodCharge freeLoopCharge x (R := ()) true = x () :=
    PopulationLoopWitness.prodCharge_true rfl x
  have h0 : passRule.prodCharge freeLoopCharge x (R := ()) false = 1 := by
    simp [prodCharge, freeLoopCharge]
  rw [chargedPhiAtShares_apply]
  change (∑' b : Bool, _)⁻¹ = _
  rw [tsum_bool, h0, h1, div_one]
  rfl

/-- **At a charge that is zero on a production the least fixed point can jump at a closed
profile.** On one rule `R → a | ⟨R⟩`, the terminal production charged `1` and the loop `0`: at the
shares `(1 − r, r)` with `0 < r < 1`, a share profile, the least fixed point is `0`; at `(1, 0)`, a
closed share profile, it is `1`; and `(1 − r, r)` tends to `(1, 0)` at both productions as
`r → 0`. -/
theorem witness_freeLoop_face :
    (∀ r : ℝ≥0∞, 0 < r → r < 1 → passRule.IsShareProfile (loopShares r) ∧
      passRule.chargedLfp freeLoopCharge (loopShares r) () = 0) ∧
      passRule.IsClosedShareProfile (loopShares 0) ∧
      passRule.chargedLfp freeLoopCharge (loopShares 0) () = 1 ∧
      ∀ R p, Tendsto (fun r => loopShares r R p) (𝓝[>] 0) (𝓝 (loopShares 0 R p)) := by
  refine ⟨fun r h0 h1 => ⟨⟨fun R b => ⟨?_, ?_⟩, fun R => ?_⟩, ?_⟩, fun R => ?_, ?_,
    fun R b => ?_⟩
  · cases b
    · exact tsub_pos_of_lt h1
    · exact h0
  · cases b
    · exact ENNReal.sub_ne_top ENNReal.one_ne_top
    · exact h1.ne_top
  · rw [shareScale_apply]
    change ∑' b : Bool, _ = _
    rw [tsum_bool]
    exact tsub_add_cancel_of_le h1.le
  · refine le_antisymm (chargedLfp_le_of_isSupersolution (y := 0) (fun R => ?_) ()) zero_le
    cases R
    rw [chargedPhiAtShares_loopShares, Pi.zero_apply, ENNReal.div_zero h0.ne', add_top,
      ENNReal.inv_top]
  · rw [shareScale_apply]
    change ∑' b : Bool, _ = _
    rw [tsum_bool]
    simp [loopShares]
  · rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_loopShares, ENNReal.zero_div, tsub_zero,
      add_zero, inv_one]
  · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    cases b
    · exact ENNReal.Tendsto.sub tendsto_const_nhds tendsto_id (Or.inl ENNReal.one_ne_top)
    · exact tendsto_id

end FreeLoopFaceWitness

/-! ### A passing target that is not the least fixed point -/

namespace SolvedChargeContinuumWitness

/-- **Without a charge floor a target that some profile prices need not be the least fixed point of
that profile.** On the pass/stop chain with charges `1` and `c^{−n}`, `c > 2`, at equal shares: a
productive skeleton, a positive charge, a share profile, and a solved charge `T` (finite and
positive at every rule, a fixed point of the charged operator) other than the least fixed point. -/
theorem exists_isSolvedCharge_ne_chargedLfp {c : ℝ≥0} (hc : 2 < c) :
    (passChain 1).Productive ∧ (passChain 1).IsPositiveCharge (passCharge c) ∧
      (passChain 1).IsShareProfile halfShares ∧
      ∃ T, (passChain 1).IsSolvedCharge (passCharge c) halfShares T ∧
        T ≠ (passChain 1).chargedLfp (passCharge c) halfShares := by
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  exact ⟨productive_passChain, fun n b => passCharge_pos hc0 n b, isShareProfile_halfShares, _,
    isSolvedCharge_greatest (bs := 1) hc0, (chargedLfp_ne_gfp (by simpa using hc) one_ne_zero).symm⟩

end SolvedChargeContinuumWitness

/-! ### An exact profile whose priced law does not finish -/

namespace SolvedChargeContinuumWitness

/-- **An exact profile whose least fixed point is not the mean charge of a finished derivation.** On
the pass/stop chain with charges `1` and `c^{−n}`, `c > 2`, at equal shares — a productive skeleton,
a positive charge with no floor, a share profile, the least fixed point a solved charge: the
harmonic part vanishes at every rule, so the profile is exact, while the priced law from `R_0` does
not finish (`extinctionVector_pricingOutput_chargedLfp_lt_one`) and the sum over the finite
derivations of mass times accumulated charge is strictly less than the least fixed point. -/
theorem exact_and_mean_accumulatedCharge_lt {c : ℝ≥0} (hc : 2 < c) :
    (passChain 1).Productive ∧ (passChain 1).IsPositiveCharge (passCharge c) ∧
      (passChain 1).IsShareProfile halfShares ∧
      (passChain 1).IsSolvedCharge (passCharge c) halfShares
        ((passChain 1).chargedLfp (passCharge c) halfShares) ∧
      (passChain 1).IsExactProfile (passCharge c) halfShares ∧
      ∑' τ : (passChain 1).Derivation 0, (passChain 1).derivMass
          ((passChain 1).pricingOutput (passCharge c) halfShares
            ((passChain 1).chargedLfp (passCharge c) halfShares)) τ *
          τ.accumulatedCharge (passCharge c) <
        (passChain 1).chargedLfp (passCharge c) halfShares 0 := by
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  have hc1 : (1 : ℝ) < c := lt_trans (by norm_num) (NNReal.coe_lt_coe.mpr hc)
  have hpos : (passChain 1).IsPositiveCharge (passCharge c) := fun n b => passCharge_pos hc0 n b
  have hx : (passChain 1).IsSolvedCharge (passCharge c) halfShares
      ((passChain 1).chargedLfp (passCharge c) halfShares) :=
    isSolvedCharge_chargedLfp productive_passChain isShareProfile_halfShares.1
      (hasPositiveRuleFloor hc0)
  set x := (passChain 1).chargedLfp (passCharge c) halfShares with hxdef
  have hM : ∀ k n, (((passChain 1).meanMatrix ((passChain 1).pricingOutput (passCharge c)
      halfShares x)) ^ k • x) n ≤ x (n + k) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [pow_succ', mul_smul, meanMatrix_smul_apply]
      have hrow : ∑' p, (passChain 1).pricingOutput (passCharge c) halfShares x n p = 1 := by
        rw [← hx.pricedLaw_rows]
        exact hx.pricedLaw.tsum_rows n
      calc _ ≤ ∑' p, (passChain 1).pricingOutput (passCharge c) halfShares x n p *
            x (n + (k + 1)) := by
            refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
            cases p
            · simp
            · have := ih (n + 1)
              simpa [show n + 1 + k = n + (k + 1) by omega] using this
        _ = x (n + (k + 1)) := by rw [ENNReal.tsum_mul_right, hrow, one_mul]
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * c / (c - 2 * (1 : ℕ)) *
      ((c : ℝ)⁻¹) ^ k)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hc1.le))
      (inv_lt_one_of_one_lt₀ hc1)).const_mul (2 * (c : ℝ) / (c - 2 * (1 : ℕ)))
    rw [mul_zero] at h
    simpa using ENNReal.tendsto_ofReal h
  have hex : (passChain 1).harmonicPart (passCharge c) halfShares x = 0 := by
    funext n
    refine le_antisymm (ge_of_tendsto' ((tendsto_add_atTop_iff_nat n).mpr hlim) fun k => ?_) zero_le
    rw [harmonicPart_apply]
    refine (iInf_le _ k).trans ((hM k n).trans ?_)
    rw [add_comm n k]
    exact chargedLfp_le (bs := 1) (by simpa using hc) (k + n)
  refine ⟨productive_passChain, hpos, isShareProfile_halfShares, hx, hex, ?_⟩
  have h := hx.tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_lt hpos
    isShareProfile_halfShares.isClosedShareProfile (s := (0 : ℕ))
    (extinctionVector_pricingOutput_chargedLfp_lt_one hc)
  rw [hex, Pi.zero_apply, add_zero] at h
  exact h

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars

end

end

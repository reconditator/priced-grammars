/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainCoreRuleSet
public import PricedGrammars.Countable.Chart
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealTail
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Countable.PassStopKeepShares
import PricedGrammars.Countable.SolvedChargeComparison
import PricedGrammars.Countable.StopEscapeSplit
import PricedGrammars.Countable.WidenedChart

/-!
# Chain profiles as pairs (law, harmonic ray), and their row profiles

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` (the choice chain of the one rule `R → t_k`,
`t_k` = `k` passes then `a`), the harmonic functions of a law `Q` whose passes have positive
finite entries form one ray: `h(n) = h(0)/Π_{i<n} Q(pass|R_i)`
(`CountableSkeleton.passStopHarmonicRay`). So at a charge with a floor the share profiles whose
priced law is a given law `Q` of finite expected charge are exactly the members
`Q`'s family at `Γ̄_Q + t·ray`, `t ≥ 0`, one for each `t`: a chain profile is a pair (law, point
of the harmonic ray).

At the unit charge such a profile is read on the rule as its reduced profile `r` at `{R_0}`
(along `CountableSkeleton.passStopBlockEquiv`). Its solved charge at `R_0` is
`x(R_0) = Γ̄_Q(R_0) + t`, the harmonic part there is `t`, the row profile has share scale
`𝔰 = 1 − t/x(R_0) = Γ̄_Q(R_0)/x(R_0) ∈ (0, 1]`, and `x(R_0) = (Σ_k r_k/(k+1))⁻¹`.

## Main definitions

* `CountableSkeleton.passStopHarmonicRay` — the ray `n ↦ (Π_{i<n} Q(pass|R_i))⁻¹`.
* `CountableSkeleton.passStopRayProfile` — the chain profile at a point `t` of the ray: the family
  member of `Q` at `Γ̄_Q + t·ray`.
* `CountableSkeleton.passStopRaySolvedCharge`, `CountableSkeleton.passStopRayRowProfile`,
  `CountableSkeleton.passStopRayShareScale` — at the unit charge, the solved charge of that chain
  profile, its row profile on the blocks `t_k`, and the share scale of the row profile.

## Main results

* `CountableSkeleton.isHarmonic_passStop_iff` — for a row function with positive finite pass
  entries, `h` is harmonic iff `h = h(0)·ray`.
* `CountableSkeleton.passStop_profiles_eq_harmonicRay` — at a charge with a floor and a law of
  finite expected charge: the share profiles priced to `Q` are the family members at
  `Γ̄_Q + t·ray`, `t ∈ [0, ∞)`, and distinct `t` give distinct profiles.
* `CountableSkeleton.chargedLfp_harmonicPart_pricingOutput_passStopRayProfile` — at a charge with a
  floor and a law of finite expected charge: the solved charge, harmonic part and pricing output of
  the chain profile at `t`.
* `CountableSkeleton.reducedProfile_passStopRayProfile`,
  `CountableSkeleton.passStop_rowProfile_harmonicRay` — at the unit charge: the row profile of the
  member at `t` entry by entry; its solved charge, its harmonic part `t` at `R_0`, its share scale
  `1 − t/x(R_0) = Γ̄_Q(R_0)/x(R_0)` in `(0, 1]`, and `x(R_0) = (Σ_k r_k/(k+1))⁻¹`.
* `CountableSkeleton.exists_passStopRayProfile_reducedProfile_eq` — at the unit charge every
  strictly positive vector of total at most one is the row profile of some member.
* `CountableSkeleton.passStopRayProfile_rowProfile_injective` — the row profile determines the law
  and the point of the ray.
* `CountableSkeleton.passStop_chainProfiles_rowProfiles` — the four statements together.
* `CountableSkeleton.isExactProfile_passStopRayProfile_iff` — at a charge with a floor and a law
  of finite expected charge, the chain profile at the point `t` of the ray is exact iff `t = 0`.

## Modeling decisions

* "Chain profiles correspond to pairs (law, harmonic ray)" is stated law by law: for each law `Q`
  of finite expected charge the share profiles whose chart is `Q` are parametrised by the
  harmonic ray of `Q`; the profile is the family member `CountableSkeleton.lawFamily`.
* The row profile is `CountableSkeleton.reducedProfile` at `{R_0}` and its share scale
  `CountableSkeleton.coreShareScale`, as in `PricedGrammars/Countable/PassStopRowProfiles.lean`.
* Nothing is formed from a law by editing it: the chain profile of a pair is the family of a given
  law at a given vector, and the law of the surjection is the chain law whose passes are the tail
  ratios of the priced law at `R`.

## Scope

* The row side (share scale, the formula for `x(R_0)`, the surjection and the injectivity) is
  stated at the unit charge, the charge of the row `γ(t_k) = k + 1`; the ray correspondence holds
  at every charge with a floor.
* The correspondence is stated for share profiles whose priced law (`CountableSkeleton.chart`) is
  a law of finite expected charge; that every share profile of the chain has such a priced law is
  not stated here.

## Tags

countable skeleton, chain grammar, harmonic function, family of a law, reduced profile, share scale
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **The harmonic ray** of a row function `Q` of the pass/stop chain:
`n ↦ (Π_{i<n} Q(pass|R_i))⁻¹`. -/
def passStopHarmonicRay (Q : ∀ n, passStop.Production n → ℝ≥0∞) :
    ℕ → ℝ≥0∞ :=
  fun n => (∏ i ∈ range n, Q i true)⁻¹

theorem passStopHarmonicRay_zero
    (Q : ∀ n, passStop.Production n → ℝ≥0∞) :
    passStopHarmonicRay Q 0 = 1 := by
  simp [passStopHarmonicRay]

/-- One step of the ray: `ray(n) = Q(pass|R_n)·ray(n + 1)`, for positive finite pass entries. -/
theorem passStopHarmonicRay_succ
    {Q : ∀ n, passStop.Production n → ℝ≥0∞}
    (h0 : ∀ n, Q n true ≠ 0) (htop : ∀ n, Q n true ≠ ⊤) (n : ℕ) :
    passStopHarmonicRay Q n = Q n true * passStopHarmonicRay Q (n + 1) := by
  have hP0 : ∏ i ∈ range n, Q i true ≠ 0 := prod_ne_zero_iff.2 fun i _ => h0 i
  have hPt : ∏ i ∈ range n, Q i true ≠ ⊤ := ENNReal.prod_ne_top fun i _ => htop i
  simp only [passStopHarmonicRay, prod_range_succ]
  rw [ENNReal.mul_inv (Or.inl hP0) (Or.inl hPt), ← mul_assoc, mul_comm (Q n true),
    mul_assoc, ENNReal.mul_inv_cancel (h0 n) (htop n), mul_one]

/-- **The harmonic functions of the pass/stop chain form one ray**: for a row function with
positive finite pass entries, `h` is harmonic iff `h = h(0)·ray`. -/
theorem isHarmonic_passStop_iff
    {Q : ∀ n, passStop.Production n → ℝ≥0∞}
    (h0 : ∀ n, Q n true ≠ 0) (htop : ∀ n, Q n true ≠ ⊤) {h : ℕ → ℝ≥0∞} :
    (passStop.meanMatrix Q).IsHarmonic h ↔
      h = h 0 • passStopHarmonicRay Q := by
  constructor
  · intro hh
    funext n
    induction n with
    | zero => simp [passStopHarmonicRay_zero]
    | succ n ih =>
      have hn := congrFun hh n
      rw [chain_meanMatrix_smul_apply, chainMean_passStop] at hn
      have hn' : Q n true * h (n + 1) = Q n true * (h 0 * passStopHarmonicRay Q (n + 1)) := by
        rw [hn, ih, Pi.smul_apply, smul_eq_mul, passStopHarmonicRay_succ h0 htop n,
          mul_left_comm]
      rw [Pi.smul_apply, smul_eq_mul]
      exact (ENNReal.mul_right_inj (h0 n) (htop n)).1 hn'
  · intro hh
    rw [hh]
    unfold NonnegKernel.IsHarmonic
    funext n
    rw [chain_meanMatrix_smul_apply, chainMean_passStop, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, passStopHarmonicRay_succ h0 htop n, mul_left_comm]

/-- The pass/stop chain is productive: every rule has the terminal production `a`. -/
theorem passStop_productive : passStop.Productive :=
  fun n => (chain_isProductive_iff (P := fun _ => Bool) fun _ b => b.toNat).mpr
    ⟨n, le_rfl, false, rfl⟩

/-- **Chain profiles are pairs (law, point of the harmonic ray).** At a charge with a floor and a
law `Q` of finite expected charge on the pass/stop chain, the share profiles whose priced law is
`Q` are exactly the family members `lawFamily γ Q (Γ̄_Q + t·ray)`, `t ∈ [0, ∞)`, and distinct `t`
give distinct profiles. -/
theorem passStop_profiles_eq_harmonicRay
    {γ : ∀ n, passStop.Production n → ℝ≥0}
    (hγ : passStop.HasChargeFloor γ) {Q : passStop.ProperLaw}
    (hQ : Q ∈ passStop.lawsOfFiniteExpectedCharge γ) :
    {m | passStop.IsShareProfile m ∧ passStop.chart γ m = Q.rows} =
      Set.range (fun t : ℝ≥0 => passStop.lawFamily γ Q (passStop.expectedCharge γ Q.rows +
          (t : ℝ≥0∞) • passStopHarmonicRay Q.rows)) ∧
    Function.Injective (fun t : ℝ≥0 => passStop.lawFamily γ Q (passStop.expectedCharge γ Q.rows +
          (t : ℝ≥0∞) • passStopHarmonicRay Q.rows)) := by
  have hγpos : passStop.IsPositiveCharge γ := by
    obtain ⟨c, hc, hle⟩ := hγ
    exact fun R p => lt_of_lt_of_le hc (hle R p)
  have hp0 := fun n => (passStop_rows_true_pos hQ.1 n).1
  have hpt := fun n => (passStop_rows_true_pos hQ.1 n).2
  have hray : (passStop.meanMatrix Q.rows).IsHarmonic (passStopHarmonicRay Q.rows) := by
    rw [isHarmonic_passStop_iff hp0 hpt, passStopHarmonicRay_zero, one_smul]
  have hrayt : ∀ n, passStopHarmonicRay Q.rows n ≠ ⊤ := fun n =>
    ENNReal.inv_ne_top.2 (prod_ne_zero_iff.2 fun i _ => hp0 i)
  have hsm : ∀ t : ℝ≥0, (passStop.meanMatrix Q.rows).IsHarmonic
      ((t : ℝ≥0∞) • passStopHarmonicRay Q.rows) ∧
      ∀ n, ((t : ℝ≥0∞) • passStopHarmonicRay Q.rows) n ≠ ⊤ := fun t => by
    refine ⟨?_, fun n => ?_⟩
    · rw [isHarmonic_passStop_iff hp0 hpt]
      simp [passStopHarmonicRay_zero]
    · simpa using ENNReal.mul_ne_top ENNReal.coe_ne_top (hrayt n)
  refine ⟨Set.ext fun m => ⟨fun ⟨hm, hc⟩ => ?_, ?_⟩, fun t t' htt => ?_⟩
  · have hmem : passStop.harmonicPart γ m (passStop.chargedLfp γ m) ∈
        {h | (passStop.meanMatrix Q.rows).IsHarmonic h ∧
          ∀ R, h R ≠ ⊤} := by
      rw [← harmonicPart_fibre_eq passStop_productive hγ hQ]
      exact ⟨m, hm, hc, rfl⟩
    obtain ⟨hh, hfin⟩ := hmem
    refine ⟨((passStop.harmonicPart γ m (passStop.chargedLfp γ m)) 0).toNNReal, ?_⟩
    simp only
    rw [ENNReal.coe_toNNReal (hfin 0), ← (isHarmonic_passStop_iff hp0 hpt).1 hh]
    exact (eq_lawFamily_add_harmonicPart passStop_productive hγ hm hc).symm
  · rintro ⟨t, rfl⟩
    exact ⟨isShareProfile_lawFamily_expectedCharge_add hγpos hQ (hsm t).1 (hsm t).2,
      chart_lawFamily_add hγ hQ.2 (hsm t).1 (hsm t).2⟩
  · have h := lawFamily_expectedCharge_add_injOn hγ hQ.2 (hsm t) (hsm t') htt
    have h0 := congrFun h 0
    simpa [passStopHarmonicRay_zero] using h0

/-! ### The row side -/

/-- **The chain profile at a point of the harmonic ray**: the family member of `Q` at
`Γ̄_Q + t·ray`. -/
def passStopRayProfile (γ : ∀ n, passStop.Production n → ℝ≥0)
    (Q : passStop.ProperLaw) (t : ℝ≥0) :
    ∀ n, passStop.Production n → ℝ≥0∞ :=
  passStop.lawFamily γ Q (passStop.expectedCharge γ Q.rows +
      (t : ℝ≥0∞) • passStopHarmonicRay Q.rows)

/-- **The member at a point of the harmonic ray, solved.** At a charge `γ` with a floor and a law
`Q` of finite expected charge on the pass/stop chain, the chain profile at `t` has solved charge
`Γ̄_Q + t·ray`, harmonic part `t·ray` and pricing output `Q`; its solved charge at `R_0` is
`Γ̄_Q(R_0) + t`. -/
theorem chargedLfp_harmonicPart_pricingOutput_passStopRayProfile
    {γ : ∀ n, passStop.Production n → ℝ≥0} (hfloor : passStop.HasChargeFloor γ)
    {Q : passStop.ProperLaw} (hQ : Q ∈ passStop.lawsOfFiniteExpectedCharge γ) (t : ℝ≥0) :
    passStop.chargedLfp γ (passStopRayProfile γ Q t) =
        passStop.expectedCharge γ Q.rows + (t : ℝ≥0∞) • passStopHarmonicRay Q.rows ∧
      passStop.harmonicPart γ (passStopRayProfile γ Q t)
          (passStop.chargedLfp γ (passStopRayProfile γ Q t)) =
        (t : ℝ≥0∞) • passStopHarmonicRay Q.rows ∧
      passStop.pricingOutput γ (passStopRayProfile γ Q t)
          (passStop.chargedLfp γ (passStopRayProfile γ Q t)) = Q.rows ∧
      passStop.chargedLfp γ (passStopRayProfile γ Q t) 0 =
        passStop.expectedCharge γ Q.rows 0 + t := by
  have hγpos : passStop.IsPositiveCharge γ := by
    obtain ⟨c, hc, hle⟩ := hfloor
    exact fun R p => lt_of_lt_of_le hc (hle R p)
  have hp0 := fun n => (passStop_rows_true_pos hQ.1 n).1
  have hpt := fun n => (passStop_rows_true_pos hQ.1 n).2
  have hray : (passStop.meanMatrix Q.rows).IsHarmonic (passStopHarmonicRay Q.rows) := by
    rw [isHarmonic_passStop_iff hp0 hpt, passStopHarmonicRay_zero, one_smul]
  have hrayt : ∀ n, passStopHarmonicRay Q.rows n ≠ ⊤ := fun n =>
    ENNReal.inv_ne_top.2 (prod_ne_zero_iff.2 fun i _ => hp0 i)
  have hh : (passStop.meanMatrix Q.rows).IsHarmonic ((t : ℝ≥0∞) • passStopHarmonicRay Q.rows) := by
    rw [isHarmonic_passStop_iff hp0 hpt]
    simp [passStopHarmonicRay_zero]
  have hht : ∀ n, ((t : ℝ≥0∞) • passStopHarmonicRay Q.rows) n ≠ ⊤ := fun n => by
    simpa using ENNReal.mul_ne_top ENNReal.coe_ne_top (hrayt n)
  have hsolve := chargedLfp_lawFamily_expectedCharge_add hfloor hQ.2 hh hht
  have hharm := harmonicPart_lawFamily_add hfloor hQ.2 hh hht
  have hpo := pricingOutput_lawFamily_expectedCharge_add_smul hγpos hQ.2 hray hrayt t
  change passStop.chargedLfp γ (passStopRayProfile γ Q t) = _ at hsolve
  change passStop.harmonicPart γ (passStopRayProfile γ Q t)
    (passStop.chargedLfp γ (passStopRayProfile γ Q t)) = _ at hharm
  change passStop.pricingOutput γ (passStopRayProfile γ Q t)
    (passStop.expectedCharge γ Q.rows + (t : ℝ≥0∞) • passStopHarmonicRay Q.rows) = Q.rows at hpo
  rw [← hsolve] at hpo
  refine ⟨hsolve, hharm, hpo, ?_⟩
  rw [hsolve, Pi.add_apply, Pi.smul_apply, passStopHarmonicRay_zero, smul_eq_mul, mul_one]

/-- **The solved charge of the chain profile at the point `t` of the ray**, at the unit charge: the
from-zero solve of the pass/stop chain at `passStopRayProfile passStop.unitCharge Q t`. For a law
`Q` of finite expected charge it is `Γ̄_Q + t·ray`
(`CountableSkeleton.chargedLfp_harmonicPart_pricingOutput_passStopRayProfile`); at any other law
nothing is claimed of it. -/
def passStopRaySolvedCharge (Q : passStop.ProperLaw) (t : ℝ≥0) : ℕ → ℝ≥0∞ :=
  passStop.chargedLfp passStop.unitCharge (passStopRayProfile passStop.unitCharge Q t)

/-- **The row profile of the chain profile at the point `t` of the ray**, at the unit charge: its
reduced profile at `{R_0}`, read at its solved charge, on the block `t_k` (`k` passes, then `a`). -/
def passStopRayRowProfile (Q : passStop.ProperLaw) (t : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  passStop.reducedProfile passStop.unitCharge (passStopRayProfile passStop.unitCharge Q t)
    (passStopRaySolvedCharge Q t) {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 k)

/-- **The share scale of the row profile at the point `t` of the ray**, at the unit charge: the
total of the reduced profile at `{R_0}` over its blocks, read at its solved charge. -/
def passStopRayShareScale (Q : passStop.ProperLaw) (t : ℝ≥0) : ℝ≥0∞ :=
  passStop.coreShareScale passStop.unitCharge (passStopRayProfile passStop.unitCharge Q t)
    (passStopRaySolvedCharge Q t) {0} ⟨0, Set.mem_singleton 0⟩

/-- **The row profile of the member at `t`**, entry by entry: at the unit charge, for a law `Q` of
finite expected charge on the pass/stop chain, the reduced profile at `{R_0}` of the block `t_k` is
`Π_{i<k} Q(pass|R_i)·Q(stop|R_k)·(k + 1)/(Γ̄_Q(R_0) + t)`. -/
theorem reducedProfile_passStopRayProfile
    {Q : passStop.ProperLaw} (hQ : Q ∈ passStop.lawsOfFiniteExpectedCharge
      passStop.unitCharge) (t : ℝ≥0) (k : ℕ) :
    passStop.reducedProfile passStop.unitCharge (passStopRayProfile passStop.unitCharge Q t)
        (passStop.chargedLfp passStop.unitCharge (passStopRayProfile passStop.unitCharge Q t))
        {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 k) =
      (∏ i ∈ range k, Q.rows i true) * Q.rows k false * ((k : ℝ≥0∞) + 1) /
        (passStop.expectedCharge passStop.unitCharge Q.rows 0 + t) := by
  obtain ⟨-, -, hpo, hx0⟩ := chargedLfp_harmonicPart_pricingOutput_passStopRayProfile
    (γ := passStop.unitCharge) ⟨1, one_pos, fun _ _ => le_rfl⟩ hQ t
  rw [reducedProfile_passStopBlockEquiv, hpo, hx0]
  simp [unitCharge]

/-- **The row profile of a chain profile on the harmonic ray.** At the unit charge, for a law `Q`
of finite expected charge on the pass/stop chain and `t ≥ 0`, the member at `Γ̄_Q + t·ray` has
solved charge `x = Γ̄_Q + t·ray` and harmonic part `t` at `R_0`; its row profile `r` (the reduced
profile at `{R_0}`) has share scale `𝔰 = 1 − t/x(R_0) = Γ̄_Q(R_0)/x(R_0)`, with `0 < 𝔰 ≤ 1`, and
`x(R_0) = (Σ_k r_k/(k+1))⁻¹`. -/
theorem passStop_rowProfile_harmonicRay
    {Q : passStop.ProperLaw}
    (hQ : Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge) (t : ℝ≥0) :
    -- the solved charge
    passStopRaySolvedCharge Q t =
      passStop.expectedCharge passStop.unitCharge Q.rows +
        (t : ℝ≥0∞) • passStopHarmonicRay Q.rows ∧
    -- the harmonic part at `R_0`
    passStop.harmonicPart passStop.unitCharge (passStopRayProfile passStop.unitCharge Q t)
        (passStopRaySolvedCharge Q t) 0 = t ∧
    -- the share scale, by its deficit and as a ratio
    passStopRayShareScale Q t =
      1 - t / (passStop.expectedCharge passStop.unitCharge Q.rows 0 + t) ∧
    passStopRayShareScale Q t =
      passStop.expectedCharge passStop.unitCharge Q.rows 0 /
        (passStop.expectedCharge passStop.unitCharge Q.rows 0 + t) ∧
    -- the share scale lies in `(0, 1]`
    0 < passStopRayShareScale Q t ∧
    passStopRayShareScale Q t ≤ 1 ∧
    -- the solved charge at `R_0`, from the row profile
    passStopRaySolvedCharge Q t 0 =
      (∑' k : ℕ, passStopRayRowProfile Q t k / ((k : ℝ≥0∞) + 1))⁻¹ := by
  obtain ⟨hsolve, hharm, -, hx0⟩ := chargedLfp_harmonicPart_pricingOutput_passStopRayProfile
    (γ := passStop.unitCharge) ⟨1, one_pos, fun _ _ => le_rfl⟩ hQ t
  have hr := reducedProfile_passStopRayProfile hQ t
  -- the expected charge at `R_0` and the solved charge there
  set G0 := passStop.expectedCharge passStop.unitCharge Q.rows 0 with hG0
  have hG0eq : G0 = ∑' j, ∏ i ∈ range j, Q.rows i true := by
    rw [hG0, expectedCharge_unitCharge, chain_expectedSize_apply]
    exact tsum_congr fun j => prod_congr rfl fun i _ => by rw [chainMean_passStop, zero_add]
  have hG0t : G0 ≠ ⊤ := hQ.2 0
  have hTsum : ∑' j, ∏ i ∈ range j, Q.rows i true ≠ ⊤ := hG0eq ▸ hG0t
  have hG0pos : 0 < G0 := by
    rw [hG0eq]
    exact lt_of_lt_of_le (by simp) (ENNReal.le_tsum 0)
  have hxt : G0 + t ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hG0t, ENNReal.coe_ne_top⟩
  have hx0' : G0 + t ≠ 0 := (lt_of_lt_of_le hG0pos le_self_add).ne'
  have hB := tsum_prod_passStop_mul_stop Q hTsum
  have hB0 : ∑' k, (∏ i ∈ range k, Q.rows i true) * Q.rows k false = 1 := by
    refine (tsum_congr fun k => ?_).trans ((hB 0).trans (by simp))
    rw [Nat.zero_add]
  have hmom : ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * ((∏ i ∈ range k, Q.rows i true) * Q.rows k false) =
      G0 := by
    rw [← ENNReal.tsum_tsum_add, hG0eq]
    exact tsum_congr fun j => hB j
  have hscale : passStopRayShareScale Q t = G0 / (G0 + t) := by
    rw [passStopRayShareScale, passStopRaySolvedCharge, coreShareScale_eq_tsum_passStopBlockEquiv]
    simp_rw [hr, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← hmom]
    congr 1
    exact tsum_congr fun k => by ring
  have hsub : G0 / (G0 + t) = 1 - t / (G0 + t) := by
    refine ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top ENNReal.coe_ne_top hx0') ?_
    rw [ENNReal.div_add_div_same, ENNReal.div_self hx0' hxt]
  refine ⟨hsolve, ?_, hscale.trans hsub, hscale, ?_, ?_, ?_⟩
  · refine (congrFun hharm 0).trans ?_
    rw [Pi.smul_apply, passStopHarmonicRay_zero, smul_eq_mul, mul_one]
  · rw [hscale]
    exact ENNReal.div_pos hG0pos.ne' hxt
  · rw [hscale]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  · refine hx0.trans ?_
    have : ∑' k : ℕ, passStopRayRowProfile Q t k / ((k : ℝ≥0∞) + 1) =
        (G0 + t)⁻¹ := by
      simp_rw [passStopRayRowProfile, passStopRaySolvedCharge, hr]
      have hk : ∀ k : ℕ, ((k : ℝ≥0∞) + 1) ≠ 0 ∧ ((k : ℝ≥0∞) + 1) ≠ ⊤ := fun k =>
        ⟨by positivity, by simp⟩
      calc ∑' k : ℕ, (∏ i ∈ range k, Q.rows i true) * Q.rows k false * ((k : ℝ≥0∞) + 1) /
            (G0 + t) / ((k : ℝ≥0∞) + 1)
          = ∑' k : ℕ, (∏ i ∈ range k, Q.rows i true) * Q.rows k false * (G0 + t)⁻¹ :=
            tsum_congr fun k => by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ ((k : ℝ≥0∞) + 1),
                mul_assoc _ ((k : ℝ≥0∞) + 1), ENNReal.mul_inv_cancel (hk k).1 (hk k).2, mul_one]
        _ = (G0 + t)⁻¹ := by rw [ENNReal.tsum_mul_right, hB0, one_mul]
    rw [this, inv_inv]

open ENNReal (tsum_nat_add_ne_zero_of_pos tsum_nat_add_ne_top) in
/-- **Every row profile of share scale at most one is the row profile of a chain profile on a
harmonic ray.** At the unit charge, for every strictly positive vector `r` on `ℕ` of total at most
one there are a law `Q` of finite expected charge on the pass/stop chain and `t ≥ 0` such that the
row profile of the member at `Γ̄_Q + t·ray` is `r` on the blocks `t_k`. -/
theorem exists_passStopRayProfile_reducedProfile_eq (r : ℕ → ℝ≥0∞) (hr : ∀ k, 0 < r k)
    (hsum : ∑' k, r k ≤ 1) :
    ∃ Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge, ∃ t : ℝ≥0, ∀ k,
      passStopRayRowProfile Q t k = r k := by
  classical
  set S := ∑' k, r k with hS
  have hStop : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hsum
  set s := ∑' k : ℕ, r k / (k + 1) with hs_def
  have hk0 : ∀ k : ℕ, (k + 1 : ℝ≥0∞) ≠ 0 := fun k => by positivity
  have hktop : ∀ k : ℕ, (k + 1 : ℝ≥0∞) ≠ ⊤ := fun k => by simp
  have hs0 : s ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.div_pos (hr 0).ne' (hktop 0)) (ENNReal.le_tsum 0)).ne'
  have hs1 : s ≤ 1 := le_trans (ENNReal.tsum_le_tsum fun k =>
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by simp))) hsum
  have hstop : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs1
  set X := s⁻¹ with hX
  have hX0 : X ≠ 0 := ENNReal.inv_ne_zero.mpr hstop
  have hXtop : X ≠ ⊤ := ENNReal.inv_ne_top.mpr hs0
  set q : ℕ → ℝ≥0∞ := fun k => r k * X / (k + 1) with hq_def
  have hq : ∀ k, 0 < q k := fun k => ENNReal.div_pos (mul_ne_zero (hr k).ne' hX0) (hktop k)
  have hqsum : ∑' k, q k = 1 := by
    have : ∀ k : ℕ, q k = X * (r k / (k + 1)) := fun k => by
      simp only [hq_def]
      rw [mul_comm, mul_div_assoc]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, ← hs_def, hX, ENNReal.inv_mul_cancel hs0 hstop]
  have hqtop : ∑' k, q k ≠ ⊤ := by rw [hqsum]; exact ENNReal.one_ne_top
  have hmom : ∑' k : ℕ, (k + 1 : ℝ≥0∞) * q k = X * S := by
    have : ∀ k : ℕ, (k + 1 : ℝ≥0∞) * q k = r k * X := fun k =>
      ENNReal.mul_div_cancel (hk0 k) (hktop k)
    simp_rw [this]
    rw [ENNReal.tsum_mul_right, mul_comm]
  have hsp := isShareProfile_keepChainShares hq hqtop
  let Q : passStop.ProperLaw := ⟨hsp.isClosedShareProfile.toPMF⟩
  have hQ : Q.rows = keepChainShares q := rfl
  have hpos : IsPositiveLaw Q := fun n b => (hsp.1 n b).1
  have hmean : ∀ n, chainMean (fun _ b => b.toNat) Q.rows n = keepChainShares q n true :=
    fun n => chainMean_passStop Q.rows n
  have hdoor0 : passStop.expectedCharge passStop.unitCharge Q.rows 0 = X * S := by
    rw [expectedCharge_unitCharge, chain_expectedSize_apply]
    simp only [zero_add]
    refine (tsum_congr fun j => prod_congr rfl fun i _ => hmean i).trans ?_
    simp only [prod_keepChainShares_true hq hqtop, hqsum, div_one]
    rw [ENNReal.tsum_tsum_add, hmom]
  have hfin : passStop.HasFiniteExpectedCharge passStop.unitCharge Q.rows := by
    intro n
    induction n with
    | zero => rw [hdoor0]; exact ENNReal.mul_ne_top hXtop hStop
    | succ n ih =>
      intro h
      apply ih
      rw [chain_expectedCharge_eq, h, hmean, ENNReal.mul_top (hsp.1 n true).1.ne']
      exact add_top _
  have hQmem : Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge := ⟨hpos, hfin⟩
  have hsub : 1 - S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  refine ⟨Q, hQmem, (X * (1 - S)).toNNReal, fun k => ?_⟩
  refine (reducedProfile_passStopRayProfile hQmem _ k).trans ?_
  rw [hdoor0,
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top hXtop hsub), ← mul_add,
    add_tsub_cancel_of_le hsum, mul_one, hQ, prod_keepChainShares_true hq hqtop, hqsum, div_one]
  have hT0 := tsum_nat_add_ne_zero_of_pos hq k
  have hTtop := tsum_nat_add_ne_top hqtop k
  simp only [keepChainShares, cond_false]
  rw [ENNReal.mul_div_cancel hT0 hTtop, mul_comm (q k), ENNReal.mul_div_cancel (hk0 k) (hktop k),
    ENNReal.mul_div_cancel_right hX0 hXtop]

/-- The expected charge at `R_0` of a law of the pass/stop chain at the unit charge is the sum of
its pass products. -/
theorem expectedCharge_unitCharge_passStop_zero (Q : passStop.ProperLaw) :
    passStop.expectedCharge passStop.unitCharge Q.rows 0 =
      ∑' j, ∏ i ∈ range j, Q.rows i true := by
  rw [expectedCharge_unitCharge, chain_expectedSize_apply]
  exact tsum_congr fun j => prod_congr rfl fun i _ => by rw [chainMean_passStop, zero_add]

/-- **The row profile determines the pair (law, point of the harmonic ray).** At the unit charge,
two members `(Q, t)`, `(Q', t')` on the pass/stop chain (laws of finite expected charge,
`t, t' ≥ 0`) with the same row profile on every block `t_k` have `Q = Q'` and `t = t'`. -/
theorem passStopRayProfile_rowProfile_injective
    {Q Q' : passStop.ProperLaw} (hQ : Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge)
    (hQ' : Q' ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge) {t t' : ℝ≥0}
    (h : ∀ k, passStopRayRowProfile Q t k = passStopRayRowProfile Q' t' k) :
    Q = Q' ∧ t = t' := by
  obtain ⟨h1, -, -, -, -, -, h7⟩ := passStop_rowProfile_harmonicRay hQ t
  obtain ⟨h1', -, -, -, -, -, h7'⟩ := passStop_rowProfile_harmonicRay hQ' t'
  have hx : ∀ {P : passStop.ProperLaw} {u : ℝ≥0},
      P ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge →
      passStopRaySolvedCharge P u 0 =
        passStop.expectedCharge passStop.unitCharge P.rows 0 + u := fun hP => by
    rw [(passStop_rowProfile_harmonicRay hP _).1, Pi.add_apply, Pi.smul_apply,
      passStopHarmonicRay_zero, smul_eq_mul, mul_one]
  -- the solved charges at `R_0` agree
  have hxx : passStop.expectedCharge passStop.unitCharge Q.rows 0 + t =
      passStop.expectedCharge passStop.unitCharge Q'.rows 0 + t' := by
    rw [← hx hQ, ← hx hQ', h7, h7']
    simp_rw [h]
  set x := passStop.expectedCharge passStop.unitCharge Q.rows 0 + t with hxdef
  have hG0pos : 0 < passStop.expectedCharge passStop.unitCharge Q.rows 0 := by
    rw [expectedCharge_unitCharge_passStop_zero]
    exact lt_of_lt_of_le (by simp) (ENNReal.le_tsum 0)
  have hx0 : x ≠ 0 := (lt_of_lt_of_le hG0pos le_self_add).ne'
  have hxt : x ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hQ.2 0, ENNReal.coe_ne_top⟩
  -- the stopping masses agree
  have hB : ∀ k, (∏ i ∈ range k, Q.rows i true) * Q.rows k false =
      (∏ i ∈ range k, Q'.rows i true) * Q'.rows k false := by
    intro k
    have hk := (reducedProfile_passStopRayProfile hQ t k).symm.trans
      ((h k).trans (reducedProfile_passStopRayProfile hQ' t' k))
    rw [← hxdef, ← hxx] at hk
    have hk0 : ((k : ℝ≥0∞) + 1) ≠ 0 := by positivity
    have hkt : ((k : ℝ≥0∞) + 1) ≠ ⊤ := by simp
    have := congrArg (fun y => y * x / ((k : ℝ≥0∞) + 1)) hk
    rwa [ENNReal.div_mul_cancel hx0 hxt, ENNReal.div_mul_cancel hx0 hxt,
      ENNReal.mul_div_cancel_right hk0 hkt, ENNReal.mul_div_cancel_right hk0 hkt] at this
  -- the pass products agree
  have hTsum : ∀ {P : passStop.ProperLaw},
      P ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge →
      ∑' j, ∏ i ∈ range j, P.rows i true ≠ ⊤ := fun hP => by
    rw [← expectedCharge_unitCharge_passStop_zero]
    exact hP.2 0
  have hT : ∀ j, ∏ i ∈ range j, Q.rows i true = ∏ i ∈ range j, Q'.rows i true := fun j => by
    rw [← tsum_prod_passStop_mul_stop Q (hTsum hQ) j,
      ← tsum_prod_passStop_mul_stop Q' (hTsum hQ') j]
    exact tsum_congr fun i => hB (j + i)
  -- the pass entries agree, hence the laws
  have hpass : ∀ n, Q.rows n true = Q'.rows n true := by
    intro n
    have hn := hT (n + 1)
    rw [prod_range_succ, prod_range_succ, hT n] at hn
    have h0 : ∏ i ∈ range n, Q'.rows i true ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => (passStop_rows_true_pos hQ'.1 i).1
    have ht : ∏ i ∈ range n, Q'.rows i true ≠ ⊤ :=
      ENNReal.prod_ne_top fun i _ => (passStop_rows_true_pos hQ'.1 i).2
    exact (ENNReal.mul_right_inj h0 ht).1 hn
  have hrow : ∀ (P : passStop.ProperLaw) n, P.rows n false = 1 - P.rows n true
      := fun P n => by
    refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (P.tsum_rows n ▸ ENNReal.le_tsum true)) ?_
    rw [← P.tsum_rows n, tsum_bool]
  have hQQ : Q = Q' := by
    refine ProperLaw.rows_injective (funext fun n => funext fun b => ?_)
    cases b
    · rw [hrow Q, hrow Q', hpass]
    · exact hpass n
  subst hQQ
  refine ⟨rfl, ?_⟩
  exact_mod_cast (ENNReal.add_right_inj (hQ.2 0)).1 hxx

/-- **Chain profiles, pairs (law, harmonic ray) and row profiles.** On the pass/stop chain at the
unit charge: (1) for every law `Q` of finite expected charge the share profiles priced to `Q` are
the members at `Γ̄_Q + t·ray`, `t ≥ 0`, one for each `t`; (2) the member at `t` has a row profile
of share scale `𝔰 = 1 − 𝔥(R_0)/x(R_0)` in `(0, 1]` (`𝔥` its harmonic part, `x` its solved
charge), and `x(R_0) = (Σ_k r_k/(k+1))⁻¹`; (3) every strictly positive row profile of total at
most one arises; (4) the row profile determines the pair. -/
theorem passStop_chainProfiles_rowProfiles :
    -- the profiles pricing a law are the points of its ray, each once
    (∀ {Q : passStop.ProperLaw}, Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge →
      {m | passStop.IsShareProfile m ∧ passStop.chart passStop.unitCharge m = Q.rows} =
        Set.range (passStopRayProfile passStop.unitCharge Q) ∧
      Function.Injective (passStopRayProfile passStop.unitCharge Q)) ∧
    -- the share scale of a row profile, and the solved charge at `R_0`
    (∀ {Q : passStop.ProperLaw}, Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge →
      ∀ t : ℝ≥0,
      passStopRayShareScale Q t =
        1 - passStop.harmonicPart passStop.unitCharge
            (passStopRayProfile passStop.unitCharge Q t) (passStopRaySolvedCharge Q t) 0 /
          passStopRaySolvedCharge Q t 0 ∧
      0 < passStopRayShareScale Q t ∧
      passStopRayShareScale Q t ≤ 1 ∧
      passStopRaySolvedCharge Q t 0 =
        (∑' k : ℕ, passStopRayRowProfile Q t k / ((k : ℝ≥0∞) + 1))⁻¹) ∧
    -- every strictly positive vector of total at most one is a row profile
    (∀ r : ℕ → ℝ≥0∞, (∀ k, 0 < r k) → ∑' k, r k ≤ 1 →
      ∃ Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge, ∃ t : ℝ≥0, ∀ k,
        passStopRayRowProfile Q t k = r k) ∧
    -- the row profile determines the law and the point
    (∀ {Q Q' : passStop.ProperLaw}, Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge →
      Q' ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge → ∀ {t t' : ℝ≥0},
      (∀ k, passStopRayRowProfile Q t k = passStopRayRowProfile Q' t' k) → Q = Q' ∧ t = t') := by
  refine ⟨fun hQ => passStop_profiles_eq_harmonicRay ⟨1, one_pos, fun _ _ => le_rfl⟩ hQ,
    fun hQ t => ?_, exists_passStopRayProfile_reducedProfile_eq,
    fun hQ hQ' _ _ h => passStopRayProfile_rowProfile_injective hQ hQ' h⟩
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := passStop_rowProfile_harmonicRay hQ t
  refine ⟨?_, h5, h6, h7⟩
  rw [h3, h2, h1, Pi.add_apply, Pi.smul_apply, passStopHarmonicRay_zero, smul_eq_mul, mul_one]

/-- **The chain profile at a point of the harmonic ray is exact iff the point is the origin.** At
a charge with a floor and a law `Q` of finite expected charge on the pass/stop chain, the family
member of `Q` at `Γ̄_Q + t·ray` is an exact profile iff `t = 0`. -/
theorem isExactProfile_passStopRayProfile_iff
    {γ : ∀ n, passStop.Production n → ℝ≥0}
    (hγ : passStop.HasChargeFloor γ) {Q : passStop.ProperLaw}
    (hQ : Q ∈ passStop.lawsOfFiniteExpectedCharge γ)
    (t : ℝ≥0) :
    passStop.IsExactProfile γ (passStopRayProfile γ Q t) ↔
      t = 0 := by
  have hp0 := fun n => (passStop_rows_true_pos hQ.1 n).1
  have hpt := fun n => (passStop_rows_true_pos hQ.1 n).2
  have hh : (passStop.meanMatrix Q.rows).IsHarmonic ((t : ℝ≥0∞) • passStopHarmonicRay Q.rows) := by
    rw [isHarmonic_passStop_iff hp0 hpt]
    simp [passStopHarmonicRay_zero]
  have hfin : ∀ n, ((t : ℝ≥0∞) • passStopHarmonicRay Q.rows) n ≠ ⊤ := fun n => by
    simp only [Pi.smul_apply, smul_eq_mul, passStopHarmonicRay]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.2 (Finset.prod_ne_zero_iff.2 fun i _ => hp0 i))
  have hpart := harmonicPart_lawFamily_add hγ hQ.2 hh hfin
  change passStop.harmonicPart γ (passStopRayProfile γ Q t)
    (passStop.chargedLfp γ (passStopRayProfile γ Q t)) = 0 ↔ t = 0
  rw [passStopRayProfile, hpart]
  constructor
  · intro h
    have h0 := congrFun h 0
    simpa [passStopHarmonicRay_zero] using h0
  · rintro rfl
    simp

end CountableSkeleton

end PricedGrammars

end

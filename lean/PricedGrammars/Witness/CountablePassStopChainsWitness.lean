/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.EscapeEquation
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Countable.ChainHeights
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Two pass/stop chains: an exact profile with a surviving root-choice law, and a surviving law

The pass/stop chain `R_n → ⟨R_{n+1}⟩ | a` at the unit charge (the skeleton
`passStop`).

*An exact profile.* At the profile `sp(a at R_n) = 2/((n+2)(n+3))` the charged operator is solved by
`x(R_n) = n + 2`, the least fixed point; the output passes with probability `(n+1)/(n+3)`, its
expected charge is `n + 2`, so the profile is exact (the solved charge grows linearly). The
derivations of the output from `R_0` are paths, taller than `j` with probability `2/((j+1)(j+2))`.
The terminal shares sum to one, so the products `Π_{i<N}(1 − sp_term(R_i)) = (N+3)/(3(N+1))` stay
above `1/3`: the terminal-share condition for exactness fails at an exact profile. The root-choice
law of the profile survives from `R_0` with probability exactly `1/3`: exactness does not need it to
finish. The mean matrix of the output has `ℓ∞` spectral radius one and no cycle.

*A surviving law.* The law passing with probability `1 − 4^{−(n+1)}` has the same rates (`ℓ∞`
spectral radius one, no cycle), survives from `R_0` with probability between `2/3` and `45/64`, and
has infinite expected size: a strictly positive law on a linear chain that does not finish.

## Main definitions

* `CountableSkeleton.PassStopChainsWitness.exactShares` — the profile
  `sp(a at R_n) = 2/((n+2)(n+3))`.
* `CountableSkeleton.PassStopChainsWitness.linearCharge` — the vector `n ↦ n + 2`.
* `CountableSkeleton.PassStopChainsWitness.exactLaw` — the law passing with probability
  `(n+1)/(n+3)`.
* `CountableSkeleton.PassStopChainsWitness.survivingLaw` — the law passing with probability
  `1 − 4^{−(n+1)}`.

## Main results

* `isShareProfile_exactShares`, `isSolvedCharge_linearCharge`, `chargedLfp_eq` — the
  profile's solved charge is `n + 2`; `pricingOutput_eq` — its output is `exactLaw`;
  `expectedCharge_exactLaw` — `Γ̄^γ_{P_sp} = n + 2`; `isExactProfile` — exact;
  `exactLaw_mem_lawsOfFiniteExpectedCharge` — the output is a law of finite expected charge.
* `prod_chainMean_exactLaw`, `tsum_ite_height_le_derivMass_exactLaw` — the depth tail
  `2/((j+1)(j+2))` from `R_0`.
* `tsum_terminalShare` — `Σ_n sp_term(R_n) = 1`; `prod_one_sub_terminalShare`,
  `not_tendsto_prod_one_sub_terminalShare` — the products are `(N+3)/(3(N+1))` and do not tend to
  zero.
* `extinctionVector_exactShares_zero`, `not_isFinishing_exactShares` — the root-choice law
  finishes from `R_0` with probability `2/3`.
* `linftySpectralRadius_exactLaw`, `linftySpectralRadius_survivingLaw` — both `ℓ∞` spectral
  radii are one; `meanMatrix_pow_apply_self` — no cycle.
* `two_thirds_le_one_sub_extinctionVector`, `one_sub_extinctionVector_le`,
  `not_isFinishing_survivingLaw`, `expectedSize_survivingLaw_zero`, `isPositiveLaw_survivingLaw`
  — the strictly positive surviving law survives from
  `R_0` with probability in `[2/3, 45/64]` and has infinite expected size.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The skeleton is shared.** The exact profile here and the inexact one of
  `PricedGrammars.Witness.CountableChainWitness` sit on one skeleton, `passStop` at the unit charge,
  whose components are single rules descending without end (`InexactChainWitness.not_isClassWF`).
* **Probabilities as reals.** The shares and laws are `ENNReal.ofReal` of real expressions; every
  identity is checked in `ℝ`.

## Scope

This module is a witness: two hand-built laws on one chain; nothing here is a result about every
admissible grammar. The survival probability of the second law is bracketed, not computed; the
growth rate other than the `ℓ∞` one is not defined here.

## Tags

witness, countable skeleton, chain grammar, exact profile, root-choice law, finishing probabilities,
depth tail, spectral radius
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PassStopChainsWitness


/-! ### The data -/

/-- **The exact profile** on the pass/stop chain: share `2/((n+2)(n+3))` at the terminal `a` of
`R_n`, and `(n+1)(n+4)/((n+2)(n+3))` at the reference to `R_{n+1}`. -/
def exactShares : ∀ n, passStop.Production n → ℝ≥0∞ := fun n b =>
  if b then ENNReal.ofReal ((n + 1) * (n + 4) / ((n + 2) * (n + 3)))
  else ENNReal.ofReal (2 / ((n + 2) * (n + 3)))

/-- **The vector** `n ↦ n + 2`. -/
def linearCharge : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (n + 2)

/-- A law on the chain from its probability of passing at every level. -/
def passLaw (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) : passStop.ProperLaw where
  productionLaw n := ⟨fun b => if b then ENNReal.ofReal (p n) else ENNReal.ofReal (1 - p n),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_bool]
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_add (by linarith [hp1 n]) (hp0 n)]
      simp)⟩

theorem passLaw_rows (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) (n : ℕ)
    (b : passStop.Production n) :
    (passLaw p hp0 hp1).rows n b =
      if b then ENNReal.ofReal (p n) else ENNReal.ofReal (1 - p n) := rfl

/-- The chain mean of a pass law is its probability of passing. -/
theorem chainMean_passLaw (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) (n : ℕ) :
    chainMean (fun _ b => b.toNat) (passLaw p hp0 hp1).rows n = ENNReal.ofReal (p n) := by
  rw [chainMean, tsum_bool, passLaw_rows, passLaw_rows]
  simp

/-- **The exact law** of the pass/stop chain, passing with probability `(n+1)/(n+3)` at `R_n`. -/
def exactLaw : passStop.ProperLaw :=
  passLaw (fun n => (n + 1) / (n + 3)) (fun _ => by positivity)
    (fun n => (div_le_one (by positivity)).mpr (by linarith))

/-- **The surviving law** of the pass/stop chain, passing with probability `1 − 4^{−(n+1)}` at
`R_n`. -/
def survivingLaw : passStop.ProperLaw :=
  passLaw (fun n => 1 - (4 ^ (n + 1))⁻¹)
    (fun n => sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
    (fun n => sub_le_self _ (by positivity))

/-! ### The exact profile and its solved charge -/

theorem exactShares_true (n : ℕ) :
    exactShares n true = ENNReal.ofReal ((n + 1) * (n + 4) / ((n + 2) * (n + 3))) := rfl

theorem exactShares_false (n : ℕ) :
    exactShares n false = ENNReal.ofReal (2 / ((n + 2) * (n + 3))) := rfl

/-- **The exact profile is a share profile.** -/
theorem isShareProfile_exactShares : passStop.IsShareProfile exactShares := by
  refine ⟨fun n b => ?_, fun n => ?_⟩
  · cases b
    · exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_ne_top⟩
    · exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_ne_top⟩
  · change ∑' b : Bool, exactShares n b = 1
    rw [tsum_bool, exactShares_true, exactShares_false,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [show 2 / ((n + 2) * (n + 3)) + ((n : ℝ) + 1) * (n + 4) / ((n + 2) * (n + 3)) = 1 by
      field_simp
      ring]
    simp

/-- **`n + 2` solves the pricing recurrence** of the chain at the exact profile and the unit charge.
-/
theorem chainPricingStep_linearCharge (n : ℕ) :
    chainPricingStep (fun _ b => b.toNat) passStop.unitCharge exactShares n
      (linearCharge (n + 1)) = linearCharge n := by
  rw [chainPricingStep, tsum_bool, exactShares_true, exactShares_false, linearCharge,
    linearCharge]
  simp only [unitCharge, ENNReal.coe_one, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
    Nat.cast_zero, one_mul, zero_mul, add_zero, div_one]
  rw [show (1 : ℝ≥0∞) + ENNReal.ofReal (((n + 1 : ℕ) : ℝ) + 2) = ENNReal.ofReal (n + 4) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      congr 1
      push_cast
      ring,
    ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp
  ring

theorem linearCharge_pos (n : ℕ) : 0 < linearCharge n := ENNReal.ofReal_pos.mpr (by positivity)

/-- **`n + 2` is a solved charge** of the exact profile at the unit charge. -/
theorem isSolvedCharge_linearCharge :
    passStop.IsSolvedCharge passStop.unitCharge exactShares linearCharge :=
  (chain_isSolvedCharge_iff _ _ _).mpr
    ⟨linearCharge_pos, fun _ => ENNReal.ofReal_ne_top, chainPricingStep_linearCharge⟩

/-- **The solved charge of the exact profile at the unit charge is `Γ̄_sp(R_n) = n + 2`**: the least
fixed point. -/
theorem chargedLfp_eq :
    passStop.chargedLfp passStop.unitCharge exactShares = linearCharge :=
  (eq_chargedLfp_of_hasChargeFloor passStop.hasChargeFloor_unitCharge
    (fun n => (isShareProfile_exactShares.2 n).le) isSolvedCharge_linearCharge).symm

/-- **The output at `n + 2` and the unit charge is the exact law**: it passes with probability
`(n+1)/(n+3)`. -/
theorem pricingOutput_eq :
    passStop.pricingOutput passStop.unitCharge exactShares linearCharge = exactLaw.rows := by
  funext n b
  rw [chain_pricingOutput_apply, exactLaw, passLaw_rows, linearCharge, linearCharge]
  cases b
  · simp only [exactShares_false, unitCharge, ENNReal.coe_one, Bool.toNat_false, Nat.cast_zero,
      zero_mul, add_zero, div_one, Bool.false_eq_true, if_false]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  · simp only [exactShares_true, unitCharge, ENNReal.coe_one, Bool.toNat_true, Nat.cast_one,
      one_mul, if_true]
    rw [show (1 : ℝ≥0∞) + ENNReal.ofReal (((n + 1 : ℕ) : ℝ) + 2) = ENNReal.ofReal (n + 4) by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1
        push_cast
        ring,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp

/-- The terminal share at `R_n` is the share of `a`. -/
theorem terminalShare_passStop (m : ∀ n, passStop.Production n → ℝ≥0∞) (n : ℕ) :
    passStop.terminalShare m n = m n false := by
  have hterm : ∀ b : passStop.Production n, passStop.IsTerminal b ↔ b = false := by
    intro b
    cases b <;> simp [IsTerminal]
  rw [terminalShare]
  refine (tsum_subtype {b : passStop.Production n | passStop.IsTerminal b} (m n)).trans ?_
  rw [tsum_bool]
  simp [Set.indicator, hterm]

/-- On the pass/stop chain a rule references only the next one. -/
theorem refs_iff {n S : ℕ} : passStop.Refs n S ↔ S = n + 1 := by
  constructor
  · rintro ⟨b, hb⟩
    by_contra h
    exact hb (by simp [Ne.symm h])
  · rintro rfl
    exact ⟨true, by simp⟩

/-- **The exact profile is exact**: the solved charge grows linearly, at the unit charge, a charge
floor. -/
theorem isExactProfile : passStop.IsExactProfile passStop.unitCharge exactShares := by
  rw [IsExactProfile, chargedLfp_eq]
  refine isSolvedCharge_linearCharge.isExactAt_of_le_add_mul
    isShareProfile_exactShares.isClosedShareProfile passStop.hasChargeFloor_unitCharge
    fun ρ hρ => ⟨ENNReal.ofReal (ρ 0 + 2), 1, ENNReal.ofReal_ne_top, ENNReal.one_ne_top,
      fun i => ?_⟩
  have hρi : ∀ i, ρ i = ρ 0 + i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [refs_iff.mp (hρ i), ih]; ring
  rw [linearCharge, hρi i, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by push_cast; ring))

/-- **At the unit charge the expected charge of the exact law on the pass/stop chain is `n + 2` at
`R_n`**, a solved charge of the exact profile (`isSolvedCharge_linearCharge`). -/
theorem expectedCharge_exactLaw :
    passStop.expectedCharge passStop.unitCharge exactLaw.rows = linearCharge := by
  have h := isSolvedCharge_linearCharge.expectedCharge_add_harmonicPart
    isShareProfile_exactShares.isClosedShareProfile
  have hex := isExactProfile
  rw [IsExactProfile, chargedLfp_eq, isExactAt_iff] at hex
  rw [hex, add_zero, pricingOutput_eq] at h
  exact h

/-! ### Heights of the output's derivations -/

/-- **Under the exact law on the pass/stop chain a derivation from `R_0` reaches depth `j` with
probability `2/((j+1)(j+2))`**: the product of the pass probabilities at `R_0, …, R_{j−1}`. -/
theorem prod_chainMean_exactLaw (j : ℕ) :
    ∏ i ∈ range j, chainMean (fun _ b => b.toNat) exactLaw.rows i =
      ENNReal.ofReal (2 / ((j + 1) * (j + 2))) := by
  simp only [exactLaw, chainMean_passLaw]
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [prod_range_succ, ih, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

/-- **The depth tail**: under the exact law on the pass/stop chain the derivations from `R_0` of
height at most `j` carry mass `1 − 2/((j+1)(j+2))`. -/
theorem tsum_ite_height_le_derivMass_exactLaw (j : ℕ) :
    ∑' τ : passStop.Derivation 0, (if τ.height ≤ j then passStop.derivMass exactLaw.rows τ else 0) =
      1 - ENNReal.ofReal (2 / ((j + 1) * (j + 2))) := by
  rw [tsum_ite_height_le_derivMass,
    chain_iterate_generatingMap_zero_of_linear _ exactLaw (fun _ b => Bool.toNat_le b) j 0]
  simp only [zero_add, prod_chainMean_exactLaw]

/-! ### The terminal-share condition fails at the exact profile -/

theorem one_sub_terminalShare (n : ℕ) :
    1 - passStop.terminalShare exactShares n =
      ENNReal.ofReal ((n + 1) * (n + 4) / ((n + 2) * (n + 3))) := by
  rw [terminalShare_passStop, exactShares_false, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  field_simp
  ring

/-- **The product of the complements of the terminal shares** of the exact profile at
`R_0, …, R_{N−1}` on the pass/stop chain is `(N+3)/(3(N+1))`. -/
theorem prod_one_sub_terminalShare (N : ℕ) :
    ∏ i ∈ range N, (1 - passStop.terminalShare exactShares i) =
      ENNReal.ofReal ((N + 3) / (3 * (N + 1))) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [prod_range_succ, ih, one_sub_terminalShare, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

/-- **The terminal-share products stay above `1/3`** along the chain `R_0, R_1, …`, so they do
not tend to zero: the terminal-share condition for exactness fails at an exact profile. -/
theorem not_tendsto_prod_one_sub_terminalShare :
    ¬ Tendsto (fun N => ∏ i ∈ range N, (1 - passStop.terminalShare exactShares (id i))) atTop
      (𝓝 0) := by
  intro h
  have hlow : ∀ N, ENNReal.ofReal (1 / 3) ≤
      ∏ i ∈ range N, (1 - passStop.terminalShare exactShares (id i)) := fun N => by
    simp only [id, prod_one_sub_terminalShare]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have := ge_of_tendsto' h hlow
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  norm_num at this

/-- **The terminal shares of the exact profile sum to one** on the pass/stop chain:
`Σ_n sp_term(R_n) = 1 < ∞`. -/
theorem tsum_terminalShare : ∑' n, passStop.terminalShare exactShares n = 1 := by
  simp only [terminalShare_passStop, exactShares_false]
  have hpart : ∀ N, ∑ n ∈ range N, ENNReal.ofReal (2 / ((n + 2) * (n + 3))) =
      ENNReal.ofReal (N / (N + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
  rw [ENNReal.tsum_eq_iSup_nat, iSup_congr hpart]
  refine le_antisymm (iSup_le fun N => ?_) ?_
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (by positivity)).mpr (by linarith))
  · have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (N / (N + 2))) atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.tendsto_ofReal ?_
      have h := (tendsto_natCast_div_add_atTop (2 : ℝ))
      exact h
    exact le_of_tendsto' hlim fun N => le_iSup (fun N : ℕ => ENNReal.ofReal (N / (N + 2))) N

/-! ### The root-choice law of the exact profile survives -/

/-- **The root-choice law of the exact profile finishes from `R_0` with probability `2/3`** on the
pass/stop chain: it survives with probability exactly `1/3`. -/
theorem extinctionVector_exactShares_zero :
    passStop.extinctionVector exactShares 0 = ENNReal.ofReal (2 / 3) := by
  have hq := chain_extinctionVector_eq_of_linear isShareProfile_exactShares.rootChoiceLaw
    (fun _ b => Bool.toNat_le b) 0
  rw [IsShareProfile.rootChoiceLaw_rows] at hq
  rw [hq]
  have hmean : ∀ i, chainMean (fun _ b => b.toNat) exactShares i =
      1 - passStop.terminalShare exactShares i := fun i => by
    rw [one_sub_terminalShare, chainMean, tsum_bool, exactShares_true]
    simp
  simp only [zero_add, hmean, prod_one_sub_terminalShare]
  have hinf : ⨅ j : ℕ, ENNReal.ofReal ((j + 3) / (3 * (j + 1))) = ENNReal.ofReal (1 / 3) := by
    refine le_antisymm ?_ (le_iInf fun j => ENNReal.ofReal_le_ofReal ?_)
    · have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal ((j + 3) / (3 * (j + 1)))) atTop
          (𝓝 (ENNReal.ofReal (1 / 3))) := by
        refine ENNReal.tendsto_ofReal ?_
        have h1 : Tendsto (fun j : ℕ => (1 / 3 : ℝ) + (2 / 3) * (1 / ((j : ℝ) + 1))) atTop
            (𝓝 (1 / 3 + 2 / 3 * 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
        rw [mul_zero, add_zero] at h1
        refine h1.congr fun j => ?_
        field_simp
        ring
      exact ge_of_tendsto' hlim fun j => iInf_le _ j
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
  rw [hinf, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

/-- **The root-choice law of the exact profile does not finish.** -/
theorem not_isFinishing_exactShares : ¬ passStop.IsFinishing exactShares := by
  intro h
  have h0 := congrFun h 0
  rw [extinctionVector_exactShares_zero, Pi.one_apply, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) zero_le_one] at h0
  norm_num at h0

/-! ### Rates -/

/-- **No cycle**: no positive power of a mean matrix on the chain returns to a rule. -/
theorem meanMatrix_pow_apply_self (Q : ∀ n, passStop.Production n → ℝ≥0∞) {j : ℕ} (hj : j ≠ 0)
    (n : ℕ) : (passStop.meanMatrix Q ^ j) n n = 0 :=
  chain_meanMatrix_pow_apply_self _ Q hj n

/-- **The exact law has `ℓ∞` spectral radius one.** -/
theorem linftySpectralRadius_exactLaw :
    NonnegKernel.linftySpectralRadius (passStop.meanMatrix exactLaw.rows) = 1 := by
  refine chain_linftySpectralRadius_eq_one _ _ (fun n => ?_) ?_
  · rw [exactLaw, chainMean_passLaw, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (by positivity)).mpr (by linarith))
  · rw [show chainMean (fun _ b => b.toNat) exactLaw.rows =
        fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 3)) from
          funext (chainMean_passLaw _ _ _),
      ← ENNReal.ofReal_one]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun j : ℕ => (1 : ℝ) - 2 * (1 / ((j : ℝ) + 3))) atTop (𝓝 (1 - 2 * 0)) :=
      tendsto_const_nhds.sub ((tendsto_const_div_atTop_nhds_zero_nat 1).comp
        (tendsto_add_atTop_nat 3) |>.const_mul 2 |>.congr fun j => by simp)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr fun j => ?_
    field_simp
    ring

/-- **The surviving law has `ℓ∞` spectral radius one.** -/
theorem linftySpectralRadius_survivingLaw :
    NonnegKernel.linftySpectralRadius (passStop.meanMatrix survivingLaw.rows) = 1 := by
  refine chain_linftySpectralRadius_eq_one _ _ (fun n => ?_) ?_
  · rw [survivingLaw, chainMean_passLaw, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
  · rw [show chainMean (fun _ b => b.toNat) survivingLaw.rows =
        fun n : ℕ => ENNReal.ofReal (1 - ((4 : ℝ) ^ (n + 1))⁻¹) from
          funext (chainMean_passLaw _ _ _),
      ← ENNReal.ofReal_one]
    refine ENNReal.tendsto_ofReal ?_
    have h4 : Tendsto (fun n : ℕ => ((4 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1 : ℝ) < 4)).comp (tendsto_add_atTop_nat 1))
      exact this
    simpa using tendsto_const_nhds.sub h4

/-! ### The surviving law -/

/-- **The passing products of the surviving law from `R_0` stay above `2/3`.** -/
theorem two_thirds_le_prod (j : ℕ) :
    ENNReal.ofReal (2 / 3) ≤ ∏ i ∈ range j, chainMean (fun _ b => b.toNat) survivingLaw.rows i := by
  simp only [survivingLaw, chainMean_passLaw]
  have hle : ∀ i : ℕ, ((4 : ℝ) ^ (i + 1))⁻¹ ≤ 1 := fun i =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hsum : ∑ i ∈ range j, ENNReal.ofReal (((4 : ℝ) ^ (i + 1))⁻¹) ≤ ENNReal.ofReal (1 / 3) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgeom : ∀ j : ℕ, ∑ i ∈ range j, ((4 : ℝ) ^ (i + 1))⁻¹ = (1 - ((4 : ℝ) ^ j)⁻¹) / 3 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ, ih]
        field_simp
        ring
    rw [hgeom]
    have : 0 ≤ ((4 : ℝ) ^ j)⁻¹ := by positivity
    linarith
  have hU := ENNReal.one_le_prod_add_sum (range j)
    (fun i => ENNReal.ofReal (1 - ((4 : ℝ) ^ (i + 1))⁻¹))
    (fun i => ENNReal.ofReal (((4 : ℝ) ^ (i + 1))⁻¹))
    (fun i => by
      have h0 : (0 : ℝ) ≤ ((4 : ℝ) ^ (i + 1))⁻¹ := by positivity
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith))
    (fun i => by
      rw [← ENNReal.ofReal_add (by linarith [hle i]) (by positivity)]
      simp)
  have h23 : ENNReal.ofReal (2 / 3) = 1 - ENNReal.ofReal (1 / 3) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [h23]
  exact tsub_le_iff_right.mpr (hU.trans (add_le_add le_rfl hsum))

/-- **The surviving law survives from `R_0` with probability at least `2/3`.** -/
theorem two_thirds_le_one_sub_extinctionVector :
    ENNReal.ofReal (2 / 3) ≤ 1 - passStop.extinctionVector survivingLaw.rows 0 := by
  rw [chain_extinctionVector_eq_of_linear survivingLaw (fun _ b => Bool.toNat_le b) 0,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top
      (iInf_le_of_le 0 (by simp))]
  simp only [zero_add]
  exact le_iInf two_thirds_le_prod

/-- **The surviving law survives from `R_0` with probability at most `45/64`**, the product of its
first two pass probabilities. -/
theorem one_sub_extinctionVector_le :
    1 - passStop.extinctionVector survivingLaw.rows 0 ≤ ENNReal.ofReal (45 / 64) := by
  rw [chain_extinctionVector_eq_of_linear survivingLaw (fun _ b => Bool.toNat_le b) 0,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top
      (iInf_le_of_le 0 (by simp))]
  refine iInf_le_of_le 2 (le_of_eq ?_)
  simp only [zero_add, prod_range_succ, prod_range_zero, one_mul, survivingLaw, chainMean_passLaw]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num

/-- **The surviving law does not finish**, though it is strictly positive on a linear chain. -/
theorem not_isFinishing_survivingLaw : ¬ passStop.IsFinishing survivingLaw.rows := by
  intro h
  have h1 := two_thirds_le_one_sub_extinctionVector
  rw [show passStop.extinctionVector survivingLaw.rows 0 = 1 from congrFun h 0, tsub_self] at h1
  exact absurd h1 (by simp)

/-- **The surviving law has infinite expected size** from `R_0`: it is not of finite expected
charge at the unit charge. -/
theorem expectedSize_survivingLaw_zero : passStop.expectedSize survivingLaw.rows 0 = ⊤ := by
  rw [chain_expectedSize_apply]
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
    (c := ENNReal.ofReal (2 / 3)) (by simp)).symm.le.trans (ENNReal.tsum_le_tsum fun j => ?_))
  simpa using two_thirds_le_prod j

/-- A pass law with pass probabilities strictly between zero and one is strictly positive. -/
theorem isPositiveLaw_passLaw (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (hpos : ∀ n, 0 < p n) (hlt : ∀ n, p n < 1) : IsPositiveLaw (passLaw p hp0 hp1) := by
  intro n b
  change 0 < (passLaw p hp0 hp1).rows n b
  rw [passLaw_rows]
  cases b
  · exact ENNReal.ofReal_pos.mpr (by linarith [hlt n])
  · exact ENNReal.ofReal_pos.mpr (hpos n)

/-- **The exact law is a law of finite expected charge**: strictly positive, with expected charge
`n + 2` at the unit charge. -/
theorem exactLaw_mem_lawsOfFiniteExpectedCharge :
    exactLaw ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge := by
  refine ⟨isPositiveLaw_passLaw _ _ _ (fun n => by positivity)
    (fun n => (div_lt_one (by positivity)).mpr (by linarith)), fun n => ?_⟩
  rw [expectedCharge_exactLaw]
  exact ENNReal.ofReal_ne_top

/-- **The surviving law is strictly positive.** -/
theorem isPositiveLaw_survivingLaw : IsPositiveLaw survivingLaw :=
  isPositiveLaw_passLaw _ _ _ (fun n => sub_pos.mpr (inv_lt_one_of_one_lt₀
    (one_lt_pow₀ (by norm_num) (by omega)))) (fun n => sub_lt_self _ (by positivity))

end PassStopChainsWitness

end CountableSkeleton

end PricedGrammars

end

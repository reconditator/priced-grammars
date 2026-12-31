/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RClassification
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.FamilyOfALaw

/-!
# The rule-constant charge solved at share scale exactly `𝔰` above the local rate

For a law `Q` with an irreducible mean matrix `M_Q`, a share scale `𝔰 ∈ (0, ∞)` and the discounted
tree-law visitation `Gr_𝔰 = Σ_k 𝔰^{-(k+1)} M_Q^k` (that is `𝔰⁻¹` times the Green kernel of `𝔰⁻¹
M_Q`), an injective enumeration `i` of the rules and a fixed rule `R₀`: where `Gr_𝔰(R₀, R₀)` is
finite, the charge constant on each rule `S` with value `γ_S = 2^{-i(S)}/Gr_𝔰(R₀, S)` is positive
and finite, and `y = Gr_𝔰 γ` (the discounted expected charge `Γ̄^{γ,𝔰}_Q`) is finite and positive at
every rule, solves `d^γ_Q + M_Q y = 𝔰 y`, and the family of `Q` at `y` has share scale exactly `𝔰`
at every rule. Above the local rate `Gr_𝔰(R₀, R₀)` is finite.

## Main results

* `CountableSkeleton.ruleConstantCharge_isDialVector_of_treeLawVisitation_ne_top` — a law with
  irreducible `M_Q`, `𝔰 ∈ (0, ∞)`, an injective `i : V → ℕ`, `Gr_𝔰(R₀, R₀) < ∞`: the explicit charge
  and solved charge, with their properties.
* `CountableSkeleton.ruleConstantCharge_isDialVector_of_localRate_lt` — the same at
  `ρ_loc < 𝔰 < ∞`.

## Modeling decisions

* **The enumeration is an argument**: an injective `i : V → ℕ`, so that the charge is a named
  object; on a countable rule set one exists (`Countable.exists_injective_nat`), and the existential
  `CountableSkeleton.exists_isDialVector_eq_of_localRate_lt` follows.
* **The charge** is written `γ R p = (2⁻¹ ^ i R / Gr_𝔰(R₀, R)).toNNReal`, constant on the
  productions of each rule, with `Gr_𝔰(R, S) = 𝔰⁻¹ · (𝔰⁻¹ M_Q).green R S`; its value in `[0, ∞]` is
  stated to be finite and nonzero, so the truncation to `ℝ≥0` loses nothing.
* **The solved charge** is `CountableSkeleton.discountedExpectedCharge γ Q 𝔰`, and its value at `R`
  is stated as `Σ_S Gr_𝔰(R, S) γ_S`, that is `Gr_𝔰 γ` (a law's charge per node at a rule-constant
  charge is the constant).

## Scope

* Rules may have infinitely many productions; strict positivity and productivity are not used. The
  solved charge is not claimed to be the least fixed point of the charged operator at the family's
  shares.

## Tags

countable skeleton, dial, rule-constant charge, tree-law visitation, solved charge, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The rule-constant charge `2^{-i(S)}/Gr_𝔰(R₀, S)` and its solved charge `Gr_𝔰 γ`**: for a law
with an irreducible mean matrix, `𝔰 ∈ (0, ∞)`, an injective enumeration `i` of the rules and a rule
`R₀` with `Gr_𝔰(R₀, R₀) < ∞` (`Gr_𝔰 = 𝔰⁻¹ · green(𝔰⁻¹ M_Q)`): the charge's values are finite and
nonzero, the charge is positive, `y = Γ̄^{γ,𝔰}_Q` is `Σ_S Gr_𝔰(·, S) γ_S`, a dial vector at `𝔰` with
`d^γ_Q + M_Q y = 𝔰 y`, and the family of `Q` at `y` has share scale `𝔰` at every rule. -/
theorem ruleConstantCharge_isDialVector_of_treeLawVisitation_ne_top (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    {i : V → ℕ} (hi : Function.Injective i) (R₀ : V)
    (hG : (s⁻¹ • G.meanMatrix Q.rows).green R₀ R₀ ≠ ⊤) :
    let Gr : V → V → ℝ≥0∞ := fun R S => s⁻¹ * (s⁻¹ • G.meanMatrix Q.rows).green R S
    let c : V → ℝ≥0∞ := fun S => 2⁻¹ ^ i S / Gr R₀ S
    let γ : ∀ R, G.Production R → ℝ≥0 := fun R _ => (c R).toNNReal
    let y := G.discountedExpectedCharge γ Q.rows s
    (∀ S, c S ≠ 0 ∧ c S ≠ ⊤) ∧ (∀ R (p : G.Production R), (γ R p : ℝ≥0∞) = c R) ∧
      G.IsPositiveCharge γ ∧ (∀ R, y R = ∑' S, Gr R S * c S) ∧ G.IsDialVector γ Q.rows s y ∧
      G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y = s • y ∧
      ∀ R, G.shareScale (G.lawFamily γ Q y) R = s := by
  intro Gr c γ y
  set K := G.meanMatrix Q.rows
  set K' : NonnegKernel V := s⁻¹ • K
  have hsi : s⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hs
  have hsit : s⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hs0
  have hK' : K'.IsIrreducible := hK.smul hsi
  have hGfin : ∀ S, Gr R₀ S ≠ ⊤ := fun S => ENNReal.mul_ne_top hsit fun h =>
    hG ((hK'.green_eq_top_iff R₀ S R₀ R₀).1 h)
  have hGpos : ∀ S, Gr R₀ S ≠ 0 := fun S => mul_ne_zero hsi fun h => by
    obtain ⟨n, hn⟩ := hK'.exists_pow_apply_ne_zero R₀ S
    rw [green_apply, ENNReal.tsum_eq_zero] at h
    exact hn (h n)
  have hw0 : ∀ S, (2⁻¹ : ℝ≥0∞) ^ i S ≠ 0 := fun S =>
    pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have hwt : ∀ S, (2⁻¹ : ℝ≥0∞) ^ i S ≠ ⊤ := fun S =>
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
  have hct : ∀ S, c S ≠ ⊤ := fun S => ENNReal.div_ne_top (hwt S) (hGpos S)
  have hc0 : ∀ S, c S ≠ 0 := fun S => ENNReal.div_ne_zero.mpr ⟨hw0 S, hGfin S⟩
  have hγ : ∀ R (p : G.Production R), (γ R p : ℝ≥0∞) = c R := fun R _ =>
    ENNReal.coe_toNNReal (hct R)
  have hd : G.chargePerNode γ Q.rows = c := by
    funext R
    rw [chargePerNode_apply]
    simp_rw [hγ, ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
  have hpos : G.IsPositiveCharge γ := fun R p => by
    rw [← ENNReal.coe_pos, hγ R p]
    exact pos_iff_ne_zero.mpr (hc0 R)
  have hyGr : ∀ R, y R = ∑' S, Gr R S * c S := fun R => by
    have hy : y = K'.green • (s⁻¹ • c) := by
      rw [green_smul, ← hd]
      rfl
    rw [hy, smul_apply]
    refine tsum_congr fun S => ?_
    simp only [Gr, Pi.smul_apply, smul_eq_mul, K']
    ring
  have heq : G.chargePerNode γ Q.rows + K • y = s • y :=
    (isLeast_discountedExpectedCharge γ Q.rows hs0 hs).1
  have hyo : y R₀ ≠ ⊤ := by
    have hsum : ∑' S, (2⁻¹ : ℝ≥0∞) ^ i S ≤ 2 := by
      calc ∑' S, (2⁻¹ : ℝ≥0∞) ^ i S ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n :=
            ENNReal.tsum_comp_le_tsum_of_injective hi fun n => (2⁻¹ : ℝ≥0∞) ^ n
        _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    have hterm : ∀ S, Gr R₀ S * c S = (2⁻¹ : ℝ≥0∞) ^ i S := fun S =>
      ENNReal.mul_div_cancel (hGpos S) (hGfin S)
    rw [hyGr]
    simp_rw [hterm]
    exact ne_top_of_le_ne_top ENNReal.ofNat_ne_top hsum
  have hsub : K • y ≤ s • y := heq ▸ le_add_self
  have hyt : ∀ R, y R ≠ ⊤ := fun R hR => by
    obtain ⟨n, hn⟩ := hK.exists_pow_apply_ne_zero R₀ R
    have h1 : (K ^ n) R₀ R * y R ≤ (s ^ n • y) R₀ :=
      (ENNReal.le_tsum (f := fun j => (K ^ n) R₀ j * y j) R).trans
        (pow_smul_le_pow_smul_of_smul_le hsub n R₀)
    rw [hR, ENNReal.mul_top hn, Pi.smul_apply, smul_eq_mul, top_le_iff] at h1
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hs) hyo h1
  have hyp : ∀ R, 0 < y R := fun R => by
    refine pos_iff_ne_zero.mpr fun h0 => hc0 R ?_
    have h2 := congrFun heq R
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, hd] at h2
    exact (add_eq_zero.mp h2).1
  exact ⟨fun S => ⟨hc0 S, hct S⟩, hγ, hpos, hyGr, ⟨hyp, hyt, heq.le⟩, heq,
    (shareScale_lawFamily_eq_iff Q hyp hyt s).mpr heq⟩

/-- **Above the local rate, the rule-constant charge `2^{-i(S)}/Gr_𝔰(R₀, S)` is solved at share
scale exactly `𝔰` by `Gr_𝔰 γ`**: for a law with an irreducible mean matrix, an injective
enumeration `i` of the rules, a rule `R₀` and `ρ_loc < 𝔰 < ∞`, with the conclusions of
`CountableSkeleton.ruleConstantCharge_isDialVector_of_treeLawVisitation_ne_top`. -/
theorem ruleConstantCharge_isDialVector_of_localRate_lt (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {i : V → ℕ} (hi : Function.Injective i) (R₀ : V)
    {s : ℝ≥0∞} (hρs : G.localRate Q.rows R₀ < s) (hs : s ≠ ⊤) :
    let Gr : V → V → ℝ≥0∞ := fun R S => s⁻¹ * (s⁻¹ • G.meanMatrix Q.rows).green R S
    let c : V → ℝ≥0∞ := fun S => 2⁻¹ ^ i S / Gr R₀ S
    let γ : ∀ R, G.Production R → ℝ≥0 := fun R _ => (c R).toNNReal
    let y := G.discountedExpectedCharge γ Q.rows s
    (∀ S, c S ≠ 0 ∧ c S ≠ ⊤) ∧ (∀ R (p : G.Production R), (γ R p : ℝ≥0∞) = c R) ∧
      G.IsPositiveCharge γ ∧ (∀ R, y R = ∑' S, Gr R S * c S) ∧ G.IsDialVector γ Q.rows s y ∧
      G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y = s • y ∧
      ∀ R, G.shareScale (G.lawFamily γ Q y) R = s := by
  refine ruleConstantCharge_isDialVector_of_treeLawVisitation_ne_top Q hK (pos_of_gt hρs).ne' hs hi
      R₀ ?_
  rw [green_smul_apply_self_eq_evalENNReal]
  exact evalENNReal_transitionSeries_self_ne_top_of_lt _ R₀ (ENNReal.inv_lt_inv.mpr hρs)

end CountableSkeleton

end PricedGrammars

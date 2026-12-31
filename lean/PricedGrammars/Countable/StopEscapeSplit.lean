/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Classical.NonnegKernel.SingletonHarmonicImage
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The stop–escape decomposition of the shares at a rule

Let `Q` be a law of finite expected charge `y = Γ̄^γ_Q` at a charge positive on every production,
`𝔥` a finite nonnegative harmonic function of its mean matrix (`M_Q 𝔥 = 𝔥`), `x = y + 𝔥`, and
`sp = sp^x` the family of `Q` at `x` (`sp_p = Q(p|R)γ_x(p)/x(R)`). Then `sp` has share scale one,
`x` is a solved charge of `sp` whose pricing output is `Q` (so `y` is the output's expected
charge), and at every rule the shares are the mixture

  `sp_p = (1 − esc(R))·rd(Q)_p + esc(R)·Q^sb_𝔥(p|R)`,  `Q^sb_𝔥(p|R) = Q(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R)`,

of the exact read-off `rd(Q)` of the output and the size-biased row at `𝔥`, with coefficients the
probability `y(R)/x(R)` that the spine stops and escape probability `esc(R) = 𝔥(R)/x(R)` at `x`. The
size-biased row is a probability row where `𝔥(R) > 0` and vanishes at every production that
references no rule with `𝔥 > 0`; where `𝔥(R) = 0` the shares are the exact read-off there and, for a
strictly positive law, `𝔥` vanishes at every rule `R` references. Under a charge floor `x` is the
least fixed point of `sp`, and the exact read-off of the output is `rtr(sp)`, the read-off of the
priced law.

## Main results

Standing: `IsPositiveCharge γ`, `HasFiniteExpectedCharge γ Q.rows`, `M_Q 𝔥 = 𝔥`, `𝔥` finite; on
every countable skeleton.

* `CountableSkeleton.isSolvedCharge_lawFamily_expectedCharge_add` — `x` is a solved charge of
  `sp`, `sp` has share scale one at every rule, the pricing output at `x` is `Q` and its expected
  charge is `y`; for `Q` strictly positive, `sp` is a share profile
  (`CountableSkeleton.isShareProfile_lawFamily_expectedCharge_add`).
* `CountableSkeleton.escapeProbability_lawFamily_expectedCharge_add`,
  `CountableSkeleton.one_sub_escapeProbability_lawFamily_expectedCharge_add` — the spine at
  `x` escapes with probability `𝔥(R)/x(R)` and stops with probability `y(R)/x(R)`.
* `CountableSkeleton.lawFamily_eq_stop_add_escape` — the decomposition, at every rule (at a rule
  with `𝔥(R) = 0` the second term is zero).
* `CountableSkeleton.tsum_sizeBiased_eq_one`,
  `CountableSkeleton.sizeBiased_eq_zero_of_forall_mem_support` — the size-biased row is a
  probability row where `0 < 𝔥(R) < ∞`, and it vanishes at a production all of whose references
  have `𝔥 = 0` (terminal productions included).
* `CountableSkeleton.lawFamily_expectedCharge_add_eq_chartInv`,
  `CountableSkeleton.eq_zero_of_isHarmonic_of_refs` — where `𝔥(R) = 0` the shares are the exact
  read-off, and, for a strictly positive law, `𝔥 = 0` at every rule `R` references.
* `CountableSkeleton.chargedLfp_lawFamily_expectedCharge_add`,
  `CountableSkeleton.readOffPricedLaw_lawFamily_expectedCharge_add`,
  `CountableSkeleton.lawFamily_eq_stop_add_escape_of_hasChargeFloor` — under a charge floor:
  `x = Γ̄_sp`, `rtr(sp)` is the exact read-off of `Q`, and the decomposition with `rtr(sp)`.
* `CountableSkeleton.sizeBiased_tsum_eq` — any row function, harmonic `𝔥_i`, a rule with
  `Σ_i 𝔥_i(R) < ∞`: the size-biased row at `Σ_i 𝔥_i` is `Σ_i (𝔥_i(R)/Σ_j 𝔥_j(R))` times the row
  at `𝔥_i`.
* `CountableSkeleton.tendsto_lawFamily_expectedCharge_add_smul`,
  `CountableSkeleton.lawFamily_expectedCharge_add_smul_eq_chartInv`,
  `CountableSkeleton.pricingOutput_lawFamily_expectedCharge_add_smul`,
  `CountableSkeleton.tendsto_expectedCharge_add_smul` — along `x_c = Γ̄^γ_Q + c·𝔥`, `c → ∞`:
  the shares tend to the size-biased row where `𝔥(R) ≠ 0` (any charge), equal the exact read-off
  where `𝔥(R) = 0` and the output is `Q` at every `c`, and `x_c(R) → ∞` where `𝔥(R) ≠ 0` (no
  hypothesis); `CountableSkeleton.rays_lawFamily_expectedCharge_add_smul` bundles the four.

## Modeling decisions

* **The first component is the exact read-off of the output.** `x` is a fixed point of the
  charged operator at `sp`, not necessarily the least; the first component is `chartInv γ Q`, the
  exact read-off of the pricing output `Q` at `x`. It is `rtr(sp)` (`readOffPricedLaw`, read at the
  least fixed point) where `x` is the least fixed point, which a charge floor guarantees.
* **The size-biased row is written out**: `Q(p|R)·(Σ_{S} c_p(S)𝔥(S))/𝔥(R)`, the sum over the
  references of `p`; no separate object is defined. At a rule with `𝔥(R) = 0` its value is a
  formula with no meaning (`0` here, since every term of the harmonic equation at `R` vanishes),
  always multiplied by the escape probability `0`.
* **Values in `[0, ∞]`.** `1 − esc(R)` is truncated subtraction; `esc(R) ≤ 1` since `𝔥 ≤ x`.
* **Rays.** The ray parameter is `c : ℝ≥0` tending to `∞`; the point is `Γ̄^γ_Q + c • 𝔥`, whose
  harmonic direction `c • 𝔥` is harmonic (`NonnegKernel.IsHarmonic.const_smul`); convergence of the
  shares is convergence in `[0, ∞]` at each rule and production.

## Scope

The barycentre over the minimal Martin boundary is not stated here (it is
`CountableSkeleton.lawFamily_barycentre_minimalMartinBoundary`, with a rule reaching every rule);
the comparison with a normalised escape direction and the values at witnesses with infinitely many
rules are not covered. The pair correspondence at a general `y` (for a strictly positive law every
family point is a solved pair) is `lawFamily_prices`, not restated here. Without a charge floor the
first component is the exact read-off of `Q`; its identity with `rtr(sp)` is proved only under a
floor. That from a rule where `𝔥` is not zero no finite derivation has positive mass under the
size-biased rows is proved in another module (`CountableSkeleton.derivMass_sizeBiased_eq_zero`).

## Tags

countable skeleton, stop–escape decomposition, size-biased row, harmonic part, exact read-off,
escape probability, family of a law
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {Q : G.ProperLaw} {𝔥 : V → ℝ≥0∞}

/-! ### The slice point -/

/-- The point `x = Γ̄^γ_Q + 𝔥` is positive at every rule, at a positive charge. -/
theorem expectedCharge_add_pos (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw)
    (𝔥 : V → ℝ≥0∞) (R : V) : 0 < (G.expectedCharge γ Q.rows + 𝔥) R :=
  (expectedCharge_pos hγ Q R).trans_le le_self_add

/-- **The slice point is a solved charge with output `Q`**: at a positive charge, a law of finite
expected charge and a finite harmonic `𝔥` of its mean matrix, `x = Γ̄^γ_Q + 𝔥` is a solved charge
of the family `sp^x`, the family has share scale one at every rule, the pricing output at `x` is
`Q`, and the output's expected charge is `Γ̄^γ_Q`. -/
theorem isSolvedCharge_lawFamily_expectedCharge_add (hγ : G.IsPositiveCharge γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) :
    G.IsSolvedCharge γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) ∧
      G.IsClosedShareProfile (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) ∧
      G.pricingOutput γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) = Q.rows ∧
      G.expectedCharge γ (G.pricingOutput γ (G.lawFamily γ Q
        (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)) =
        G.expectedCharge γ Q.rows := by
  have hpos := expectedCharge_add_pos hγ Q 𝔥
  have hxfin : ∀ R, (G.expectedCharge γ Q.rows + 𝔥) R ≠ ⊤ := fun R =>
    ENNReal.add_ne_top.mpr ⟨hΓ R, hfin R⟩
  have hP := pricingOutput_lawFamily hγ Q hpos hxfin
  refine ⟨⟨hpos, hxfin, chargedPhiAtShares_lawFamily hγ Q hxfin⟩, ?_, hP, by rw [hP]⟩
  refine (shareScale_lawFamily_eq_iff Q hpos hxfin 1).mpr ?_
  rw [one_smul, smul_add, ← add_assoc, ← expectedCharge_eq, hh]

/-- **For a strictly positive law the family at the slice point is a share profile.** Here `γ` is a
positive charge, the expected charge of `Q` is finite, and `𝔥` is finite and harmonic under the mean
matrix of `Q`. -/
theorem isShareProfile_lawFamily_expectedCharge_add (hγ : G.IsPositiveCharge γ)
    (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) :
    G.IsShareProfile (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) :=
  ⟨isUnnormalizedShares_lawFamily hγ hQ.1 (expectedCharge_add_pos hγ Q 𝔥)
      fun R => ENNReal.add_ne_top.mpr ⟨hQ.2 R, hfin R⟩,
    (isSolvedCharge_lawFamily_expectedCharge_add hγ hQ.2 hh hfin).2.1⟩

/-- **The escape probability at the slice point is `𝔥(R)/x(R)`**: the harmonic part of `x = Γ̄^γ_Q +
𝔥` under the output's mean matrix is `𝔥`. Here `γ` is a positive charge, the expected charge of `Q`
is finite, and `𝔥` is finite and harmonic under the mean matrix of `Q`. -/
theorem escapeProbability_lawFamily_expectedCharge_add (hγ : G.IsPositiveCharge γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) (R : V) :
    G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) R =
      𝔥 R / (G.expectedCharge γ Q.rows + 𝔥) R := by
  rw [escapeProbability_apply, harmonicPart,
    (isSolvedCharge_lawFamily_expectedCharge_add hγ hΓ hh hfin).2.2.1]
  rw [expectedCharge, NonnegKernel.harmonicPart_potential_add hΓ hh]

/-- **The probability that the spine stops at the slice point is `y(R)/x(R)`**: `1 − esc(R) =
Γ̄^γ_Q(R)/x(R)`. Here `γ` is a positive charge, the expected charge of `Q` is finite, and `𝔥` is
finite and harmonic under the mean matrix of `Q`. -/
theorem one_sub_escapeProbability_lawFamily_expectedCharge_add (hγ : G.IsPositiveCharge γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) (R : V) :
    1 - G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) R =
      G.expectedCharge γ Q.rows R / (G.expectedCharge γ Q.rows + 𝔥) R := by
  have hpos := expectedCharge_add_pos hγ Q 𝔥 R
  have hxfin : (G.expectedCharge γ Q.rows + 𝔥) R ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hΓ R, hfin R⟩
  rw [escapeProbability_lawFamily_expectedCharge_add hγ hΓ hh hfin]
  refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (hfin R) hpos.ne') ?_
  rw [← ENNReal.add_div, ← Pi.add_apply, ENNReal.div_self hpos.ne' hxfin]

/-! ### The size-biased row -/

/-- **The harmonic equation at a rule** in production form: `𝔥(R) = Σ_p Q(p|R)Σ_S c_p(S)𝔥(S)`, for
`𝔥` harmonic for the mean matrix of the row function `Q`. -/
theorem tsum_mul_sum_mult_eq_of_isHarmonic {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hh : (G.meanMatrix Q).IsHarmonic 𝔥) (R : V) :
    ∑' p, Q R p * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S = 𝔥 R := by
  rw [← meanMatrix_smul_apply, hh]

/-- **The size-biased row is a probability row** where `0 < 𝔥(R) < ∞`:
`Σ_p Q(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R) = 1`, for `𝔥` harmonic for the mean matrix of the row function `Q`.
-/
theorem tsum_sizeBiased_eq_one {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hh : (G.meanMatrix Q).IsHarmonic 𝔥) {R : V} (h0 : 𝔥 R ≠ 0) (htop : 𝔥 R ≠ ⊤) :
    ∑' p, Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R = 1 := by
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_mul_sum_mult_eq_of_isHarmonic hh,
    ENNReal.mul_inv_cancel h0 htop]

/-- **The size-biased row vanishes at a production all of whose references have `𝔥 = 0`**;
in particular at every terminal production. -/
theorem sizeBiased_eq_zero_of_forall_mem_support (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    {p : G.Production R} (hp : ∀ S ∈ (G.mult R p).support, 𝔥 S = 0) :
    Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R = 0 := by
  rw [Finset.sum_eq_zero fun S hS => by rw [hp S hS, mul_zero], mul_zero, ENNReal.zero_div]

/-! ### The decomposition -/

/-- The production charge at `y + 𝔥` adds the references' `𝔥`. -/
theorem prodCharge_add (γ : ∀ R, G.Production R → ℝ≥0) (y 𝔥 : V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    G.prodCharge γ (y + 𝔥) p =
      G.prodCharge γ y p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S := by
  simp only [prodCharge, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]

/-- **The stop–escape decomposition**: at a positive charge, a law of finite expected charge and a
finite harmonic `𝔥` of its mean matrix, at `x = Γ̄^γ_Q + 𝔥` and every rule,
`sp^x_p = (1 − esc(R))·rd(Q)_p + esc(R)·Q(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R)`, with `rd(Q)` the exact
read-off of `Q` and `esc` the escape probability of the spine at `x`. -/
theorem lawFamily_eq_stop_add_escape (hγ : G.IsPositiveCharge γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) (R : V) (p : G.Production R) :
    G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥) R p =
      (1 - G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
          (G.expectedCharge γ Q.rows + 𝔥) R) * G.chartInv γ Q R p +
        G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
          (G.expectedCharge γ Q.rows + 𝔥) R *
          (Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R) := by
  set x := G.expectedCharge γ Q.rows + 𝔥
  set a := ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S
  rw [one_sub_escapeProbability_lawFamily_expectedCharge_add hγ hΓ hh hfin,
    escapeProbability_lawFamily_expectedCharge_add hγ hΓ hh hfin,
    ← lawFamily_first_eq_mul_chartInv hγ hΓ, lawFamily_apply, prodCharge_add, mul_add,
    ENNReal.add_div, ProperLaw.rows_apply]
  congr 1
  by_cases h0 : 𝔥 R = 0
  · have hzero : Q.rows R p * a = 0 := by
      have h := tsum_mul_sum_mult_eq_of_isHarmonic hh R
      rw [h0] at h
      exact ENNReal.tsum_eq_zero.mp h p
    rw [ProperLaw.rows_apply] at hzero
    rw [hzero, ENNReal.zero_div, h0, ENNReal.zero_div, zero_mul]
  · simp only [div_eq_mul_inv]
    calc Q.productionLaw R p * a * (x R)⁻¹
        = Q.productionLaw R p * a * (x R)⁻¹ * (𝔥 R * (𝔥 R)⁻¹) := by
          rw [ENNReal.mul_inv_cancel h0 (hfin R), mul_one]
      _ = 𝔥 R * (x R)⁻¹ * (Q.productionLaw R p * a * (𝔥 R)⁻¹) := by ring

/-- **Where `𝔥(R) = 0` the shares are the exact read-off** at `R`. Here `γ` is a positive charge,
the expected charge of `Q` is finite, and `𝔥` is finite and harmonic under the mean matrix of `Q`.
-/
theorem lawFamily_expectedCharge_add_eq_chartInv (hγ : G.IsPositiveCharge γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) {R : V} (h0 : 𝔥 R = 0) (p : G.Production R) :
    G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥) R p = G.chartInv γ Q R p := by
  rw [lawFamily_eq_stop_add_escape hγ hΓ hh hfin,
    escapeProbability_lawFamily_expectedCharge_add hγ hΓ hh hfin, h0, ENNReal.zero_div,
    tsub_zero, one_mul, zero_mul, add_zero]

/-- **A harmonic function vanishing at a rule vanishes at every rule it references**, for the mean
matrix of a strictly positive law. -/
theorem eq_zero_of_isHarmonic_of_refs (hQ : IsPositiveLaw Q)
    (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥) {R S : V} (h0 : 𝔥 R = 0) (hRS : G.Refs R S) :
    𝔥 S = 0 := by
  have h := congrFun hh R
  rw [h0, NonnegKernel.smul_apply] at h
  have hS := ENNReal.tsum_eq_zero.mp h S
  exact (mul_eq_zero.mp hS).resolve_left ((meanMatrix_ne_zero_iff_refs hQ R S).mpr hRS)

/-! ### Under a charge floor -/

/-- **Under a charge floor the slice point is the least fixed point** of its family. Here the slice
point is `Γ̄^γ_Q + 𝔥`, the expected charge `Γ̄^γ_Q` of the law `Q` is finite, and `𝔥` is finite and
harmonic for the mean matrix of `Q`. -/
theorem chargedLfp_lawFamily_expectedCharge_add (hfl : G.HasChargeFloor γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows)
    (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥) (hfin : ∀ R, 𝔥 R ≠ ⊤) :
    G.chargedLfp γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) =
      G.expectedCharge γ Q.rows + 𝔥 := by
  obtain ⟨hs, hm, -⟩ := isSolvedCharge_lawFamily_expectedCharge_add
    hfl.hasPerRuleChargeFloor.isPositiveCharge hΓ hh hfin
  exact (eq_chargedLfp_of_hasChargeFloor hfl (fun R => (hm R).le) hs).symm

/-- **Under a charge floor `rtr(sp)` is the exact read-off of `Q`** at the slice point `Γ̄^γ_Q + 𝔥`,
with `sp` the family there of a law `Q` of finite expected charge and `𝔥` a finite harmonic function
of its mean matrix. -/
theorem readOffPricedLaw_lawFamily_expectedCharge_add (hfl : G.HasChargeFloor γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) :
    G.readOffPricedLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) =
      G.chartInv γ Q := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  funext R p
  rw [readOffPricedLaw, chargedLfp_lawFamily_expectedCharge_add hfl hΓ hh hfin,
    (isSolvedCharge_lawFamily_expectedCharge_add hγ hΓ hh hfin).2.2.1]
  rfl

/-- **The stop–escape decomposition under a charge floor**, with `rtr(sp)`:
`sp_p = (1 − esc(R))·rtr(sp)_p + esc(R)·Q(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R)` at every rule. Here `sp` is the
family of the law `Q` at `Γ̄^γ_Q + 𝔥`, the expected charge of `Q` is finite, and `𝔥` is finite and
harmonic for the mean matrix of `Q`. -/
theorem lawFamily_eq_stop_add_escape_of_hasChargeFloor (hfl : G.HasChargeFloor γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) (R : V) (p : G.Production R) :
    G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥) R p =
      (1 - G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
          (G.expectedCharge γ Q.rows + 𝔥) R) *
          G.readOffPricedLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) R p +
        G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
          (G.expectedCharge γ Q.rows + 𝔥) R *
          (Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R) := by
  rw [readOffPricedLaw_lawFamily_expectedCharge_add hfl hΓ hh hfin]
  exact lawFamily_eq_stop_add_escape hfl.hasPerRuleChargeFloor.isPositiveCharge hΓ hh hfin R p

/-- **The size-biased row is linear in the escape direction**: for a family `𝔥_i` of functions
harmonic for the mean matrix of a row function `Q`, at a rule where `Σ_i 𝔥_i(R) < ∞`, the
size-biased row at `Σ_i 𝔥_i` is `Σ_i (𝔥_i(R)/Σ_j 𝔥_j(R))` times the size-biased row at `𝔥_i`. -/
theorem sizeBiased_tsum_eq {Q : ∀ R, G.Production R → ℝ≥0∞} {ι : Type*} (𝔥 : ι → V → ℝ≥0∞)
    (hh : ∀ i, (G.meanMatrix Q).IsHarmonic (𝔥 i)) {R : V} (htop : ∑' i, 𝔥 i R ≠ ⊤)
    (p : G.Production R) :
    Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * ∑' i, 𝔥 i S) /
        ∑' i, 𝔥 i R =
      ∑' i, (𝔥 i R / ∑' j, 𝔥 j R) *
        (Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) / 𝔥 i R) := by
  set H := ∑' j, 𝔥 j R
  have hterm : ∀ i, (𝔥 i R / H) *
      (Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) / 𝔥 i R) =
      Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) / H := by
    intro i
    by_cases hi : 𝔥 i R = 0
    · have hz : Q R p * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S = 0 := by
        have h := tsum_mul_sum_mult_eq_of_isHarmonic (hh i) R
        rw [hi] at h
        exact ENNReal.tsum_eq_zero.mp h p
      rw [hz, hi, ENNReal.zero_div, ENNReal.zero_div, zero_mul]
    · have hit : 𝔥 i R ≠ ⊤ := ne_top_of_le_ne_top htop (ENNReal.le_tsum (f := fun j => 𝔥 j R) i)
      simp only [div_eq_mul_inv]
      calc 𝔥 i R * H⁻¹ *
            (Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) * (𝔥 i R)⁻¹)
          = Q R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 i S) * H⁻¹ *
              (𝔥 i R * (𝔥 i R)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hi hit, mul_one]
  rw [tsum_congr hterm]
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  congr 2
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ENNReal.tsum_mul_left]

/-- **The law stays `Q` along the ray**: at a positive charge, a law of finite expected charge and a
finite harmonic `𝔥`, the pricing output of the family at `Γ̄^γ_Q + c·𝔥` is `Q` for every finite
`c`. -/
theorem pricingOutput_lawFamily_expectedCharge_add_smul (hγ : G.IsPositiveCharge γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) (c : ℝ≥0) :
    G.pricingOutput γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥))
      (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) = Q.rows :=
  (isSolvedCharge_lawFamily_expectedCharge_add hγ hΓ (NonnegKernel.IsHarmonic.const_smul hh _)
    fun R => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin R)).2.2.1

/-- **Where `𝔥(R) = 0` the shares along the ray are the exact read-off of `Q`.** Here `γ` is a
positive charge, the expected charge of `Q` is finite, and `𝔥` is finite and harmonic under the mean
matrix of `Q`. -/
theorem lawFamily_expectedCharge_add_smul_eq_chartInv (hγ : G.IsPositiveCharge γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) {R : V} (h0 : 𝔥 R = 0) (c : ℝ≥0) (p : G.Production R) :
    G.lawFamily γ Q (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) R p = G.chartInv γ Q R p :=
  lawFamily_expectedCharge_add_eq_chartInv hγ hΓ (NonnegKernel.IsHarmonic.const_smul hh _)
    (fun S => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin S))
    (by rw [Pi.smul_apply, h0, smul_zero]) p

/-- **The point `Γ̄^γ_Q + c·𝔥` diverges along the ray**: for a law `Q` and any vector `𝔥`, at a rule
`R` where `𝔥(R) ≠ 0` its value tends to `∞` as `c → ∞`. -/
theorem tendsto_expectedCharge_add_smul (Q : G.ProperLaw) {R : V} (h0 : 𝔥 R ≠ 0) :
    Tendsto (fun c : ℝ≥0 => (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) R) atTop (𝓝 ⊤) := by
  have hc : Tendsto (fun c : ℝ≥0 => (c : ℝ≥0∞)) atTop (𝓝 ⊤) := ENNReal.tendsto_coe_nhds_top.mpr
    tendsto_id
  have h := (ENNReal.Tendsto.mul_const (b := 𝔥 R) hc (Or.inl ENNReal.top_ne_zero)).const_add
    (G.expectedCharge γ Q.rows R)
  rw [ENNReal.top_mul h0, add_top] at h
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h

/-- **Along the ray the shares tend to the size-biased row** where `𝔥(R) ≠ 0`: at every charge,
for a law of finite expected charge and a finite `𝔥`, as `c → ∞`,
`sp^{Γ̄^γ_Q + c𝔥}_p → Q(p|R)Σ_S c_p(S)𝔥(S)/𝔥(R)` at every production of `R`. -/
theorem tendsto_lawFamily_expectedCharge_add_smul
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hfin : ∀ R, 𝔥 R ≠ ⊤) {R : V} (h0 : 𝔥 R ≠ 0)
    (p : G.Production R) :
    Tendsto (fun c : ℝ≥0 => G.lawFamily γ Q (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) R p)
      atTop (𝓝 (Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R)) := by
  have key : ∀ q A a Y h c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ →
      q * (A + c * a) / (Y + c * h) = q * (A * c⁻¹ + a) / (Y * c⁻¹ + h) := by
    intro q A a Y h c hc0 hct
    rw [← ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr hct)
      (ENNReal.inv_ne_top.mpr hc0)]
    congr 1
    · rw [show q * (A + c * a) * c⁻¹ = q * (A * c⁻¹ + a * (c * c⁻¹)) by ring,
        ENNReal.mul_inv_cancel hc0 hct, mul_one]
    · rw [show (Y + c * h) * c⁻¹ = Y * c⁻¹ + h * (c * c⁻¹) by ring,
        ENNReal.mul_inv_cancel hc0 hct, mul_one]
  set A := G.prodCharge γ (G.expectedCharge γ Q.rows) p
  set a := ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S
  set Y := G.expectedCharge γ Q.rows R
  set q := Q.rows R p
  have hA : A ≠ ⊤ := prodCharge_ne_top γ hΓ p
  have hY : Y ≠ ⊤ := hΓ R
  have hq : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p)
  have hform : ∀ c : ℝ≥0, 0 < c →
      G.lawFamily γ Q (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) R p =
        q * (A * (c : ℝ≥0∞)⁻¹ + a) / (Y * (c : ℝ≥0∞)⁻¹ + 𝔥 R) := by
    intro c hc
    have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
    have hsum : ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * ((c : ℝ≥0∞) • 𝔥) S =
        (c : ℝ≥0∞) * a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [lawFamily_apply, prodCharge_add, hsum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← ProperLaw.rows_apply]
    exact key _ _ _ _ _ _ hc0 ENNReal.coe_ne_top
  have hinv : Tendsto (fun c : ℝ≥0 => ((c : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
    have hc : Tendsto (fun c : ℝ≥0 => (c : ℝ≥0∞)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_coe_nhds_top.mpr tendsto_id
    simpa using tendsto_inv_iff.mpr hc
  have hnum : Tendsto (fun c : ℝ≥0 => q * (A * (c : ℝ≥0∞)⁻¹ + a)) atTop (𝓝 (q * a)) := by
    have h1 := (ENNReal.Tendsto.const_mul hinv (Or.inr hA)).add_const a
    rw [mul_zero, zero_add] at h1
    exact ENNReal.Tendsto.const_mul h1 (Or.inr hq)
  have hden : Tendsto (fun c : ℝ≥0 => Y * (c : ℝ≥0∞)⁻¹ + 𝔥 R) atTop (𝓝 (𝔥 R)) := by
    have h1 := (ENNReal.Tendsto.const_mul hinv (Or.inr hY)).add_const (𝔥 R)
    rwa [mul_zero, zero_add] at h1
  have hlim := ENNReal.Tendsto.div hnum (Or.inr h0) hden (Or.inl (hfin R))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  exact (hform c hc).symm

/-- **The rays**: at a positive charge, a law of finite expected charge and a finite harmonic `𝔥`,
along `x_c = Γ̄^γ_Q + c·𝔥`, `c → ∞`: the shares tend to the size-biased row at every rule with
`𝔥(R) ≠ 0`, equal the exact read-off of `Q` at every rule with `𝔥(R) = 0`, the pricing output at
`x_c` is `Q` for every `c`, and `x_c(R) → ∞` where `𝔥(R) ≠ 0`. -/
theorem rays_lawFamily_expectedCharge_add_smul (hγ : G.IsPositiveCharge γ)
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥)
    (hfin : ∀ R, 𝔥 R ≠ ⊤) :
    (∀ R, 𝔥 R ≠ 0 → ∀ p : G.Production R,
      Tendsto (fun c : ℝ≥0 => G.lawFamily γ Q (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) R p)
        atTop
        (𝓝 (Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) / 𝔥 R))) ∧
      (∀ R, 𝔥 R = 0 → ∀ (c : ℝ≥0) (p : G.Production R),
        G.lawFamily γ Q (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) R p =
          G.chartInv γ Q R p) ∧
      (∀ c : ℝ≥0, G.pricingOutput γ (G.lawFamily γ Q
        (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥))
          (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) = Q.rows) ∧
      ∀ R, 𝔥 R ≠ 0 →
        Tendsto (fun c : ℝ≥0 => (G.expectedCharge γ Q.rows + (c : ℝ≥0∞) • 𝔥) R) atTop
          (𝓝 ⊤) :=
  ⟨fun _ h0 p => tendsto_lawFamily_expectedCharge_add_smul hΓ hfin h0 p,
    fun _ h0 c p => lawFamily_expectedCharge_add_smul_eq_chartInv hγ hΓ hh hfin h0 c p,
    pricingOutput_lawFamily_expectedCharge_add_smul hγ hΓ hh hfin,
    fun _ h0 => tendsto_expectedCharge_add_smul Q h0⟩

end CountableSkeleton

end PricedGrammars

end

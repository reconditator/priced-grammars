/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Countable.ProductiveRestriction
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.ComputableHarmonicPart
import PricedGrammars.Countable.PhantomShare

/-!
# The harmonic part on the productive restriction

At a vector that is `∞` at every rule that is not productive, the pricing output of a countable
skeleton at a productive rule puts zero on every production that references a rule that is not
productive, and agrees with the pricing output of the productive restriction on the others. Hence
the mean matrix from a productive rule lives on the productive rules and is the restriction's, its
powers applied to the vector are the restriction's, and the harmonic part at a productive rule is
the harmonic part of the productive restriction there. At unnormalised shares of share scale at most
one at every rule, the least fixed point is such a vector under a charge floor, and also on finitely
many rules at a positive charge with the positive rule floor (RF), with no charge floor: then the
least fixed point of the restriction is the least fixed point of the skeleton read on the productive
rules. The exactness of a profile is therefore a question about the restriction, and one criterion
follows with no assumption that the skeleton is productive: under a charge floor, a least fixed
point bounded over the productive rules is exact.

## Main results

* `CountableSkeleton.chargedLfp_eq_top_of_nonProductiveScale_of_finite` — on finitely many rules,
  at a positive charge and unnormalised shares of share scale at most one at the rules that are not
  productive (nothing asked at the others), under (RF) the least fixed point is `∞` at every rule
  that is not productive; no charge floor.
* `CountableSkeleton.eq_top_of_isSupersolution_of_not_isProductive_of_finite`,
  `CountableSkeleton.chargedLfp_eq_top_of_not_isProductive_of_finite` — at share scale at most one
  at every rule: on finitely many rules, at a positive charge and unnormalised shares, a
  supersolution positive at every rule that is not productive is `∞` there, and the least fixed
  point under (RF) is `∞` there.
* `CountableSkeleton.pow_smul_comp_productiveRestriction`,
  `CountableSkeleton.harmonicPart_productiveRestriction` — at a vector `∞` off the productive
  rules, the powers of the mean matrix applied to any vector, and the harmonic part, at a productive
  rule are those of the productive restriction; any charge, any shares.
* `CountableSkeleton.chargedLfp_productiveRestriction` — when the least fixed point is `∞` off the
  productive rules, the restriction's least fixed point is its restriction.
* `CountableSkeleton.tendsto_meanMatrix_pow_smul_of_iSup_ne_top`,
  `CountableSkeleton.isExactProfile_of_iSup_ne_top` — under a charge floor, at unnormalised shares
  of share scale at most one at every rule, a least fixed point bounded over the productive rules
  has `M^n x → 0` at every rule and is exact.

## Modeling decisions

* The productive restriction and the restricted charge, shares and vector are those of
  `CountableSkeleton.productiveRestriction`: composition with the two inclusions, no row rescaled.
* A production with a reference at `∞` has production charge `∞` and pricing output `0`; a rule that
  is not productive has pricing output `0` on every production (`a / ∞ = 0`). No hypothesis on the
  shares is needed for the transfer statements.

## Scope

* Nothing is said here about laws, derivations or heights on the restriction.
* On finitely many rules (RF) enters only to make the least fixed point positive at the rules that
  are not productive; whether it can be dropped there is not decided here.

## Tags

countable skeleton, productive restriction, harmonic part, exact profile, mean matrix
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The rules that are not productive -/

/-- **On finitely many rules the least fixed point is `∞` at every rule that is not productive**, at
a positive charge and unnormalised shares of share scale at most one at the rules that are not
productive, with the positive rule floor (RF); no charge floor, nothing asked of the shares at the
productive rules. -/
theorem chargedLfp_eq_top_of_nonProductiveScale_of_finite [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) (hrf : G.HasPositiveRuleFloor γ m)
    {R : V} (hR : ¬ G.IsProductive R) : G.chargedLfp γ m R = ⊤ :=
  eq_top_of_isSupersolution_of_nonProductiveScale_of_finite hγ hm hs
    (chargedPhiAtShares_chargedLfp γ m).le (fun S _ ↦ chargedLfp_pos hrf S) hR

/-- **On finitely many rules a supersolution is `∞` at every rule that is not productive**, at a
positive charge and unnormalised shares of share scale at most one at every rule, when it is
positive there; no charge floor. At the least value among those rules every production gains a
positive charge over it. -/
theorem eq_top_of_isSupersolution_of_not_isProductive_of_finite [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, G.shareScale m R ≤ 1) {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y)
    (hpos : ∀ S, ¬ G.IsProductive S → 0 < y S) {R₁ : V} (hR₁ : ¬ G.IsProductive R₁) :
    y R₁ = ⊤ :=
  eq_top_of_isSupersolution_of_nonProductiveScale_of_finite hγ hm (fun R _ => hs R) hy hpos hR₁

/-- **On finitely many rules the least fixed point is `∞` at every rule that is not productive**, at
a positive charge and unnormalised shares of share scale at most one at every rule, with the
positive rule floor (RF); no charge floor. -/
theorem chargedLfp_eq_top_of_not_isProductive_of_finite [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, G.shareScale m R ≤ 1) (hrf : G.HasPositiveRuleFloor γ m) {R : V}
    (hR : ¬ G.IsProductive R) : G.chargedLfp γ m R = ⊤ :=
  chargedLfp_eq_top_of_nonProductiveScale_of_finite hγ hm (fun R _ => hs R) hrf hR

/-! ### The pricing output, the mean matrix and the harmonic part on the restriction -/

/-- **The pricing output of the productive restriction** is the skeleton's pricing output on the
productions it keeps; any charge, shares and vector. -/
theorem pricingOutput_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : {R : V // G.IsProductive R})
    (p : G.productiveRestriction.Production R) :
    G.productiveRestriction.pricingOutput (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
      (fun S ↦ x S.1) R p = G.pricingOutput γ m x R.1 p.1 := by
  rw [pricingOutput_apply, pricingOutput_apply, prodCharge_productiveRestriction]

/-- At a vector `∞` at every rule that is not productive, a production with a reference to such a
rule has pricing output `0`. -/
theorem pricingOutput_eq_zero_of_mult_ne_zero (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤)
    {R S : V} {p : G.Production R} (hS : G.mult R p S ≠ 0) (hSp : ¬ G.IsProductive S) :
    G.pricingOutput γ m x R p = 0 := by
  have htop : G.prodCharge γ x p = ⊤ :=
    top_le_iff.1 ((hx S hSp).symm.trans_le (le_add_self.trans (add_le_prodCharge γ x hS)))
  rw [pricingOutput_apply, htop, ENNReal.div_top]

/-- **The mean matrix of the productive restriction** at the restricted vector is the skeleton's
between productive rules, at a vector `∞` at every rule that is not productive. -/
theorem meanMatrix_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤)
    (R S : {R : V // G.IsProductive R}) :
    G.productiveRestriction.meanMatrix (G.productiveRestriction.pricingOutput
      (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) (fun S ↦ x S.1)) R S =
      G.meanMatrix (G.pricingOutput γ m x) R.1 S.1 := by
  rw [meanMatrix_apply, meanMatrix_apply]
  simp only [pricingOutput_productiveRestriction, productiveRestriction_mult_apply]
  refine tsum_subtype_eq_of_support_subset
    (s := {p : G.Production R.1 | ∀ S, G.mult R.1 p S ≠ 0 → G.IsProductive S})
    (f := fun p ↦ G.pricingOutput γ m x R.1 p * (G.mult R.1 p S.1 : ℝ≥0∞)) fun p hp T hT ↦ ?_
  by_contra hTp
  exact hp (by
    simp only [pricingOutput_eq_zero_of_mult_ne_zero γ m hx hT hTp, zero_mul])

/-- **The powers of the mean matrix on the productive restriction, applied to any vector**: at a
vector `x` that is `∞` at every rule that is not productive, the `n`-th power of the mean matrix of
the pricing output at `x`, applied to a vector `v`, at a productive rule is the restriction's
applied to the restricted `v`. -/
theorem pow_smul_comp_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤)
    (v : V → ℝ≥0∞) (n : ℕ) (R : {R : V // G.IsProductive R}) :
    (G.productiveRestriction.meanMatrix (G.productiveRestriction.pricingOutput
      (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) (fun S ↦ x S.1)) ^ n • fun S ↦ v S.1) R =
      (G.meanMatrix (G.pricingOutput γ m x) ^ n • v) R.1 := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, pow_succ', mul_smul, NonnegKernel.smul_apply,
      NonnegKernel.smul_apply]
    simp only [meanMatrix_productiveRestriction γ m hx, ih]
    refine tsum_subtype_eq_of_support_subset (s := {S : V | G.IsProductive S})
      (f := fun S ↦ G.meanMatrix (G.pricingOutput γ m x) R.1 S *
        (G.meanMatrix (G.pricingOutput γ m x) ^ n • v) S) fun S hS ↦ ?_
    by_contra hSp
    exact hS (by
      simp only [meanMatrix_pricingOutput_eq_zero R.1 (hx S hSp), zero_mul])

/-- **The harmonic part on the productive restriction**: at a vector `∞` at every rule that is not
productive, the harmonic part at a productive rule is the harmonic part of the productive
restriction there, at the restricted charge, shares and vector; any charge and shares. Off the
productive rules it is `0` (`CountableSkeleton.harmonicPart_eq_zero_of_not_isProductive`). -/
theorem harmonicPart_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤)
    (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.harmonicPart (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
      (fun S ↦ x S.1) R = G.harmonicPart γ m x R.1 := by
  rw [harmonicPart_apply, harmonicPart_apply]
  exact iInf_congr fun n => pow_smul_comp_productiveRestriction γ m hx _ n R

/-- **The least fixed point of the productive restriction** is the skeleton's read on the productive
rules, when the skeleton's least fixed point is `∞` at every rule that is not productive; any
charge and shares. -/
theorem chargedLfp_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞)
    (hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ m S = ⊤) :
    G.productiveRestriction.chargedLfp (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) =
      fun S ↦ G.chargedLfp γ m S.1 := by
  have h0 : ∀ x : V → ℝ≥0∞, (∀ S, ¬ G.IsProductive S → x S = ⊤) → ∀ R,
      ∀ p ∉ {p : G.Production R | ∀ S, G.mult R p S ≠ 0 → G.IsProductive S},
        m R p / G.prodCharge γ x p = 0 := fun x hx R p hp ↦ by
    obtain ⟨S, hS, hSn⟩ : ∃ S, G.mult R p S ≠ 0 ∧ ¬ G.IsProductive S := by
      by_contra h
      push Not at h
      exact hp h
    have htop : G.prodCharge γ x p = ⊤ := (isPhantom_iff (γ := γ) x p).2 ⟨S, hS, hx S hSn⟩
    simp [htop]
  exact chargedLfp_setRestriction (P := {R | G.IsProductive R}) (fun _ _ _ hp ↦ hp) γ m
    (fun R _ ↦ h0 _ hx R) fun x hx' R _ ↦ h0 x hx' R

/-! ### Exactness with no productive skeleton -/

/-- **`M^n x → 0` for a least fixed point bounded on the productive rules**, under a charge floor,
at unnormalised shares of share scale at most one at every rule; no productive skeleton. At a rule
that is not productive the powers vanish from the first on; at a productive rule they are the
restriction's, whose least fixed point is a bounded solved charge. -/
theorem tendsto_meanMatrix_pow_smul_of_iSup_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hs : ∀ R, G.shareScale m R ≤ 1)
    (hb : ⨆ R : {R : V // G.IsProductive R}, G.chargedLfp γ m R.1 ≠ ⊤) (R : V) :
    Tendsto (fun n => (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ n •
      G.chargedLfp γ m) R) atTop (𝓝 0) := by
  have hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ m S = ⊤ := fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hm hfl hs).2 hS
  by_cases hR : G.IsProductive R
  · set H := G.productiveRestriction
    set γ' : ∀ R, H.Production R → ℝ≥0 := fun R p ↦ γ R.1 p.1
    set m' : ∀ R, H.Production R → ℝ≥0∞ := fun R p ↦ m R.1 p.1
    have hz := chargedLfp_productiveRestriction γ m hx
    have hfl' : H.HasChargeFloor γ' := by
      obtain ⟨c, hc, h⟩ := hfl
      exact ⟨c, hc, fun R p ↦ h R.1 p.1⟩
    have hs' : ∀ R, H.shareScale m' R ≤ 1 := fun R ↦
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (hs R.1)
    have hsol : H.IsSolvedCharge γ' m' (fun S ↦ G.chargedLfp γ m S.1) := by
      refine ⟨fun S ↦ ?_, fun S ↦ chargedLfp_ne_top_of_isProductive γ hm S.2, ?_⟩
      · exact ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).trans_le
          ((leastCharge_le_chargedPhiAtShares γ (hs S.1) _).trans_eq
            (congrFun (chargedPhiAtShares_chargedLfp γ m) S.1))
      · rw [← hz]; exact chargedPhiAtShares_chargedLfp γ' m'
    have hc := meanMatrix_smul_le_of_isSolvedCharge hsol hs' hb
    have ht := NonnegKernel.tendsto_pow_smul_zero_of_le_smul
      (one_sub_leastCharge_div_lt_one hfl' hb) hc hsol.ne_top ⟨R, hR⟩
    refine ht.congr fun n => ?_
    exact pow_smul_comp_productiveRestriction γ m hx _ n ⟨R, hR⟩
  · refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ', mul_smul, NonnegKernel.smul_apply]
    refine ENNReal.tsum_eq_zero.mpr fun S => ?_
    rw [meanMatrix_apply, ENNReal.tsum_eq_zero.mpr fun p => by
      rw [pricingOutput_eq_zero_of_not_isProductive γ m hx hR p, zero_mul], zero_mul]

/-- **A least fixed point bounded on the productive rules is exact**, under a charge floor, at
unnormalised shares of share scale at most one at every rule; no productive skeleton. -/
theorem isExactProfile_of_iSup_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hs : ∀ R, G.shareScale m R ≤ 1)
    (hb : ⨆ R : {R : V // G.IsProductive R}, G.chargedLfp γ m R.1 ≠ ⊤) :
    G.IsExactProfile γ m := by
  refine (isExactProfile_iff γ m).mpr (funext fun R => le_antisymm ?_ zero_le)
  rw [Pi.zero_apply, harmonicPart_apply]
  exact ge_of_tendsto' (tendsto_meanMatrix_pow_smul_of_iSup_ne_top hm hfl hs hb R)
    fun n => iInf_le _ n

end CountableSkeleton

end PricedGrammars

end

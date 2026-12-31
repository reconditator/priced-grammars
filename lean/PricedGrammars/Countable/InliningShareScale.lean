/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Countable.ExactnessTest
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.InliningDerivations
import PricedGrammars.Countable.InliningMeans
import PricedGrammars.Countable.NamedLaw
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# A core rule's share scale

At a positive charge and a solved charge `x` of a share profile `m`, the pricing output `P = P_x`
has a block law `P^{V₀}` at a set `V₀` of rules; where it has row mass one at every core rule (on a
productive skeleton, under a charge floor at the least fixed point of a share profile,
`rowMass_pricingOutput_chargedLfp_eq_one`), the reduced profile is the family of the inlined law at
`x|_{V₀}` and the inlined grammar carries the share scale identity
`d^{V₀} + M^{V₀} x|_{V₀} = ms^{V₀} ⊙ x|_{V₀}`. The core rule's share scale is in `(0, 1]`, its
deficit times `x(R)` is the harmonic part of `x` under the taboo kernel of `M_x` at `V₀` (the
spine's escape before the core rule set), and the deficit is at most the unfinished mass of the
root-choice law.

## Main results

* `CountableSkeleton.extinctionVector_apply_le_rowMass` — for a law, the finishing probabilities are
  at most the row mass at any set `V₀`.
* `CountableSkeleton.rowMass_pricingOutput_chargedLfp_eq_one` — productive skeleton, share profile,
  charge floor: at the least fixed point, the priced law's block law has row mass one at every rule.
* `CountableSkeleton.coreShareScale_mul_eq` — solved charge with row mass one on `V₀`:
  `ms^{V₀}_R·x(R) = d^{V₀}(R) + (M^{V₀} x|_{V₀})(R)`.
* `CountableSkeleton.coreShareScale_le_one`, `CountableSkeleton.coreShareScale_pos` — closed share
  profile (for the upper bound), positive charge, solved charge, row mass one: `0 < ms^{V₀}_R ≤ 1`.
* `CountableSkeleton.coreShareScaleDeficit_mul_eq_harmonicPart` — under the same hypotheses,
  `(1 − ms^{V₀}_R)·x(R)` is the harmonic part of `x` under `taboo M_x V₀` at `R`.
* `CountableSkeleton.harmonicPart_taboo_div_le_unfinishedMass` — closed share profile, solved
  charge, no row-mass hypothesis: that escape divided by `x(R)` is at most the root-choice law's
  unfinished mass.
* `CountableSkeleton.coreShareScaleDeficit_le_unfinishedMass`,
  `CountableSkeleton.one_le_coreShareScale_add_unfinishedMass` — `1 − ms^{V₀}_R ≤ em^sp_{V₀}(R)`, at
  a closed share profile, a positive charge and a solved charge whose priced law has row mass one on
  `V₀`.
* `CountableSkeleton.isSolvedPair_reducedProfile`,
  `CountableSkeleton.eq_of_isSolvedCharge_reducedProfile`,
  `CountableSkeleton.realRadius_firstEntranceKernel_lt_one` — share profile, positive charge, solved
  charge, row mass one: `x|_{V₀}` is a solved charge of the reduced pricing with output `P^{V₀}`,
  the only one on a finite `V₀`, and `M^{V₀}` has spectral radius below one.
* `CountableSkeleton.coreShareScale_eq_one_of_harmonicPart_eq_zero` — closed share profile, positive
charge, solved charge, row mass one: where `𝔥` vanishes at a core rule, the core rule's share scale
is one.
* `CountableSkeleton.harmonicPart_eq_potential_firstEntranceKernel`,
  `CountableSkeleton.harmonicPart_eq_zero_of_coreShareScale_eq_one` — finite `V₀`, share profile,
  positive charge, solved charge, row mass one:
  `𝔥|_{V₀} = Σ_n (M^{V₀})^n ((1 − ms^{V₀}) ⊙ x|_{V₀})`, so share scale one at every core rule
  gives `𝔥 = 0` on `V₀` (`CountableSkeleton.harmonicPart_firstEntranceKernel_eq_zero`: `M^{V₀}`
  leaves no harmonic part).

## Modeling decisions

* **Row mass one as a hypothesis.** The identities on the inlined grammar need the priced law's
  pieces cut at `V₀` to close at every core rule;
on a productive skeleton it holds under a charge floor at a share profile's
least fixed point and is a hypothesis elsewhere.
* **The deficit through a product.** The deficit identity is stated as `(1 − ms)·x(R) = 𝔥_{V₀}(R)`,
  with `x(R)` finite and positive, and the bound against the unfinished mass also as
  `1 ≤ ms + em^sp`, with no truncated subtraction.

## Scope

The equivalence of share scale one on `V₀` with `𝔥 ≡ 0` everywhere at an irreducible mean matrix,
and the matrix forms `ρ(diag(ms)^{-1}M^{V₀}) < 1`, `ρ(M^{V₀}) ≤ 1 − γ_min/max x` and
`x|_{V₀} = (diag ms − M^{V₀})^{-1}d^{V₀}`, are not stated. The deficit bound is not proved without
row mass one of the priced law on `V₀`.

## Tags

countable skeleton, core rule set, share scale, deficit, spine, escape, root-choice law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} (V₀ : Set V)

/-! ### Row mass against finishing -/

/-- **A law finishes no more often than its pieces cut at `V₀` close**: the finishing probabilities
of `G`
are at most the row mass at `V₀`, for a law. -/
theorem extinctionVector_apply_le_rowMass (Q : G.ProperLaw) (R : V) :
    G.extinctionVector Q.rows R ≤ G.rowMass Q.rows V₀ R := by
  classical
  rw [rowMass_eq_extinctionVector]
  refine extinctionVector_le_of_generatingMap_le (fun T => ?_) R
  have hq1 := extinctionVector_le_one (Q.toKilledRegion V₀)
  conv_rhs => rw [← generatingMap_extinctionVector (G := G.killedRegion V₀)]
  rw [generatingMap_apply, generatingMap_apply]
  refine ENNReal.tsum_le_tsum fun p => mul_le_mul_right ?_ _
  rw [← Finsupp.prod_filter_mul_prod_filter_not (fun S => S ∉ V₀)]
  refine mul_le_of_le_one_right' ?_
  exact Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (hq1 S)

/-- **Under a charge floor the priced law's pieces close at every core rule set**: on a
productive skeleton, at a share profile and its least fixed point, the block law of the pricing
output has row mass one at every rule. -/
theorem rowMass_pricingOutput_chargedLfp_eq_one {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive) (hm : G.IsShareProfile m)
    (hfl : G.HasChargeFloor γ) (R : V) :
    G.rowMass (G.pricingOutput γ m (G.chargedLfp γ m)) V₀ R = 1 := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hfin := (safe_pricing_finishing_of_hasChargeFloor hG hm hfl).2.2.2.2
  refine le_antisymm (rowMass_le_one hx.pricedLaw V₀ R) ?_
  have := extinctionVector_apply_le_rowMass V₀ hx.pricedLaw R
  rwa [hx.pricedLaw_rows, congrFun hfin R] at this

/-! ### The share scale identity on the inlined grammar -/

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **The share scale identity on the grammar inlined onto `V₀`**: at a solved charge `x` whose
priced law has row mass one at every core rule,
`ms^{V₀}_R · x(R) = d^{V₀}(R) + (M^{V₀} x|_{V₀})(R)`. -/
theorem coreShareScale_mul_eq (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    G.coreShareScale γ m x V₀ R * x R = G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
      ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R := by
  have hrm' : ∀ R : V₀, G.rowMass hx.pricedLaw.rows V₀ R = 1 := hrm
  rw [coreShareScale, ← ENNReal.tsum_mul_right]
  have hterm : ∀ blk : G.Block V₀ R, G.reducedProfile γ m x V₀ R blk * x R =
      G.blockLaw hx.pricedLaw.rows V₀ R blk * G.inlineOntoCharge γ V₀ R blk +
        ∑' S, G.blockLaw hx.pricedLaw.rows V₀ R blk * (G.blockMult V₀ blk S : ℝ≥0∞) * x S := by
    intro blk
    rw [reducedProfile, ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R), mul_add,
      ← ENNReal.tsum_mul_left]
    simp_rw [mul_assoc]
    rfl
  simp_rw [hterm]
  rw [ENNReal.tsum_add, tsum_blockLaw_mul_inlineOntoCharge_eq γ hx.pricedLaw V₀ R (hrm' R),
    ENNReal.tsum_comm, NonnegKernel.smul_apply]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := V₀)]
  · refine tsum_congr fun S => ?_
    rw [ENNReal.tsum_mul_right, tsum_blockLaw_mul_blockMult_eq hx.pricedLaw V₀ R S (hrm' R)]
    rfl
  · intro S hS
    by_contra hV
    refine hS (ENNReal.tsum_eq_zero.mpr fun blk => ?_)
    rw [blockMult_apply_of_notMem V₀ hV, Nat.cast_zero, mul_zero, zero_mul]

/-- At a closed share profile and a positive charge, a solved charge restricted to `V₀` is a
supersolution of the reduced system: `d^{V₀} + M^{V₀} x|_{V₀} ≤ x|_{V₀}`. -/
theorem pieceExpectedCharge_add_firstEntranceKernel_smul_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (R : V₀) :
    G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
      ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R ≤
        x R := by
  refine NonnegKernel.potential_taboo_add_firstEntranceKernel_smul_le _ _ (fun T => ?_) R
  rw [chargePerNode_add_meanMatrix_smul_pricingOutput hγ hx.ne_top, hm T, one_mul]

/-- **A core rule's share scale is at most one**: at a closed share profile, a positive charge
and a solved charge whose priced law has row mass one at every core rule. -/
theorem coreShareScale_le_one (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m)
    (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    G.coreShareScale γ m x V₀ R ≤ 1 := by
  have h := (coreShareScale_mul_eq V₀ hx hrm R).trans_le
    (pieceExpectedCharge_add_firstEntranceKernel_smul_le V₀ hγ hm hx R)
  exact (ENNReal.mul_le_mul_iff_left (hx.pos R).ne' (hx.ne_top R)).mp (by rw [one_mul]; exact h)

/-- **A core rule's share scale is positive**: at a positive charge and a solved charge whose
priced law has row mass one at every core rule. -/
theorem coreShareScale_pos (hγ : G.IsPositiveCharge γ) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    0 < G.coreShareScale γ m x V₀ R := by
  have hb : 0 < G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R := by
    refine (chargePerNode_pos hγ hx.pricedLaw R).trans_le ?_
    rw [pieceExpectedCharge, NonnegKernel.potential_apply]
    exact (le_of_eq (by simp)).trans (ENNReal.le_tsum 0)
  have h := coreShareScale_mul_eq V₀ hx hrm R
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, zero_mul] at h
  exact hb.ne' (le_antisymm (le_self_add.trans h.symm.le) zero_le)

/-- **The deficit is the escape before the core rule set**: at a closed share profile, a
positive charge and a solved charge whose priced law has row mass one at every core rule,
`(1 − ms^{V₀}_R)·x(R)` is the harmonic part at `R` of `x` under the taboo kernel of `M_x` at `V₀`,
the mass of the spine paths that neither stop nor reach a core-rule leaf
(`NonnegKernel.iInf_tsum_doobTransform_pow`). -/
theorem coreShareScaleDeficit_mul_eq_harmonicPart (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    G.coreShareScaleDeficit γ m x V₀ R * x R =
      ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x R := by
  set M := G.meanMatrix (G.pricingOutput γ m x)
  set L := M.taboo V₀
  have hsol : G.chargePerNode γ (G.pricingOutput γ m x) + M • x = x := funext fun T => by
    rw [chargePerNode_add_meanMatrix_smul_pricingOutput hγ hx.ne_top, hm T, one_mul]
  have hexc : L.IsExcessive x := fun T =>
    (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le M V₀) x T).trans
      (le_add_self.trans_eq (congrFun hsol T))
  have hsub : x - L • x = G.chargePerNode γ (G.pricingOutput γ m x) + M • V₀.indicator x := by
    funext T
    have hT := congrFun hsol T
    rw [NonnegKernel.smul_eq_taboo_smul_add_smul_indicator M V₀ x] at hT
    rw [Pi.sub_apply, Pi.add_apply]
    have hLfin : (L • x) T ≠ ⊤ := ne_top_of_le_ne_top (hx.ne_top T) (hexc T)
    rw [← hT]
    simp only [Pi.add_apply]
    rw [add_comm (G.chargePerNode γ _ T), add_assoc, ENNReal.add_sub_cancel_left hLfin]
    exact add_comm _ _
  have hriesz := congrFun (NonnegKernel.potential_sub_add_harmonicPart hexc) R
  rw [Pi.add_apply, hsub, NonnegKernel.potential_taboo_add_smul_indicator_apply] at hriesz
  have key : G.coreShareScale γ m x V₀ R * x R + L.harmonicPart x R = x R := by
    rw [coreShareScale_mul_eq V₀ hx hrm R]
    exact hriesz
  rw [coreShareScaleDeficit, ENNReal.sub_mul fun _ _ => hx.ne_top R, one_mul]
  exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top (hx.ne_top R)
    (le_self_add.trans_eq key)) key.symm

/-! ### The deficit against the root-choice law -/

/-- The references of a production into the rules outside `V₀` carry at most its references. -/
theorem sum_killedRegion_mult_mul_le {R : V} (p : G.Production R) (y : V → ℝ≥0∞) :
    ∑ S ∈ ((G.killedRegion V₀).mult R p).support, ((G.killedRegion V₀).mult R p S : ℝ≥0∞) * y S ≤
      ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S := by
  classical
  refine (Finset.sum_le_sum fun S _ => mul_le_mul_left
    (Nat.cast_le.mpr (G.killedRegion_mult_le V₀ p S)) _).trans
    (Finset.sum_le_sum_of_subset (f := fun S => (G.mult R p S : ℝ≥0∞) * y S) fun S hS => ?_)
  have h := Finsupp.mem_support_iff.mp hS
  exact Finsupp.mem_support_iff.mpr fun h0 => h
    (Nat.eq_zero_of_le_zero (h0 ▸ G.killedRegion_mult_le V₀ p S))

/-- **The spine before the core rule set survives no longer than the root-choice law's cut trees
stay open**: at a closed share profile and a solved charge, for every `n` and rule `R`,
`((taboo M_x V₀)^n x)(R)/x(R) + T_{V₀}^n(0)(R) ≤ 1`, with `T_{V₀}` the tree system of the killed
region at the shares. -/
theorem taboo_pow_smul_div_add_iterate_le_one (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (n : ℕ) (R : V) :
    (((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀) ^ n • x) R / x R +
      ((G.killedRegion V₀).generatingMap m)^[n] 0 R ≤ 1 := by
  rw [← meanMatrix_killedRegion]
  set M := (G.killedRegion V₀).meanMatrix (G.pricingOutput γ m x)
  have ht1 : ∀ k S, ((G.killedRegion V₀).generatingMap m)^[k] 0 S ≤ 1 := fun k S =>
    (iterate_generatingMap_zero_le (G := G.killedRegion V₀) m k S).trans
      (IsClosedShareProfile.extinctionVector_le_one (G := G.killedRegion V₀) hm S)
  induction n generalizing R with
  | zero =>
    rw [pow_zero, one_smul, ENNReal.div_self (hx.pos R).ne' (hx.ne_top R),
      Function.iterate_zero_apply, Pi.zero_apply, add_zero]
  | succ n ih =>
    set u : V → ℝ≥0∞ := fun S => (M ^ n • x) S / x S
    set t := ((G.killedRegion V₀).generatingMap m)^[n] 0
    have hux : ∀ S, (M ^ n • x) S = u S * x S := fun S =>
      (ENNReal.div_mul_cancel (hx.pos S).ne' (hx.ne_top S)).symm
    have hprod : ∀ p : G.Production R,
        G.pricingOutput γ m x R p * (∑ S ∈ ((G.killedRegion V₀).mult R p).support,
            ((G.killedRegion V₀).mult R p S : ℝ≥0∞) * (M ^ n • x) S) / x R +
          m R p * ((G.killedRegion V₀).mult R p).prod (fun S k => t S ^ k) ≤ m R p := by
      intro p
      by_cases hm0 : m R p = 0
      · simp [pricingOutput_apply, hm0]
      set B := ∑ S ∈ ((G.killedRegion V₀).mult R p).support,
        ((G.killedRegion V₀).mult R p S : ℝ≥0∞) * (M ^ n • x) S
      have hfirst : G.pricingOutput γ m x R p * B / x R =
          m R p * (B / G.prodCharge γ x p) := by
        rw [pricingOutput_apply]
        simp only [div_eq_mul_inv]
        calc m R p * x R * (G.prodCharge γ x p)⁻¹ * B * (x R)⁻¹
            = m R p * (B * (G.prodCharge γ x p)⁻¹) * (x R * (x R)⁻¹) := by ring
          _ = m R p * (B * (G.prodCharge γ x p)⁻¹) := by
            rw [ENNReal.mul_inv_cancel (hx.pos R).ne' (hx.ne_top R), mul_one]
      rw [hfirst, ← mul_add]
      refine mul_le_of_le_one_right' ?_
      rcases ((G.killedRegion V₀).mult R p).support.eq_empty_or_nonempty with hemp | hne
      · have hB0 : B = 0 := by
          change ∑ S ∈ ((G.killedRegion V₀).mult R p).support, _ = 0
          rw [hemp, Finset.sum_empty]
        rw [hB0, ENNReal.zero_div, zero_add, Finsupp.prod, hemp, Finset.prod_empty]
      obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_max_image _ u hne
      have hB : B ≤ G.prodCharge γ x p * u S₀ := by
        calc B ≤ ∑ S ∈ ((G.killedRegion V₀).mult R p).support,
              ((G.killedRegion V₀).mult R p S : ℝ≥0∞) * x S * u S₀ := by
              refine Finset.sum_le_sum fun S hS => ?_
              rw [hux, mul_comm (u S), ← mul_assoc]
              exact mul_le_mul_right (hmax S hS) _
          _ = (∑ S ∈ ((G.killedRegion V₀).mult R p).support,
              ((G.killedRegion V₀).mult R p S : ℝ≥0∞) * x S) * u S₀ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ G.prodCharge γ x p * u S₀ :=
              mul_le_mul_left ((sum_killedRegion_mult_mul_le V₀ p x).trans le_add_self) _
      have hprodt : ((G.killedRegion V₀).mult R p).prod (fun S k => t S ^ k) ≤ t S₀ := by
        classical
        rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hS₀]
        refine (mul_le_of_le_one_right' (Finset.prod_le_one' fun S _ =>
          pow_le_one₀ zero_le (ht1 n S))).trans ?_
        exact pow_le_of_le_one zero_le (ht1 n S₀) (Finsupp.mem_support_iff.mp hS₀)
      calc B / G.prodCharge γ x p + ((G.killedRegion V₀).mult R p).prod (fun S k => t S ^ k)
          ≤ u S₀ + t S₀ := add_le_add (ENNReal.div_le_of_le_mul' hB) hprodt
        _ ≤ 1 := ih S₀
    rw [(NonnegKernel.pow_succ_smul M n x).2, meanMatrix_smul_apply, Function.iterate_succ_apply',
      generatingMap_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans (hm R).le
    simpa only [div_eq_mul_inv] using hprod p

/-- **The escape before the core rule set is at most the root-choice law's unfinished mass**: at
a closed share profile and a solved charge, `𝔥_{V₀}(R)/x(R) ≤ em^sp_{V₀}(R)`, with `𝔥_{V₀}` the
harmonic part of `x` under the taboo kernel of `M_x` at `V₀`. -/
theorem harmonicPart_taboo_div_le_unfinishedMass (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (R : V) :
    ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x R / x R ≤
      G.unfinishedMass m V₀ R := by
  have hrm1 : G.rowMass m V₀ R ≤ 1 := by
    rw [rowMass_eq_extinctionVector]
    exact IsClosedShareProfile.extinctionVector_le_one (G := G.killedRegion V₀) hm R
  have hsum : ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x R / x R +
      G.rowMass m V₀ R ≤ 1 := by
    rw [rowMass_eq_extinctionVector, extinctionVector_apply_eq_iSup, ENNReal.add_iSup]
    refine iSup_le fun n => (add_le_add ?_ le_rfl).trans
      (taboo_pow_smul_div_add_iterate_le_one V₀ hx hm n R)
    rw [NonnegKernel.harmonicPart_apply]
    exact ENNReal.div_le_div_right (iInf_le _ n) _
  exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top hrm1) hsum

/-- **The deficit of a core rule's share scale is at most the root-choice law's unfinished mass**:
`1 − ms^{V₀}_R ≤ em^sp_{V₀}(R)`, at a closed share profile, a positive charge and a solved charge
whose priced law has row mass one at every core rule. -/
theorem coreShareScaleDeficit_le_unfinishedMass (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    G.coreShareScaleDeficit γ m x V₀ R ≤ G.unfinishedMass m V₀ R := by
  have h := coreShareScaleDeficit_mul_eq_harmonicPart V₀ hγ hm hx hrm R
  have h' : G.coreShareScaleDeficit γ m x V₀ R =
      ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x R / x R :=
    (ENNReal.eq_div_iff (hx.pos R).ne' (hx.ne_top R)).mpr (by rw [mul_comm]; exact h)
  rw [h']
  exact harmonicPart_taboo_div_le_unfinishedMass V₀ hx hm R

/-- **The deficit with the row mass**: `ms^{V₀}_R + em^sp_{V₀}(R) ≥ 1`, stated without a truncated
subtraction, at a closed share profile, a positive charge and a solved charge whose priced law has
row mass one at every core rule. -/
theorem one_le_coreShareScale_add_unfinishedMass (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    1 ≤ G.coreShareScale γ m x V₀ R + G.unfinishedMass m V₀ R := by
  have h1 := coreShareScale_add_coreShareScaleDeficit
    (coreShareScale_le_one V₀ hγ hm hx hrm R)
  calc (1 : ℝ≥0∞) = G.coreShareScale γ m x V₀ R + G.coreShareScaleDeficit γ m x V₀ R := h1.symm
    _ ≤ _ := add_le_add le_rfl (coreShareScaleDeficit_le_unfinishedMass V₀ hγ hm hx hrm R)

/-! ### The reduced pricing on the inlined grammar -/

/-- **The reduced profile prices the inlined law at `x|_{V₀}`**: at a share profile, a positive
charge and a solved charge `x` whose priced law has row mass one at every core rule, `x|_{V₀}` is a
solved charge of the reduced pricing on the grammar inlined onto `V₀`, and its pricing output is
the block law `P^{V₀}` of the pricing output. -/
theorem isSolvedPair_reducedProfile (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    (G.inlineOnto V₀ hne).IsSolvedPair (G.inlineOntoCharge γ V₀) (G.reducedProfile γ m x V₀)
        (fun S => x S) ∧
      (G.inlineOnto V₀ hne).pricingOutput (G.inlineOntoCharge γ V₀) (G.reducedProfile γ m x V₀)
        (fun S => x S) = fun (R : V₀) blk => G.blockLaw (G.pricingOutput γ m x) V₀ R blk := by
  rw [reducedProfile_eq_lawFamily hx V₀ hne hrm]
  have hQ : IsPositiveLaw (G.inlinedLaw hx.pricedLaw V₀ hne hrm) := by
    intro R blk
    have h1 := inlinedLaw_rows hx.pricedLaw V₀ hne hrm R blk
    rw [ProperLaw.rows_apply] at h1
    rw [h1, blockLaw]
    refine pos_iff_ne_zero.mpr (derivMass_ne_zero (G := G.killedRegion V₀)
      (P := hx.pricedLaw.rows) (fun T p => ?_) blk)
    change G.pricingOutput γ m x T p ≠ 0
    exact (pricingOutput_pos (G := G) (γ := γ) (m := m) (x := x) (R := T) (p := p)
      ((hm.1 T p).1) (hx.pos T) hx.ne_top).ne'
  obtain ⟨h1, h2⟩ := lawFamily_prices (IsPositiveCharge.inlineOntoCharge hγ V₀ hne) hQ
    (y := fun S : V₀ => x S) (fun S => hx.pos S) fun S => hx.ne_top S
  refine ⟨h1, ?_⟩
  rw [h2]
  funext R blk
  exact inlinedLaw_rows hx.pricedLaw V₀ hne hrm R blk

/-- **`x|_{V₀}` is the only solved charge of the reduced pricing**: on a finite core rule set, at
a share profile, a positive charge and a solved charge whose priced law has row mass one at every
core rule. -/
theorem eq_of_isSolvedCharge_reducedProfile [Finite V₀] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) {y : V₀ → ℝ≥0∞}
    (hy : (G.inlineOnto V₀ hne).IsSolvedCharge (G.inlineOntoCharge γ V₀)
      (G.reducedProfile γ m x V₀) y) : y = fun S : V₀ => x S :=
  hy.eq_of_finite (isSolvedPair_reducedProfile V₀ hγ hm hx hne hrm).1.solved
    (IsPositiveCharge.inlineOntoCharge hγ V₀ hne)
    fun R => coreShareScale_le_one V₀ hγ hm.isClosedShareProfile hx hrm R

/-- **The first-entrance mean matrix has spectral radius below one**: on a finite core rule set,
at a share profile, a positive charge and a solved charge whose priced law has row mass one at
every core rule. -/
theorem realRadius_firstEntranceKernel_lt_one [Fintype V₀] [DecidableEq V₀]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix.realRadius < 1 := by
  have h := isSolvedPair_reducedProfile V₀ hγ hm hx hne hrm
  have hr := h.1.solved.realRadius_lt_one (IsPositiveCharge.inlineOntoCharge hγ V₀ hne)
    fun R => coreShareScale_le_one V₀ hγ hm.isClosedShareProfile hx hrm R
  have hk := meanMatrix_inlineOnto_blockLaw V₀ hne hx.pricedLaw hrm
  rw [hx.pricedLaw_rows] at hk
  rw [h.2, hk] at hr
  exact hr

/-- **Exactness gives share scale one at every core rule**: at a closed share profile, a positive
charge and a solved charge `x` whose priced law has row mass one at every core rule, if the
harmonic part `𝔥` of `x` vanishes at a core rule, the core rule's share scale is one there. -/
theorem coreShareScale_eq_one_of_harmonicPart_eq_zero (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) {R : V₀}
    (h0 : G.harmonicPart γ m x R = 0) : G.coreShareScale γ m x V₀ R = 1 := by
  have hle : ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).harmonicPart x R ≤
      G.harmonicPart γ m x R := by
    rw [harmonicPart, NonnegKernel.harmonicPart_apply, NonnegKernel.harmonicPart_apply]
    have hpow : ∀ n, ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀ ^ n • x) ≤
        (G.meanMatrix (G.pricingOutput γ m x) ^ n • x) := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [(NonnegKernel.pow_succ_smul _ n x).2, (NonnegKernel.pow_succ_smul _ n x).2]
        exact (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le _ V₀) _).trans
          (NonnegKernel.smul_mono_right _ ih)
    exact iInf_mono fun n => hpow n R
  have hd := coreShareScaleDeficit_mul_eq_harmonicPart V₀ hγ hm hx hrm R
  rw [h0, nonpos_iff_eq_zero.mp (hle.trans_eq h0)] at *
  have hdef : G.coreShareScaleDeficit γ m x V₀ R = 0 := by
    rcases mul_eq_zero.mp hd with h | h
    · exact h
    · exact absurd h (hx.pos R).ne'
  have := coreShareScale_add_coreShareScaleDeficit (coreShareScale_le_one V₀ hγ hm hx hrm R)
  rwa [hdef, add_zero] at this

/-! ### The harmonic part on the core rule set -/

/-- On a finite core rule set the first-entrance kernel leaves no harmonic part of `x|_{V₀}`: at a
share profile, a positive charge and a solved charge whose priced law has row mass one at every
core rule. -/
theorem harmonicPart_firstEntranceKernel_eq_zero [Finite V₀] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).harmonicPart
      (fun S : V₀ => x S) = 0 := by
  have h := isSolvedPair_reducedProfile V₀ hγ hm hx hne hrm
  have hex := h.1.solved.isExactAt_of_finite (IsPositiveCharge.inlineOntoCharge hγ V₀ hne)
    fun R => coreShareScale_le_one V₀ hγ hm.isClosedShareProfile hx hrm R
  have hk := meanMatrix_inlineOnto_blockLaw V₀ hne hx.pricedLaw hrm
  rw [hx.pricedLaw_rows] at hk
  rw [IsExactAt, harmonicPart, h.2, hk] at hex
  exact hex

/-- **The harmonic part on the core rule set**: on a finite core rule set, at a share profile, a
positive charge and a solved charge whose priced law has row mass one at every core rule,
`𝔥|_{V₀} = Σ_n (M^{V₀})^n ((1 − ms^{V₀}) ⊙ x|_{V₀})`. -/
theorem harmonicPart_eq_potential_firstEntranceKernel [Finite V₀] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    G.harmonicPart γ m x R =
      ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).potential
        (fun S => G.coreShareScaleDeficit γ m x V₀ S * x S) R := by
  have hsol : x = G.chargePerNode γ (G.pricingOutput γ m x) +
      G.meanMatrix (G.pricingOutput γ m x) • x := (funext fun T => by
    rw [chargePerNode_add_meanMatrix_smul_pricingOutput hγ hx.ne_top, hm.2 T, one_mul]).symm
  set M := G.meanMatrix (G.pricingOutput γ m x)
  set KH := M.firstEntranceKernel V₀
  set b := G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀
  set e : V₀ → ℝ≥0∞ := fun S => G.coreShareScaleDeficit γ m x V₀ S * x S
  -- the Riesz decomposition of `x` under `M`, read on `V₀`
  have h1 := congrFun (NonnegKernel.potential_add_harmonicPart hsol) R
  rw [Pi.add_apply, NonnegKernel.potential_apply_eq_potential_firstEntranceKernel] at h1
  -- `x|_{V₀}` solves the reduced system with the deficit as an extra charge
  have hred : (fun S : V₀ => x S) = (b + e) + KH • fun S : V₀ => x S := by
    funext S
    have hms := coreShareScale_mul_eq V₀ hx hrm S
    have hsum := coreShareScale_add_coreShareScaleDeficit
      (coreShareScale_le_one V₀ hγ hm.isClosedShareProfile hx hrm S)
    calc x S = (G.coreShareScale γ m x V₀ S + G.coreShareScaleDeficit γ m x V₀ S) * x S := by
          rw [hsum, one_mul]
      _ = _ := by
          rw [add_mul, hms, Pi.add_apply, Pi.add_apply]
          simp only [b, e, KH, M]
          ring
  have h2 := congrFun (NonnegKernel.potential_add_harmonicPart hred) R
  rw [harmonicPart_firstEntranceKernel_eq_zero V₀ hγ hm hx hne hrm, add_zero,
    NonnegKernel.potential_add, Pi.add_apply] at h2
  have hfin : KH.potential b R ≠ ⊤ :=
    ne_top_of_le_ne_top (hx.ne_top R) (le_self_add.trans_eq h2)
  have h3 : KH.potential b R + G.harmonicPart γ m x R = KH.potential b R + KH.potential e R := by
    rw [h2]
    exact h1
  exact (ENNReal.add_right_inj hfin).mp h3

/-- **Share scale one at every core rule gives exactness on the core rule set**: on a finite core
rule set, at a share profile, a positive charge and a solved charge whose priced law has row mass
one at every core rule, if `ms^{V₀} ≡ 1` then `𝔥` vanishes on `V₀`. -/
theorem harmonicPart_eq_zero_of_coreShareScale_eq_one [Finite V₀] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1)
    (h1 : ∀ R : V₀, G.coreShareScale γ m x V₀ R = 1) (R : V₀) : G.harmonicPart γ m x R = 0 := by
  rw [harmonicPart_eq_potential_firstEntranceKernel V₀ hγ hm hx hne hrm R]
  have he : (fun S : V₀ => G.coreShareScaleDeficit γ m x V₀ S * x S) = 0 := funext fun S => by
    rw [coreShareScaleDeficit, h1 S, tsub_self, zero_mul, Pi.zero_apply]
  rw [he, NonnegKernel.potential_apply]
  simp

end CountableSkeleton

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Charge
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.RowReadings
public import PricedGrammars.Countable.SigmaStart
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Skeleton.PositiveCharge
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Countable.FiniteRuleDialCopy
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.DerivationLaw.Moments.ChargeCensus

/-!
# A finite skeleton as a countable skeleton: the chart, its read-off and the charge readings

For a finite skeleton `G`, read as the countable skeleton `G↑`
(`Skeleton.toCountableSkeleton`), the pricing objects that carry the same name on both sides are
the same objects: the chart and the chart at a share scale, the read-off at a share scale, the
share gap, the least and the largest charge, the production charges at the expected charge of a law
(plain and discounted), the production charge of a start production of a union, and active
productions and active charges. Charges enter by `Skeleton.toCountableCharge`, shares by
`Skeleton.toCountableShares` (`m ↦ m / n_R`), rows, vectors and real values by `ENNReal.ofReal`.

## Main results

* `Skeleton.chart_toCountableSkeleton` — on a productive skeleton, at a positive
  charge and unnormalised shares, the countable chart is the finite chart read in `[0, ∞]`.
* `Skeleton.shareScaleChart_toCountableSkeleton` — the countable chart at a share scale `s > 0`
  is the finite one (productive, positive charge, unnormalised shares), through
  `Skeleton.toCountableShares_smul`.
* `Skeleton.shareScaleReadOff_toCountableSkeleton` — at a nonnegative function in place of the
  charge, a proper law `Q` and a share scale above the real radius of `M_Q`, the countable read-off
  is the passage of the finite read-off.
* `Skeleton.shareGap_toCountableSkeleton` — at a nonnegative function in place of the charge,
  nonnegative shares and a vector `x ≥ 0`, the share gaps agree.
* `Skeleton.leastCharge_toCountableSkeleton`, `Skeleton.maxCharge_toCountableSkeleton` — the least
  charge (when some production exists) and the largest charge (always) agree.
* `Skeleton.prodChargeAtExpected_toCountableSkeleton` — at a nonnegative function in place of the
  charge and the nonnegative rows of a subcritical law, the production charges at the expected
  charge agree; `Skeleton.prodChargeAtDiscounted_toCountableSkeleton` — at a nonnegative function in
  place of the charge, nonnegative rows and a share scale above the real radius of `M_Q`: the
  production charges at the discounted expected charge agree.
* `Skeleton.startProdCharge_toCountableSkeleton` — for a family of productive skeletons,
  at positive charges, unnormalised shares and nonnegative values in place of the start
  charges, the production charge of the start production of the union is the finite one at the
  solved charges of the starts.
* `Skeleton.isActive_toCountableSkeleton_iff`, `Skeleton.isActiveCharge_toCountableSkeleton_iff`
  — active productions and active charges agree.

## Modeling decisions

* **Share scales.** A real share scale `s` enters as `ENNReal.ofReal s`; the read-off is compared
  where `s` exceeds the real radius of the mean matrix, where both discounted expected charges are
  finite, nonnegative and equal. At a rule where the discounted expected charge vanishes, both
  read-offs are `0` there (each production has zero row value or zero expected charge).
* **Readings through `toReal`.** The countable share gap reads the pricing output through `toReal`;
  at a production of zero expected charge the countable output is `0` or `∞` and the finite one
  is `0`, and both are read as `0`, so the share-gap bridge carries no positive charge.
* **Least charge.** The finite least charge is a minimum defined when some production exists; the
  countable one is an infimum in `[0, ∞]` (`∞` on an empty rule type). The bridge carries the
  nonemptiness instance of the finite definition. The finite largest charge has the junk value `0`
  with no production, which is the countable empty supremum, so that bridge has no hypothesis.
* **Start productions.** The finite production charge of a start production is the arithmetic
  `γ°_i + Γ₀_i`; the countable one reads `Γ₀_i` as the least fixed point of the summand at its
  start. The bridge takes `Γ₀_i` to be the finite solved charge at the start.

## Scope

* The read-off and the discounted expected charges are joined only at a share scale above the
  real radius of the mean matrix; at other share scales they are not compared.
* The finite theorems on these objects (the chart bijection, the share-scale read-off identities,
  the union's start shares) are not re-derived here; both the finite and the countable theories
  stand on their own proofs, and this module joins their objects.

## Tags

countable skeleton, finite skeleton, chart, share scale, read-off, share gap, least charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The chart and the chart at a share scale -/

/-- **The chart agrees**: on a productive skeleton, at a positive charge and
unnormalised shares, the countable chart at the countable shares `m / n_R` is the finite chart
read in `[0, ∞]`. -/
theorem chart_toCountableSkeleton (hprod : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (G.toCountableSkeleton).chart (G.toCountableCharge γ) (G.toCountableShares m) =
      fun R p => ENNReal.ofReal (G.chart γ m R p) :=
  funext fun R => funext fun p =>
    pricingOutput_chargedLfp_toCountableSkeleton hprod hγ hm R p

/-- **The chart at a share scale agrees**: on a productive skeleton, at a positive
charge, unnormalised shares and a share scale `s > 0`, the countable chart at share scale `s` is
the finite one read in `[0, ∞]`. -/
theorem shareScaleChart_toCountableSkeleton (hprod : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {s : ℝ}
    (hs : 0 < s) :
    (G.toCountableSkeleton).shareScaleChart (G.toCountableCharge γ) (ENNReal.ofReal s)
        (G.toCountableShares m) = fun R p => ENNReal.ofReal (G.shareScaleChart γ s m R p) := by
  rw [CountableSkeleton.shareScaleChart, ← toCountableShares_smul hs.le,
    chart_toCountableSkeleton hprod hγ (m := s • m) fun R p => mul_pos hs (hm R p)]
  rfl

/-- **The read-off at a share scale agrees above the radius**: at a nonnegative function in place of
the charge, a proper law `Q` and a share scale `s` above the real radius of `M_Q`, the countable
read-off of the law read in `[0, ∞]` is the passage `m ↦ m / n_R` of the finite read-off. -/
theorem shareScaleReadOff_toCountableSkeleton [DecidableEq V] {γ Q : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hQ : G.IsProperLaw Q) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) :
    (G.toCountableSkeleton).shareScaleReadOff (G.toCountableCharge γ) (ENNReal.ofReal s)
        (G.toProperLaw Q hQ) = G.toCountableShares (G.shareScaleReadOff γ s Q) := by
  funext R p
  have hs0 : 0 < s := (Matrix.realRadius_nonneg _).trans_lt hs
  have hy0 := discountedExpectedCharge_nonneg hγ hQ.1 hs
  have hc : 0 ≤ G.prodCharge γ (G.discountedExpectedCharge γ Q s) p :=
    add_nonneg (hγ R p) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S))
  have hn : (G.n R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  rw [CountableSkeleton.shareScaleReadOff, CountableSkeleton.lawFamily_apply, rows_toProperLaw,
    discountedExpectedCharge_toCountableSkeleton hγ hQ.1 hs,
    prodCharge_toCountableSkeleton hγ hy0, toCountableShares_apply,
    shareScaleReadOff_apply]
  change ENNReal.ofReal (Q R p) * _ / _ / _ = _
  rw [← ENNReal.ofReal_mul (hQ.1 R p)]
  rcases (hy0 R).eq_or_lt with hyR | hyR
  · have hsum : ∑ q, Q R q * G.prodChargeFun γ (G.discountedExpectedCharge γ Q s) R q =
        s * G.discountedExpectedCharge γ Q s R := by
      have h := congrFun (smul_discountedExpectedCharge γ hQ.1 hs) R
      rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h
      rw [← expectedChargeOp_apply, expectedChargeOp_eq_affineOp, h]
      rfl
    rw [← hyR, mul_zero] at hsum
    have hQc := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_nonneg (hQ.1 R q)
      (add_nonneg (hγ R q) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
        (hy0 S)))).1 hsum p (Finset.mem_univ p)
    have hQc' : Q R p * G.prodCharge γ (G.discountedExpectedCharge γ Q s) p = 0 := hQc
    rw [← hyR, mul_zero, div_zero, ENNReal.ofReal_zero, ENNReal.zero_div, hQc',
      ENNReal.ofReal_zero, ENNReal.zero_div, ENNReal.zero_div]
  · have ha : 0 ≤ Q R p * G.prodCharge γ (G.discountedExpectedCharge γ Q s) p /
        G.discountedExpectedCharge γ Q s R / s :=
      div_nonneg (div_nonneg (mul_nonneg (hQ.1 R p) hc) hyR.le) hs0.le
    rw [← ENNReal.ofReal_div_of_pos hyR, ← ENNReal.ofReal_div_of_pos hs0,
      show (G.n R : ℝ) * Q R p * G.prodChargeAtDiscounted γ Q s R p /
        (s * G.discountedExpectedCharge γ Q s R) = Q R p * G.prodCharge γ
          (G.discountedExpectedCharge γ Q s) p / G.discountedExpectedCharge γ Q s R / s * G.n R
        by rw [prodChargeAtDiscounted_apply]; simp only [prodCharge]; ring,
      ENNReal.ofReal_mul ha, ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right hn (ENNReal.natCast_ne_top _)]

/-! ### The share gap -/

/-- **The share gap agrees**: at a nonnegative function in place of the charge, nonnegative shares
and a vector `x ≥ 0`, the countable share gap at the countable shares `m / n_R` is the finite share
gap. -/
theorem shareGap_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V)
    (g : G.Production R → ℝ) :
    (G.toCountableSkeleton).shareGap (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x S)) R g = G.shareGap γ m x R g := by
  have hsh : ∀ p, (G.toCountableShares m R p).toReal = m R p / G.n R := fun p => by
    rw [toCountableShares_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal (hm R p),
      ENNReal.toReal_natCast]
  have hout : ∀ p, ((G.toCountableSkeleton).pricingOutput (G.toCountableCharge γ)
      (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) R p).toReal =
      G.pricingOutput γ m x R p := fun p => by
    have hc : 0 ≤ G.prodCharge γ x p :=
      add_nonneg (hγ R p) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))
    rw [CountableSkeleton.pricingOutput_apply, prodCharge_toCountableSkeleton hγ hx,
      toCountableShares_apply, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hm R p), ENNReal.toReal_natCast, ENNReal.toReal_ofReal (hx R),
      ENNReal.toReal_ofReal hc, pricingOutput_apply]
    ring
  rw [CountableSkeleton.shareGap, CountableSkeleton.pricedAvg, CountableSkeleton.pricedAvg,
    tsum_fintype, tsum_fintype, shareGap, pricedAvg_apply, shareAvg_apply, Finset.sum_div]
  simp only [hout, hsh]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-! ### The least and the largest charge -/

/-- **The least charge agrees**: when the skeleton has a production, the countable least charge
of the charge read in `ℝ≥0` is the finite least charge read in `[0, ∞]`. -/
theorem leastCharge_toCountableSkeleton (γ : G.ProdFun)
    [Nonempty ((R : V) × G.Production R)] :
    (G.toCountableSkeleton).leastCharge (G.toCountableCharge γ) =
      ENNReal.ofReal (G.leastCharge γ) := by
  refine le_antisymm ?_ (le_iInf₂ fun R p => ?_)
  · obtain ⟨R, p, h⟩ := exists_leastCharge_eq γ
    refine iInf_le_of_le R (iInf_le_of_le p ?_)
    rw [coe_toCountableCharge, h]
  · rw [coe_toCountableCharge]
    exact ENNReal.ofReal_le_ofReal (leastCharge_le γ R p)

/-- **The largest charge agrees**: the countable largest charge of the charge read in `ℝ≥0` is
the finite largest charge read in `[0, ∞]` (both `0` when there is no production). -/
theorem maxCharge_toCountableSkeleton (γ : G.ProdFun) :
    (G.toCountableSkeleton).maxCharge (G.toCountableCharge γ) =
      ENNReal.ofReal (G.maxCharge γ) := by
  by_cases h : Nonempty ((R : V) × G.Production R)
  · refine le_antisymm (iSup₂_le fun R p => ?_) ?_
    · rw [coe_toCountableCharge]
      exact ENNReal.ofReal_le_ofReal (le_maxCharge G γ R p)
    · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.2 h)
        fun q : (R : V) × G.Production R => γ q.1 q.2
      rw [maxCharge, dif_pos h, hq, ← coe_toCountableCharge γ]
      exact le_iSup₂ (f := fun R p => ((G.toCountableCharge γ R p : ℝ≥0) : ℝ≥0∞)) q.1 q.2
  · rw [maxCharge, dif_neg h, ENNReal.ofReal_zero]
    exact iSup_eq_bot.2 fun R => (h ⟨⟨R, ((G.toCountableSkeleton).nonempty R).some⟩⟩).elim

/-! ### Production charges at the expected charge of a law -/

/-- **The production charge at the expected charge of a law agrees**: at a nonnegative function in
place of the charge and the nonnegative rows of a subcritical law, the countable `Γ̄^γ_Q(p)` is the
finite one read in `[0, ∞]`. -/
theorem prodChargeAtExpected_toCountableSkeleton [DecidableEq V]
    {γ Q : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) (hQ : ∀ R p, 0 ≤ Q R p)
    (hsub : G.IsSubcriticalLaw Q) (R : V) (p : G.Production R) :
    (G.toCountableSkeleton).prodChargeAtExpected (G.toCountableCharge γ)
        (fun R p => ENNReal.ofReal (Q R p)) R p =
      ENNReal.ofReal (G.prodChargeAtExpected γ Q R p) := by
  rw [CountableSkeleton.prodChargeAtExpected,
    expectedCharge_toCountableSkeleton hγ hQ hsub,
    prodCharge_toCountableSkeleton hγ (expectedCharge_nonneg G hγ hQ)]
  rfl

/-- **The production charge at the discounted expected charge agrees above the radius**: at a
nonnegative function in place of the charge, nonnegative rows `Q` and a share scale `s` above the
real radius of `M_Q`, the countable `Γ̄^{γ,𝔰}_Q(p)` is the finite one read in `[0, ∞]`. -/
theorem prodChargeAtDiscounted_toCountableSkeleton [DecidableEq V]
    {γ Q : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) (R : V) (p : G.Production R) :
    (G.toCountableSkeleton).prodChargeAtDiscounted (G.toCountableCharge γ)
        (fun R p => ENNReal.ofReal (Q R p)) (ENNReal.ofReal s) R p =
      ENNReal.ofReal (G.prodChargeAtDiscounted γ Q s R p) := by
  have hy := discountedExpectedCharge_nonneg hγ hQ hs
  rw [CountableSkeleton.prodChargeAtDiscounted,
    discountedExpectedCharge_toCountableSkeleton hγ hQ hs,
    prodCharge_toCountableSkeleton hγ hy]
  rfl

/-- **The production charge of a start production agrees**: for a family of productive skeletons,
at positive charges, unnormalised shares and nonnegative values `γ°` in place of the
start charges, the countable production charge of the start production of the summand `j` of the
union is the finite `γ°_j + Γ₀_j` at the solved charges `Γ₀_j` of the starts, read in
`[0, ∞]`. -/
theorem startProdCharge_toCountableSkeleton {ι : Type} {W : ι → Type*}
    [∀ j, Fintype (W j)] {H : ∀ j, Skeleton (W j)}
    (hprod : ∀ j, (H j).Productive) (s : ∀ j, W j) {γ m : ∀ j, (H j).ProdFun}
    (hγ : ∀ j, (H j).IsPositiveCharge (γ j)) (hm : ∀ j, (H j).IsUnnormalizedShares (m j))
    {γ₀ : ι → ℝ} (hγ₀ : ∀ j, 0 ≤ γ₀ j) (j : ι) :
    CountableSkeleton.startProdCharge (fun j => (H j).toCountableSkeleton) s
        (fun j => (H j).toCountableCharge (γ j))
        (fun j => (H j).toCountableShares (m j)) (fun j => (γ₀ j).toNNReal) j =
      ENNReal.ofReal (startProdCharge γ₀
        (fun j => (H j).chargedLfp (γ j) (m j) (s j)) j) := by
  have hΓ := (ChargedLfp.isNonnegFixedPoint_chargedLfp
    (hγ j) (hm j) (hprod j)).1 (s j)
  rw [CountableSkeleton.startProdCharge,
    chargedLfp_toCountableSkeleton (hprod j) (hγ j) (hm j),
    startProdCharge, ENNReal.ofReal_add (hγ₀ j) hΓ]
  rfl

/-! ### Active productions and active charges -/

/-- **Active productions agree**: a production is active for a start in the countable skeleton
iff it is active in the finite skeleton. -/
theorem isActive_toCountableSkeleton_iff (s : V) {R : V} (p : G.Production R) :
    (G.toCountableSkeleton).IsActive s p ↔ G.IsActive s p :=
  reach_toCountableSkeleton_iff

/-- **Active charges agree**: a charge read in `ℝ≥0` is positive on the active productions of a
start in the countable skeleton iff it is in the finite skeleton. -/
theorem isActiveCharge_toCountableSkeleton_iff (s : V) (γ : G.ProdFun) :
    (G.toCountableSkeleton).IsActiveCharge s (G.toCountableCharge γ) ↔
      G.IsActiveCharge s γ :=
  forall_congr' fun _ => imp_congr (reach_toCountableSkeleton_iff) <|
    forall_congr' fun _ => Real.toNNReal_pos

end Skeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Escort
public import PricedGrammars.Countable.FiniteSkeletonDerivations
public import PricedGrammars.Countable.GeometricMixture
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.Countable.ThinnedSkeleton
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Visitation.ChargePointedSpine
public import PricedGrammars.Pricing.EscortRows
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Pricing.ThinnedSkeleton
import PricedGrammars.Countable.FiniteSkeletonCensus
import PricedGrammars.Countable.FiniteSkeletonMasses

/-!
# A finite skeleton as a countable skeleton: thinned, mixture, escort and spine readings

For a finite skeleton, the laws the finite library reads off given rows are the ones
the countable library reads off the same rows read in `[0, ∞]` on the countable skeleton
(`Skeleton.toCountableSkeleton`): the thinned skeleton and its thinned law, the two-law powered
sums with the geometric mixture weights, rows and law, the escort rows, and the spine kernel and
killing of a pricing output.

## Main definitions

* `Skeleton.toCountableThinnedIso` — the countable skeleton of the finite thinned skeleton
  is the thinned countable skeleton, rule by rule, a kept set of references carried one by one.

## Main results

* `Skeleton.thinnedLaw_toCountableSkeleton` — the thinned law at share scale `𝔰 ≥ 1` is carried
  to the production the isomorphism assigns; rows `Q ≥ 0`.
* `Skeleton.twoLawPoweredSum_toCountableSkeleton` — the two-law powered sums are carried; rows
  `P, Q ≥ 0`, order `α > 0`.
* `Skeleton.geometricMixtureWeights_toCountableSkeleton`,
  `Skeleton.geometricMixtureRows_toCountableSkeleton`, `Skeleton.geometricMixtureLaw_toCountable`
  — the mixture weights, rows and law are carried; rows `P, Q ≥ 0`, order `0 < α ≤ 1`; the rows and
  the law where the two-law powered sums are finite and nonzero.
* `Skeleton.escortRows_toCountableSkeleton` — the escort rows are carried; rows `Q ≥ 0`, order
  `β ≥ 0`, where the powered sums are finite and nonzero.
* `Skeleton.spineKernel_toCountableSkeleton`, `Skeleton.spineKilling_toCountableSkeleton` — the
  spine kernel and killing at a positive charge, nonnegative shares and a positive state
  are the finite conjugated mean matrix and charge per node over the state;
  `Skeleton.PricedGrammar.spineKernel_toCountableSkeleton`,
  `Skeleton.PricedGrammar.spineKilling_toCountableSkeleton` read them at a priced grammar.

## Modeling decisions

* **Readings, not laws formed.** Every object here is a reading of given rows; the bridges compare
  the two readings and form nothing.
* **Rows read in `[0, ∞]`.** Real rows enter by `ENNReal.ofReal`; the finite library reads the
  powered sums back in `ℝ` by `ENNReal.toReal`, so the rows bridges are stated where those sums are
  finite and nonzero, which excludes the finite junk value `0`.
* **References.** A finite reference is a pair of a rule and an index, a countable one a pair of a
  rule in the support of the reference multiset and an index; `Skeleton.toCountableRefEquiv` carries
  one to the other, and kept sets of references are carried by it.

## Scope

* The thinned law is compared at `𝔰 ≥ 1` only, the mixture at `0 < α ≤ 1` (the powered sums at
  `α > 0`), the escort rows at `β ≥ 0`, the hypotheses of the bridges; outside these ranges
  nothing is stated.
* The one `example` (the conclusion of `Skeleton.sum_thinnedLaw` read through the countable
  thinned law) adds rows `Q ≥ 0` and `𝔰 ≥ 1`; the finite theorem holds at every share
  scale and every real row.
* Both theories of these readings stand on their own proofs; this module joins the objects and
  replaces neither.

## Tags

countable skeleton, finite skeleton, thinned skeleton, geometric mixture, escort rows, spine kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal

/-- **Powers of two nonnegative reals read in `[0, ∞]`**: at an order `0 < α ≤ 1`,
`a^α·b^{1−α}` in `[0, ∞]` is the real `a^α·b^{1−α}` when `a > 0` and `0` otherwise. -/
theorem ENNReal.ofReal_rpow_mul_ofReal_rpow_one_sub {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ENNReal.ofReal a ^ α * ENNReal.ofReal b ^ (1 - α) =
      ENNReal.ofReal (if 0 < a then a ^ α * b ^ (1 - α) else 0) := by
  split_ifs with h
  · rw [ENNReal.ofReal_mul (Real.rpow_nonneg ha α), ENNReal.ofReal_rpow_of_nonneg ha hα0.le,
      ENNReal.ofReal_rpow_of_nonneg hb (sub_nonneg.mpr hα1)]
  · rw [le_antisymm (not_lt.mp h) ha, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hα0, zero_mul]

namespace PricedGrammars

namespace Skeleton

section General

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A nonnegative real weight times the powers of finite `[0, ∞]` values over the references of a
production, divided by a finite nonzero value, is the real reading of the same expression. -/
theorem ofReal_mul_prod_pow_div_toCountableSkeleton {R : V} (p : G.Production R)
    {w : ℝ} (hw : 0 ≤ w) {Z : V → ℝ≥0∞} (hZ : ∀ S, Z S ≠ ⊤) (hZR : Z R ≠ 0) :
    ENNReal.ofReal w * (((G.toCountableSkeleton).mult R p).prod fun S k => Z S ^ k) / Z R =
      ENNReal.ofReal (w * (∏ S, (Z S).toReal ^ G.mult R p S) / (Z R).toReal) := by
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZR (hZ R)), ENNReal.ofReal_toReal (hZ R),
    ENNReal.ofReal_mul hw, ENNReal.ofReal_prod_of_nonneg fun S _ => by positivity,
    Finsupp.prod_fintype _ _ fun S => pow_zero _]
  congr 2
  exact Finset.prod_congr rfl fun S _ => by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hZ S)]; rfl

/-! ### Two-law powered sums and the geometric mixture -/

/-- **The two-law powered sums are carried**: at rows `P, Q ≥ 0` and an order `α > 0`, the
countable two-law powered sum of the rows read in `[0, ∞]` is the finite one. -/
theorem twoLawPoweredSum_toCountableSkeleton {P Q : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) (hQ : ∀ R p, 0 ≤ Q R p) {α : ℝ} (hα : 0 < α) (R : V) :
    (G.toCountableSkeleton).twoLawPoweredSum (fun R p => ENNReal.ofReal (P R p))
        (fun R p => ENNReal.ofReal (Q R p)) α R = G.twoLawPoweredSum P Q α R := by
  rw [CountableSkeleton.twoLawPoweredSum, twoLawPoweredSum_eq, ← tsum_toCountable]
  refine tsum_congr fun τ => ?_
  rw [derivMass_toCountable hP, derivMass_toCountable hQ]
  split_ifs with h
  · rfl
  · rw [ENNReal.ofReal_of_nonpos (not_lt.mp h), ENNReal.zero_rpow_of_pos hα, zero_mul]

/-- **The mixture weights are carried**: at rows `P, Q ≥ 0` and an order `0 < α ≤ 1`, the
countable mixture weights of the rows read in `[0, ∞]` are the finite ones read in `[0, ∞]`. -/
theorem geometricMixtureWeights_toCountableSkeleton {P Q : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) (hQ : ∀ R p, 0 ≤ Q R p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (R : V) (p : G.Production R) :
    (G.toCountableSkeleton).geometricMixtureWeights (fun R p => ENNReal.ofReal (P R p))
        (fun R p => ENNReal.ofReal (Q R p)) α R p =
      ENNReal.ofReal (G.geometricMixtureWeights P Q α R p) :=
  ENNReal.ofReal_rpow_mul_ofReal_rpow_one_sub (hP R p) (hQ R p) hα0 hα1

/-- **The mixture rows are carried**: at rows `P, Q ≥ 0` and an order `0 < α ≤ 1`, where the
two-law powered sums are finite at every rule and nonzero at `R`, the countable mixture rows at
`R` are the finite ones read in `[0, ∞]`. -/
theorem geometricMixtureRows_toCountableSkeleton {P Q : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) (hQ : ∀ R p, 0 ≤ Q R p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hZ : ∀ S, G.twoLawPoweredSum P Q α S ≠ ⊤) {R : V} (hZR : G.twoLawPoweredSum P Q α R ≠ 0)
    (p : G.Production R) :
    (G.toCountableSkeleton).geometricMixtureRows (fun R p => ENNReal.ofReal (P R p))
        (fun R p => ENNReal.ofReal (Q R p)) α R p =
      ENNReal.ofReal (G.geometricMixtureRows P Q α R p) := by
  have hw : 0 ≤ G.geometricMixtureWeights P Q α R p := by
    rw [geometricMixtureWeights_apply]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (hP R p) α) (Real.rpow_nonneg (hQ R p) _)
    · exact le_rfl
  rw [CountableSkeleton.geometricMixtureRows,
    geometricMixtureWeights_toCountableSkeleton hP hQ hα0 hα1]
  simp_rw [twoLawPoweredSum_toCountableSkeleton hP hQ hα0]
  rw [ofReal_mul_prod_pow_div_toCountableSkeleton p hw hZ hZR, geometricMixtureRows_apply]

/-- **The geometric mixture is carried**: at rows `P, Q ≥ 0` and an order `0 < α ≤ 1`, where the
two-law powered sum from `s` is finite and nonzero, the countable mixture at the passage of a
derivation is the finite mixture read in `[0, ∞]`. -/
theorem geometricMixtureLaw_toCountable {P Q : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) (hQ : ∀ R p, 0 ≤ Q R p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : V}
    (hZ : G.twoLawPoweredSum P Q α s ≠ ⊤) (hZ0 : G.twoLawPoweredSum P Q α s ≠ 0)
    (τ : G.Derivation s) :
    (G.toCountableSkeleton).geometricMixtureLaw (fun R p => ENNReal.ofReal (P R p))
        (fun R p => ENNReal.ofReal (Q R p)) α s (τ.toCountable) =
      ENNReal.ofReal (G.geometricMixtureLaw P Q α s τ) := by
  rw [CountableSkeleton.geometricMixtureLaw, derivMass_toCountable hP,
    derivMass_toCountable hQ, twoLawPoweredSum_toCountableSkeleton hP hQ hα0,
    ENNReal.ofReal_rpow_mul_ofReal_rpow_one_sub (Derivation.prob_nonneg hP τ)
      (Derivation.prob_nonneg hQ τ) hα0 hα1, geometricMixtureLaw_apply,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ0 hZ), ENNReal.ofReal_toReal hZ]

/-! ### Escort rows -/

/-- **The escort rows are carried**: at rows `Q ≥ 0` and an order `β ≥ 0`, where the powered sums
are finite at every rule and nonzero at `R`, the countable escort rows at `R` are the finite ones
read in `[0, ∞]`. -/
theorem escortRows_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {β : ℝ} (hβ : 0 ≤ β) (hY : ∀ S, G.poweredSum Q β S ≠ ⊤) {R : V}
    (hYR : G.poweredSum Q β R ≠ 0) (p : G.Production R) :
    (G.toCountableSkeleton).escortRows (fun R p => ENNReal.ofReal (Q R p)) β R p =
      ENNReal.ofReal (G.escortRows Q β R p) := by
  rw [CountableSkeleton.escortRows, escortRows_apply]
  simp_rw [poweredSum_toCountableSkeleton hQ]
  rw [ENNReal.ofReal_rpow_of_nonneg (hQ R p) hβ,
    ofReal_mul_prod_pow_div_toCountableSkeleton p (Real.rpow_nonneg (hQ R p) β) hY hYR]

/-! ### The spine -/

/-- **The spine kernel is carried**: at a positive charge `γ`, nonnegative shares `m` and a
positive state `x`, the countable spine kernel is the finite mean matrix of the pricing output
conjugated by `x`, `M(R,S)·x(S)/x(R)`. -/
theorem spineKernel_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R p, 0 ≤ m R p) {x : V → ℝ} (hx : ∀ R, 0 < x R) :
    (G.toCountableSkeleton).spineKernel (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x S)) =
      NonnegKernel.ofMatrix ((G.meanMat γ m x).diagConj x) := by
  have hout : (G.toCountableSkeleton).pricingOutput (G.toCountableCharge γ)
      (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) =
      fun R p => ENNReal.ofReal (G.pricingOutput γ m x R p) :=
    funext fun R => funext fun p =>
      pricingOutput_toCountableSkeleton hγ hm (fun S => (hx S).le) R p
  have hnn : ∀ R p, 0 ≤ G.pricingOutput γ m x R p := fun R p => by
    rw [pricingOutput_apply]
    exact div_nonneg (mul_nonneg (hm R p) (hx R).le) (mul_nonneg (Nat.cast_nonneg _)
      (prodCharge_nonneg hγ.nonneg (fun S => (hx S).le) p))
  ext R S
  rw [CountableSkeleton.spineKernel, hout, NonnegKernel.doobTransform_apply,
    meanMatrix_toCountableSkeleton hnn, NonnegKernel.ofMatrix_apply,
    NonnegKernel.ofMatrix_apply, Matrix.diagConj_apply, ENNReal.ofReal_div_of_pos (hx R),
    ← ENNReal.ofReal_mul (meanMatrix_nonneg G hnn R S)]
  rfl

/-- **The spine's killing is carried**: at a positive charge `γ`, nonnegative shares `m`
and a positive state `x`, the countable killing at `R` is the finite charge per node over
`x(R)`. -/
theorem spineKilling_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R p, 0 ≤ m R p) {x : V → ℝ} (hx : ∀ R, 0 < x R)
    (R : V) :
    (G.toCountableSkeleton).spineKilling (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x S)) R =
      ENNReal.ofReal (G.chargePerNodeOfOutput γ m x R / x R) := by
  have hout : (G.toCountableSkeleton).pricingOutput (G.toCountableCharge γ)
      (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) =
      fun R p => ENNReal.ofReal (G.pricingOutput γ m x R p) :=
    funext fun R => funext fun p =>
      pricingOutput_toCountableSkeleton hγ hm (fun S => (hx S).le) R p
  have hnn : ∀ R p, 0 ≤ G.pricingOutput γ m x R p := fun R p => by
    rw [pricingOutput_apply]
    exact div_nonneg (mul_nonneg (hm R p) (hx R).le) (mul_nonneg (Nat.cast_nonneg _)
      (prodCharge_nonneg hγ.nonneg (fun S => (hx S).le) p))
  rw [CountableSkeleton.spineKilling, hout,
    chargePerNode_toCountableSkeleton hγ.nonneg hnn, ENNReal.ofReal_div_of_pos (hx R)]
  rfl

/-- **The spine kernel of a priced grammar is carried**: the countable spine kernel at the charge,
shares and solved charges of a priced grammar is its finite spine kernel. -/
theorem PricedGrammar.spineKernel_toCountableSkeleton (P : G.PricedGrammar) :
    (G.toCountableSkeleton).spineKernel (G.toCountableCharge P.charge)
        (G.toCountableShares P.shares) (fun S => ENNReal.ofReal (P.solvedCharge S)) =
      NonnegKernel.ofMatrix P.spineKernel :=
  Skeleton.spineKernel_toCountableSkeleton P.charge_pos
    (fun R p => (P.isShareVector.1 R p).le) (P.solvedCharge_pos)

/-- **The spine's killing of a priced grammar is carried**: the countable killing
at the charge, shares and solved charges of a priced grammar is its finite killing rate. -/
theorem PricedGrammar.spineKilling_toCountableSkeleton (P : G.PricedGrammar)
    (R : V) :
    (G.toCountableSkeleton).spineKilling (G.toCountableCharge P.charge)
        (G.toCountableShares P.shares) (fun S => ENNReal.ofReal (P.solvedCharge S)) R =
      ENNReal.ofReal (P.spineKilling R) :=
  Skeleton.spineKilling_toCountableSkeleton P.charge_pos
    (fun R p => (P.isShareVector.1 R p).le) (P.solvedCharge_pos) R

end General

/-! ### The thinned skeleton -/

section Thinned

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Thinned reference multisets are carried**: a thinned production of the countable skeleton
whose kept set is the image of a finite kept set references each rule as often as the finite thinned
production. -/
theorem thinned_mult_toCountableSkeleton {R : V} (q : G.thinned.Production R)
    (S : V) :
    (G.toCountableSkeleton).thinned.mult R
        ⟨q.1, q.2.map (G.toCountableRefEquiv q.1).toEmbedding⟩ S = G.thinned.mult R q S := by
  rw [CountableSkeleton.thinned_mult_apply, thinned_mult, Finset.card_filter, Finset.card_filter,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

/-- **The thinned skeleton is carried**: the countable skeleton of the finite thinned skeleton is
the thinned countable skeleton, on the same rules, the production `(p, A)` going to `p` with the
image of `A` under `Skeleton.toCountableRefEquiv`. -/
def toCountableThinnedIso :
    CountableSkeleton.SkeletonRuleIso (G.thinned.toCountableSkeleton)
      (G.toCountableSkeleton).thinned :=
  .ofSameRules (fun _ => Equiv.sigmaCongrRight fun p =>
      Equiv.finsetCongr (G.toCountableRefEquiv p))
    fun _ q S => finCongr (thinned_mult_toCountableSkeleton q S).symm

/-- The isomorphism sends `(p, A)` to `p` with the image of `A`. -/
theorem toCountableThinnedIso_apply {R : V}
    (q : G.thinned.Production R) :
    (toCountableThinnedIso).productionEquiv R q =
      ⟨q.1, q.2.map (G.toCountableRefEquiv q.1).toEmbedding⟩ := rfl

/-- **Production data read on the thinned skeleton are carried**: through the isomorphism, the
countable reading of production data on the thinned skeleton is the finite reading. -/
theorem thinnedProdFun_toCountableSkeleton (f : G.ProdFun) {R : V}
    (q : G.thinned.Production R) :
    (G.toCountableSkeleton).thinnedProdFun f R
        ((toCountableThinnedIso).productionEquiv R q) = G.thinnedProdFun f R q := rfl

/-- **The thinned law is carried**: at rows `Q ≥ 0` and a share scale `𝔰 ≥ 1`, the countable
thinned law of the rows read in `[0, ∞]` at `p` with the image of a kept set `A` (the production
`Skeleton.toCountableThinnedIso` assigns to `(p, A)`) is the finite thinned law read in
`[0, ∞]`. -/
theorem thinnedLaw_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {s : ℝ} (hs : 1 ≤ s) {R : V} (p : G.Production R) (A : Finset (G.ChildRef p)) :
    (G.toCountableSkeleton).thinnedLaw (fun R p => ENNReal.ofReal (Q R p)) (ENNReal.ofReal s) R
        ⟨p, A.map (G.toCountableRefEquiv p).toEmbedding⟩ =
      ENNReal.ofReal (G.thinnedLaw Q s R ⟨p, A⟩) := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hsize : (G.toCountableSkeleton).refCount p = ∑ S, G.mult R p S := by
    rw [← CountableSkeleton.card_childRef, ← G.card_childRef p]
    exact (Fintype.card_congr (G.toCountableRefEquiv p)).symm
  rw [CountableSkeleton.thinnedLaw_apply, thinnedLaw_apply,
    Finset.card_map, hsize, ENNReal.ofReal_mul (mul_nonneg (hQ R p) (by positivity)),
    ENNReal.ofReal_mul (hQ R p), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (sub_nonneg.mpr hinv), ENNReal.ofReal_sub 1 (inv_nonneg.mpr hs0.le),
    ENNReal.ofReal_inv_of_pos hs0, ENNReal.ofReal_one]

/- Forgetting the thinning recovers the rows, read through the countable thinned law: the
conclusion of `Skeleton.sum_thinnedLaw` at rows `Q ≥ 0` and a share scale `𝔰 ≥ 1`. -/
example {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ} (hs : 1 ≤ s) {R : V}
    (p : G.Production R) :
    ∑ A : Finset (G.ChildRef p), G.thinnedLaw Q s R ⟨p, A⟩ = Q R p := by
  have hnn : ∀ A : Finset (G.ChildRef p), 0 ≤ G.thinnedLaw Q s R ⟨p, A⟩ := fun A => by
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
    rw [thinnedLaw_apply]
    exact mul_nonneg (mul_nonneg (hQ R p) (by positivity))
      (pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hs)) _)
  rw [← ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun A _ => hnn A) (hQ R p),
    ENNReal.ofReal_sum_of_nonneg fun A _ => hnn A]
  have h1 := CountableSkeleton.sum_thinnedLaw (G := G.toCountableSkeleton)
    (fun R p => ENNReal.ofReal (Q R p)) (ENNReal.one_le_ofReal.mpr hs) (R := R) p
  have h2 : ∀ A : Finset (G.ChildRef p), ENNReal.ofReal (G.thinnedLaw Q s R ⟨p, A⟩) =
      (G.toCountableSkeleton).thinnedLaw (fun R p => ENNReal.ofReal (Q R p))
        (ENNReal.ofReal s) R ⟨p, Equiv.finsetCongr (G.toCountableRefEquiv p) A⟩ := fun A =>
    (thinnedLaw_toCountableSkeleton hQ hs p A).symm
  rw [Fintype.sum_congr _ _ h2, ← h1]
  exact Fintype.sum_equiv (Equiv.finsetCongr (G.toCountableRefEquiv p)) _ _ fun A => rfl

end Thinned

end Skeleton

end PricedGrammars

end

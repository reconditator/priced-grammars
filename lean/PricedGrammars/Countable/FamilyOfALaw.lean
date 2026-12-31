/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RealAction
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Classical.NonnegKernel.RealActionRow
import PricedGrammars.Countable.Finishing

/-!
# The family of a law on countable skeletons: a law with any solved charges is a solved pricing

On a countable skeleton at a charge `γ` positive on every production, with no charge floor, no
positive rule floor (RF), no reach and no irreducibility: for a proper strictly positive law `Q` and
a vector `y ∈ (0, ∞)^V`, the family `sp^y_p = Q(p|R)·γ_y(p)/y(R)` is unnormalised shares at which
`y` is fixed by the charged operator and the pricing output at `y` is `Q`; conversely every solved
pair is the family of exactly one law, its priced law. Along the family the share scale is
`ms_R(sp^y) = (d^γ_Q(R) + (M_Q y)(R))/y(R)`; where the expected charge `Γ̄^γ_Q` is finite it is read
through the excess `zx = y − Γ̄^γ_Q`, and the slices of the family by the share scale are the
supersolutions of `d^γ_Q + M_Q y ≤ 𝔰y`, above the discounted expected charge `Γ̄^{γ,𝔰}_Q`, with the
slice `ms ≡ 𝔰` the discounted expected charge plus the finite `𝔰`-harmonic directions.

## Main results

* `CountableSkeleton.chargedPhiAtShares_lawFamily`, `CountableSkeleton.pricingOutput_lawFamily` —
  positive charge, any law, `y` finite (and positive for the output): `y` is fixed by the
  charged operator at the family, and the pricing output there is the law.
* `CountableSkeleton.lawFamily_prices`, `CountableSkeleton.pricedLaw_lawFamily` — positive charge,
  strictly positive law, `y ∈ (0, ∞)^V`: `(sp^y, y)` is a solved pair whose priced law is `Q`.
* `CountableSkeleton.IsSolvedCharge.lawFamily_pricedLaw`,
  `CountableSkeleton.IsSolvedCharge.eq_pricedLaw_of_lawFamily_eq`,
  `CountableSkeleton.IsSolvedCharge.existsUnique_lawFamily_eq` — positive charge: at a solved
  charge `y` of shares `m`, `m` is the family at `y` of the priced law, and of no other law.
* `CountableSkeleton.lawFamily_bij` — positive charge: `(Q, y) ↦ (sp^y, y)` is a bijection from
  strictly positive laws times `(0, ∞)^V` onto the solved pairs.
* `CountableSkeleton.shareScale_lawFamily` — no hypothesis:
  `ms_R(sp^y) = (d^γ_Q(R) + (M_Q y)(R))/y(R)`.
* `CountableSkeleton.shareScale_lawFamily_eq_top_iff`,
  `CountableSkeleton.shareScale_lawFamily_ne_top` — `y(R) ∈ (0, ∞)`: the share scale is
  infinite exactly where `d^γ_Q(R)` or `(M_Q y)(R)` is; at a rule with finitely many productions and
  `y` finite it is finite.
* `CountableSkeleton.chargePerNode_add_meanMatrix_smul_lawFamily` — `y ∈ (0, ∞)^V`:
  `d^γ_Q + M_Q y = ms(sp^y) ⊙ y`.
* `CountableSkeleton.chargePerNode_meanMatrix_eq_of_shareScale_lawFamily_eq` — two laws whose
  families have the same share scale at `R` at every `y ∈ (0, ∞)^V` have the same charge per node
  and mean row at `R`, where the first charge per node at `R` is finite and both mean rows at `R`
  have finite entries.
* `CountableSkeleton.toReal_shareScale_lawFamily` — finite expected charge, `y(R) ∈ (0, ∞)`,
  `(M_Q y)(R)` finite: `ms_R(sp^y) = 1 + (M_Q zx − zx)(R)/y(R)` in `ℝ`.
* `CountableSkeleton.toReal_lawFamily`, `CountableSkeleton.lawFamily_first_eq_mul_chartInv`,
  `CountableSkeleton.tsum_lawFamily_second` — at a finite expected charge and `y` finite, the split
  of the shares rule by rule into `Q(p|R)·Γ̄^γ_Q(p)/y(R)` (at a positive charge, the exact read-off
  times `Γ̄^γ_Q(R)/y(R)`) and `Q(p|R)·Σ_S c_p(S)·zx(S)/y(R)`, whose sum over the row is
  `(M_Q zx)(R)/y(R)` where also `y(R) > 0` and `(M_Q y)(R)` is finite.
* `CountableSkeleton.isShareProfile_chartInv` — positive charge, strictly positive law of finite
  expected charge: the exact read-off is a share profile.
* `CountableSkeleton.shareScale_lawFamily_eq_one_iff`,
  `CountableSkeleton.shareScale_lawFamily_le_one_iff` — finite expected charge,
  `y ∈ (0, ∞)^V`: `ms ≡ 1` exactly when the excess is real harmonic, `ms ≤ 1` at every rule exactly
  when it is real superharmonic.
* `CountableSkeleton.shareScale_lawFamily_le_iff`, `CountableSkeleton.shareScale_lawFamily_eq_iff`
  — `y ∈ (0, ∞)^V`: `ms(sp^y) ≤ 𝔰` (`= 𝔰`) at every rule iff `d^γ_Q + M_Q y ≤ 𝔰y` (`= 𝔰y`).
* `CountableSkeleton.discountedExpectedCharge_le_of_shareScale_lawFamily_le`,
  `CountableSkeleton.exists_shareScale_lawFamily_le_iff`,
  `CountableSkeleton.isLeast_shareScale_lawFamily_le` — `𝔰 ∈ (0, ∞)`: every point of share scale
  at most `𝔰` lies above `Γ̄^{γ,𝔰}_Q`; at a positive charge such points exist iff `Γ̄^{γ,𝔰}_Q` is
  finite, and it is then the least of them.
* `CountableSkeleton.shareScale_lawFamily_eq_set` — positive charge, `𝔰 ∈ (0, ∞)`, `Γ̄^{γ,𝔰}_Q`
  finite: the points of share scale `𝔰` at every rule are `Γ̄^{γ,𝔰}_Q + h`, `h` finite with
  `M_Q h = 𝔰h`.
* `CountableSkeleton.isShareProfile_lawFamily_div` — positive charge, strictly positive law,
  `𝔰 ∈ (0, ∞)`, `Γ̄^{γ,𝔰}_Q` finite: the read-off at share scale `𝔰`, `sp^y/𝔰` at
  `y = Γ̄^{γ,𝔰}_Q`, is a share profile.
* `CountableSkeleton.shareScale_lawFamily_eq_top_of_meanMatrix_eq_top`,
  `CountableSkeleton.shareScale_lawFamily_eq_top_of_chargePerNode_eq_top` — any law: an infinite
  mean entry towards a rule where `y > 0`, or an infinite charge per node, makes the share scale `∞`
  at every `y` finite at the rule.
* `CountableSkeleton.setOf_shareScale_lawFamily_eq_one` — positive charge, any law `Q`: the vectors
  `y ∈ (0, ∞)^V` with `ms(sp^y) ≡ 1` are the finite vectors `Γ̄^γ_Q + 𝔥`, `𝔥` finite and
  `M_Q`-harmonic.
* `CountableSkeleton.setOf_isSolvedPair_pricingOutput_eq` — positive charge, strictly positive law
  `Q`: the solved charges of the solved pairs with output `Q` and share scale one are the same
  vectors; `CountableSkeleton.IsSolvedPair.isPositiveLaw_of_pricingOutput_eq` — the output of a
  solved pair is strictly positive.

## Modeling decisions

* **The family, the solved pairs and the read-offs** are `lawFamily`,
  `IsSolvedPair`, `IsSolvedCharge.pricedLaw`, `chartInv` (the exact read-off is the family at the
  law's own expected charge, and the read-off at a point is the family at that point).
* **Values in `[0, ∞]`.** The share-scale identities are stated in `[0, ∞]` with no summability
  hypothesis; the statements about the excess, a real vector of either sign, are stated in `ℝ`
  through the real action `NonnegKernel.realAction` and the predicates
  `NonnegKernel.IsRealHarmonic`, `NonnegKernel.IsRealSuperharmonic`, at rules where the
  `[0, ∞]` quantities they read are finite.
* **The discounted expected charge** at share scale `𝔰` is `discountedExpectedCharge γ Q 𝔰`, read
  at `𝔰 ∈ (0, ∞)`; at `𝔰 = 1` it is the expected charge (`discountedExpectedCharge_one`).
* **A law is read, never edited**: every law here is given, or is the priced law of a solved
  charge.
* **The slice at share scale one** is stated on the family first, with no positivity of `Q`;
  read through solved pairs it needs `Q` strictly positive (the output of a solved pair always
  is). The right side is restricted to finite vectors: for a law of infinite expected charge both
  sides are empty.

## Scope

* The formula of the share scale in the excess needs `(M_Q y)(R)` finite: where it is infinite the
  share scale is `⊤` and the real action on the excess is not meaningful at `R`.
* The share scales determine the charge per node and the mean row at a rule only where the charge
  per node is finite and the mean rows have finite entries: a row with an infinite charge per node
  or an infinite mean entry has `ms_R ≡ ⊤` whatever the rest of the row, and there the share scales
  determine neither (`shareScale_lawFamily_eq_top_of_chargePerNode_eq_top`,
  `shareScale_lawFamily_eq_top_of_meanMatrix_eq_top`).
* The size-biased reading of the second term on the slice `ms ≡ 1` is not formalised.
* Nothing here says that `y` is the least fixed point of the charged operator at `sp^y`, or that the
  shares determine the solved charge.

## Tags

countable skeleton, family of a law, solved pair, share scale, excess, harmonic, discounted
expected charge, read-off
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### The pair correspondence -/

/-- The family's share over the production charge is the law's row over
`y(R)`, at a positive charge and a finite `y`. -/
theorem lawFamily_div_prodCharge (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) {y : V → ℝ≥0∞}
    (hfin : ∀ S, y S ≠ ⊤) (R : V) (p : G.Production R) :
    G.lawFamily γ Q y R p / G.prodCharge γ y p = Q.productionLaw R p / y R := by
  rw [lawFamily_apply, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm,
    mul_assoc (Q.productionLaw R p), ENNReal.mul_inv_cancel (prodCharge_pos y (hγ R p)).ne'
      (prodCharge_ne_top γ hfin p), mul_one]

/-- **`y` is fixed by the charged operator at the family of a law at `y`**: at a positive charge and
`y` finite at every rule, for any law (zero entries allowed). -/
theorem chargedPhiAtShares_lawFamily (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw)
    {y : V → ℝ≥0∞} (hfin : ∀ S, y S ≠ ⊤) : G.chargedPhiAtShares γ (G.lawFamily γ Q y) y = y := by
  funext R
  rw [chargedPhiAtShares_apply]
  simp_rw [lawFamily_div_prodCharge hγ Q hfin R, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, inv_inv]

/-- **The pricing output at the family of a law at `y` is the law**: at a positive charge and `y`
finite and positive at every rule, for any law. -/
theorem pricingOutput_lawFamily (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) {y : V → ℝ≥0∞}
    (hpos : ∀ S, 0 < y S) (hfin : ∀ S, y S ≠ ⊤) :
    G.pricingOutput γ (G.lawFamily γ Q y) y = Q.rows := by
  funext R p
  rw [pricingOutput_apply, mul_comm, mul_div_assoc, lawFamily_div_prodCharge hγ Q hfin R p,
    ProperLaw.rows_apply, ENNReal.mul_div_cancel (hpos R).ne' (hfin R)]

/-- **The family of a law is a solved pair pricing the law**: at a
positive charge, for a strictly positive law `Q` and `y ∈ (0, ∞)^V`, `(sp^y, y)` is a solved pair
and the pricing output at `y` is `Q`. -/
theorem lawFamily_prices (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    {y : V → ℝ≥0∞} (hpos : ∀ S, 0 < y S) (hfin : ∀ S, y S ≠ ⊤) :
    G.IsSolvedPair γ (G.lawFamily γ Q y) y ∧ G.pricingOutput γ (G.lawFamily γ Q y) y = Q.rows :=
  ⟨⟨isUnnormalizedShares_lawFamily hγ hQ hpos hfin,
    ⟨hpos, hfin, chargedPhiAtShares_lawFamily hγ Q hfin⟩⟩, pricingOutput_lawFamily hγ Q hpos hfin⟩

/-- **The law priced at the family's solved pair is the law.** Here `γ` is a positive charge, the
law `Q` is strictly positive, and the family is taken at a vector `y` that is strictly positive and
finite at every rule. -/
theorem pricedLaw_lawFamily (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    {y : V → ℝ≥0∞} (hpos : ∀ S, 0 < y S) (hfin : ∀ S, y S ≠ ⊤) :
    (lawFamily_prices hγ hQ hpos hfin).1.solved.pricedLaw = Q := by
  ext R p
  rw [IsSolvedCharge.pricedLaw_productionLaw, (lawFamily_prices hγ hQ hpos hfin).2,
    ProperLaw.rows_apply]

/-- **Every solved charge is the family of its priced law**: at a positive charge, at a solved
charge `y` of shares `m`, the family of the priced law at `y` is `m`. -/
theorem IsSolvedCharge.lawFamily_pricedLaw (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m y) :
    G.lawFamily γ h.pricedLaw y = m := by
  funext R p
  rw [lawFamily_apply, h.pricedLaw_productionLaw, pricingOutput_apply,
    ENNReal.div_mul_cancel (prodCharge_pos y (hγ R p)).ne' (prodCharge_ne_top γ h.ne_top p),
    ENNReal.mul_div_cancel_right (h.pos R).ne' (h.ne_top R)]

/-- **At most one law**: at a positive charge, a law whose family at a solved charge `y` of shares
`m` is `m` is the priced law. -/
theorem IsSolvedCharge.eq_pricedLaw_of_lawFamily_eq (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m y)
    {Q : G.ProperLaw} (hQ : G.lawFamily γ Q y = m) : Q = h.pricedLaw := by
  ext R p
  rw [h.pricedLaw_productionLaw, ← hQ, pricingOutput_lawFamily hγ Q h.pos h.ne_top,
    ProperLaw.rows_apply]

/-- **A solved charge is the family of exactly one law**, at a positive charge. -/
theorem IsSolvedCharge.existsUnique_lawFamily_eq (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m y) :
    ∃! Q : G.ProperLaw, G.lawFamily γ Q y = m :=
  ⟨h.pricedLaw, h.lawFamily_pricedLaw hγ, fun _ hQ => h.eq_pricedLaw_of_lawFamily_eq hγ hQ⟩

/-- **The pair correspondence is a bijection**: at a positive charge, `(Q, y) ↦ (sp^y, y)` maps
the strictly positive laws times `(0, ∞)^V` bijectively onto the solved pairs. -/
theorem lawFamily_bij (hγ : G.IsPositiveCharge γ) :
    Set.BijOn (fun Qy : G.ProperLaw × (V → ℝ≥0∞) => (G.lawFamily γ Qy.1 Qy.2, Qy.2))
      {Qy | IsPositiveLaw Qy.1 ∧ (∀ R, 0 < Qy.2 R) ∧ ∀ R, Qy.2 R ≠ ⊤}
      {my | G.IsSolvedPair γ my.1 my.2} := by
  refine ⟨fun Qy ⟨hQ, hpos, hfin⟩ => (lawFamily_prices hγ hQ hpos hfin).1, ?_, ?_⟩
  · rintro ⟨Q₁, y₁⟩ ⟨hQ₁, hpos₁, hfin₁⟩ ⟨Q₂, y₂⟩ - heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hm, rfl⟩ := heq
    have hs := (lawFamily_prices hγ hQ₁ hpos₁ hfin₁).1.solved
    rw [Prod.mk.injEq]
    exact ⟨(hs.eq_pricedLaw_of_lawFamily_eq hγ rfl).trans
      (hs.eq_pricedLaw_of_lawFamily_eq hγ hm.symm).symm, rfl⟩
  · rintro ⟨m, y⟩ ⟨hm, hs⟩
    exact ⟨(hs.pricedLaw, y), ⟨hs.isPositiveLaw_pricedLaw hm, hs.pos, hs.ne_top⟩,
      by
        change (G.lawFamily γ hs.pricedLaw y, y) = (m, y)
        rw [hs.lawFamily_pricedLaw hγ]⟩

/-! ### The share scale along the family -/

/-- **The share scale along the family**: `ms_R(sp^y) = (d^γ_Q(R) + (M_Q y)(R))/y(R)`, for every
law and every `y`, with no hypothesis. -/
theorem shareScale_lawFamily (Q : G.ProperLaw) (y : V → ℝ≥0∞) (R : V) :
    G.shareScale (G.lawFamily γ Q y) R =
      (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y) R / y R := by
  rw [shareScale_apply, chargePerNode_add_meanMatrix_smul_apply]
  simp_rw [lawFamily_apply, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  rfl

/-- **Where the share scale is infinite**: at `y(R) ∈ (0, ∞)`, the share scale of the family is
`⊤` exactly where `d^γ_Q(R)` or `(M_Q y)(R)` is. -/
theorem shareScale_lawFamily_eq_top_iff (Q : G.ProperLaw) {y : V → ℝ≥0∞} {R : V}
    (hpos : 0 < y R) (hfin : y R ≠ ⊤) :
    G.shareScale (G.lawFamily γ Q y) R = ⊤ ↔
      G.chargePerNode γ Q.rows R = ⊤ ∨ (G.meanMatrix Q.rows • y) R = ⊤ := by
  rw [shareScale_lawFamily, ENNReal.div_eq_top, Pi.add_apply, ENNReal.add_eq_top]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h hpos.ne'
    · exact h
  · exact fun h => Or.inr ⟨h, hfin⟩

/-- **At a rule with finitely many productions the share scale is finite**: at `y` finite at every
rule and positive at `R`, a rule with finitely many productions has a finite share scale along the
family. -/
theorem shareScale_lawFamily_ne_top (Q : G.ProperLaw) {y : V → ℝ≥0∞} {R : V}
    [Finite (G.Production R)] (hpos : 0 < y R) (hfin : ∀ S, y S ≠ ⊤) :
    G.shareScale (G.lawFamily γ Q y) R ≠ ⊤ := by
  have := Fintype.ofFinite (G.Production R)
  rw [shareScale_apply, tsum_fintype]
  refine ENNReal.sum_ne_top.mpr fun p _ => ?_
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (prodCharge_ne_top γ hfin p)) hpos.ne'

/-- **The charge per node plus the mean matrix at `y` is the share scale times `y`** along the
family, at `y ∈ (0, ∞)^V`: `d^γ_Q + M_Q y = ms(sp^y) ⊙ y`. -/
theorem chargePerNode_add_meanMatrix_smul_lawFamily (Q : G.ProperLaw) {y : V → ℝ≥0∞}
    (hpos : ∀ S, 0 < y S) (hfin : ∀ S, y S ≠ ⊤) :
    G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y =
      fun R => G.shareScale (G.lawFamily γ Q y) R * y R := by
  funext R
  rw [shareScale_lawFamily, ENNReal.div_mul_cancel (hpos R).ne' (hfin R)]

/-- **A positive test vector with a finite mean at a rule**: for two row functions whose mean
rows at `R` have finite entries, some `y` finite and positive at every rule has `(M_Q y)(R)` and
`(M_{Q'} y)(R)` finite. -/
theorem exists_meanMatrix_smul_apply_ne_top (Q Q' : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (hM : ∀ S, G.meanMatrix Q R S ≠ ⊤) (hM' : ∀ S, G.meanMatrix Q' R S ≠ ⊤) :
    ∃ y : V → ℝ≥0∞, (∀ S, 0 < y S) ∧ (∀ S, y S ≠ ⊤) ∧
      (G.meanMatrix Q • y) R ≠ ⊤ ∧ (G.meanMatrix Q' • y) R ≠ ⊤ := by
  classical
  set s : Set V := {S | G.meanMatrix Q R S ≠ 0 ∨ G.meanMatrix Q' R S ≠ 0} with hs
  have hsub : s ⊆ ⋃ p : G.Production R, ((G.mult R p).support : Set V) := by
    intro S hS
    rcases hS with h | h <;>
    · obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff _ R S).mp h
      exact Set.mem_iUnion.mpr ⟨p, Finsupp.mem_support_iff.mpr hp⟩
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.mp
    ((Set.countable_iUnion fun p => (G.mult R p).support.countable_toSet).mono hsub)
  set D : V → ℝ≥0∞ := fun S => 1 + G.meanMatrix Q R S + G.meanMatrix Q' R S with hD
  have hDtop : ∀ S, D S ≠ ⊤ := fun S =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hM S⟩, hM' S⟩
  have hD0 : ∀ S, D S ≠ 0 := fun S => by simp [hD]
  set y : V → ℝ≥0∞ := fun S => if h : S ∈ s then 2⁻¹ ^ f ⟨S, h⟩ / D S else 1 with hy
  have hpos : ∀ S, 0 < y S := fun S => by
    by_cases h : S ∈ s
    · simp only [hy, dif_pos h]
      exact ENNReal.div_pos (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
        (hDtop S)
    · simp [hy, dif_neg h]
  have hfin : ∀ S, y S ≠ ⊤ := fun S => by
    by_cases h : S ∈ s
    · simp only [hy, dif_pos h]
      exact ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)) (hD0 S)
    · simp [hy, dif_neg h]
  have hbound : ∀ (K : NonnegKernel V), (∀ S, K R S ≤ D S) → (∀ S, S ∉ s → K R S = 0) →
      (K • y) R ≠ ⊤ := by
    intro K hKD hK0
    rw [NonnegKernel.smul_apply, ← tsum_subtype_eq_of_support_subset (s := s) (fun S hS => by
      by_contra h
      exact hS (show K R S * y S = 0 by rw [hK0 S h, zero_mul]))]
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) ?_ ?_
    · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    · refine le_trans (ENNReal.tsum_le_tsum fun S => ?_)
        (ENNReal.tsum_comp_le_tsum_of_injective hf fun n => (2⁻¹ : ℝ≥0∞) ^ n)
      simp only [hy, dif_pos S.2]
      exact (mul_le_mul_left (hKD S) _).trans_eq (ENNReal.mul_div_cancel (hD0 S) (hDtop S))
  refine ⟨y, hpos, hfin, hbound _ (fun S => ?_) (fun S hS => ?_),
    hbound _ (fun S => ?_) (fun S hS => ?_)⟩
  · exact le_add_self.trans (le_self_add)
  · by_contra h
    exact hS (Or.inl h)
  · exact le_add_self
  · by_contra h
    exact hS (Or.inr h)

/-- **The share scales along the family determine the first moments at a rule**: two laws whose
families have the same share scale at `R` at every `y ∈ (0, ∞)^V` have the same charge per node and
the same mean row at `R`, provided the first law's charge per node at `R` is finite and both mean
rows at `R` have finite entries. -/
theorem chargePerNode_meanMatrix_eq_of_shareScale_lawFamily_eq {Q Q' : G.ProperLaw} {R : V}
    (h : ∀ y : V → ℝ≥0∞, (∀ S, 0 < y S) → (∀ S, y S ≠ ⊤) →
      G.shareScale (G.lawFamily γ Q y) R = G.shareScale (G.lawFamily γ Q' y) R)
    (hd : G.chargePerNode γ Q.rows R ≠ ⊤) (hM : ∀ S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hM' : ∀ S, G.meanMatrix Q'.rows R S ≠ ⊤) :
    G.chargePerNode γ Q'.rows R = G.chargePerNode γ Q.rows R ∧
      ∀ S, G.meanMatrix Q'.rows R S = G.meanMatrix Q.rows R S := by
  classical
  have hA : ∀ y : V → ℝ≥0∞, (∀ S, 0 < y S) → (∀ S, y S ≠ ⊤) →
      G.chargePerNode γ Q.rows R + (G.meanMatrix Q.rows • y) R =
        G.chargePerNode γ Q'.rows R + (G.meanMatrix Q'.rows • y) R := by
    intro y hpos hfin
    have := h y hpos hfin
    rw [shareScale_lawFamily, shareScale_lawFamily] at this
    have h2 := congrArg (· * y R) this
    simp only [ENNReal.div_mul_cancel (hpos R).ne' (hfin R), Pi.add_apply] at h2
    exact h2
  obtain ⟨y, hpos, hfin, ha, ha'⟩ := exists_meanMatrix_smul_apply_ne_top Q.rows Q'.rows hM hM'
  have hscale : ∀ (Q₀ : G.ProperLaw) (t : ℝ≥0∞),
      (G.meanMatrix Q₀.rows • (t • y)) R = t * (G.meanMatrix Q₀.rows • y) R := fun Q₀ t => by
    rw [smul_comm, Pi.smul_apply, smul_eq_mul]
  have htpos : ∀ S, 0 < ((2⁻¹ : ℝ≥0∞) • y) S := fun S =>
    ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (hpos S).ne'
  have htfin : ∀ S, ((2⁻¹ : ℝ≥0∞) • y) S ≠ ⊤ := fun S =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) (hfin S)
  have e1 := hA y hpos hfin
  have e2 := hA _ htpos htfin
  rw [hscale, hscale] at e2
  have hd' : G.chargePerNode γ Q'.rows R ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at e1
    exact ENNReal.add_ne_top.mpr ⟨hd, ha⟩ e1
  have hI : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_add hd ha, ENNReal.toReal_add hd' ha'] at r1
  rw [ENNReal.toReal_add hd (ENNReal.mul_ne_top hI ha),
    ENNReal.toReal_add hd' (ENNReal.mul_ne_top hI ha'), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at r2
  have hdd : (G.chargePerNode γ Q'.rows R).toReal = (G.chargePerNode γ Q.rows R).toReal := by
    linarith
  have hdeq : G.chargePerNode γ Q'.rows R = G.chargePerNode γ Q.rows R :=
    (ENNReal.toReal_eq_toReal_iff' hd' hd).mp hdd
  have haeq : (G.meanMatrix Q.rows • y) R = (G.meanMatrix Q'.rows • y) R := by
    rw [hdeq] at e1
    exact (ENNReal.add_right_inj hd).mp e1
  refine ⟨hdeq, fun S => ?_⟩
  set e : V → ℝ≥0∞ := fun T => if T = S then 1 else 0 with he
  have hepos : ∀ T, 0 < (y + e) T := fun T => (hpos T).trans_le le_self_add
  have hefin : ∀ T, (y + e) T ≠ ⊤ := fun T => ENNReal.add_ne_top.mpr ⟨hfin T, by
    simp only [he]; split_ifs <;> simp⟩
  have hsingle : ∀ (Q₀ : G.ProperLaw), (G.meanMatrix Q₀.rows • e) R = G.meanMatrix Q₀.rows R S :=
    fun Q₀ => by
      rw [NonnegKernel.smul_apply]
      simp only [he, mul_ite, mul_one, mul_zero]
      exact tsum_ite_eq S _
  have e3 := hA _ hepos hefin
  rw [smul_add, smul_add, Pi.add_apply, Pi.add_apply, hsingle, hsingle, hdeq, ← add_assoc,
    ← add_assoc, haeq] at e3
  exact ((ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨hd, ha'⟩)).mp e3).symm

/-! ### The share scale in terms of the excess -/

/-- At a finite expected charge, `(M_Q Γ̄^γ_Q)(R)`, the second term of the splitting
`Γ̄^γ_Q = d^γ_Q + M_Q Γ̄^γ_Q` (`CountableSkeleton.expectedCharge_eq`), is finite. -/
theorem meanMatrix_smul_expectedCharge_ne_top {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hΓ : G.HasFiniteExpectedCharge γ Q) (R : V) :
    (G.meanMatrix Q • G.expectedCharge γ Q) R ≠ ⊤ := by
  have h := congrFun (expectedCharge_eq γ Q) R
  rw [Pi.add_apply] at h
  exact ne_top_of_le_ne_top (hΓ R) (h ▸ le_add_self)

theorem chargePerNode_ne_top_of_hasFiniteExpectedCharge {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hΓ : G.HasFiniteExpectedCharge γ Q) (R : V) : G.chargePerNode γ Q R ≠ ⊤ := by
  have h := congrFun (expectedCharge_eq γ Q) R
  rw [Pi.add_apply] at h
  exact ne_top_of_le_ne_top (hΓ R) (h ▸ le_self_add)

/-- `d^γ_Q(R) = Γ̄^γ_Q(R) − (M_Q Γ̄^γ_Q)(R)` in `ℝ`, at a finite expected charge. -/
theorem toReal_chargePerNode {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hΓ : G.HasFiniteExpectedCharge γ Q) (R : V) :
    (G.chargePerNode γ Q R).toReal =
      (G.expectedCharge γ Q R).toReal -
        ((G.meanMatrix Q • G.expectedCharge γ Q) R).toReal := by
  have h := congrFun (expectedCharge_eq γ Q) R
  rw [Pi.add_apply] at h
  rw [h, ENNReal.toReal_add (chargePerNode_ne_top_of_hasFiniteExpectedCharge hΓ R)
    (meanMatrix_smul_expectedCharge_ne_top hΓ R), add_sub_cancel_right]

/-- The real action of the mean matrix on the excess at a rule where `(M_Q y)(R)` is finite, at a
finite expected charge: `(M_Q zx)(R) = (M_Q y)(R) − (M_Q Γ̄^γ_Q)(R)`. -/
theorem realAction_excess_apply {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hΓ : G.HasFiniteExpectedCharge γ Q) {y : V → ℝ≥0∞} {R : V}
    (hMy : (G.meanMatrix Q • y) R ≠ ⊤) :
    (G.meanMatrix Q).realAction (G.excess γ Q y) R =
      ((G.meanMatrix Q • y) R).toReal -
        ((G.meanMatrix Q • G.expectedCharge γ Q) R).toReal :=
  NonnegKernel.realAction_toReal_sub_apply hMy (meanMatrix_smul_expectedCharge_ne_top hΓ R)

/-- **The share scale in terms of the excess**: at a finite expected charge, `y(R) ∈ (0, ∞)` and
`(M_Q y)(R)` finite, `ms_R(sp^y) = 1 + ((M_Q zx)(R) − zx(R))/y(R)` in `ℝ`, with `zx = y − Γ̄^γ_Q`
the excess. -/
theorem toReal_shareScale_lawFamily {Q : G.ProperLaw} (hΓ : G.HasFiniteExpectedCharge γ Q.rows)
    {y : V → ℝ≥0∞} {R : V} (hpos : 0 < y R) (hfin : y R ≠ ⊤)
    (hMy : (G.meanMatrix Q.rows • y) R ≠ ⊤) :
    (G.shareScale (G.lawFamily γ Q y) R).toReal =
      1 + ((G.meanMatrix Q.rows).realAction (G.excess γ Q.rows y) R -
        G.excess γ Q.rows y R) / (y R).toReal := by
  have hy0 : (y R).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hfin⟩
  rw [shareScale_lawFamily, ENNReal.toReal_div, Pi.add_apply,
    ENNReal.toReal_add (chargePerNode_ne_top_of_hasFiniteExpectedCharge hΓ R) hMy,
    toReal_chargePerNode hΓ R, realAction_excess_apply hΓ hMy, excess_apply]
  field_simp
  ring

/-- **The split of the shares, rule by rule**: at a finite expected charge and `y` finite at every
rule, `sp^y_p = Q(p|R)·Γ̄^γ_Q(p)/y(R) + Q(p|R)·Σ_S c_p(S)·zx(S)/y(R)` in `ℝ`. -/
theorem toReal_lawFamily {Q : G.ProperLaw} (hΓ : G.HasFiniteExpectedCharge γ Q.rows)
    {y : V → ℝ≥0∞} (hfin : ∀ S, y S ≠ ⊤) (R : V) (p : G.Production R) :
    (G.lawFamily γ Q y R p).toReal =
      (Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R).toReal +
        (Q.rows R p).toReal *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows y S) /
            (y R).toReal := by
  rw [lawFamily_apply, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_mul, prodChargeAtExpected_apply, prodCharge, prodCharge,
    ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hfin S)),
    ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hΓ S)),
    ENNReal.toReal_sum fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hfin S),
    ENNReal.toReal_sum fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hΓ S)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, excess_apply, ProperLaw.rows_apply,
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- **The first term of the split is the exact read-off scaled**: at a positive charge and a
finite expected charge, `Q(p|R)·Γ̄^γ_Q(p)/y(R) = (Γ̄^γ_Q(R)/y(R))·sp^{Γ̄^γ_Q}_p`. -/
theorem lawFamily_first_eq_mul_chartInv (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (y : V → ℝ≥0∞) (R : V) (p : G.Production R) :
    Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R =
      G.expectedCharge γ Q.rows R / y R * G.chartInv γ Q R p := by
  have h1 := ENNReal.mul_inv_cancel (expectedCharge_pos hγ Q R).ne' (hΓ R)
  calc Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R
      = Q.rows R p * G.prodChargeAtExpected γ Q.rows R p * (y R)⁻¹ *
          (G.expectedCharge γ Q.rows R * (G.expectedCharge γ Q.rows R)⁻¹) := by
        rw [h1, mul_one, div_eq_mul_inv]
    _ = _ := by
        rw [chartInv_apply, ProperLaw.rows_apply, div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- **The exact read-off is a share profile**: at a positive charge, for a strictly positive law
of finite expected charge, `sp^{Γ̄^γ_Q}` is unnormalised shares of share scale one at every rule. -/
theorem isShareProfile_chartInv (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hΓ : G.HasFiniteExpectedCharge γ Q.rows) :
    G.IsShareProfile (G.chartInv γ Q) := by
  refine ⟨isUnnormalizedShares_chartInv hγ hQ hΓ, fun R => ?_⟩
  rw [chartInv, shareScale_lawFamily, ← expectedCharge_eq,
    ENNReal.div_self (expectedCharge_pos hγ Q R).ne' (hΓ R)]

/-- **The second terms of the split sum to `(M_Q zx)(R)/y(R)`**: at a finite expected charge,
`y` finite at every rule and positive at `R`, and `(M_Q y)(R)` finite. -/
theorem tsum_lawFamily_second {Q : G.ProperLaw}
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) {y : V → ℝ≥0∞} (hfin : ∀ S, y S ≠ ⊤) {R : V}
    (hpos : 0 < y R) (hMy : (G.meanMatrix Q.rows • y) R ≠ ⊤) :
    ∑' p, (Q.rows R p).toReal *
        (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows y S) /
          (y R).toReal =
      (G.meanMatrix Q.rows).realAction (G.excess γ Q.rows y) R / (y R).toReal := by
  have hms : G.shareScale (G.lawFamily γ Q y) R ≠ ⊤ := by
    rw [Ne, shareScale_lawFamily_eq_top_iff Q hpos (hfin R), not_or]
    exact ⟨chargePerNode_ne_top_of_hasFiniteExpectedCharge hΓ R, hMy⟩
  have hfirst : ∑' p, Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R =
      G.expectedCharge γ Q.rows R / y R := by
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    congr 1
    rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
    rfl
  have hfirst_ne : ∑' p, Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R ≠ ⊤ := by
    rw [hfirst]
    exact ENNReal.div_ne_top (hΓ R) hpos.ne'
  have hterm : ∀ p, (Q.rows R p).toReal *
      (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows y S) / (y R).toReal =
      (G.lawFamily γ Q y R p).toReal -
        (Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R).toReal := fun p => by
    rw [toReal_lawFamily hΓ hfin R p]
    ring
  simp_rw [hterm]
  rw [(ENNReal.summable_toReal hms).tsum_sub (ENNReal.summable_toReal hfirst_ne),
    ← ENNReal.tsum_toReal_eq (fun p => ne_top_of_le_ne_top hms (ENNReal.le_tsum p)),
    ← ENNReal.tsum_toReal_eq (fun p => ne_top_of_le_ne_top hfirst_ne
      (ENNReal.le_tsum (f := fun p => Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R) p)),
    ← shareScale_apply, hfirst, shareScale_lawFamily, ENNReal.toReal_div, ENNReal.toReal_div,
    Pi.add_apply, ENNReal.toReal_add (chargePerNode_ne_top_of_hasFiniteExpectedCharge hΓ R) hMy,
    toReal_chargePerNode hΓ R, realAction_excess_apply hΓ hMy]
  ring

/-- At a finite expected charge, for every `y` and `a`, `(d^γ_Q + M_Q y)(R) = a` reads
`(M_Q y)(R) + Γ̄^γ_Q(R) = a + (M_Q Γ̄^γ_Q)(R)`. -/
theorem meanMatrix_smul_add_expectedCharge {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hΓ : G.HasFiniteExpectedCharge γ Q) {y : V → ℝ≥0∞} {R : V} {a : ℝ≥0∞} :
    (G.chargePerNode γ Q + G.meanMatrix Q • y) R = a ↔
      (G.meanMatrix Q • y) R + G.expectedCharge γ Q R =
        a + (G.meanMatrix Q • G.expectedCharge γ Q) R := by
  have h := congrFun (expectedCharge_eq γ Q) R
  rw [Pi.add_apply] at h
  rw [h, Pi.add_apply, ← add_assoc, add_comm ((G.meanMatrix Q • y) R),
    ENNReal.add_left_inj (meanMatrix_smul_expectedCharge_ne_top hΓ R)]

theorem meanMatrix_smul_add_expectedCharge_le {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hΓ : G.HasFiniteExpectedCharge γ Q) {y : V → ℝ≥0∞} {R : V} {a : ℝ≥0∞} :
    (G.chargePerNode γ Q + G.meanMatrix Q • y) R ≤ a ↔
      (G.meanMatrix Q • y) R + G.expectedCharge γ Q R ≤
        a + (G.meanMatrix Q • G.expectedCharge γ Q) R := by
  have h := congrFun (expectedCharge_eq γ Q) R
  rw [Pi.add_apply] at h
  rw [h, Pi.add_apply, ← add_assoc, add_comm ((G.meanMatrix Q • y) R),
    ENNReal.add_le_add_iff_right (meanMatrix_smul_expectedCharge_ne_top hΓ R)]

/-- **`ms ≡ 1` exactly when the excess is harmonic**: at a finite expected charge and
`y ∈ (0, ∞)^V`, the family has share scale one at every rule iff the excess `y − Γ̄^γ_Q` is a real
harmonic vector of the mean matrix. -/
theorem shareScale_lawFamily_eq_one_iff {Q : G.ProperLaw}
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) {y : V → ℝ≥0∞} (hpos : ∀ S, 0 < y S)
    (hfin : ∀ S, y S ≠ ⊤) :
    (∀ R, G.shareScale (G.lawFamily γ Q y) R = 1) ↔
      (G.meanMatrix Q.rows).IsRealHarmonic (G.excess γ Q.rows y) := by
  have hid := chargePerNode_add_meanMatrix_smul_lawFamily (γ := γ) Q hpos hfin
  have hMΓ := meanMatrix_smul_expectedCharge_ne_top hΓ
  have key : (∀ R, G.shareScale (G.lawFamily γ Q y) R = 1) ↔
      ∀ R, (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y) R = y R := by
    refine forall_congr' fun R => ?_
    rw [hid, ← ENNReal.mul_left_inj (hpos R).ne' (hfin R), one_mul]
  rw [key]
  constructor
  · intro h
    have hMy : ∀ R, (G.meanMatrix Q.rows • y) R ≠ ⊤ := fun R =>
      ne_top_of_le_ne_top (hfin R) ((h R) ▸ le_add_self)
    have hK : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ := fun R S =>
      NonnegKernel.ne_top_of_smul_ne_top (hMy R) (hpos S).ne'
    exact (NonnegKernel.isRealHarmonic_toReal_sub_iff hK hfin hΓ hMy hMΓ).mpr fun R =>
      (meanMatrix_smul_add_expectedCharge hΓ).mp (h R)
  · intro h
    have hMy : ∀ R, (G.meanMatrix Q.rows • y) R ≠ ⊤ := fun R =>
      NonnegKernel.smul_apply_ne_top_of_realSummable h.1 hfin (hMΓ R)
    have hK : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ := fun R => (h.1 R).1
    exact fun R => (meanMatrix_smul_add_expectedCharge hΓ).mpr
      ((NonnegKernel.isRealHarmonic_toReal_sub_iff hK hfin hΓ hMy hMΓ).mp h R)

/-- **`ms ≤ 1` at every rule exactly when the excess is superharmonic**: at a finite expected
charge and `y ∈ (0, ∞)^V`, the family has share scale at most one at every rule iff the excess
`y − Γ̄^γ_Q` is a real superharmonic vector of the mean matrix. -/
theorem shareScale_lawFamily_le_one_iff {Q : G.ProperLaw}
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) {y : V → ℝ≥0∞} (hpos : ∀ S, 0 < y S)
    (hfin : ∀ S, y S ≠ ⊤) :
    (∀ R, G.shareScale (G.lawFamily γ Q y) R ≤ 1) ↔
      (G.meanMatrix Q.rows).IsRealSuperharmonic (G.excess γ Q.rows y) := by
  have hid := chargePerNode_add_meanMatrix_smul_lawFamily (γ := γ) Q hpos hfin
  have hMΓ := meanMatrix_smul_expectedCharge_ne_top hΓ
  have key : (∀ R, G.shareScale (G.lawFamily γ Q y) R ≤ 1) ↔
      ∀ R, (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y) R ≤ y R := by
    refine forall_congr' fun R => ?_
    rw [hid, ← ENNReal.mul_le_mul_iff_left (hpos R).ne' (hfin R), one_mul]
  rw [key]
  constructor
  · intro h
    have hMy : ∀ R, (G.meanMatrix Q.rows • y) R ≠ ⊤ := fun R =>
      ne_top_of_le_ne_top (hfin R) (le_add_self.trans (h R))
    have hK : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ := fun R S =>
      NonnegKernel.ne_top_of_smul_ne_top (hMy R) (hpos S).ne'
    exact (NonnegKernel.isRealSuperharmonic_toReal_sub_iff hK hfin hΓ hMy hMΓ).mpr fun R =>
      (meanMatrix_smul_add_expectedCharge_le hΓ).mp (h R)
  · intro h
    have hMy : ∀ R, (G.meanMatrix Q.rows • y) R ≠ ⊤ := fun R =>
      NonnegKernel.smul_apply_ne_top_of_realSummable h.1 hfin (hMΓ R)
    have hK : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ := fun R => (h.1 R).1
    exact fun R => (meanMatrix_smul_add_expectedCharge_le hΓ).mpr
      ((NonnegKernel.isRealSuperharmonic_toReal_sub_iff hK hfin hΓ hMy hMΓ).mp h R)

/-! ### The slices of a family by the share scale -/

/-- **The slice `ms ≤ 𝔰` is the supersolution set**: at `y ∈ (0, ∞)^V` and any `𝔰`, the family
has share scale at most `𝔰` at every rule iff `d^γ_Q + M_Q y ≤ 𝔰y`. -/
theorem shareScale_lawFamily_le_iff (Q : G.ProperLaw) {y : V → ℝ≥0∞} (hpos : ∀ S, 0 < y S)
    (hfin : ∀ S, y S ≠ ⊤) (s : ℝ≥0∞) :
    (∀ R, G.shareScale (G.lawFamily γ Q y) R ≤ s) ↔
      G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y ≤ s • y := by
  refine forall_congr' fun R => ?_
  rw [shareScale_lawFamily, ENNReal.div_le_iff (hpos R).ne' (hfin R), Pi.smul_apply, smul_eq_mul,
    mul_comm]

/-- **The slice `ms ≡ 𝔰` is the solution set**: at `y ∈ (0, ∞)^V` and any `𝔰`, the family has
share scale `𝔰` at every rule iff `d^γ_Q + M_Q y = 𝔰y`. -/
theorem shareScale_lawFamily_eq_iff (Q : G.ProperLaw) {y : V → ℝ≥0∞} (hpos : ∀ S, 0 < y S)
    (hfin : ∀ S, y S ≠ ⊤) (s : ℝ≥0∞) :
    (∀ R, G.shareScale (G.lawFamily γ Q y) R = s) ↔
      G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y = s • y := by
  rw [funext_iff]
  refine forall_congr' fun R => ?_
  rw [shareScale_lawFamily, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h => by rw [← h, ENNReal.div_mul_cancel (hpos R).ne' (hfin R)],
    fun h => by rw [h, ENNReal.mul_div_cancel_right (hpos R).ne' (hfin R)]⟩

/-- **Every point of share scale at most `𝔰` lies above the discounted expected charge**: at
`𝔰 ∈ (0, ∞)` and `y ∈ (0, ∞)^V` with `ms(sp^y) ≤ 𝔰` at every rule, `Γ̄^{γ,𝔰}_Q ≤ y`. -/
theorem discountedExpectedCharge_le_of_shareScale_lawFamily_le (Q : G.ProperLaw) {s : ℝ≥0∞}
    (hs0 : s ≠ 0) (hs : s ≠ ⊤) {y : V → ℝ≥0∞} (hpos : ∀ S, 0 < y S) (hfin : ∀ S, y S ≠ ⊤)
    (h : ∀ R, G.shareScale (G.lawFamily γ Q y) R ≤ s) :
    G.discountedExpectedCharge γ Q.rows s ≤ y :=
  (isLeast_discountedExpectedCharge_of_le γ Q.rows hs0 hs).2
    ((shareScale_lawFamily_le_iff Q hpos hfin s).mp h)

/-- At a positive charge the discounted expected charge of a law at share scale `𝔰 < ∞` is positive
at every rule. -/
theorem discountedExpectedCharge_pos (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) {s : ℝ≥0∞}
    (hs : s ≠ ⊤) (R : V) : 0 < G.discountedExpectedCharge γ Q.rows s R := by
  rw [discountedExpectedCharge, NonnegKernel.potential_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hs) (chargePerNode_pos hγ Q R).ne').trans_le
    le_self_add

/-- At a positive charge, `𝔰 ∈ (0, ∞)` and a finite discounted expected charge, the family at
`y = Γ̄^{γ,𝔰}_Q` has share scale `𝔰` at every rule. -/
theorem shareScale_lawFamily_discountedExpectedCharge (hγ : G.IsPositiveCharge γ)
    (Q : G.ProperLaw) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) (R : V) :
    G.shareScale (G.lawFamily γ Q (G.discountedExpectedCharge γ Q.rows s)) R = s :=
  (shareScale_lawFamily_eq_iff Q (discountedExpectedCharge_pos hγ Q hs) hfin s).mpr
    (isLeast_discountedExpectedCharge γ Q.rows hs0 hs).1 R

/-- **Points of share scale at most `𝔰` exist exactly when the discounted expected charge is
finite**: at a positive charge and `𝔰 ∈ (0, ∞)`. -/
theorem exists_shareScale_lawFamily_le_iff (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw)
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    (∃ y : V → ℝ≥0∞, (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧
        ∀ R, G.shareScale (G.lawFamily γ Q y) R ≤ s) ↔
      ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ := by
  constructor
  · rintro ⟨y, hy, h⟩ R
    exact ne_top_of_le_ne_top (hy R).2 (discountedExpectedCharge_le_of_shareScale_lawFamily_le
      Q hs0 hs (fun S => (hy S).1) (fun S => (hy S).2) h R)
  · intro hfin
    exact ⟨_, fun R => ⟨discountedExpectedCharge_pos hγ Q hs R, hfin R⟩,
      fun R => (shareScale_lawFamily_discountedExpectedCharge hγ Q hs0 hs hfin R).le⟩

/-- **The discounted expected charge is the least point of share scale at most `𝔰`**: at a
positive charge, `𝔰 ∈ (0, ∞)` and `Γ̄^{γ,𝔰}_Q` finite at every rule. -/
theorem isLeast_shareScale_lawFamily_le (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) {s : ℝ≥0∞}
    (hs0 : s ≠ 0) (hs : s ≠ ⊤) (hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) :
    IsLeast {y : V → ℝ≥0∞ | (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧
        ∀ R, G.shareScale (G.lawFamily γ Q y) R ≤ s}
      (G.discountedExpectedCharge γ Q.rows s) :=
  ⟨⟨fun R => ⟨discountedExpectedCharge_pos hγ Q hs R, hfin R⟩,
      fun R => (shareScale_lawFamily_discountedExpectedCharge hγ Q hs0 hs hfin R).le⟩,
    fun _ ⟨hy, h⟩ => discountedExpectedCharge_le_of_shareScale_lawFamily_le Q hs0 hs
      (fun S => (hy S).1) (fun S => (hy S).2) h⟩

/-- **The slice `ms ≡ 𝔰` is the discounted expected charge plus the `𝔰`-harmonic directions**: at
a positive charge, `𝔰 ∈ (0, ∞)` and `Γ̄^{γ,𝔰}_Q` finite at every rule, the points of share scale
`𝔰` at every rule are exactly `Γ̄^{γ,𝔰}_Q + h` with `h` finite and `M_Q h = 𝔰h`. -/
theorem shareScale_lawFamily_eq_set (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) {s : ℝ≥0∞}
    (hs0 : s ≠ 0) (hs : s ≠ ⊤) (hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) :
    {y : V → ℝ≥0∞ | (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧ ∀ R, G.shareScale (G.lawFamily γ Q y) R = s} =
      (G.discountedExpectedCharge γ Q.rows s + ·) ''
        {h | (G.meanMatrix Q.rows).IsScaledHarmonic s h ∧ ∀ R, h R ≠ ⊤} := by
  have himg := NonnegKernel.image_potential_add_eq (K := s⁻¹ • G.meanMatrix Q.rows)
    (d := s⁻¹ • G.chargePerNode γ Q.rows) hfin
  have hsol : ∀ y : V → ℝ≥0∞, y = s⁻¹ • G.chargePerNode γ Q.rows +
      (s⁻¹ • G.meanMatrix Q.rows) • y ↔
        G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y = s • y := by
    intro y
    rw [smul_assoc, ← smul_add]
    constructor
    · intro h
      rw [h, smul_smul, ENNReal.mul_inv_cancel hs0 hs, one_smul, ← h]
    · intro h
      rw [h, smul_smul, ENNReal.inv_mul_cancel hs0 hs, one_smul]
  ext y
  constructor
  · rintro ⟨hy, h⟩
    have hy' : y ∈ {y : V → ℝ≥0∞ | y = s⁻¹ • G.chargePerNode γ Q.rows +
        (s⁻¹ • G.meanMatrix Q.rows) • y ∧ ∀ i, y i ≠ ⊤} :=
      ⟨(hsol y).mpr ((shareScale_lawFamily_eq_iff Q (fun R => (hy R).1) (fun R => (hy R).2) s).mp
        h), fun R => (hy R).2⟩
    rw [← himg] at hy'
    obtain ⟨h', ⟨hh, hhfin⟩, rfl⟩ := hy'
    exact ⟨h', ⟨(NonnegKernel.isScaledHarmonic_iff hs0 hs).mpr hh, hhfin⟩, rfl⟩
  · rintro ⟨h', ⟨hh, hhfin⟩, rfl⟩
    have hmem : G.discountedExpectedCharge γ Q.rows s + h' ∈ {y : V → ℝ≥0∞ |
        y = s⁻¹ • G.chargePerNode γ Q.rows + (s⁻¹ • G.meanMatrix Q.rows) • y ∧
          ∀ i, y i ≠ ⊤} := by
      rw [← himg]
      exact ⟨h', ⟨(NonnegKernel.isScaledHarmonic_iff hs0 hs).mp hh, hhfin⟩, rfl⟩
    have hpos : ∀ R, 0 < (G.discountedExpectedCharge γ Q.rows s + h') R := fun R =>
      (discountedExpectedCharge_pos hγ Q hs R).trans_le le_self_add
    exact ⟨fun R => ⟨hpos R, hmem.2 R⟩,
      (shareScale_lawFamily_eq_iff Q hpos hmem.2 s).mpr ((hsol _).mp hmem.1)⟩

/-- **The read-off at share scale `𝔰` is a share profile**: at a positive charge, for a strictly
positive law, `𝔰 ∈ (0, ∞)` and `Γ̄^{γ,𝔰}_Q` finite at every rule, the shares `sp^y/𝔰` at
`y = Γ̄^{γ,𝔰}_Q` are a share profile. -/
theorem isShareProfile_lawFamily_div (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) :
    G.IsShareProfile fun R p =>
      G.lawFamily γ Q (G.discountedExpectedCharge γ Q.rows s) R p / s := by
  have hsh := isUnnormalizedShares_lawFamily hγ hQ (discountedExpectedCharge_pos hγ Q hs) hfin
  refine ⟨fun R p => ⟨ENNReal.div_pos (hsh R p).1.ne' hs, ENNReal.div_ne_top (hsh R p).2 hs0⟩,
    fun R => ?_⟩
  rw [shareScale_apply]
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv, ← shareScale_apply,
    shareScale_lawFamily_discountedExpectedCharge hγ Q hs0 hs hfin R, ENNReal.div_self hs0 hs]

section

open Filter Topology

variable {Q : G.ProperLaw} {𝔥 : V → ℝ≥0∞}

/-- **The slice of the family at share scale one**: at a charge positive on every production and
for every law `Q`, the vectors `y ∈ (0, ∞)^V` at which the family `sp^y` has share scale one at
every rule are exactly the finite vectors `Γ̄^γ_Q + 𝔥` with `𝔥` finite and `M_Q 𝔥 = 𝔥`. -/
theorem setOf_shareScale_lawFamily_eq_one (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) :
    {y : V → ℝ≥0∞ | (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧ ∀ R, G.shareScale (G.lawFamily γ Q y) R = 1} =
      {y | ∀ R, y R ≠ ⊤} ∩ (G.expectedCharge γ Q.rows + ·) ''
        {𝔥 | (G.meanMatrix Q.rows).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} := by
  ext y
  constructor
  · rintro ⟨hy, hs⟩
    have hpos : ∀ S, 0 < y S := fun S => (hy S).1
    have hfin : ∀ S, y S ≠ ⊤ := fun S => (hy S).2
    have heq : y = G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y := by
      rw [(shareScale_lawFamily_eq_iff Q hpos hfin 1).mp hs, one_smul]
    have hMy : ∀ S, (G.meanMatrix Q.rows • y) S ≠ ⊤ := fun S =>
      ne_top_of_le_ne_top (hfin S) (le_add_self.trans (congrFun heq S).symm.le)
    refine ⟨hfin, NonnegKernel.harmonicPart (G.meanMatrix Q.rows) y,
      ⟨NonnegKernel.isHarmonic_harmonicPart (NonnegKernel.isExcessive_of_eq heq) hMy,
        fun S => ne_top_of_le_ne_top (hfin S) (NonnegKernel.harmonicPart_le _ _ S)⟩, ?_⟩
    exact NonnegKernel.potential_add_harmonicPart heq
  · rintro ⟨hfin, 𝔥, ⟨hh, -⟩, rfl⟩
    have hpos : ∀ S, 0 < (G.expectedCharge γ Q.rows + 𝔥) S := fun S =>
      (expectedCharge_pos hγ Q S).trans_le le_self_add
    refine ⟨fun S => ⟨hpos S, hfin S⟩, (shareScale_lawFamily_eq_iff Q hpos hfin 1).mpr ?_⟩
    rw [one_smul, smul_add, ← add_assoc, ← expectedCharge_eq, hh]

/-- **The output of a solved pair is strictly positive**: if a solved pair `(m, y)` has output `Q`
(a row function), every row value of `Q` is positive. -/
theorem IsSolvedPair.isPositiveLaw_of_pricingOutput_eq {m : ∀ R, G.Production R → ℝ≥0∞}
    {y : V → ℝ≥0∞} (h : G.IsSolvedPair γ m y) {Q : G.ProperLaw}
    (hQ : G.pricingOutput γ m y = Q.rows) : IsPositiveLaw Q := fun R p => by
  have h1 : 0 < G.pricingOutput γ m y R p :=
    pricingOutput_pos (h.shares R p).1 (h.solved.pos R) h.solved.ne_top
  rw [hQ] at h1
  exact h1

/-- **The slice through solved pairs**: at a charge positive on every production and for a
strictly positive law `Q`, the solved charges `y` of the solved pairs `(m, y)` with output `Q` and
share scale one at every rule are exactly the finite vectors `Γ̄^γ_Q + 𝔥`, `𝔥` finite and
`M_Q`-harmonic. -/
theorem setOf_isSolvedPair_pricingOutput_eq (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) :
    {y : V → ℝ≥0∞ | ∃ m, G.IsSolvedPair γ m y ∧ G.pricingOutput γ m y = Q.rows ∧
        ∀ R, G.shareScale m R = 1} =
      {y | ∀ R, y R ≠ ⊤} ∩ (G.expectedCharge γ Q.rows + ·) ''
        {𝔥 | (G.meanMatrix Q.rows).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} := by
  rw [← setOf_shareScale_lawFamily_eq_one hγ Q]
  ext y
  constructor
  · rintro ⟨m, hp, hout, hs⟩
    have hlaw : hp.solved.pricedLaw = Q := by
      ext R p
      exact congrFun (congrFun hout R) p
    have hm : G.lawFamily γ Q y = m := by
      rw [← hlaw]
      exact hp.solved.lawFamily_pricedLaw hγ
    exact ⟨fun R => ⟨hp.solved.pos R, hp.solved.ne_top R⟩, by rw [hm]; exact hs⟩
  · rintro ⟨hy, hs⟩
    obtain ⟨hp, hout⟩ := lawFamily_prices hγ hQ (fun S => (hy S).1) fun S => (hy S).2
    exact ⟨_, hp, hout, hs⟩

/-- At a rule whose mean entry towards a rule with positive `y` is infinite, the share scale along
the family is `∞` wherever `y` is finite at the rule. -/
theorem shareScale_lawFamily_eq_top_of_meanMatrix_eq_top {V : Type*} {G : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} (Q : G.ProperLaw) {y : V → ℝ≥0∞} {R S : V}
    (hM : G.meanMatrix Q.rows R S = ⊤) (hS : 0 < y S) (hR : y R ≠ ⊤) :
    G.shareScale (G.lawFamily γ Q y) R = ⊤ := by
  have hMy : (G.meanMatrix Q.rows • y) R = ⊤ := by
    rw [NonnegKernel.smul_apply]
    refine top_le_iff.mp (le_trans ?_ (ENNReal.le_tsum (f := fun T =>
      G.meanMatrix Q.rows R T * y T) S))
    rw [hM, ENNReal.top_mul hS.ne']
  rw [shareScale_lawFamily, Pi.add_apply, hMy, add_top, ENNReal.top_div_of_ne_top hR]

/-- At a rule with an infinite charge per node the share scale along the family is `∞` wherever `y`
is finite at the rule. -/
theorem shareScale_lawFamily_eq_top_of_chargePerNode_eq_top {V : Type*} {G : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} (Q : G.ProperLaw) {y : V → ℝ≥0∞} {R : V}
    (hd : G.chargePerNode γ Q.rows R = ⊤) (hR : y R ≠ ⊤) :
    G.shareScale (G.lawFamily γ Q y) R = ⊤ := by
  rw [shareScale_lawFamily, Pi.add_apply, hd, top_add, ENNReal.top_div_of_ne_top hR]

end

end CountableSkeleton

end PricedGrammars

end

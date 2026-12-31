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
import PricedGrammars.Classical.NonnegKernel.ExcessiveIrreducible
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Countable.InliningShareScale

/-!
# The core-rule law's resolvent, and exactness at an irreducible mean matrix

At a positive charge and a solved charge `x` of a closed share profile whose priced law `P = P_x`
has row mass one at every core rule, the grammar inlined onto a finite core rule set `V₀` carries
the share scale identity `d^{V₀} + M^{V₀} x|_{V₀} = ms^{V₀} ⊙ x|_{V₀}`
(`CountableSkeleton.coreShareScale_mul_eq`). Read as real matrices over `V₀`, it gives the spectral
bounds of the first-entrance mean matrix `M^{V₀}` and the resolvent form of `x|_{V₀}`, in the form
of the resolvent of a finite skeleton's discounted expected charge
(`Skeleton.discountedExpectedCharge_eq_inv_mulVec`), with a diagonal share scale in place of a
scalar one. At an irreducible mean matrix, a profile exact at one rule is exact everywhere, so at a
share profile exactness on a nonempty finite core rule set is exactness.

## Main results

* `CountableSkeleton.firstEntranceKernel_apply_ne_top` — closed share profile, positive charge,
  solved charge: the entries of `M^{V₀}` are finite (no row-mass hypothesis).
* `CountableSkeleton.realRadius_diagonal_inv_mul_firstEntranceKernel_lt_one` — finite `V₀`,
  closed share profile, positive charge, solved charge, row mass one on `V₀`:
  `ρ(diag(ms^{V₀})⁻¹ M^{V₀}) < 1`.
* `CountableSkeleton.realRadius_firstEntranceKernel_le_one_sub_div` — finite nonempty `V₀`,
  closed share profile, positive charge, solved charge, a lower bound `c` of the charge and an
  upper bound `X` of `x` on `V₀`: `ρ(M^{V₀}) ≤ 1 − c/X` (no row-mass hypothesis).
* `CountableSkeleton.isUnit_diagonal_sub_firstEntranceKernel`,
  `CountableSkeleton.toReal_eq_inv_mulVec_pieceExpectedCharge` — under the hypotheses of the first
  bound: `diag ms^{V₀} − M^{V₀}` is invertible and `x|_{V₀} = (diag ms^{V₀} − M^{V₀})⁻¹ d^{V₀}`.
* `CountableSkeleton.harmonicPart_eq_zero_of_isIrreducible` — closed share profile, positive
  charge, solved charge, irreducible mean matrix of the priced law: if the harmonic part
  vanishes at one rule it vanishes at every rule.
* `CountableSkeleton.coreShareScale_eq_one_iff_harmonicPart_eq_zero` — finite nonempty `V₀`,
  share profile, positive charge, solved charge, a block at each core rule, row mass one on `V₀`,
  irreducible mean matrix: `ms^{V₀} ≡ 1` iff `𝔥 ≡ 0`.

## Modeling decisions

* **Real matrices over `V₀`.** `M^{V₀}` is read through `NonnegKernel.toMatrix` (entrywise
  `toReal`), and `x`, `d^{V₀}`, `ms^{V₀}` through `toReal`; every one of them is finite under the
  hypotheses, so nothing is lost. The spectral radius is `Matrix.realRadius`.
* **The floor as two bounds.** The bound `ρ(M^{V₀}) ≤ 1 − γ_min/max_{V₀} x` is stated for every
  lower bound `c` of the charge and every upper bound `X` of `x` on `V₀`; the minimum of the
  charge and the maximum of `x` are one such pair. A positive `c` (a charge floor) makes the
  bound below one.
* **Row mass one as a hypothesis**, as in `CountableSkeleton.coreShareScale_mul_eq`; it holds on a
  productive skeleton under a charge floor at a share profile's least fixed point
  (`CountableSkeleton.rowMass_pricingOutput_chargedLfp_eq_one`).

## Scope

The spectral radius bound by `c/X` does not read the row mass; the strict bound for the diagonal
scaling and the resolvent do. Irreducibility is used only for the equivalence of exactness on the
core rule set with exactness.

## Tags

countable skeleton, core rule set, share scale, spectral radius, resolvent, Collatz–Wielandt,
irreducible, harmonic part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} (V₀ : Set V)
variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-! ### Finiteness of the core-rule data -/

/-- The charge per node at a rule is at most the expected charge of the piece there. -/
theorem chargePerNode_le_pieceExpectedCharge (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V₀) :
    G.chargePerNode γ Q R ≤ G.pieceExpectedCharge γ Q V₀ R := by
  rw [pieceExpectedCharge, NonnegKernel.potential_apply]
  exact (le_of_eq (by simp)).trans (ENNReal.le_tsum 0)

/-- The expected charge of the piece of a solved charge's priced law is at most the solved charge.
Here `γ` is a positive charge and `m` is a closed share profile. -/
theorem pieceExpectedCharge_le (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (R : V₀) : G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R
        ≤ x R :=
  le_self_add.trans (pieceExpectedCharge_add_firstEntranceKernel_smul_le V₀ hγ hm hx R)

/-- **The first-entrance means are finite**: at a closed share profile, a positive charge and a
solved charge, every entry of `M^{V₀}` of the priced law is finite. -/
theorem firstEntranceKernel_apply_ne_top (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (R S : V₀) :
    (G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ R S ≠ ⊤ := by
  intro htop
  have h1 : (G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ R S * x S ≤ x R := by
    refine le_trans ?_ (le_add_self.trans (pieceExpectedCharge_add_firstEntranceKernel_smul_le V₀ hγ
        hm hx R))
    rw [NonnegKernel.smul_apply]
    exact ENNReal.le_tsum (f := fun T : V₀ =>
      (G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ R T * x T) S
  rw [htop, ENNReal.top_mul (hx.pos S).ne'] at h1
  exact hx.ne_top R (top_le_iff.mp h1)

/-- The expected charge of the piece is at least any lower bound of the charge. Here the law is the
one priced at a solved charge of the shares `m`. -/
theorem le_pieceExpectedCharge_of_le (hx : G.IsSolvedCharge γ m x) {c : ℝ≥0} (hc : ∀ R p, c ≤ γ R p)
    (R : V₀) : (c : ℝ≥0∞) ≤ G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R := by
  refine le_trans ?_ (chargePerNode_le_pieceExpectedCharge V₀ _ R)
  rw [chargePerNode_apply, ← hx.pricedLaw_rows]
  calc (c : ℝ≥0∞) = ∑' p, hx.pricedLaw.rows R p * c := by
        rw [ENNReal.tsum_mul_right, hx.pricedLaw.tsum_rows, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun p => by gcongr; exact hc R p

/-! ### The real form of the share scale identity -/

section Matrix

variable [Fintype V₀] [DecidableEq V₀]

omit [DecidableEq V₀] in
/-- The share scale identity on the inlined grammar in real coordinates:
`ms^{V₀}(R)·x(R) = d^{V₀}(R) + (M^{V₀} x|_{V₀})(R)`. Here `γ` is a positive charge, `m` is a closed
share profile and `x` is a solved charge at `m` whose priced law has row mass one on `V₀`. -/
theorem coreShareScale_toReal_mul_eq (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    (G.coreShareScale γ m x V₀ R).toReal * (x R).toReal =
      (G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R).toReal +
        ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix.mulVec
          (fun S : V₀ => (x S).toReal) R := by
  have h := congrArg ENNReal.toReal (coreShareScale_mul_eq V₀ hx hrm R)
  have hle := pieceExpectedCharge_add_firstEntranceKernel_smul_le V₀ hγ hm hx R
  have hfin : G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
      ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R ≠
        ⊤ := ne_top_of_le_ne_top (hx.ne_top R) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.mp hfin).1
    (ENNReal.add_ne_top.mp hfin).2] at h
  rw [h, ← NonnegKernel.toReal_smul (firstEntranceKernel_apply_ne_top V₀ hγ hm hx)
    (fun S => hx.ne_top S)]

/-- **The core-rule law's diagonally scaled means have spectral radius below one**: at a closed
share profile, a positive charge and a solved charge whose priced law has row mass one on a
finite `V₀`, `ρ(diag(ms^{V₀})⁻¹ M^{V₀}) < 1`. -/
theorem realRadius_diagonal_inv_mul_firstEntranceKernel_lt_one (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    (Matrix.diagonal (fun R : V₀ => (G.coreShareScale γ m x V₀ R).toReal⁻¹) *
      ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix).realRadius < 1 := by
  set A := ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix
  set s : V₀ → ℝ := fun R => (G.coreShareScale γ m x V₀ R).toReal
  have hs : ∀ R, 0 < s R := fun R => ENNReal.toReal_pos (coreShareScale_pos V₀ hγ hx hrm R).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (coreShareScale_le_one V₀ hγ hm hx hrm R))
  have hnn : ∀ i j, 0 ≤ (Matrix.diagonal (fun R => (s R)⁻¹) * A) i j := fun i j => by
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (inv_nonneg.mpr (hs i).le) (NonnegKernel.toMatrix_nonneg _ i j)
  refine (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt hnn one_pos).mpr
    ⟨fun S => (x S).toReal, fun S => ENNReal.toReal_pos (hx.pos S).ne' (hx.ne_top S), fun R => ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, one_mul]
  have hid := coreShareScale_toReal_mul_eq V₀ hγ hm hx hrm R
  have hd : 0 < (G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R).toReal := by
    refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top (hx.ne_top R) (pieceExpectedCharge_le V₀ hγ hm
        hx R))
    exact ((chargePerNode_pos hγ hx.pricedLaw R).trans_le (by
      rw [hx.pricedLaw_rows]; exact chargePerNode_le_pieceExpectedCharge V₀ _ R)).ne'
  rw [inv_mul_lt_iff₀ (hs R)]
  change A.mulVec (fun S : V₀ => (x S).toReal) R < s R * (x R).toReal
  rw [hid]
  linarith

/-- **Under a charge floor the first-entrance means have spectral radius at most
`1 − c/X`**: at a closed share profile, a positive charge and a solved charge on a finite
nonempty `V₀`, for every lower bound `c` of the charge and every upper bound `X` of `x` on `V₀`,
`ρ(M^{V₀}) ≤ 1 − c/X`. -/
theorem realRadius_firstEntranceKernel_le_one_sub_div [Nonempty V₀]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    {c : ℝ≥0} (hc : ∀ R p, c ≤ γ R p) {X : ℝ} (hX : ∀ S : V₀, (x S).toReal ≤ X) :
    ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix.realRadius ≤
      1 - c / X := by
  set A := ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix
  have hxpos : ∀ S : V₀, 0 < (x S).toReal := fun S =>
    ENNReal.toReal_pos (hx.pos S).ne' (hx.ne_top S)
  have hdfin : ∀ R : V₀, G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (hx.ne_top R) (pieceExpectedCharge_le V₀ hγ hm hx R)
  -- `(A x)(R) + d(R) ≤ x(R)` in real coordinates
  have hsup : ∀ R : V₀, (G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R).toReal +
      A.mulVec (fun S : V₀ => (x S).toReal) R ≤ (x R).toReal := fun R => by
    have hle := pieceExpectedCharge_add_firstEntranceKernel_smul_le V₀ hγ hm hx R
    have hfin := ne_top_of_le_ne_top (hx.ne_top R) hle
    have h := (ENNReal.toReal_le_toReal hfin (hx.ne_top R)).mpr hle
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mp hfin).1 (ENNReal.add_ne_top.mp hfin).2,
      congrFun (NonnegKernel.toReal_smul (firstEntranceKernel_apply_ne_top V₀ hγ hm hx)
        (y := fun S : V₀ => x S) fun S => hx.ne_top S) R] at h
  have hcd : ∀ R : V₀, (c : ℝ) ≤ (G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R).toReal
      := fun R => by
    have h := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (hdfin R)).mpr
      (le_pieceExpectedCharge_of_le V₀ hx hc R)
    rwa [ENNReal.coe_toReal] at h
  have hAx : ∀ R : V₀, 0 ≤ A.mulVec (fun S : V₀ => (x S).toReal) R := fun R =>
    Finset.sum_nonneg fun S _ => mul_nonneg (NonnegKernel.toMatrix_nonneg _ R S) (hxpos S).le
  obtain ⟨R₀⟩ := ‹Nonempty V₀›
  have hX0 : 0 < X := (hxpos R₀).trans_le (hX R₀)
  have hcX : (c : ℝ) ≤ X := (hcd R₀).trans (by linarith [hsup R₀, hAx R₀, hX R₀])
  refine Matrix.realRadius_le_of_mulVec_le (NonnegKernel.toMatrix_nonneg _) hxpos ?_ fun R => ?_
  · rw [sub_nonneg, div_le_one hX0]
    exact hcX
  · have h1 := hsup R
    have h2 := hcd R
    have h3 : (c : ℝ) * (x R).toReal ≤ c * X := mul_le_mul_of_nonneg_left (hX R) c.2
    have h4 : (c : ℝ) / X * (x R).toReal ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hX0]
      linarith
    rw [sub_mul, one_mul]
    linarith

/-- **The resolvent exists**: at a closed share profile, a positive charge and a solved charge whose
priced law has row mass one on a finite `V₀`, `diag ms^{V₀} − M^{V₀}` is invertible. -/
theorem isUnit_diagonal_sub_firstEntranceKernel (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    IsUnit (Matrix.diagonal (fun R : V₀ => (G.coreShareScale γ m x V₀ R).toReal) -
      ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix) := by
  set A := ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix
  set s : V₀ → ℝ := fun R => (G.coreShareScale γ m x V₀ R).toReal
  have hs : ∀ R, s R ≠ 0 := fun R => (ENNReal.toReal_pos (coreShareScale_pos V₀ hγ hx hrm R).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (coreShareScale_le_one V₀ hγ hm hx hrm R))).ne'
  have hu := Matrix.isUnit_one_sub_of_realRadius_lt_one
    (realRadius_diagonal_inv_mul_firstEntranceKernel_lt_one V₀ hγ hm hx hrm)
  have heq : Matrix.diagonal s - A =
      Matrix.diagonal s * (1 - Matrix.diagonal (fun R => (s R)⁻¹) * A) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have : (fun R => s R * (s R)⁻¹) = fun _ => (1 : ℝ) := funext fun R => mul_inv_cancel₀ (hs R)
    rw [this, Matrix.diagonal_one, Matrix.one_mul]
  rw [heq]
  refine IsUnit.mul ?_ hu
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun R _ => hs R)

/-- **The solved charge on the core rule set is the resolvent of the expected charge of the piece at
a diagonal share scale**: at a closed share profile, a positive charge and a solved charge whose
priced law has row mass one on a finite `V₀`, `x|_{V₀} = (diag ms^{V₀} − M^{V₀})⁻¹ d^{V₀}`. -/
theorem toReal_eq_inv_mulVec_pieceExpectedCharge (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    (fun R : V₀ => (x R).toReal) =
      (Matrix.diagonal (fun R : V₀ => (G.coreShareScale γ m x V₀ R).toReal) -
        ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix)⁻¹.mulVec
        (fun R : V₀ => (G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R).toReal) := by
  set B := Matrix.diagonal (fun R : V₀ => (G.coreShareScale γ m x V₀ R).toReal) -
    ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀).toMatrix
  have hu := isUnit_diagonal_sub_firstEntranceKernel V₀ hγ hm hx hrm
  have h2 : B.mulVec (fun R : V₀ => (x R).toReal) =
      fun R : V₀ => (G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R).toReal := by
    funext R
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
      coreShareScale_toReal_mul_eq V₀ hγ hm hx hrm R]
    ring
  rw [← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mulVec]

end Matrix

/-! ### Exactness at an irreducible mean matrix -/

/-- **At an irreducible mean matrix, exact at one rule is exact everywhere**: at a closed share
profile, a positive charge and a solved charge whose priced law has an irreducible mean matrix,
if the harmonic part vanishes at one rule it vanishes at every rule. -/
theorem harmonicPart_eq_zero_of_isIrreducible (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hirr : (G.meanMatrix (G.pricingOutput γ m x)).IsIrreducible) {R : V}
    (h0 : G.harmonicPart γ m x R = 0) : G.harmonicPart γ m x = 0 := by
  set M := G.meanMatrix (G.pricingOutput γ m x)
  have hsol : ∀ T, G.chargePerNode γ (G.pricingOutput γ m x) T + (M • x) T = x T := fun T => by
    rw [← Pi.add_apply, chargePerNode_add_meanMatrix_smul_pricingOutput hγ hx.ne_top, hm T,
      one_mul]
  have hexc : M.IsExcessive x := fun T => le_add_self.trans_eq (hsol T)
  have hfin : ∀ T, (M • x) T ≠ ⊤ := fun T =>
    ne_top_of_le_ne_top (hx.ne_top T) (le_add_self.trans_eq (hsol T))
  exact hirr.eq_zero_of_isExcessive (NonnegKernel.isHarmonic_harmonicPart hexc hfin).isExcessive h0

/-- **At an irreducible mean matrix, exact on the core rule set iff exact**: on a finite nonempty
`V₀`, at a share profile, a positive charge and a solved charge whose priced law has row mass one
on `V₀` and an irreducible mean matrix, the core rule's share scale is one at every core rule iff
the harmonic part vanishes at every rule. -/
theorem coreShareScale_eq_one_iff_harmonicPart_eq_zero [Finite V₀] (hV₀ : V₀.Nonempty)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1)
    (hirr : (G.meanMatrix (G.pricingOutput γ m x)).IsIrreducible) :
    (∀ R : V₀, G.coreShareScale γ m x V₀ R = 1) ↔ G.harmonicPart γ m x = 0 := by
  constructor
  · intro h1
    obtain ⟨R, hR⟩ := hV₀
    exact harmonicPart_eq_zero_of_isIrreducible hγ hm.isClosedShareProfile hx hirr
      (harmonicPart_eq_zero_of_coreShareScale_eq_one V₀ hγ hm hx hne hrm h1 ⟨R, hR⟩)
  · intro h0 R
    exact coreShareScale_eq_one_of_harmonicPart_eq_zero V₀ hγ hm.isClosedShareProfile hx hrm
      (congrFun h0 R)

end CountableSkeleton

end PricedGrammars

end

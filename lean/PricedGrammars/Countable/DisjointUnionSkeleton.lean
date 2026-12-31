/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.Order.FixedPointCertificates

/-!
# The disjoint union of a family of countable skeletons: pricing copy by copy

A family of countable skeletons `G j` on rule types `V j` has a disjoint union on the rule type
`Σ j, V j`: the rule `⟨j, R⟩` has the productions of `R` in `G j`, and each production's references
are its references in `G j` placed in copy `j`. No production references another copy, so every
object of the pricing is computed copy by copy: the charged operator at `⟨j, R⟩` is the charged
operator of `G j` at the restriction of the vector to copy `j`, the least fixed point of the union
restricts to the least fixed point of each copy, and so do the mean matrix's action, the expected
charge and the tree total.

## Main definitions

* `CountableSkeleton.sigma` — the disjoint union of a family of countable skeletons.

## Main results

* `CountableSkeleton.sigma_prodCharge`, `CountableSkeleton.sigma_chargedPhiAtShares_apply` — the
  production charge and the charged operator are those of the copy.
* `CountableSkeleton.sigma_chargedLfp` — the least fixed point of the union is, in every
  copy, the least fixed point of the copy; any charge, any shares.
* `CountableSkeleton.sigma_isShareProfile_iff` — shares on the union are a share profile iff they
  are one on every copy.
* `CountableSkeleton.sigma_meanMatrix_pow_smul_apply`,
  `CountableSkeleton.sigma_expectedCharge_apply` — the powers of the mean matrix and the
  expected charge are those of the copy.
* `CountableSkeleton.sigma_extinctionVector_apply` — the tree total is that of the copy.

## Modeling decisions

* **Reference multisets placed by an embedding.** The references of a production of `⟨j, R⟩` is
  `Finsupp.embDomain` of the copy's reference multiset along `S ↦ ⟨j, S⟩`, so it vanishes off copy
  `j`.
* **Charges, shares and laws on the union** are functions on `Σ j, V j`; the copy's datum is their
  restriction `fun R => γ ⟨j, R⟩`, which is a datum of `G j` by definition.

## Scope

Only the disjoint union: no production references another copy. Assembling shares from different
profiles copy by copy is a choice of shares on the union and is covered; a grammar whose copies
share a rule (a common start, a hub) is not of this form. Nothing is claimed about a particular
family, and the harmonic part and the spine are not restated copy by copy.

## Tags

countable skeleton, disjoint union, copies, assembly, least fixed point, charged operator
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **The disjoint union** of a family of countable skeletons: rules `⟨j, R⟩`, the productions of
`R` in `G j`, the references of each production placed in copy `j`. -/
abbrev sigma {ι : Type*} {V : ι → Type*} (G : ∀ j, CountableSkeleton (V j)) :
    CountableSkeleton (Σ j, V j) where
  Production R := (G R.1).Production R.2
  countable R := (G R.1).countable R.2
  nonempty R := (G R.1).nonempty R.2
  mult R p := Finsupp.embDomain ⟨Sigma.mk R.1, sigma_mk_injective⟩ ((G R.1).mult R.2 p)

variable {ι : Type*} {V : ι → Type*} {G : ∀ j, CountableSkeleton (V j)}

/-- The references of a production of `⟨j, R⟩` at `⟨j, S⟩` is its reference multiset in the copy at
`S`. -/
theorem sigma_mult_apply_mk {j : ι} {R : V j} (p : (G j).Production R) (S : V j) :
    (sigma G).mult ⟨j, R⟩ p ⟨j, S⟩ = (G j).mult R p S :=
  Finsupp.embDomain_apply_self _ _ _

/-- The references of a production of `⟨j, R⟩` vanishes off copy `j`. -/
theorem sigma_mult_apply_of_ne {j i : ι} (h : i ≠ j) {R : V j} (p : (G j).Production R)
    (S : V i) : (sigma G).mult ⟨j, R⟩ p ⟨i, S⟩ = 0 := by
  refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
  rintro ⟨T, hT⟩
  exact h (congrArg Sigma.fst hT).symm

/-- A series over the rules of the union whose terms vanish off copy `j` is the series over the
copy. -/
theorem tsum_sigma_of_ne {j : ι} (f : (Σ i, V i) → ℝ≥0∞) (hf : ∀ i, i ≠ j → ∀ S, f ⟨i, S⟩ = 0) :
    ∑' T, f T = ∑' S, f ⟨j, S⟩ := by
  rw [ENNReal.tsum_sigma', tsum_eq_single j fun i hi => ENNReal.tsum_eq_zero.mpr (hf i hi)]

/-- **The production charge of a production of the union** is that of the copy at the
restricted vector. -/
theorem sigma_prodCharge (γ : ∀ R, (sigma G).Production R → ℝ≥0) (x : (Σ j, V j) → ℝ≥0∞)
    {j : ι} {R : V j} (p : (G j).Production R) :
    (sigma G).prodCharge γ x (R := ⟨j, R⟩) p =
      (G j).prodCharge (fun S => γ ⟨j, S⟩) (fun S => x ⟨j, S⟩) p := by
  rw [prodCharge_eq_tsum, prodCharge_eq_tsum, tsum_sigma_of_ne _ fun i hi S => by
    rw [sigma_mult_apply_of_ne hi, Nat.cast_zero, zero_mul]]
  exact congrArg _ (tsum_congr fun S => by rw [← sigma_mult_apply_mk p S])

/-- **The charged operator of the union is the copy's charged operator** at the restricted
vector. -/
theorem sigma_chargedPhiAtShares_apply (γ : ∀ R, (sigma G).Production R → ℝ≥0)
    (m : ∀ R, (sigma G).Production R → ℝ≥0∞) (x : (Σ j, V j) → ℝ≥0∞) (j : ι) (R : V j) :
    (sigma G).chargedPhiAtShares γ m x ⟨j, R⟩ =
      (G j).chargedPhiAtShares (fun S => γ ⟨j, S⟩) (fun S => m ⟨j, S⟩) (fun S => x ⟨j, S⟩) R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  simp only [sigma_prodCharge]

/-- **The least fixed point of the union is computed copy by copy**:
`Γ̄_m(⟨j, R⟩)` is the least fixed point of the copy `G j` at the restricted charge and shares. -/
theorem sigma_chargedLfp (γ : ∀ R, (sigma G).Production R → ℝ≥0)
    (m : ∀ R, (sigma G).Production R → ℝ≥0∞) (j : ι) (R : V j) :
    (sigma G).chargedLfp γ m ⟨j, R⟩ =
      (G j).chargedLfp (fun S => γ ⟨j, S⟩) (fun S => m ⟨j, S⟩) R :=
  OrderHom.lfp_apply_sigma_mk _ (fun i => (G i).chargedPhiAtShares (fun S => γ ⟨i, S⟩)
    (fun S => m ⟨i, S⟩)) (sigma_chargedPhiAtShares_apply γ m) j R

/-- **Shares on the union are a share profile iff they are one on every copy.** -/
theorem sigma_isShareProfile_iff (m : ∀ R, (sigma G).Production R → ℝ≥0∞) :
    (sigma G).IsShareProfile m ↔ ∀ j, (G j).IsShareProfile fun S => m ⟨j, S⟩ := by
  simp only [IsShareProfile, IsUnnormalizedShares, shareScale, Sigma.forall]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-- **The mean matrix of the union acts copy by copy.** -/
theorem sigma_meanMatrix_smul_apply (Q : ∀ R, (sigma G).Production R → ℝ≥0∞)
    (y : (Σ j, V j) → ℝ≥0∞) (j : ι) (R : V j) :
    ((sigma G).meanMatrix Q • y) ⟨j, R⟩ =
      ((G j).meanMatrix (fun S => Q ⟨j, S⟩) • fun S => y ⟨j, S⟩) R := by
  rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply, tsum_sigma_of_ne (j := j) _
    fun i hi S => by simp [meanMatrix_apply, sigma_mult_apply_of_ne hi]]
  refine tsum_congr fun S => ?_
  simp only [meanMatrix_apply]
  exact congrArg (· * _) (tsum_congr fun p => by rw [← sigma_mult_apply_mk p S])

/-- **The powers of the mean matrix of the union act copy by copy.** -/
theorem sigma_meanMatrix_pow_smul_apply (Q : ∀ R, (sigma G).Production R → ℝ≥0∞)
    (y : (Σ j, V j) → ℝ≥0∞) (n : ℕ) (j : ι) (R : V j) :
    ((sigma G).meanMatrix Q ^ n • y) ⟨j, R⟩ =
      ((G j).meanMatrix (fun S => Q ⟨j, S⟩) ^ n • fun S => y ⟨j, S⟩) R := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n _).2, (NonnegKernel.pow_succ_smul _ n _).2,
      sigma_meanMatrix_smul_apply]
    exact congrArg (fun f => ((G j).meanMatrix (fun S => Q ⟨j, S⟩) • f) R) (funext ih)

/-- **The expected charge of a row function on the union is that of the copy.** -/
theorem sigma_expectedCharge_apply (γ : ∀ R, (sigma G).Production R → ℝ≥0)
    (Q : ∀ R, (sigma G).Production R → ℝ≥0∞) (j : ι) (R : V j) :
    (sigma G).expectedCharge γ Q ⟨j, R⟩ =
      (G j).expectedCharge (fun S => γ ⟨j, S⟩) (fun S => Q ⟨j, S⟩) R := by
  simp only [expectedCharge, NonnegKernel.potential_apply, sigma_meanMatrix_pow_smul_apply]
  rfl

/-- The tree system of the union acts copy by copy. -/
theorem sigma_generatingMap_apply (Q : ∀ R, (sigma G).Production R → ℝ≥0∞)
    (s : (Σ j, V j) → ℝ≥0∞) (j : ι) (R : V j) :
    (sigma G).generatingMap Q s ⟨j, R⟩ =
      (G j).generatingMap (fun S => Q ⟨j, S⟩) (fun S => s ⟨j, S⟩) R := by
  rw [generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun p => ?_
  rw [Finsupp.prod_embDomain]
  rfl

/-- **The tree total of the union is that of the copy.** -/
theorem sigma_extinctionVector_apply (Q : ∀ R, (sigma G).Production R → ℝ≥0∞) (j : ι)
    (R : V j) :
    (sigma G).extinctionVector Q ⟨j, R⟩ = (G j).extinctionVector (fun S => Q ⟨j, S⟩) R :=
  OrderHom.lfp_apply_sigma_mk _ (fun i => (G i).generatingMap fun S => Q ⟨i, S⟩)
    (sigma_generatingMap_apply Q) j R

end CountableSkeleton

end PricedGrammars

end

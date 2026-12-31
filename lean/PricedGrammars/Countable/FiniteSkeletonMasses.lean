/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Countable.FiniteSkeletonDerivations
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw

/-!
# A finite skeleton as a countable skeleton: the mass and the law of a derivation

For a finite skeleton, the mass of a derivation under real rows `Q ≥ 0` is the mass
of the same derivation of the countable skeleton (`Skeleton.toCountableSkeleton`) under the rows
read in `[0, ∞]`; the same holds for the mass under a finite law. A series over the derivations
from a rule is the series over the countable derivations, the two discrete σ-algebras correspond
under the passage, and at a law whose derivations finish (subcriticality of the finite law) the
finite derivation measure is carried to the law of the countable derivation.

## Main results

* `Skeleton.derivMass_toCountable` — the countable mass under the rows read in `[0, ∞]` is the
  finite probability of the derivation read in `[0, ∞]`; rows `Q ≥ 0`, not necessarily a law.
* `Skeleton.derivMass_productionLaw_toCountable` —
  the countable mass under the production masses of a
  finite law `L` is the finite mass `DerivationLaw.derivMass L`; any finite law.
* `Skeleton.derivMass_toProperLaw_toCountable` — at a proper law `Q`, the countable mass under the
  countable law `Skeleton.toProperLaw` is the finite mass under `Skeleton.rowsLaw`.
* `Skeleton.extinctionVector_productionLaw_toCountableSkeleton` —
  the countable finishing probability of
  the production masses of a finite law is its finite total mass `DerivationLaw.mass`.
* `Skeleton.extinctionVector_toProperLaw_eq_one` — at a proper law whose finite law is
  subcritical, the countable finishing probabilities are one at every rule.
* `Skeleton.derivationMeasure_map_toCountable` — at a proper law whose finite law is subcritical,
  the finite derivation measure carried by the passage is the law `CountableSkeleton.derivPMF` of
  the countable derivation.
* `Skeleton.isSafeLaw_toCountableSkeleton_iff` — at a proper law `Q`, the countable law of `Q` is
  safe (`CountableSkeleton.IsSafeLaw`) iff `Q` is (`Skeleton.IsSafeLaw`).

## Modeling decisions

* **Rows read in `[0, ∞]`.** Real rows enter the countable skeleton by `ENNReal.ofReal`, as in
  `Skeleton.toProperLaw`; the finite probability of a derivation is real and nonnegative at
  nonnegative rows, so it is read the same way.
* **Junk value of the finite measure.** `Skeleton.derivationMeasure` is the zero measure off the
  subcritical finite laws, while the countable law is stated wherever the derivation from the
  start finishes; the measure bridge carries the subcriticality of the finite law, which excludes
  that junk value.
* **σ-algebras.** Both derivation types carry the discrete σ-algebra; the measurable equivalence
  is the equivalence `Skeleton.toCountableDerivation`, measurable both ways.

## Scope

* The measure bridge is stated at subcritical finite laws only; at a law that is not subcritical
  the finite measure is, by its definition, the zero measure, and nothing is compared there.
* Both the finite and the countable theories of the derivation mass stand on their own proofs;
  this module joins them and replaces neither.

## Tags

countable skeleton, finite skeleton, derivation mass, derivation measure, discrete σ-algebra
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The mass of a derivation -/

/-- **The mass of a derivation is carried**: at rows `Q ≥ 0`, the mass of the passage of a
derivation under the rows read in `[0, ∞]` is the probability of the derivation read in
`[0, ∞]`. -/
theorem derivMass_toCountable {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) {R : V}
    (τ : G.Derivation R) :
    (G.toCountableSkeleton).derivMass (fun R p => ENNReal.ofReal (Q R p)) (τ.toCountable) =
      ENNReal.ofReal (τ.prob Q) := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.toCountable_node, CountableSkeleton.derivMass_node, Derivation.prob_node,
      ENNReal.ofReal_mul (hQ _ p),
      ENNReal.ofReal_prod_of_nonneg fun c _ => Derivation.prob_nonneg hQ _, Fintype.prod_sigma]
    congr 1
    refine (Finset.prod_subset (Finset.subset_univ _) fun S _ hS => ?_).trans
      (Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ih S i)
    have : IsEmpty (Fin ((G.toCountableSkeleton).mult _ p S)) := by
      rw [Finsupp.notMem_support_iff.mp hS]; infer_instance
    rw [Finset.univ_eq_empty, Finset.prod_empty]

/-- **The mass under a finite law is carried**: the mass of the passage of a derivation under the
production masses of a finite law `L` is its finite mass under `L`. -/
theorem derivMass_productionLaw_toCountable (L : DerivationLaw.ProperLaw G) {R : V}
    (τ : G.Derivation R) :
    (G.toCountableSkeleton).derivMass (fun R p => L.productionLaw R p)
        (τ.toCountable) = DerivationLaw.derivMass L τ := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.toCountable_node, CountableSkeleton.derivMass_node, DerivationLaw.derivMass,
      Fintype.prod_sigma]
    congr 1
    refine (Finset.prod_subset (Finset.subset_univ _) fun S _ hS => ?_).trans
      (Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ih S i)
    have : IsEmpty (Fin ((G.toCountableSkeleton).mult _ p S)) := by
      rw [Finsupp.notMem_support_iff.mp hS]; infer_instance
    rw [Finset.univ_eq_empty, Finset.prod_empty]

/-- **The mass under a proper law is carried**: the mass of the passage of a derivation under the
countable law of a proper law `Q` is its finite mass under the law of the rows. -/
theorem derivMass_toProperLaw_toCountable {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {R : V} (τ : G.Derivation R) :
    (G.toCountableSkeleton).derivMass (G.toProperLaw Q hQ).rows (τ.toCountable) =
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ := by
  rw [rows_toProperLaw hQ, derivMass_toCountable hQ.1, weight_rowsLaw]

/-! ### Series over derivations -/

/-- **The finishing probability of a finite law is its total mass**: the countable finishing
probability of the production masses of a finite law `L` is the total mass of the finite
derivations. -/
theorem extinctionVector_productionLaw_toCountableSkeleton
    (L : DerivationLaw.ProperLaw G) (R : V) :
    (G.toCountableSkeleton).extinctionVector (fun R p => L.productionLaw R p) R =
      DerivationLaw.mass L R := by
  rw [← CountableSkeleton.tsum_derivMass, ← tsum_toCountable, DerivationLaw.mass]
  exact tsum_congr fun τ => derivMass_productionLaw_toCountable L τ

/-- **A subcritical finite law finishes on the countable skeleton**: at a proper law whose finite
law is subcritical, the countable finishing probabilities are one at every rule. -/
theorem extinctionVector_toProperLaw_eq_one [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ)) (R : V) :
    (G.toCountableSkeleton).extinctionVector (G.toProperLaw Q hQ).rows R = 1 := by
  rw [← CountableSkeleton.tsum_derivMass, ← tsum_toCountable,
    ← DerivationLaw.mass_eq_one _ hsub R, DerivationLaw.mass]
  exact tsum_congr fun τ => derivMass_toProperLaw_toCountable hQ τ

/-! ### The discrete σ-algebras and the derivation measure -/

/-- **The derivation measure is carried to the countable law**: at a proper law `Q` whose finite
law is subcritical, the image of the finite derivation measure from `s` under the passage is the
law of the countable derivation from `s` under the countable law of `Q`. -/
theorem derivationMeasure_map_toCountable [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ)) {s : V}
    (h : (G.toCountableSkeleton).extinctionVector (G.toProperLaw Q hQ).rows s = 1) :
    (G.derivationMeasure Q hQ s).map (G.toCountableMeasurableEquiv s) =
      ((G.toCountableSkeleton).derivPMF _ h).toMeasure := by
  rw [G.derivationMeasure_of_isSubcritical Q hQ s hsub]
  ext A hA
  rw [(G.toCountableMeasurableEquiv s).map_apply, PMF.toMeasure_apply _ hA,
    PMF.toMeasure_apply _ (MeasurableSet.of_discrete),
    ← (G.toCountableMeasurableEquiv s).toEquiv.tsum_eq (A.indicator _)]
  refine tsum_congr fun τ => ?_
  by_cases hτ : τ.toCountable ∈ A
  · rw [Set.indicator_of_mem (s := G.toCountableMeasurableEquiv s ⁻¹' A) hτ,
      Set.indicator_of_mem (s := A) (a := (G.toCountableMeasurableEquiv s).toEquiv τ) hτ]
    exact (derivMass_toProperLaw_toCountable hQ τ).symm
  · rw [Set.indicator_of_notMem (s := G.toCountableMeasurableEquiv s ⁻¹' A) hτ,
      Set.indicator_of_notMem (s := A) (a := (G.toCountableMeasurableEquiv s).toEquiv τ) hτ]

/-! ### Safe laws -/

/-- **A law is safe on the finite skeleton iff it is safe on the countable one**: at a proper law
`Q`, the countable law of `Q` is positive with finite expected size at every rule iff `Q` is
positive and subcritical. -/
theorem isSafeLaw_toCountableSkeleton_iff [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) :
    (G.toCountableSkeleton).IsSafeLaw (G.toProperLaw Q hQ) ↔ G.IsSafeLaw Q := by
  have hu : G.toCountableCharge (fun _ _ => 1) = (G.toCountableSkeleton).unitCharge := by
    funext R p
    exact Real.toNNReal_one
  have h := hasFiniteExpectedCharge_toCountableSkeleton_iff (γ := fun _ _ => 1)
    (fun _ _ => one_pos) hQ
  rw [hu, ← rows_toProperLaw hQ, CountableSkeleton.HasFiniteExpectedCharge,
    CountableSkeleton.expectedCharge_unitCharge] at h
  rw [CountableSkeleton.IsSafeLaw, CountableSkeleton.HasFiniteExpectedSize, h, IsSafeLaw,
    and_iff_right hQ]
  exact and_congr_left' (forall₂_congr fun R p => ENNReal.ofReal_pos)

end Skeleton

end PricedGrammars

end

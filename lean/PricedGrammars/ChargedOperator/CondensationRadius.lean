/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Classical.NonnegMatrix.CondensationSpectralRadius
public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Pricing.ChargedCertificate

/-!
# The condensation route to the spectral radius

A nonnegative matrix is bounded above by ordering its coordinates by the condensation of its
digraph and reading the radius off the diagonal blocks. This module states that route with the
condensation components as objects:

* the spectral radius is the **supremum** of the diagonal blocks' radii, and when the radius
  is positive the supremum is **attained**;
* consequently the matrix is subcritical exactly when every diagonal block is;
* at skeleton level, a condensation component of a nonnegative mean matrix lies inside one component
  of the dependency graph `Condensation.component`, and the radius of the mean matrix is the
  supremum of the radii of its blocks on those components.

The matrix statements — the component `Matrix.condensationClass`, the radius as the
attained supremum of the component blocks' radii, and subcriticality block by block — are in
`PricedGrammars.Classical.NonnegMatrix.CondensationSpectralRadius`; this module reads
them at skeleton level.

## Main results

* `Skeleton.spectralRadius_meanMatrix_lt_one_iff` — the skeleton-level instantiation:
  the mean matrix of a nonnegative assignment is subcritical exactly when every condensation
  block is.
* `condensationClass_subset_component`, `PoweredDivergence.sccClass_subset_component` — a
  condensation component of a nonnegative mean matrix, or of any nonnegative matrix entrywise below
  it, lies inside one component of the dependency graph.
* `Skeleton.spectralRadius_meanMatrix_eq_iSup_blockOn_component` — the radius of a
  nonnegative mean matrix is the supremum of the radii of its blocks on the components of the
  dependency graph `Condensation.component`.

## Modeling decisions

* **Standing assumptions.** Entrywise nonnegativity throughout, and a nonempty finite index
  type for every statement about the spectral radius. No irreducibility and no primitivity
  is assumed; positivity of the radius only where a statement says so.
* **Spectral radius.** The radius is `spectralRadius ℂ` of the complexified matrix, valued
  in `ℝ≥0∞`.
* **Indexing by coordinates.** The supremum is indexed by *coordinates*, not by components:
  `condensationClass M x` and `condensationClass M y` are the same set whenever `x` and `y`
  lie in the same component, so the indexing repeats each block but needs no quotient and no
  choice of representative.
* **No reindexing.** The matrix is not permuted into a normal form; the diagonal blocks are
  read in place.
* **Blocks.** `blockOn M S` keeps the entries of `M` inside `S × S` and zeroes the rest (a
  square matrix on the full index type).
* **Mean matrices.** At skeleton level the matrix is `G.meanMatrix P` for an arbitrary
  nonnegative per-production assignment `P`; nothing requires `P` to be a probability row
  or the output of a particular charge.

## Scope

* Attainment of the supremum is proved only for a positive spectral radius; at radius `0` no
  attaining component is produced.
* No block-triangular form, Perron eigenvector, irreducibility of an attaining block, or other
  eigenvalue, period or multiplicity of the normal form is stated here; the statements concern
  the spectral radius only.

## References

G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber. Preuss. Akad.
Wiss. (1912), 456–477.

R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, CUP 1991, §3.2.

## Tags

nonnegative matrix, condensation, spectral radius, subcritical, mean matrix
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace CondensationRadius

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The condensation -/

/-! ### The radius is the supremum of the blocks' radii -/

end CondensationRadius

/-! ### The skeleton-level instantiations -/

namespace Skeleton

open Matrix
open PricedGrammars.CondensationRadius

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **From the blocks to the skeleton.** The mean matrix of a nonnegative assignment is
subcritical exactly when its restriction to every strongly connected component of the
dependency graph is. -/
theorem spectralRadius_meanMatrix_lt_one_iff [Nonempty V] {P : ∀ R, G.Production R → ℝ}
    (hP : ∀ R (p : G.Production R), 0 ≤ P R p) :
    spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) < 1 ↔
      ∀ x : V, spectralRadius ℂ ((blockOn (G.meanMatrix P)
        (condensationClass (G.meanMatrix P) x)).map Complex.ofReal) < 1 :=
  spectralRadius_lt_one_iff_forall_condensationClass (G.meanMatrix_nonneg hP)

end Skeleton

/-! ### Condensation components inside the components of the dependency graph -/

namespace CondensationRadius

open Matrix
open PricedGrammars.Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (pool : V → ℝ)

/-- **A condensation component of the mean matrix lies inside one component of the reference
digraph.** Mutual reachability in the mean matrix's digraph is mutual reachability in the dependency
graph, and the reference component is saturated for it. Here the assignment `P` is nonnegative. -/
theorem condensationClass_subset_component {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) (x : V) :
    condensationClass (G.meanMatrix P) x ⊆ (↑(component G x) : Set V) := by
  intro S hS
  rcases (Matrix.reachFinset_eq_iff (G.meanMatrix_nonneg hP)).mp
    (mem_sccClass.mp hS) with ⟨h1, h2⟩
  refine Finset.mem_coe.mpr ((mem_component_iff G x S).mpr ?_)
  rcases h1 with rfl | hSx
  · exact Or.inl rfl
  · rcases h2 with h3 | hxS
    · exact Or.inl h3.symm
    · exact Or.inr ⟨reach_of_reaches_meanMatrix G hP hxS,
        reach_of_reaches_meanMatrix G hP hSx⟩

end CondensationRadius

/-! ### The radius of a mean matrix as the supremum of its component blocks' radii -/

namespace Skeleton

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The radius of a mean matrix is the supremum of its component blocks' radii.** Every strongly
connected block of a nonnegative mean matrix lies inside one component of the dependency graph, and
a principal block never has the larger radius. -/
theorem spectralRadius_meanMatrix_eq_iSup_blockOn_component [Nonempty V] (G : Skeleton V)
    {P : ∀ R : V, G.Production R → ℝ} (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) :
    spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal)
      = ⨆ R : V, spectralRadius ℂ
          (((G.meanMatrix P).blockOn (↑(Condensation.component G R) : Set V)).map
            Complex.ofReal) := by
  refine le_antisymm ?_ (iSup_le fun R =>
    Matrix.spectralRadius_blockOn_le (G.meanMatrix_nonneg hP) _)
  rw [Matrix.spectralRadius_eq_iSup_condensationClass (G.meanMatrix_nonneg hP)]
  exact iSup_le fun x => le_iSup_of_le x
    (Matrix.spectralRadius_blockOn_le_of_subset (G.meanMatrix_nonneg hP)
      (CondensationRadius.condensationClass_subset_component G hP x))

end Skeleton

open scoped BigOperators ENNReal in
open Matrix in
open Skeleton Condensation in
/-- **A strongly connected component of a dominated digraph lies inside one component of the
dependency graph.** Here `P` is a nonnegative assignment and `N` a nonnegative matrix entrywise at
most its mean matrix. -/
theorem PoweredDivergence.sccClass_subset_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : (R : V) → G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p) {N : Matrix V V ℝ}
    (hN : ∀ (i j : V), (0 : ℝ) ≤ N i j) (hNM : ∀ (i j : V), N i j ≤ G.meanMatrix P i j) (x : V) :
    Matrix.sccClass N x ⊆
    (↑(PricedGrammars.Condensation.component G x) : Set V) := by
  intro S hS
  rcases (Matrix.reachFinset_eq_iff hN).mp
    (Matrix.mem_sccClass.mp hS) with ⟨h1, h2⟩
  refine Finset.mem_coe.mpr ((Condensation.mem_component_iff G x S).mpr ?_)
  rcases h1 with rfl | hSx
  · exact Or.inl rfl
  · rcases h2 with h3 | hxS
    · exact Or.inl h3.symm
    · exact Or.inr ⟨Condensation.reach_of_reaches_le_meanMatrix G hP hN hNM hxS,
        Condensation.reach_of_reaches_le_meanMatrix G hP hN hNM hSx⟩

open Matrix in
/-- **The real radius of a mean matrix is the supremum of its component radii.** The supremum over a
finite rule type is attained, and the attained value is finite, so the passage from the extended
radius to the real one commutes with it. Here the assignment `P` is nonnegative. -/
theorem Skeleton.realRadius_meanMatrix_eq_iSup_componentRadius {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    {P : (R : V) → G.Production R → ℝ} (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p) :
    Matrix.realRadius (G.meanMatrix P) = ⨆ R,
    Matrix.componentRadius (G.meanMatrix P)
    (PricedGrammars.Condensation.component G R) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Real.iSup_of_isEmpty, realRadius, spectrum.SpectralRadius.of_subsingleton,
      ENNReal.toReal_zero]
  · obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x : V => spectralRadius ℂ
      (((G.meanMatrix P).blockOn (↑(Condensation.component G x) : Set V)).map Complex.ofReal)
    have hsup : spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal)
        = spectralRadius ℂ (((G.meanMatrix P).blockOn
            (↑(Condensation.component G x₀) : Set V)).map Complex.ofReal) := by
      rw [spectralRadius_meanMatrix_eq_iSup_blockOn_component G hP]
      exact le_antisymm (iSup_le hx₀) (le_iSup (f := fun x : V => spectralRadius ℂ
        (((G.meanMatrix P).blockOn (↑(Condensation.component G x) : Set V)).map Complex.ofReal)) x₀)
    have hfin := Matrix.spectralRadius_map_ofReal_ne_top
      ((G.meanMatrix P).blockOn (↑(Condensation.component G x₀) : Set V))
    have hval : realRadius (G.meanMatrix P)
        = componentRadius (G.meanMatrix P) (Condensation.component G x₀) :=
      congrArg ENNReal.toReal hsup
    rw [hval]
    exact le_antisymm (le_ciSup (f := fun x : V =>
        componentRadius (G.meanMatrix P) (Condensation.component G x)) (Finite.bddAbove_range _) x₀)
      (ciSup_le fun x => ENNReal.toReal_mono hfin (hx₀ x))

end PricedGrammars

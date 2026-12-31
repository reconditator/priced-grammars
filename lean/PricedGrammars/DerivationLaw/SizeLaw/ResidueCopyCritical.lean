/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyPerron
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries

/-!
# The critical classes of the residue copy

Let `𝔉` be a polynomial system that finishes, `D ≥ 1` a common multiple of the size periods of its
critical classes, and `K` the residue copy of `𝔉` at the modulus `D`. The residue `j` occurs at `R`
when the mass of the sizes of `R` that are `≡ j (mod D)` is positive, and the lift of a set `C` of
rules is the set of pairs `(T, i)` with `T ∈ C` and `i` occurring at `T`. The critical classes of
`K` are exactly the lifts of the critical classes of `𝔉`: no critical class splits and no other one
appears. The sizes of each pair of `K` lie in one residue class modulo `D`, and every critical class
of `K` has a pair whose size period divides `D`.

## Main definitions

* `MonotonePolySystem.residueRep` — the number in `[0, D)` on whose residue class the sizes of a
  pair lie.
* `MonotonePolySystem.residueLeftFamily`, `MonotonePolySystem.residueRightFamily` — a family of
  Perron pairs of `𝔉`, lifted to the critical classes of the residue copy.

## Main results

All for a system that finishes (`leastSolution = 1`) and a common multiple `D ≥ 1` of the size
periods, except the second, which needs only a probabilistic system.

* `MonotonePolySystem.bijOn_residueLift` — the critical classes of the residue copy.
* `MonotonePolySystem.mod_eq_residueRep_of_treeCoeff_ne_zero` — the coefficients at a pair that are
  not zero lie in one residue class.
* `MonotonePolySystem.exists_sizePeriod_dvd_of_isCriticalClass_residueCopy` — every critical class
  of the residue copy has a pair whose size period divides `D`.
* `MonotonePolySystem.isPerronFamily_residueCopy` — the lifted family is a family of Perron pairs.

## Modeling decisions

* `residueRep` is `ZMod.val` where the residue occurs and `1 % D`, the residue of the one size `1`,
  where it does not.
* A critical class `E` of the residue copy is the lift of `Prod.fst '' E`; the lifted family reads
  the Perron pair of `𝔉` there.

## Scope

* Classes of the residue copy that are not critical are not described.

## Tags

critical class, residue class, size period, Perron vector
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace MonotonePolySystem

universe u v

variable {V : Type u} [Fintype V] (F : MonotonePolySystem.{u, v} V) (D : ℕ)

/-- The **residue of a pair**: the number `r ∈ [0, D)` on whose residue class modulo `D` the sizes
of the pair lie, namely the representative of `j` where `j` occurs at `R` and `1 % D` where it does
not. JUNK VALUE at `D = 0`, a case no statement here reads. -/
def residueRep (x : V × ZMod D) : ℕ :=
  if 0 < F.residueMass D x.1 x.2 then x.2.val else 1 % D

/-- The left Perron vectors of the critical classes of the residue copy, lifted from a family `u` of
the system. -/
def residueLeftFamily (u : Set V → V → ℝ) : Set (V × ZMod D) → V × ZMod D → ℝ :=
  fun E => F.residueLeft D (u (Prod.fst '' E))

/-- The right Perron vectors of the critical classes of the residue copy, lifted from a family `v`
of the system. -/
def residueRightFamily (v : Set V → V → ℝ) : Set (V × ZMod D) → V × ZMod D → ℝ :=
  fun E => F.residueRight D (Prod.fst '' E) (v (Prod.fst '' E))

variable [NeZero D]

theorem residueRep_lt (x : V × ZMod D) : F.residueRep D x < D := by
  unfold residueRep
  split_ifs
  exacts [ZMod.val_lt _, Nat.mod_lt _ (NeZero.pos D)]

variable {F D}

/-- In the residue copy of a probabilistic system the coefficients at a pair that are not zero lie
in one residue class modulo `D`, that of `MonotonePolySystem.residueRep`. -/
theorem mod_eq_residueRep_of_treeCoeff_ne_zero (hF : F.IsProbabilistic) (x : V × ZMod D) {n : ℕ}
    (hn : (F.residueCopy D).treeCoeff x n ≠ 0) : n % D = F.residueRep D x := by
  obtain ⟨R, j⟩ := x
  unfold residueRep
  split_ifs with h
  · rw [treeCoeff_residueCopy_of_residueMass_pos D hF h] at hn
    have hj : (n : ZMod D) = j := by
      by_contra hj
      exact hn (if_neg hj)
    rw [← hj, ZMod.val_natCast]
  · have h0 : F.residueMass D R j = 0 := le_antisymm (not_lt.1 h) (F.residueMass_nonneg D R j)
    rw [treeCoeff_residueCopy_of_residueMass_eq_zero D h0] at hn
    have h1 : n = 1 := by
      by_contra h1
      exact hn (if_neg h1)
    rw [h1]

variable [DecidableEq V]

omit [NeZero D] in
/-- The strongly connected class of a rule that reaches itself is a class. -/
theorem isClass_sccClass_of_reachable {R : V} (hR : Reachable F.meanMatrix R R) :
    IsClass F.meanMatrix (sccClass F.meanMatrix R) := by
  have hM := F.meanMatrix_nonneg
  have hmem := mem_sccClass_iff_of_reachable hM hR
  refine ⟨⟨R, self_mem_sccClass _ R⟩, fun x hx y hy => ?_, fun y hy hy' => ?_⟩
  · exact ((hmem x).1 hx).1.trans hM ((hmem y).1 hy).2
  · obtain ⟨x, hx, hyx⟩ := hy
    obtain ⟨x', hx', hxy⟩ := hy'
    exact (hmem y).2 ⟨hyx.trans hM ((hmem x).1 hx).1, ((hmem x').1 hx').2.trans hM hxy⟩

/-- In a system that finishes, if a critical class of the residue copy lies in the lift of a class
`C` of the system, then `C` is critical: otherwise the block on the lift would have spectral radius
below one. -/
theorem isCriticalClass_of_subset_residueLift (hF : F.leastSolution = 1) {C : Set V}
    (hC : IsClass F.meanMatrix C) {E : Set (V × ZMod D)}
    (hE : IsCriticalClass (F.residueCopy D).meanMatrix E) (hEC : E ⊆ F.residueLift D C) :
    IsCriticalClass F.meanMatrix C := by
  obtain ⟨x, -⟩ := hE.1.nonempty
  have : Nonempty V := ⟨x.1⟩
  have : Nonempty (V × ZMod D) := ⟨x⟩
  have hM := F.meanMatrix_nonneg
  obtain ⟨u, -, ρ, hρ, hu, -, hu0, -, hueig, -, -⟩ := exists_class_perron_pair hM hC
  have h1 := spectralRadius_blockOn_class hM hC.nonempty hρ hu hu0 hueig
  have h2 := spectralRadius_blockOn_residueLift D hF hu0 hueig hC.nonempty hρ hu
  refine ⟨hC, le_antisymm ((spectralRadius_blockOn_le hM C).trans
    (F.spectralRadius_meanMatrix_le_one_of_leastSolution_eq_one hF)) ?_⟩
  rw [h1, ← h2, ← hE.2]
  exact spectralRadius_blockOn_le_of_subset (F.residueCopy D).meanMatrix_nonneg hEC

variable (hF : F.leastSolution = 1) (hD : F.IsSizePeriodMultiple D)
include hF hD

/-- **No other critical class.** In a system that finishes let `D ≥ 1` be a common multiple of the
size periods. Then `C ↦` the lift of `C` is a bijection from the critical classes of the system onto
those of the residue copy. -/
theorem bijOn_residueLift :
    Set.BijOn (F.residueLift D) {C | IsCriticalClass F.meanMatrix C}
      {E | IsCriticalClass (F.residueCopy D).meanMatrix E} := by
  refine ⟨fun C hC => isCriticalClass_residueLift hF hC (hD C hC), fun C _ C' _ h => ?_,
    fun E hE => ?_⟩
  · rw [← image_fst_residueLift hF D C, ← image_fst_residueLift hF D C']
    exact congrArg (Prod.fst '' ·) h
  · obtain ⟨x, hx⟩ := hE.1.nonempty
    have hproj {y z : V × ZMod D} (hy : y ∈ E) (hz : z ∈ E) : Reachable F.meanMatrix y.1 z.1 :=
      reachable_of_reachable_residueCopy hF D (hE.1.connected y hy z hz)
    have hR := hproj hx hx
    have hEC : E ⊆ F.residueLift D (sccClass F.meanMatrix x.1) := fun y hy =>
      ⟨(mem_sccClass_iff_of_reachable F.meanMatrix_nonneg hR y.1).2 ⟨hproj hy hx, hproj hx hy⟩,
        residueMass_pos_of_mem_isClass D hE.1 hy⟩
    have hC := isCriticalClass_of_subset_residueLift hF (isClass_sccClass_of_reachable hR) hE hEC
    exact ⟨_, hC, IsClass.eq_of_mem (isClass_residueLift hF hC (hD _ hC)) hE.1 (hEC hx) hx⟩

/-- In a system that finishes let `D ≥ 1` be a common multiple of the size periods. A critical class
`E` of the residue copy is the lift of the critical class `Prod.fst '' E` of the system. -/
theorem isCriticalClass_image_fst {E : Set (V × ZMod D)}
    (hE : IsCriticalClass (F.residueCopy D).meanMatrix E) :
    IsCriticalClass F.meanMatrix (Prod.fst '' E) ∧ F.residueLift D (Prod.fst '' E) = E := by
  obtain ⟨C, hC, rfl⟩ := (bijOn_residueLift hF hD).surjOn hE
  rw [image_fst_residueLift hF]
  exact ⟨hC, rfl⟩

/-- In a system that finishes let `D ≥ 1` be a common multiple of the size periods. Every critical
class of the residue copy contains a pair whose size period divides `D`. -/
theorem exists_sizePeriod_dvd_of_isCriticalClass_residueCopy {E : Set (V × ZMod D)}
    (hE : IsCriticalClass (F.residueCopy D).meanMatrix E) :
    ∃ x₀ ∈ E, sizePeriod ((F.residueCopy D).sizes x₀) ∣ D := by
  obtain ⟨hC, hEC⟩ := isCriticalClass_image_fst hF hD hE
  obtain ⟨⟨T, i⟩, hx⟩ := hE.1.nonempty
  refine ⟨(T, i), hx, ?_⟩
  have hi : 0 < F.residueMass D T i := residueMass_pos_of_mem_isClass D hE.1 hx
  obtain ⟨N, hN⟩ := exists_forall_mem_sizes hF hC (hD _ hC) (Set.mem_image_of_mem _ hx) hi
  obtain ⟨n, hNn, hn⟩ := ZMod.exists_le_natCast_eq i N
  have hn' : ((n + D : ℕ) : ZMod D) = i := by simp [hn]
  have hF' := isProbabilistic_of_leastSolution_eq_one F hF
  have h := (dvd_sizePeriod_iff ((F.residueCopy D).sizes (T, i)) _).1 dvd_rfl
    (n + D) ((mem_sizes_residueCopy_iff D hF' hi).2 ⟨hN _ (by omega) hn', hn'⟩)
    n ((mem_sizes_residueCopy_iff D hF' hi).2 ⟨hN n hNn hn, hn⟩)
  rw [Nat.cast_add, add_sub_cancel_left] at h
  exact Int.natCast_dvd_natCast.1 h

/-- In a system that finishes let `D ≥ 1` be a common multiple of the size periods. A family of
Perron pairs of the critical classes of the system lifts to one of the residue copy. -/
theorem isPerronFamily_residueCopy {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) :
    IsPerronFamily (F.residueCopy D).meanMatrix (F.residueLeftFamily D u)
      (F.residueRightFamily D v) := fun E hE => by
  obtain ⟨hC, hEC⟩ := isCriticalClass_image_fst hF hD hE
  have h := isClassPerronPair_residueLift hF hC (hD _ hC) (huv _ hC)
  rwa [hEC] at h

end MonotonePolySystem

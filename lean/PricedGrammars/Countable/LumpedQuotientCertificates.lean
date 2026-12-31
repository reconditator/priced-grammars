/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.LumpableReadings
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Countable.FinishingWithoutProductivity
import PricedGrammars.Countable.SizeStrataCoefficients

/-!
# Lumpable laws: the linear certificates and the size law read through the quotient

Let `Q` be a proper law on a countable skeleton with finitely many productions at every rule,
lumpable over a partition `π : V → W` of its rules into finitely many classes, with `M_𝔓` the mean
matrix of the class counts (`CountableSkeleton.lumpedMeanMatrix`, read as a real matrix) and `𝔉` the
offspring polynomial system of the quotient law (`CountableSkeleton.ProperLaw.lumpedLaw`). Two
readings are carried by the quotient:

* the two linear systems that decide criticality hold at `M_𝔓`, one pair per class of the digraph of
  `M_𝔓`, and read the finite expected size of `Q` itself and, where every rule can finish, its
  finishing;
* the size law of the derivations of `Q`: the mass of the derivations from `R` with `n` nodes is the
  `n`-th coefficient of the coordinate `π R` of the quotient's tree function, so at a critical
  irreducible quotient with a surjective `π`, a production of positive probability with at least two
  references and two consecutive sizes of positive mass from every rule it decays as `n^{−3/2}`.

## Main results

* `CountableSkeleton.IsLumpable.linearCertificates_lumpedMeanMatrix` — on a skeleton with finitely
  many productions at every rule, for a proper lumpable `Q` and a surjective `π` onto finitely many
  classes: at every class `C` of `M_𝔓`, block radius `≤ 1` iff `{y ≥ 𝟙, M_𝔓|_C y ≤ y}` is feasible,
  `< 1` iff `{y ≥ 0, y − M_𝔓|_C y ≥ 𝟙}` is, `= 1` iff the first is and the second is not; every
  class radius is at most `ρ(M_𝔓)`, one attains it when `ρ(M_𝔓) > 0`, and `ρ(M_𝔓) = 0` without a
  class; `Q` has finite expected size from every rule iff every class has a feasible second
  system, and, where every rule can finish (`q > 0`), `Q` finishes iff every class has a feasible
  first system.
* `CountableSkeleton.IsLumpable.strataSum_eq_ofReal_treeCoeff_lumpedLaw` — on a skeleton
  with finitely many productions at every rule, with finitely many classes: `Q_R(|τ| = n)` is the
  tree coefficient `[zⁿ] y_{π R}` of the quotient system; no criticality or irreducibility is used.
* `CountableSkeleton.IsLumpable.isEquivalent_toReal_strataSum_lumpedLaw` — the size law on the
  countable law: with `M_𝔓` irreducible with positive left and right eigenvectors `ℓ`, `v` at one, a
  production of positive probability with at least two references, `π` surjective, and from every
  rule two consecutive sizes of positive mass,
  `Q_R(|τ| = n) ~ v(π R) √(Σ ℓ / (2π ℓ·𝔉″(𝟙)[v, v])) n^{−3/2}`.

## Modeling decisions

* A partition into classes is a map `π : V → W` with `W` finite; it is asked surjective where a
  statement reads `Q` through every class.
* A class of `M_𝔓` is `Matrix.IsClass` (nonempty, strongly connected, maximal), so every
  coordinate of a class lies on a cycle: the classes are the cyclic classes of `M_𝔓`. Vectors on a
  class are vectors on `W` read on the class.
* `Q_R(|τ| = n)` is `CountableSkeleton.strataSum Q R n 1`, the mass under `Q` of the finite
  derivations from `R` with `n` nodes; it is a probability under the derivation law where `Q`
  finishes from `R`.
* "Every rule can finish" is `q > 0` at every rule.

## Scope

* Finitely many classes and finitely many productions at every rule (which make `M_𝔓` finite and the
  quotient system polynomial) are hypotheses; no statement is made at an infinite partition.
* The size law is stated at a critical irreducible quotient with the aperiodicity and branching
  hypotheses named above; reducible, periodic and non-critical quotients are not covered by it
  (the identification of the strata with the tree coefficients holds without them).
* The finishing reading assumes that every rule can finish (`q > 0`); no statement is made without
  it.

## Tags

countable skeleton, lumpable, quotient law, linear feasibility, spectral radius, size law
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V}

/-- **Deciding criticality by linear feasibility at the quotient** (read at `M_𝔓`). On a
skeleton with finitely many productions at every rule, for a proper law lumpable along a surjective
`π` onto finitely many classes: at every class `C` of the digraph of `M_𝔓` the subinvariant system
decides `ρ(M_𝔓|_C) ≤ 1`, the gap system decides `ρ(M_𝔓|_C) < 1`, and `C` is critical iff the first
is feasible and the second is not; `ρ(M_𝔓)` is the maximum of the class radii (zero without a
class); `Q` has finite expected size iff every class has a feasible gap system, and, where every
rule can finish, `Q` finishes iff every class has a feasible subinvariant system. -/
theorem IsLumpable.linearCertificates_lumpedMeanMatrix [Fintype W] [DecidableEq W]
    (hfr : G.HasFiniteProductions) {Q : G.ProperLaw} {π : V → W} (h : G.IsLumpable Q.rows π)
    (hπ : Function.Surjective π) :
    let M := (G.lumpedMeanMatrix Q.rows π).toMatrix
    (∀ C : Finset W, M.IsClass (C : Set W) →
      (M.componentRadius C ≤ 1 ↔
        ∃ y : W → ℝ, (∀ a ∈ C, 1 ≤ y a) ∧ ∀ a ∈ C, ∑ b ∈ C, M a b * y b ≤ y a) ∧
      (M.componentRadius C < 1 ↔
        ∃ y : W → ℝ, (∀ a ∈ C, 0 ≤ y a) ∧ ∀ a ∈ C, 1 ≤ y a - ∑ b ∈ C, M a b * y b) ∧
      (M.componentRadius C = 1 ↔
        (∃ y : W → ℝ, (∀ a ∈ C, 1 ≤ y a) ∧ ∀ a ∈ C, ∑ b ∈ C, M a b * y b ≤ y a) ∧
          ¬∃ y : W → ℝ, (∀ a ∈ C, 0 ≤ y a) ∧ ∀ a ∈ C, 1 ≤ y a - ∑ b ∈ C, M a b * y b)) ∧
    (∀ C : Finset W, M.IsClass (C : Set W) → M.componentRadius C ≤ M.realRadius) ∧
    (0 < M.realRadius →
      ∃ C : Finset W, M.IsClass (C : Set W) ∧ M.componentRadius C = M.realRadius) ∧
    ((∀ C : Finset W, ¬M.IsClass (C : Set W)) → M.realRadius = 0) ∧
    (G.HasFiniteExpectedSize Q.rows ↔ ∀ C : Finset W, M.IsClass (C : Set W) →
      ∃ y : W → ℝ, (∀ a ∈ C, 0 ≤ y a) ∧ ∀ a ∈ C, 1 ≤ y a - ∑ b ∈ C, M a b * y b) ∧
    ((∀ R, 0 < G.extinctionVector Q.rows R) →
      (G.IsFinishing Q.rows ↔ ∀ C : Finset W, M.IsClass (C : Set W) →
        ∃ y : W → ℝ, (∀ a ∈ C, 1 ≤ y a) ∧ ∀ a ∈ C, ∑ b ∈ C, M a b * y b ≤ y a)) := by
  intro M
  have hM : ∀ a b, 0 ≤ M a b := NonnegKernel.toMatrix_nonneg _
  have hfin := lumpedMeanMatrix_ne_top hfr Q π
  refine ⟨fun C hC => ⟨(hC.isBlockClass hM).componentRadius_le_one_iff_exists_subinvariant hM,
      Matrix.componentRadius_lt_one_iff_exists_gap hM C,
      (hC.isBlockClass hM).componentRadius_eq_one_iff_subinvariant_not_gap hM⟩,
    fun C hC => ?_, Matrix.exists_isClass_componentRadius_eq_realRadius hM,
    Matrix.realRadius_eq_zero_of_forall_not_isClass hM, ?_, fun hq => ?_⟩
  · obtain ⟨c, -⟩ := hC.nonempty
    have : Nonempty W := ⟨c⟩
    exact Matrix.realRadius_mono (Matrix.blockOn_nonneg hM _) (Matrix.blockOn_le hM _)
  · rw [h.hasFiniteExpectedSize_iff_realRadius_lt_one hπ hfin]
    exact Matrix.realRadius_lt_one_iff_forall_isClass_gap hM
  · rw [h.isFinishing_iff_realRadius_le_one_of_pos hπ hq hfin]
    exact Matrix.realRadius_le_one_iff_forall_isClass_subinvariant hM

/-- **The size strata of a lumpable law are the quotient's tree coefficients** (read on
the countable law): on a skeleton with finitely many productions at every rule, for a proper law
lumpable over finitely many classes, the mass of the derivations from `R` with `n` nodes is the
`n`-th coefficient of the coordinate `π R` of the tree function of the quotient's offspring
system. -/
theorem IsLumpable.strataSum_eq_ofReal_treeCoeff_lumpedLaw [Fintype W] (hfr :
    G.HasFiniteProductions)
    {Q : G.ProperLaw} {π : V → W} (h : G.IsLumpable Q.rows π) (R : V) (n : ℕ) :
    G.strataSum Q.rows R n 1 = ENNReal.ofReal (((Q.lumpedLaw π).offspringSystem
      (ProperLaw.hasFiniteProductions_lumpedSkeleton hfr Q π)).treeCoeff (π R) n) := by
  rw [(ProperLaw.isLumpingOf_lumpedLaw h).strataSum_one_eq
    (ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q R)) n]
  exact ProperLaw.strataSum_eq_ofReal_treeCoeff_offspringSystem _ _ (π R) n

/-- **The size law of a critical lumpable law** (read on the countable law): on a
skeleton with finitely many productions at every rule, let `Q` be proper and lumpable along a
surjective `π` onto finitely many classes, `M_𝔓` irreducible with positive left and right
eigenvectors `ℓ`, `v` at eigenvalue one, some production of positive probability with at least two
references, and from every rule two consecutive sizes of positive mass. Then at every rule `R`,
`Q_R(|τ| = n) ~ v(π R) √(Σ ℓ / (2π ℓ·𝔉″(𝟙)[v, v])) n^{−3/2}`, `𝔉` the quotient's system. -/
theorem IsLumpable.isEquivalent_toReal_strataSum_lumpedLaw [Fintype W] (hfr :
    G.HasFiniteProductions)
    {Q : G.ProperLaw} {π : V → W} (h : G.IsLumpable Q.rows π) (hπ : Function.Surjective π)
    (hirr : (G.lumpedMeanMatrix Q.rows π).toMatrix.IsIrreducible) {ℓ v : W → ℝ}
    (hℓ : ∀ a, 0 < ℓ a) (hv : ∀ a, 0 < v a)
    (hℓm : Matrix.vecMul ℓ (G.lumpedMeanMatrix Q.rows π).toMatrix = ℓ)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q.rows R p ∧ 2 ≤ G.refCount p)
    (haper : ∀ R, ∃ n, 0 < G.strataSum Q.rows R n 1 ∧ 0 < G.strataSum Q.rows R (n + 1) 1)
    (R : V) :
    let F := (Q.lumpedLaw π).offspringSystem (ProperLaw.hasFiniteProductions_lumpedSkeleton hfr Q π)
    Asymptotics.IsEquivalent Filter.atTop (fun n => (G.strataSum Q.rows R n 1).toReal)
      (fun n => v (π R) * √(ℓ ⬝ᵥ 1 / (2 * Real.pi * ℓ ⬝ᵥ F.hessian 1 v)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  intro F
  have hs : ∀ R n, (G.strataSum Q.rows R n 1).toReal = F.treeCoeff (π R) n := fun R n => by
    rw [h.strataSum_eq_ofReal_treeCoeff_lumpedLaw hfr R n,
      ENNReal.toReal_ofReal (F.treeCoeff_nonneg _ _)]
  have haper' : ∀ a, ∃ n, 0 < F.treeCoeff a n ∧ 0 < F.treeCoeff a (n + 1) := fun a => by
    obtain ⟨R', rfl⟩ := hπ a
    obtain ⟨n, h0, h1⟩ := haper R'
    rw [h.strataSum_eq_ofReal_treeCoeff_lumpedLaw hfr, ENNReal.ofReal_pos] at h0 h1
    exact ⟨n, h0, h1⟩
  simp only [hs]
  exact h.isEquivalent_treeCoeff_lumpedLaw hfr hirr hℓ hv hℓm hvm hnl haper' (π R)

end CountableSkeleton

end PricedGrammars

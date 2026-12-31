/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LumpableReadings
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival

/-!
# The depth tail of a lumpable law at every rule, read at the quotient

Let `Q` be a proper law on a countable skeleton with finitely many productions at every rule,
lumpable along `π` onto a finite set of classes, and `M_𝔓` its lumped mean matrix. The finite-type
polynomial system of the class counts (`CountableSkeleton.ProperLaw.offspringSystem` of the lumped
law) has mean matrix `M_𝔓` (`CountableSkeleton.ProperLaw.meanMatrix_offspringSystem_lumpedLaw`) and
its `n`-th iterate at `π R` is `Q_R(height ≤ n)`
(`CountableSkeleton.IsLumpable.iterate_evalReal_offspringSystem_lumpedLaw`).
The finite-type survival theorems therefore read, at every rule `R`, on the tail
`1 − Q_R(height ≤ n)`:
* every rule: with `u > 0` a left eigenvector of `M_𝔓` at `ρ > 0`, the tail is at most
  `(Σ u / u(π R))·ρ^n` for every `n`;
* irreducible `M_𝔓`, `0 < ρ < 1`: the tail is of the exact order `ρ^n`;
* primitive `M_𝔓` with Perron vectors `u`, `v` (`u·v = 1`), `0 < ρ < 1`: the tail is
  `~ c·v(π R)·ρ^n`, `c` the limit constant of the quotient system.

## Main results

* `CountableSkeleton.IsLumpable.one_sub_heightMass_le_mul_pow` — the bound at every rule.
* `CountableSkeleton.IsLumpable.isTheta_one_sub_heightMass` — the exact order, `M_𝔓` irreducible.
* `CountableSkeleton.IsLumpable.isEquivalent_one_sub_heightMass` — the asymptotic, `M_𝔓`
  primitive.

## Modeling decisions

* The tail `1 − Q_R(height ≤ n)` is read in `ℝ` (`ENNReal.toReal` of the height-truncated mass);
  the eigenvectors and `ρ` are those of the real matrix of `M_𝔓`.

## Scope

* Finitely many productions at every rule and finitely many classes; the hypotheses on `M_𝔓` are
  those of the finite-type theorems.

## Tags

countable skeleton, lumpable law, quotient, depth tail, subcritical, Perron vector
-/

@[expose] public section

noncomputable section

open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V} {Q : G.ProperLaw} {π : V → W}
variable [Fintype W] (hG : G.HasFiniteProductions)

include hG in
/-- **The depth tail at every rule is at most a multiple of `ρ^n`** (lumpable, read at the
quotient): for `u > 0` with `u M_𝔓 = ρ u`, `ρ > 0`, `1 − Q_R(height ≤ n) ≤ (Σ u/u(π R)) ρ^n` for
every `n` and every rule `R`. Here every rule has finitely many productions. -/
theorem IsLumpable.one_sub_heightMass_le_mul_pow (h : G.IsLumpable Q.rows π) {u : W → ℝ}
    {ρ : ℝ} (hu : ∀ a, 0 < u a)
    (hum : Matrix.vecMul u (G.lumpedMeanMatrix Q.rows π).toMatrix = ρ • u) (hρ : 0 < ρ)
    (n : ℕ) (R : V) :
    1 - (G.heightMass Q.rows n R).toReal ≤ u ⬝ᵥ 1 / u (π R) * ρ ^ n := by
  have hM := ProperLaw.meanMatrix_offspringSystem_lumpedLaw hG Q π
  have hF := ProperLaw.isProbabilistic_offspringSystem (Q.lumpedLaw π)
    (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
  have := MonotonePolySystem.one_sub_iterate_evalReal_apply_le_mul_pow _ hF hu (hM ▸ hum) hρ n
    (π R)
  rwa [Pi.sub_apply, Pi.one_apply, h.iterate_evalReal_offspringSystem_lumpedLaw hG] at this

include hG in
/-- **The depth tail has the exact order `ρ^n`** (lumpable, `M_𝔓` irreducible): for `u > 0` with `u
M_𝔓 = ρ u` and `0 < ρ < 1`, `1 − Q_R(height ≤ n) = Θ(ρ^n)` at every rule `R`. Here every rule has
finitely many productions. -/
theorem IsLumpable.isTheta_one_sub_heightMass (h : G.IsLumpable Q.rows π)
    (hirr : (G.lumpedMeanMatrix Q.rows π).toMatrix.IsIrreducible) {u : W → ℝ} {ρ : ℝ}
    (hu : ∀ a, 0 < u a)
    (hum : Matrix.vecMul u (G.lumpedMeanMatrix Q.rows π).toMatrix = ρ • u) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (R : V) :
    (fun n => 1 - (G.heightMass Q.rows n R).toReal) =Θ[atTop] fun n => ρ ^ n := by
  have hM := ProperLaw.meanMatrix_offspringSystem_lumpedLaw hG Q π
  have hF := ProperLaw.isProbabilistic_offspringSystem (Q.lumpedLaw π)
    (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
  have := MonotonePolySystem.isTheta_one_sub_iterate_evalReal_apply _ hF (hM ▸ hirr) hu
    (hM ▸ hum) hρ hρ1 (π R)
  simp_rw [Pi.sub_apply, Pi.one_apply, h.iterate_evalReal_offspringSystem_lumpedLaw hG] at this
  exact this

include hG in
/-- **The depth tail is asymptotic to `c·v(π R)·ρ^n`** (lumpable, `M_𝔓` primitive): with Perron
vectors `u, v > 0` of `M_𝔓` at `0 < ρ < 1`, `u·v = 1`, and `c` the limit constant of the quotient
system, `1 − Q_R(height ≤ n) ~ c·v(π R)·ρ^n` at every rule `R`. Here every rule has finitely many
productions. -/
theorem IsLumpable.isEquivalent_one_sub_heightMass [DecidableEq W] (h : G.IsLumpable Q.rows π)
    (hprim : (G.lumpedMeanMatrix Q.rows π).toMatrix.IsPrimitive) {u v : W → ℝ} {ρ : ℝ}
    (hu : ∀ a, 0 < u a) (hv : ∀ a, 0 < v a)
    (hum : Matrix.vecMul u (G.lumpedMeanMatrix Q.rows π).toMatrix = ρ • u)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = ρ • v) (huv : u ⬝ᵥ v = 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (R : V) :
    let F := (Q.lumpedLaw π).offspringSystem (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
    Asymptotics.IsEquivalent atTop (fun n => 1 - (G.heightMass Q.rows n R).toReal)
      fun n => (⨅ k, u ⬝ᵥ (1 - F.evalReal^[k] 0) / ρ ^ k) * v (π R) * ρ ^ n := by
  intro F
  have hM := ProperLaw.meanMatrix_offspringSystem_lumpedLaw hG Q π
  have hF := ProperLaw.isProbabilistic_offspringSystem (Q.lumpedLaw π)
    (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)
  have := MonotonePolySystem.isEquivalent_one_sub_iterate_evalReal_apply F hF (hM ▸ hprim) hu hv
    (hM ▸ hum) (hM ▸ hvm) huv hρ hρ1 (π R)
  have key : ∀ n, F.evalReal^[n] 0 (π R) = (G.heightMass Q.rows n R).toReal := fun n =>
    h.iterate_evalReal_offspringSystem_lumpedLaw hG n R
  simp_rw [Pi.sub_apply, Pi.one_apply, key] at this
  exact this

end CountableSkeleton

end PricedGrammars

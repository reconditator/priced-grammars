/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosing
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationJointLaw
import PricedGrammars.DerivationLaw.DepthTail.YaglomResidues

/-!
# Yaglom's law along the residue classes, for every weighting of the rules

At an irreducible critical law of period `h` the counts of generation `n` over `n`, given a node at
depth `n`, converge in law along each residue class of the depth to a random multiple `W u_j` of one
vector carried by one cyclic class. Weighted by `w ≥ 0` they converge in law to the exponential law
of mean `B ⟨u_j, w⟩`, `B` the constant of the law, which is the point mass at zero where `w`
vanishes on the cyclic class.

## Main results

* `PricedGrammars.Skeleton.tendsto_law_dotProduct_derivCensus_residue` — the convergence in law of
  the weighted generation, the case of mean zero included.

## Modeling decisions

* Convergence in law is stated against bounded continuous functions; the exponential law of mean
  `l ≥ 0` is `DepthTail.expOfMean l`, the point mass at zero for `l = 0`.

## Scope

* Finite skeletons, proper laws with an irreducible mean matrix of radius one and any period, and
  some production of positive probability with two references. No rate is given.

## Tags

Yaglom's theorem, period, cyclic class, exponential law
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PricedGrammars.DepthTail
open scoped Matrix Topology

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Yaglom's law along the residue classes, weighted.** `Q` is a proper law whose mean matrix is
irreducible of radius one and period `h`, with cyclic classes `c`, some production of positive
probability has two references, and `u, v > 0` are the left and the right fixed vector of the mean
matrix with `u ⬝ v = 1`. Given a node at depth `n` of a derivation from the rule `R`, along the
depths with `c R + n = j`, `⟨gen_n, w⟩ / n` converges in law, for every `w ≥ 0`, to the exponential
law of mean `B ⟨u_j, w⟩`, `B` half the second factorial moment of the productions read at `v` and
averaged by `u`, and `u_j S = h * u S` on the cyclic class `j` and zero off it; it is the point mass
at zero when this mean is zero. -/
theorem tendsto_law_dotProduct_derivCensus_residue {G : Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    {i₀ : V} {h : ℕ} (hper : (G.meanMatrix Q).IsPeriod i₀ h) {c : V → ZMod h}
    (hc : (G.meanMatrix Q).IsCyclicClassMap i₀ h c)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (R : V) {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (j : ZMod h) :
    let B : ℝ := (∑ T, u T * ∑ p : G.Production T, Q T p *
      ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2
    let uj : V → ℝ := fun S => if c S = j then (h : ℝ) * u S else 0
    let P : ℕ → Measure (G.Derivation R) := fun n => ProbabilityTheory.cond
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ)
        (Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hcrit.le hnl) R).toMeasure
      {τ | n < DerivationLaw.height τ}
    ∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n : ℕ =>
        ∫ τ, f ((fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n) ∂P n)
      (atTop ⊓ 𝓟 {n : ℕ | c R + n = j})
      (𝓝 (∫ x, f x ∂(expOfMean (B * (uj ⬝ᵥ w))))) := by
  intro B uj P f
  have hB : 0 < B :=
    half_pos ((G.offspringSystem Q hQ.1).dotProduct_hessianOne_pos hu hv hnl)
  have hl : 0 ≤ uj ⬝ᵥ w := Finset.sum_nonneg fun S _ => mul_nonneg (by
    dsimp only [uj]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (hu S).le
    · exact le_rfl) (hw S)
  have hcont : Continuous fun x : V → ℝ => x ⬝ᵥ w :=
    continuous_finsetSum _ fun S _ => (continuous_apply S).mul continuous_const
  have key := tendsto_cond_lt_height_derivCensus_residue_vector hQ hM hcrit hnl hper hc hu hv hum
    hvm huv R j (f.compContinuous ⟨_, hcont⟩)
  have hB' : expMeasure B⁻¹ = (expMeasure 1).map fun x => x * B := by
    rw [map_mul_expMeasure_one hB.le, expOfMean, if_neg hB.ne']
  have hlim : ∫ x, (f.compContinuous ⟨_, hcont⟩) (x • uj) ∂(expMeasure B⁻¹) =
      ∫ x, f x ∂(expOfMean (B * (uj ⬝ᵥ w))) := by
    rw [← map_mul_expMeasure_one (mul_nonneg hB.le hl), hB',
      integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change f ((x * B) • uj ⬝ᵥ w) = f (x * (B * (uj ⬝ᵥ w)))
    rw [smul_dotProduct, smul_eq_mul, mul_assoc]
  rw [← hlim]
  refine key.congr fun n => integral_congr_ae (.of_forall fun τ => ?_)
  change f ((n : ℝ)⁻¹ • (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w) = _
  rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_div]

end PricedGrammars.Skeleton

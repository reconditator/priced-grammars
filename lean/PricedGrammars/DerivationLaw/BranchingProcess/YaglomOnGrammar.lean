/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomVector
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer

/-!
# Yaglom's theorem on the grammar

Let `G` be a skeleton and `Q` a proper law on it with irreducible critical mean matrix `M_Q`
(`ρ(M_Q) = 1`; strictly positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v`, `u ⬝ᵥ v = 1`) and a production of
positive probability with at least two references. Then every rule finishes with probability one and
the derivations from `R` carry a probability law. Given a node at depth `n`, the depth-`n` census
`Z_n` (the number of nodes of each rule at depth `n`) grows linearly in `n`: `⟨Z_n, v⟩ / n`
converges in law to the exponential law of mean
`B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`, and at a primitive `M_Q` the
vector `Z_n / n` converges in law to `W · u` with `W` exponential of mean `B`. Without primitivity
the direction can fail to converge (a periodic witness grammar, on which the census alternates
between the rules from one depth to the next, is in `PricedGrammars.Witness.YaglomWitness`).

## Main results

* `Skeleton.tendsto_cond_lt_height_dotProduct_div_critical` — under the hypotheses above, given
  a node at depth `n`: the Laplace transform of `⟨Z_n, v⟩ / n` at `t ≥ 0` tends to `1/(1 + tB)`;
  its law converges against every bounded continuous function to the exponential law of mean
  `B`; and `ℙ(⟨Z_n, v⟩ / n > x) → e^{−x/B}` for `x ≥ 0`. Periodic laws are covered.
* `Skeleton.tendsto_cond_lt_height_derivCensus_div_of_isPrimitive` — at a primitive `M_Q`, for
  every nonnegative nonzero `w`, `⟨Z_n, w⟩ / n` converges in law to the exponential law of mean
  `⟨u, w⟩ B`, and `Z_n / n` converges in law to `W · u`.

## Modeling decisions

* **The law is read, not formed.** The derivation law is `CriticalSize.derivPMFOfConsistent` of
  the rows law, formed from its masses once they are known to total one
  (`Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible`); conditioning on a node at depth `n`
  is `ProbabilityTheory.cond` on `{τ | n < height τ}`. Nothing forms, edits or installs a law.
* **Convergence in law** is stated as convergence of `∫ f` for every bounded continuous `f`
  (or of the Laplace transform, or of the tails), so no probability-measure structure on the
  conditioned laws is needed in the statements; the exponential law of mean `β` is
  `ProbabilityTheory.expMeasure β⁻¹`, and the law of `W · u` is read as `∫ f (x • u)` against it.
* **From the process.** The grammar statements are the process statements
  (`MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure`, its tail and Laplace forms,
  and both limits against bounded continuous functions,
  `MultitypeGaltonWatson.tendsto_integral_cond_generationVector_critical` in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomVector.lean`) carried by the
  law transfer of one generation given survival
  (`Skeleton.integral_cond_lt_height_comp_derivCensus`,
  `Skeleton.measureReal_cond_lt_height_derivCensus`). `B` is written out from `Q` and `c_p`; it
  is the quadratic form `u ⬝ᵥ 𝔉″(𝟙)[v, v] / 2` of the law's offspring system by definition.
* **Criticality** is carried by `ρ(M_Q) = 1` together with `u`, `v` at eigenvalue one (the
  radius supplies total mass one).

## Scope

* Irreducible critical laws with a branching production only; reducible, subcritical and
  supercritical laws are not covered here.
* The vector limit `Z_n / n → W · u` is stated at a primitive mean matrix only; at a periodic one no
  limit (along the residue classes of the period, say) is stated.
* No concrete grammar is treated here; the witness grammars of these statements are in
  `PricedGrammars.Witness.YaglomWitness`.
* No rate of convergence is stated.
* The objects are derivations; nothing is said about strings or ambiguity.

## References

* A. M. Yaglom, *Certain limit theorems of the theory of branching random processes*, Doklady
  Akad. Nauk SSSR 56 (1947), 795–798.
* A. Joffe and F. Spitzer, *On multitype branching processes with ρ ≤ 1*, J. Math. Anal. Appl.
  19 (1967), 409–430.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, Chapter V, Section 5.

## Tags

Yaglom's theorem, exponential limit law, multitype branching process, critical, periodic
-/
@[expose] public section

open scoped ENNReal Matrix
open MeasureTheory Filter Topology ProbabilityTheory

namespace PricedGrammars.Skeleton

open MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Yaglom's theorem on the grammar.** At a proper law on a skeleton with irreducible critical
`M_Q` and a production of positive probability with at least two references, given a node at depth
`n`, `⟨Z_n, v⟩ / n` converges in law to the exponential law of mean `B`: in Laplace transform,
against every bounded continuous function, and in its tails. Here `Z_n` is the census at depth `n`,
`u` and `v` are strictly positive left and right eigenvectors of the mean matrix `M_Q` at eigenvalue
one with `u ⬝ᵥ v = 1`, and `B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`,
`c_p(S)` the number of references of `p` to `S`. -/
theorem tendsto_cond_lt_height_dotProduct_div_critical {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (R : V) :
    let B : ℝ := (∑ T, u T * ∑ p : G.Production T, Q T p *
      ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2
    let P : ℕ → Measure (G.Derivation R) := fun n => ProbabilityTheory.cond
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ)
        (Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hcrit.le hnl) R).toMeasure
      {τ | n < DerivationLaw.height τ}
    let X : ℕ → G.Derivation R → ℝ := fun n τ =>
      (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ v / n
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ => ∫ τ, Real.exp (-t * X n τ) ∂P n) atTop
      (𝓝 (1 / (1 + t * B)))) ∧
    (∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n : ℕ => ∫ τ, f (X n τ) ∂P n) atTop
      (𝓝 (∫ x, f x ∂(ProbabilityTheory.expMeasure B⁻¹)))) ∧
    ∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ => (P n).real {τ | x < X n τ}) atTop
      (𝓝 (Real.exp (-x / B))) := by
  intro B P X
  have hcons := Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hcrit.le hnl
  set F := G.offspringSystem Q hQ.1 with hFdef
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  refine ⟨fun t ht => ?_, fun f => ?_, fun x hx => ?_⟩
  · refine (tendsto_integral_cond_exp_neg_mul_dotProduct_div (F := F) hM hu hv hum hvm huv hnl R
      ht).congr fun n => ?_
    exact (integral_cond_lt_height_comp_derivCensus hQ hcons R n
      fun j => Real.exp (-t * ((fun S => (j S : ℝ)) ⬝ᵥ v / n))).symm
  · refine ((tendsto_integral_cond_generationVector_critical F hM hnl hu hv hum hvm huv R).1
      f).congr fun n => ?_
    exact (integral_cond_lt_height_comp_derivCensus hQ hcons R n
      fun j => f ((fun S => (j S : ℝ)) ⬝ᵥ v / n)).symm
  · refine (tendsto_cond_dotProduct_div_gt (F := F) hM hu hv hum hvm huv hnl R hx).congr
      fun n => ?_
    exact (measureReal_cond_lt_height_derivCensus hQ hcons R n
      {j | x < (fun S => (j S : ℝ)) ⬝ᵥ v / n}).symm

/-- **Yaglom's theorem on the grammar at a primitive mean matrix.** At a proper law `Q` on a
skeleton with primitive critical `M_Q` and a production of positive probability with at least two
references, given a node at depth `n`: for every nonnegative nonzero `w`, `⟨Z_n, w⟩ / n` converges
in law to the exponential law of mean `⟨u, w⟩ B`, and `Z_n / n` converges in law to `W · u`, `W`
exponential of mean `B`. Here `Z_n` is the census at depth `n`, `u` and `v` are strictly positive
left and right eigenvectors of the mean matrix `M_Q` at eigenvalue one with `u ⬝ᵥ v = 1`, and
`B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`, `c_p(S)` the number of references
of `p` to `S`. -/
theorem tendsto_cond_lt_height_derivCensus_div_of_isPrimitive {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hprim : (G.meanMatrix Q).IsPrimitive)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (R : V) :
    let B : ℝ := (∑ T, u T * ∑ p : G.Production T, Q T p *
      ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2
    let P : ℕ → Measure (G.Derivation R) := fun n => ProbabilityTheory.cond
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ)
        (Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hprim.isIrreducible
          hcrit.le hnl) R).toMeasure
      {τ | n < DerivationLaw.height τ}
    (∀ w : V → ℝ, (∀ S, 0 ≤ w S) → w ≠ 0 → ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ =>
          ∫ τ, f ((fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n) ∂P n) atTop
        (𝓝 (∫ x, f x ∂(ProbabilityTheory.expMeasure ((u ⬝ᵥ w) * B)⁻¹)))) ∧
    ∀ f : BoundedContinuousFunction (V → ℝ) ℝ,
      Tendsto (fun n : ℕ =>
          ∫ τ, f ((n : ℝ)⁻¹ • fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ∂P n) atTop
        (𝓝 (∫ x, f (x • u) ∂(ProbabilityTheory.expMeasure B⁻¹))) := by
  intro B P
  have hM := hprim.isIrreducible
  have hcons := Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hcrit.le hnl
  set F := G.offspringSystem Q hQ.1 with hFdef
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  set W := offspringArrayLaw F.offspringMeasure
  have hW : ∀ n, IsProbabilityMeasure (W[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]) :=
    fun n => isProbabilityMeasure_cond_generationVector_ne_zero_single _ R
      (iterate_genFun_offspringMeasure_zero_lt_one (F := F) hM hu hv hum hvm huv hnl R n)
  refine ⟨fun w hw hw0 f => ?_, fun f => ?_⟩
  · have huw : 0 < u ⬝ᵥ w := by
      obtain ⟨S, hS⟩ := Function.ne_iff.1 hw0
      have hwS : 0 < w S := lt_of_le_of_ne (hw S) (Ne.symm hS)
      calc 0 < u S * w S := mul_pos (hu S) hwS
        _ ≤ u ⬝ᵥ w := Finset.single_le_sum (f := fun T => u T * w T)
          (fun T _ => mul_nonneg (hu T).le (hw T)) (Finset.mem_univ S)
    have hm : ∀ n : ℕ, Measurable fun ω =>
        (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n := fun n =>
      (Measurable.of_discrete (f := fun j : V → ℕ => (fun S => (j S : ℝ)) ⬝ᵥ w / n)).comp
        (measurable_generationVector _ n)
    let ν : ℕ → ProbabilityMeasure ℝ := fun n =>
      ⟨(W[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).map
        fun ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n,
        Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (tendsto_cond_dotProduct_div_expMeasure_of_isPrimitive (F := F) hprim hu hv hum hvm huv
        hnl R hw huw ν fun n => rfl) f
    refine h.congr fun n => ?_
    rw [integral_cond_lt_height_comp_derivCensus hQ hcons R n
      fun j => f ((fun S => (j S : ℝ)) ⬝ᵥ w / n)]
    exact integral_map (hm n).aemeasurable f.continuous.aestronglyMeasurable
  · refine ((tendsto_integral_cond_generationVector_critical F hM hnl hu hv hum hvm huv R).2
      hprim f).congr fun n => ?_
    exact (integral_cond_lt_height_comp_derivCensus hQ hcons R n
      fun j => f ((n : ℝ)⁻¹ • fun S => (j S : ℝ))).symm

end PricedGrammars.Skeleton

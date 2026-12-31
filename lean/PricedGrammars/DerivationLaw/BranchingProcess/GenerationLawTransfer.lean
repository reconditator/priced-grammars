/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.Probability.CondLintegral
import PricedGrammars.Classical.Probability.LaplaceContinuityPi
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun

/-!
# The law of the generations: derivations and the branching process

Let `G` be a skeleton and `Q` a proper law on it whose derivations from every rule carry total mass
one (`hcons`: every rule finishes with probability one). The masses of the rows law are then a
probability law on the derivations from `R` (`CriticalSize.derivPMFOfConsistent`), and the depth-`n`
census `DerivationLaw.derivCensus τ n` (the number of nodes of each rule at depth `n`) is a random
vector on it. The multitype Galton–Watson process of `Q` runs the offspring laws
`(Skeleton.offspringSystem Q).offspringMeasure` (a type-`R` individual has the reference multiset of
a production drawn from `Q(·|R)` as children), and its generation `n` from one type-`R` individual
is `MultitypeGaltonWatson.generationVector (Pi.single R 1) n`.

This module proves that the two random vectors have the same law, and carries the law to the
events and expectations through which the limit theorems of the process are read on the
grammar. The last section takes all generations together: the sequence of the censuses of a
derivation has the law of the sequence of the generations of the process, a product of one-step
probabilities.

## Main results

On a skeleton, at a proper law `Q` whose derivations from every rule carry total
mass one:

* `Skeleton.map_derivCensus_derivPMFOfConsistent` — **the law transfer**: the law of the
  depth-`n` census under the derivation law from `R` is the law of `Z_n` under the branching
  process of `Q` from one type-`R` individual.
* `Skeleton.map_derivCensus_cond_lt_height` — the same given a node at depth `n` (on the grammar)
  and given `Z_n ≠ 0` (on the process).
* `Skeleton.integral_cond_lt_height_comp_derivCensus`,
  `Skeleton.measureReal_cond_lt_height_derivCensus` — expectations of real functions of the
  depth-`n` census, and probabilities of its events, given a node at depth `n`, are those of
  `Z_n` given `Z_n ≠ 0`.
* `Skeleton.tsum_ite_derivCensus_eq_measure`, `Skeleton.tsum_lt_height_eq_measure` — the mass of
  the derivations with census `j` at depth `n`, and of those with a node at depth `n`, are
  `ℙ(Z_n = j)` and `ℙ(Z_n ≠ 0)`.
* `Skeleton.map_derivCensus_path_derivPMFOfConsistent` — **all generations together**: the sequence
  of the censuses of a derivation from `R` has the law of the sequence `(Z_n)_n`.
* `Skeleton.toMeasure_forall_le_derivCensus_eq_prod`, `Skeleton.cond_forall_le_derivCensus_eq` — the
  probability that the censuses at depths `0, …, n` are `j 0, …, j n` is the product of the one-step
  probabilities `MultitypeGaltonWatson.stepProb` when `j 0` is one node labelled `R`, and `0`
  otherwise; and given those censuses, the census at depth `n + 1` has the one-step probabilities
  from `j n` (the Markov property).

With no hypothesis on the total masses `q_S` of the derivations from the rules `S`, except in the
last item:

* `Skeleton.tsum_ite_forall_le_derivCensus_eq_prod` — the mass of the finite derivations from `R`
  with censuses `j 0, …, j n` at depths `0, …, n` is the same product times `∏_S q_S ^ (j n)(S)`;
  `Skeleton.tsum_ite_forall_le_derivCensus_eq` — it is the probability of those generations in the
  process times that factor; `Skeleton.tsum_derivMass_mul_prod_prod_pow_derivCensus` — the
  generating function of the first generations.
* `Skeleton.toMeasure_derivPMFOfConsistent_apply` — at total mass one at every rule, the probability
  of a set of derivations under the derivation law is the sum of their masses.

## Modeling decisions

* **The law is read, not formed.** The derivation law is the caller's rows law read through its
  masses, and the process is the law of the offspring array of `Q`'s offspring system; nothing
  forms, edits or installs a law.
* **Total mass one** is the hypothesis `hcons : ∀ T, mass (G.rowsLaw Q hQ) T = 1`; at a
  subcritical law it is `DerivationLaw.mass_eq_one`, and at an irreducible law of radius at most
  one with a branching production `Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible`.
* **Uniqueness of the law.** The two laws on `V → ℕ` are compared through their Laplace
  transforms on the orthant, `w ↦ 𝔼 exp (-⟨Z_n, w⟩)` for `w ≥ 0`, which are the generating
  functions at `s = exp (-w) ∈ [0, 1]^V`: the census generating function of the grammar
  (`Skeleton.tsum_derivMass_rowsLaw_mul_prod_pow_derivCensus`) and that of the process
  (`MultitypeGaltonWatson.integral_prod_pow_generationVector_single`) are the same iterate of
  the offspring system. Equal Laplace transforms give equal laws by the continuity theorem on the
  orthant (`ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg`)
  applied to a constant sequence.
* **Survival.** On a skeleton a derivation has a node at depth `n` exactly when its
  depth-`n` census is nonzero (`DerivationLaw.derivCensus_ne_zero_iff_lt_height`), so the event
  `n < height` is the event `Z_n ≠ 0` read on derivations. The conditioned laws are compared
  through `ProbabilityTheory.map_cond_preimage` (conditioning on a preimage commutes with the
  pushforward), in `PricedGrammars/Classical/Probability/CondLintegral.lean`.

## Scope

* Total mass one at every rule is assumed wherever a law on derivations is formed. When some rule
  does not finish with probability one the derivation masses from it do not form a probability law;
  the masses of the finite derivations by their first generations are then those of the process
  times the probability that every node of the last of them finishes, and no equality of laws is
  stated.
* The objects are derivations; nothing is said about strings or ambiguity.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, Chapter II.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, Chapter V, Section 1.

## Tags

multitype branching process, generation census, law of a generation, Laplace transform
-/
@[expose] public section

open scoped ENNReal Matrix
open MeasureTheory Filter Topology ProbabilityTheory

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

open MultitypeGaltonWatson ProbabilityTheory

/-- **The law of a generation is the law of the branching process's generation.** On a skeleton,
at a proper law whose derivations from every rule carry total mass one, the
depth-`n` census of a derivation drawn from `R` has the law of the `n`-th generation of the
branching process of the law started from one type-`R` individual. -/
theorem map_derivCensus_derivPMFOfConsistent {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V)
    (n : ℕ) :
    (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure.map
        (fun τ => DerivationLaw.derivCensus τ n) =
      (offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure).map
        (generationVector (Pi.single R 1) n) := by
  classical
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF
  set P := (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure with hP
  set W := offspringArrayLaw F.offspringMeasure with hW
  set c : (V → ℕ) → (V → ℝ) := fun j S => (j S : ℝ) with hc
  have hcm : Measurable c := Measurable.of_discrete
  have hcinj : Function.Injective c := fun a b h => funext fun S =>
    Nat.cast_injective (R := ℝ) (congrFun h S)
  have hZ : Measurable (generationVector (V := V) (Pi.single R 1) n) :=
    measurable_generationVector _ n
  have hg : Measurable fun τ : G.Derivation R => DerivationLaw.derivCensus τ n :=
    Measurable.of_discrete
  have : IsProbabilityMeasure (P.map fun τ => DerivationLaw.derivCensus τ n) :=
    Measure.isProbabilityMeasure_map hg.aemeasurable
  have : IsProbabilityMeasure (W.map (generationVector (Pi.single R 1) n)) :=
    Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hp1 : IsProbabilityMeasure ((P.map fun τ => DerivationLaw.derivCensus τ n).map c) :=
    Measure.isProbabilityMeasure_map hcm.aemeasurable
  have hp2 : IsProbabilityMeasure ((W.map (generationVector (Pi.single R 1) n)).map c) :=
    Measure.isProbabilityMeasure_map hcm.aemeasurable
  -- the Laplace transforms agree
  have hlap : ∀ w : V → ℝ, 0 ≤ w →
      ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂((P.map fun τ => DerivationLaw.derivCensus τ n).map c) =
        ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂((W.map (generationVector (Pi.single R 1) n)).map c) := by
    intro w hw
    set s : V → ℝ := fun S => Real.exp (-w S) with hs
    have hs0 : ∀ S, 0 ≤ s S := fun S => (Real.exp_pos _).le
    have hs1 : s ∈ Set.Icc (0 : V → ℝ) 1 :=
      ⟨fun S => hs0 S, fun S => Real.exp_le_one_iff.2 (neg_nonpos.2 (hw S))⟩
    rw [Measure.map_map hcm hg, Measure.map_map hcm hZ,
      integral_map (hcm.comp hg).aemeasurable (by fun_prop),
      integral_map (hcm.comp hZ).aemeasurable (by fun_prop)]
    have hexp : ∀ j : V → ℕ, Real.exp (-(w ⬝ᵥ fun S => (j S : ℝ))) =
        ∏ S, Real.exp (-w S) ^ j S := fun j => by
      rw [dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun S _ => ?_
      rw [← Real.exp_nat_mul]
      ring_nf
    simp only [Function.comp_def, hc, hexp]
    rw [integral_prod_pow_generationVector_single _ R hs1 n]
    have hproc : (genFun F.offspringMeasure)^[n] s R = F.evalReal^[n] s R := by
      rw [show genFun F.offspringMeasure = F.evalReal from
        funext fun y => F.genFun_offspringMeasure y]
    rw [hproc]
    have hnn : ∀ m S, 0 ≤ F.evalReal^[m] s S := by
      intro m
      induction m with
      | zero => exact hs0
      | succ m ih => rw [Function.iterate_succ_apply']; exact F.evalReal_nonneg ih
    have hint : ∀ τ : G.Derivation R, ∏ S, Real.exp (-w S) ^ DerivationLaw.derivCensus τ n S =
        (∏ S, ENNReal.ofReal (s S) ^ DerivationLaw.derivCensus τ n S).toReal := by
      intro τ
      rw [ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun S _ => ?_
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (hs0 S)]
    simp_rw [hint]
    rw [PMF.integral_toReal]
    · rw [PMF.expect_def]
      have h := tsum_derivMass_rowsLaw_mul_prod_pow_derivCensus hQ hcons hs0 n R
      exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal (hnn n R))
    · rw [PMF.expect_def]
      exact (tsum_derivMass_rowsLaw_mul_prod_pow_derivCensus hQ hcons hs0 n R).trans_ne
        ENNReal.ofReal_ne_top
  have hae : ∀ μ : Measure (V → ℕ), ∀ᵐ x ∂(μ.map c), 0 ≤ x := fun μ =>
    (ae_map_iff hcm.aemeasurable (measurableSet_le measurable_const measurable_id)).2
      (ae_of_all _ fun j S => Nat.cast_nonneg _)
  let ν₁ : ProbabilityMeasure (V → ℝ) := ⟨_, hp1⟩
  let ν₂ : ProbabilityMeasure (V → ℝ) := ⟨_, hp2⟩
  have hν : ν₁ = ν₂ := tendsto_nhds_unique tendsto_const_nhds
    (ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg
      (ν := fun _ => ν₁) (ν₀ := ν₂) (fun _ => hae _) (hae _) fun w hw => by
        simp only [ν₁, ν₂, ProbabilityMeasure.coe_mk, hlap w hw]
        exact tendsto_const_nhds)
  have hmap := congrArg Subtype.val hν
  refine Measure.ext_iff_singleton.2 fun j => ?_
  have hpre : c ⁻¹' {c j} = {j} := by
    rw [← Set.image_singleton, hcinj.preimage_image]
  have h := congrArg (fun μ : Measure (V → ℝ) => μ {c j}) hmap
  change ((P.map fun τ => DerivationLaw.derivCensus τ n).map c) {c j} =
    ((W.map (generationVector (Pi.single R 1) n)).map c) {c j} at h
  rwa [Measure.map_apply hcm (measurableSet_singleton _),
    Measure.map_apply hcm (measurableSet_singleton _), hpre] at h

/-- **The law of a generation given a node at that depth.** At a proper law whose derivations from
every rule carry total mass one, the depth-`n` census of a derivation from `R` given a node at depth
`n` has the law of the `n`-th generation of the branching process of the law, started from one
type-`R` individual, given that it is not empty. -/
theorem map_derivCensus_cond_lt_height {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V)
    (n : ℕ) :
    ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).map (fun τ => DerivationLaw.derivCensus τ n) =
      ((offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure)[|
        {ω | generationVector (Pi.single R 1) n ω ≠ 0}]).map
        (generationVector (Pi.single R 1) n) := by
  have hs : MeasurableSet {j : V → ℕ | j ≠ 0} := (measurableSet_singleton 0).compl
  have h1 : {τ : G.Derivation R | n < DerivationLaw.height τ} =
      (fun τ => DerivationLaw.derivCensus τ n) ⁻¹' {j | j ≠ 0} := by
    ext τ
    exact (DerivationLaw.derivCensus_ne_zero_iff_lt_height τ n).symm
  have h2 : {ω | generationVector (Pi.single R 1) n ω ≠ 0} =
      generationVector (V := V) (Pi.single R 1) n ⁻¹' {j | j ≠ 0} := rfl
  rw [h1, h2, map_cond_preimage _ Measurable.of_discrete hs,
    map_cond_preimage _ (measurable_generationVector _ n) hs,
    map_derivCensus_derivPMFOfConsistent hQ hcons R n]

/-- **Expectations of a generation given survival agree** on the derivations and on the process.
Here `Q` is proper and the derivations from every rule carry total mass one. -/
theorem integral_cond_lt_height_comp_derivCensus {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V)
    (n : ℕ) (g : (V → ℕ) → ℝ) :
    ∫ τ, g (DerivationLaw.derivCensus τ n)
        ∂((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]) =
      ∫ ω, g (generationVector (Pi.single R 1) n ω)
        ∂((offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure)[|
          {ω | generationVector (Pi.single R 1) n ω ≠ 0}]) := by
  rw [← integral_map (Measurable.of_discrete.aemeasurable)
      Measurable.of_discrete.aestronglyMeasurable,
    ← integral_map (measurable_generationVector _ n).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    map_derivCensus_cond_lt_height hQ hcons R n]

/-- **Probabilities of events of a generation given survival agree** on the derivations and on the
process. Here `Q` is proper and the derivations from every rule carry total mass one. -/
theorem measureReal_cond_lt_height_derivCensus {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V)
    (n : ℕ) (A : Set (V → ℕ)) :
    ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).real {τ | DerivationLaw.derivCensus τ n ∈ A} =
      ((offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure)[|
        {ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) n ω ∈ A} := by
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  change _ = ((offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure)[|
        {ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
        (generationVector (Pi.single R 1) n ⁻¹' A)
  rw [← map_measureReal_apply (measurable_generationVector _ n) hA,
    ← map_derivCensus_cond_lt_height hQ hcons R n,
    map_measureReal_apply Measurable.of_discrete hA]
  rfl

/-- **The mass of the derivations of a given generation is its probability on the process.** Here
`Q` is proper and the derivations from every rule carry total mass one. -/
theorem tsum_ite_derivCensus_eq_measure {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V)
    (n : ℕ) (j : V → ℕ) :
    (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ n = j then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) =
      offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
        {ω | generationVector (Pi.single R 1) n ω = j} := by
  classical
  have hA : MeasurableSet ({j} : Set (V → ℕ)) := measurableSet_singleton j
  change _ = offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    (generationVector (Pi.single R 1) n ⁻¹' {j})
  rw [← Measure.map_apply (measurable_generationVector _ n) hA,
    ← map_derivCensus_derivPMFOfConsistent hQ hcons R n,
    Measure.map_apply Measurable.of_discrete hA,
    PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun τ => ?_
  simp [Set.indicator_apply]

/-- **The mass of the derivations with a node at depth `n` is the survival probability of the
process to generation `n`.** Here `Q` is proper and the derivations from every rule carry total mass
one. -/
theorem tsum_lt_height_eq_measure {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V)
    (n : ℕ) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) =
      offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
        {ω | generationVector (Pi.single R 1) n ω ≠ 0} := by
  classical
  have hA : MeasurableSet {j : V → ℕ | j ≠ 0} := (measurableSet_singleton 0).compl
  change _ = offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    (generationVector (Pi.single R 1) n ⁻¹' {j | j ≠ 0})
  rw [← Measure.map_apply (measurable_generationVector _ n) hA,
    ← map_derivCensus_derivPMFOfConsistent hQ hcons R n,
    Measure.map_apply Measurable.of_discrete hA,
    PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun τ => ?_
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq,
    DerivationLaw.derivCensus_ne_zero_iff_lt_height]
  rfl

end PricedGrammars.Skeleton

namespace PricedGrammars.Skeleton

/-! ### All generations together -/

section Path

open DerivationLaw MultitypeGaltonWatson ProbabilityTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The generating function of the first generations of a derivation**: at a proper law `Q`, for
marks `s₀, …, s_n ≥ 0`, the sum over the finite derivations from `R` of their probability times
`∏_{k ≤ n} ∏_S s_k(S) ^ (nodes labelled S at depth k)` is the nested iterate of the offspring
generating function from the vector of the finishing probabilities. -/
theorem tsum_derivMass_mul_prod_prod_pow_derivCensus (hQ : G.IsProperLaw Q) (n : ℕ)
    {s : ℕ → V → ℝ} (hs : ∀ k S, 0 ≤ s k S) (R : V) :
    0 ≤ nestedIterate (G.offspringSystem Q hQ.1).evalReal n s
        (fun S => (mass (G.rowsLaw Q hQ) S).toReal) R ∧
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ *
        ∏ k ∈ Finset.range (n + 1), ∏ S, ENNReal.ofReal (s k S) ^ derivCensus τ k S =
      ENNReal.ofReal (nestedIterate (G.offspringSystem Q hQ.1).evalReal n s
        (fun S => (mass (G.rowsLaw Q hQ) S).toReal) R) := by
  set F := G.offspringSystem Q hQ.1
  set L := G.rowsLaw Q hQ
  have hmass : ∀ S, mass L S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one L S)
  induction n generalizing s R with
  | zero =>
    refine ⟨mul_nonneg (hs 0 R) ENNReal.toReal_nonneg, ?_⟩
    simp only [zero_add, Finset.prod_range_one, derivCensus_zero, prod_pow_single]
    rw [ENNReal.tsum_mul_right, nestedIterate, Pi.mul_apply, ENNReal.ofReal_mul (hs 0 R),
      ENNReal.ofReal_toReal (hmass R), mul_comm]
    rfl
  | succ n ih =>
    have ih' := fun S => ih (s := fun k => s (k + 1)) (fun k S => hs (k + 1) S) S
    refine ⟨mul_nonneg (hs 0 R) (F.evalReal_nonneg (fun S => (ih' S).1) R), ?_⟩
    rw [tsum_derivation _ (fun S τ => derivMass L τ *
        ∏ k ∈ Finset.range (n + 1), ∏ U, ENNReal.ofReal (s (k + 1) U) ^ derivCensus τ k U)
      (fun p => ENNReal.ofReal (s 0 R) * L.productionLaw R p)]
    · simp_rw [fun S => (ih' S).2, mul_assoc]
      rw [← Finset.mul_sum, nestedIterate, Pi.mul_apply, ENNReal.ofReal_mul (hs 0 R)]
      congr 1
      have h := congrFun (iterate_treeStep_rowsLaw_eq_ofReal hQ (fun S => (ih' S).1) 1) R
      simp only [Function.iterate_one] at h
      rw [TreeSystem.treeStep_apply] at h
      exact h
    · intro p ch
      rw [Finset.prod_range_succ', derivCensus_zero, prod_pow_single]
      simp_rw [prod_pow_derivCensus_node_succ, derivMass]
      rw [Finset.prod_comm, Finset.prod_mul_distrib]
      ring

/-- **The generations of a derivation are those of the branching process, at every proper law**: on
a skeleton, at a proper law `Q`, for every rule `R`, every `n` and all count vectors `j 0, …, j n`,
the total probability of the finite derivations from `R` whose depth-`k` census is `j k` for every
`k ≤ n` is the probability that generations `0, …, n` of the branching process of `Q` from one
type-`R` individual are `j 0, …, j n`, times `∏_S q_S ^ (j n)(S)`, `q_S` the total probability of
the finite derivations from `S`. No finishing hypothesis is made. -/
theorem tsum_ite_forall_le_derivCensus_eq (hQ : G.IsProperLaw Q) (R : V) (n : ℕ)
    (j : ℕ → V → ℕ) :
    ∑' τ : G.Derivation R, (if ∀ k ≤ n, derivCensus τ k = j k then
        derivMass (G.rowsLaw Q hQ) τ else 0) =
      offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
          {ω | ∀ k ≤ n, generationVector (Pi.single R 1) k ω = j k} *
        ∏ S, mass (G.rowsLaw Q hQ) S ^ j n S := by
  classical
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF
  set L := G.rowsLaw Q hQ
  set W := offspringArrayLaw F.offspringMeasure
  have hmass : ∀ S, mass L S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one L S)
  set q : V → ℝ := fun S => (mass L S).toReal
  have hq : q ∈ Set.Icc (0 : V → ℝ) 1 := ⟨fun S => ENNReal.toReal_nonneg, fun S => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (mass_le_one L S)
    rwa [ENNReal.toReal_one] at this⟩
  -- the first generations, read as one vector of counts
  set pth : (ℕ → V → ℕ) → (Fin (n + 1) × V → ℕ) := fun x i => x i.1 i.2
  have hpth : ∀ x y, pth x = pth y ↔ ∀ k ≤ n, x k = y k := fun x y =>
    ⟨fun h k hk => funext fun S => congrFun h (⟨k, Nat.lt_succ_of_le hk⟩, S),
      fun h => funext fun i => congrFun (h i.1 (Nat.lt_succ_iff.1 i.1.2)) i.2⟩
  have hprod : ∀ (s : Fin (n + 1) × V → ℝ) (x : ℕ → V → ℕ), ∏ i, s i ^ pth x i =
      ∏ k ∈ Finset.range (n + 1), ∏ S,
        (if h : k < n + 1 then s (⟨k, h⟩, S) else 1) ^ x k S := fun s x => by
    rw [Fintype.prod_prod_type, Finset.prod_range]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun S _ => ?_
    rw [dif_pos k.2]
  set D : Measure (G.Derivation R) := Measure.count.withDensity fun τ => derivMass L τ
  have hDfin : IsFiniteMeasure D := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_count]
    exact hmass R
  set a : G.Derivation R → Fin (n + 1) × V → ℕ := fun τ => pth (derivCensus τ)
  have ha : Measurable a := Measurable.of_discrete
  set b : (ℕ → V × ℕ → V → ℕ) → Fin (n + 1) × V → ℕ := fun ω =>
    pth fun k => generationVector (Pi.single R 1) k ω
  have hb : Measurable b := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.2).comp (measurable_generationVector _ i.1)
  set d : (ℕ → V × ℕ → V → ℕ) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (∏ S, q S ^ generationVector (Pi.single R 1) n ω S)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp
    ((Measurable.of_discrete (f := fun x : V → ℕ => ∏ S, q S ^ x S)).comp
      (measurable_generationVector _ n))
  have hWfin : IsFiniteMeasure (W.withDensity d) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc ∫⁻ ω, d ω ∂W ≤ ∫⁻ _, 1 ∂W := lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (prod_pow_mem_Icc hq _).2
      _ = 1 := by simp
  have hmeas : D.map a = (W.withDensity d).map b := by
    refine ext_of_integral_prod_pow _ _ fun s hs => ?_
    set s' : ℕ → V → ℝ := fun k S => if h : k < n + 1 then s (⟨k, h⟩, S) else 1
    have hs' : ∀ k, s' k ∈ Set.Icc (0 : V → ℝ) 1 := fun k => by
      refine ⟨fun S => ?_, fun S => ?_⟩ <;> by_cases h : k < n + 1
      · simp only [s', dif_pos h]; exact hs.1 _
      · simp only [s', dif_neg h]; exact zero_le_one
      · simp only [s', dif_pos h]; exact hs.2 _
      · simp only [s', dif_neg h]; exact le_rfl
    rw [integral_map ha.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      integral_map hb.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hR : ∫ ω, (d ω).toReal • ∏ i, s i ^ b ω i ∂W = nestedIterate F.evalReal n s' q R := by
      have h := integral_prod_prod_pow_generationVector F.offspringMeasure (Pi.single R 1) hs' n hq
      rw [Fintype.prod_pow_pi_single_one, show genFun F.offspringMeasure = F.evalReal from
        funext fun y => F.genFun_offspringMeasure y] at h
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      beta_reduce
      rw [show ∏ i, s i ^ b ω i = _ from
        hprod s fun k => generationVector (Pi.single R 1) k ω,
        ENNReal.toReal_ofReal (prod_pow_mem_Icc hq _).1, smul_eq_mul, mul_comm]
    obtain ⟨hN0, hN⟩ := tsum_derivMass_mul_prod_prod_pow_derivCensus hQ n
      (fun k S => (hs' k).1 S) R
    rw [hR, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun τ => Finset.prod_nonneg fun i _ =>
      pow_nonneg (hs.1 i) _) Measurable.of_discrete.aestronglyMeasurable,
      lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
      lintegral_count, ← ENNReal.toReal_ofReal hN0, ← hN]
    congr 1
    refine tsum_congr fun τ => ?_
    rw [Pi.mul_apply, hprod, ENNReal.ofReal_prod_of_nonneg fun k _ =>
      (prod_pow_mem_Icc (hs' k) _).1]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg ((hs' k).1 S) _]
    exact Finset.prod_congr rfl fun S _ => ENNReal.ofReal_pow ((hs' k).1 S) _
  have hpt := congrArg (fun m : Measure (Fin (n + 1) × V → ℕ) => m {pth j}) hmeas
  beta_reduce at hpt
  rw [Measure.map_apply ha (measurableSet_singleton _),
    Measure.map_apply hb (measurableSet_singleton _),
    withDensity_apply _ (ha (measurableSet_singleton _)),
    withDensity_apply _ (hb (measurableSet_singleton _)),
    ← lintegral_indicator (ha (measurableSet_singleton _)), lintegral_count] at hpt
  have hset : b ⁻¹' {pth j} = {ω | ∀ k ≤ n, generationVector (Pi.single R 1) k ω = j k} := by
    ext ω
    exact hpth (fun k => generationVector (Pi.single R 1) k ω) j
  have hconst : ∫⁻ ω in b ⁻¹' {pth j}, d ω ∂W =
      ∫⁻ _ω in b ⁻¹' {pth j}, ∏ S, mass L S ^ j n S ∂W := by
    refine setLIntegral_congr_fun (hb (measurableSet_singleton _)) fun ω hω => ?_
    have h := (hpth (fun k => generationVector (Pi.single R 1) k ω) j).1 hω n le_rfl
    simp only [d]
    rw [h, ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hq.1 S) _]
    refine Finset.prod_congr rfl fun S _ => ?_
    rw [ENNReal.ofReal_pow (hq.1 S), ENNReal.ofReal_toReal (hmass S)]
  rw [hconst, setLIntegral_const, hset, mul_comm] at hpt
  rw [← hpt]
  refine tsum_congr fun τ => ?_
  rw [Set.indicator_apply]
  exact if_congr (hpth (derivCensus τ) j).symm rfl rfl

/-- **The joint law of the generations of a derivation**: on a skeleton, at a proper law `Q`, for
every rule `R`, every `n` and all count vectors `j 0, …, j n`, the total probability of the finite
derivations from `R` whose depth-`k` census is `j k` for every `k ≤ n` is `0` unless `j 0` is one
node labelled `R`, and then `∏_{k < n} p(j k, j (k + 1)) · ∏_S q_S ^ (j n)(S)`: `p(z, z')` is the
probability that independent productions, one drawn from the row of each of the nodes counted by
`z`, have children counted by `z'`, and `q_S` is the total probability of the finite derivations
from `S`. No finishing hypothesis is made. -/
theorem tsum_ite_forall_le_derivCensus_eq_prod (hQ : G.IsProperLaw Q) (R : V) (n : ℕ)
    (j : ℕ → V → ℕ) :
    ∑' τ : G.Derivation R, (if ∀ k ≤ n, derivCensus τ k = j k then
        derivMass (G.rowsLaw Q hQ) τ else 0) =
      (if j 0 = Pi.single R 1 then 1 else 0) *
        (∏ k ∈ Finset.range n,
          stepProb (G.offspringSystem Q hQ.1).offspringMeasure (j k) (j (k + 1))) *
        ∏ S, mass (G.rowsLaw Q hQ) S ^ j n S := by
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _ (isProbabilistic_offspringSystem hQ)
  rw [tsum_ite_forall_le_derivCensus_eq hQ, measure_forall_le_generationVector_eq]

variable (hQ : G.IsProperLaw Q) (hcons : ∀ T, mass (G.rowsLaw Q hQ) T = 1)

omit [DecidableEq V] in
/-- The probability of a set of derivations under the derivation law is the sum of their masses.
Here `Q` is proper and the derivations from every rule carry total mass one. -/
theorem toMeasure_derivPMFOfConsistent_apply (R : V) (P : G.Derivation R → Prop)
    [DecidablePred P] :
    (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure {τ | P τ} =
      ∑' τ : G.Derivation R, if P τ then derivMass (G.rowsLaw Q hQ) τ else 0 := by
  rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun τ => ?_
  rw [Set.indicator_apply]
  exact if_congr Iff.rfl (CriticalSize.derivPMFOfConsistent_apply _ hcons τ) rfl

/-- **The joint law of the generations under the derivation law**: at a proper law whose derivations
from every rule carry total mass one, the probability that a derivation from `R` has census `j k` at
depth `k` for every `k ≤ n` is the product of the one-step probabilities of the branching process of
the law, `∏_{k < n} p(j k, j (k + 1))`, when `j 0` is one node labelled `R`, and `0` otherwise. -/
theorem toMeasure_forall_le_derivCensus_eq_prod (R : V) (n : ℕ) (j : ℕ → V → ℕ) :
    (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure
        {τ | ∀ k ≤ n, derivCensus τ k = j k} =
      (if j 0 = Pi.single R 1 then 1 else 0) *
        ∏ k ∈ Finset.range n,
          stepProb (G.offspringSystem Q hQ.1).offspringMeasure (j k) (j (k + 1)) := by
  classical
  rw [toMeasure_derivPMFOfConsistent_apply, tsum_ite_forall_le_derivCensus_eq_prod hQ]
  simp [hcons]

/-- **The Markov property of the generations of a derivation**: at a proper law whose derivations
from every rule carry total mass one, given that a derivation from `R` has census `j k` at depth `k`
for every `k ≤ n` (an event of positive probability), its census at depth `n + 1` is `z` with
probability `p(j n, z)`, the one-step probability of the branching process of the law from `j n` to
`z`: it has the law of the children, counted by label, of independent productions, one per node at
depth `n`, each drawn from the row of its node's rule. -/
theorem cond_forall_le_derivCensus_eq (R : V) (n : ℕ) (j : ℕ → V → ℕ)
    (hj : (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure
      {τ | ∀ k ≤ n, derivCensus τ k = j k} ≠ 0) (z : V → ℕ) :
    ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | ∀ k ≤ n, derivCensus τ k = j k}]) {τ | derivCensus τ (n + 1) = z} =
      stepProb (G.offspringSystem Q hQ.1).offspringMeasure (j n) z := by
  set P := (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure
  set j' : ℕ → V → ℕ := fun k => if k ≤ n then j k else z
  have hj' : ∀ k ≤ n, j' k = j k := fun k hk => if_pos hk
  have hjs : j' (n + 1) = z := if_neg (Nat.not_succ_le_self n)
  have hset : {τ : G.Derivation R | ∀ k ≤ n, derivCensus τ k = j k} ∩
      {τ | derivCensus τ (n + 1) = z} = {τ | ∀ k ≤ n + 1, derivCensus τ k = j' k} := by
    ext τ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · rw [hj' k (Nat.lt_succ_iff.1 hk), h1 k (Nat.lt_succ_iff.1 hk)]
      · rw [hjs, h2]
    · intro h
      exact ⟨fun k hk => by rw [h k (hk.trans n.le_succ), hj' k hk], by
        rw [h (n + 1) le_rfl, hjs]⟩
  have hsame : {τ : G.Derivation R | ∀ k ≤ n, derivCensus τ k = j k} =
      {τ | ∀ k ≤ n, derivCensus τ k = j' k} := by
    ext τ
    exact forall₂_congr fun k hk => by rw [hj' k hk]
  have h1 := toMeasure_forall_le_derivCensus_eq_prod hQ hcons R (n + 1) j'
  rw [Finset.prod_range_succ, ← mul_assoc,
    ← toMeasure_forall_le_derivCensus_eq_prod hQ hcons R n j', ← hsame, hjs, hj' n le_rfl] at h1
  rw [cond_apply MeasurableSet.of_discrete, hset, h1, ← mul_assoc,
    ENNReal.inv_mul_cancel hj (measure_ne_top _ _), one_mul]

/-- **The derivation law is the branching process, all generations together**: on a skeleton, at a
proper law `Q` whose derivations from every rule carry total mass one, the sequence of the censuses
of a derivation drawn from `R` has the law of the sequence of the generations of the branching
process of `Q` started from one type-`R` individual, as laws on sequences of count vectors. -/
theorem map_derivCensus_path_derivPMFOfConsistent (R : V) :
    (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure.map
        (fun τ n => derivCensus τ n) =
      (offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure).map
        (fun ω n => generationVector (Pi.single R 1) n ω) := by
  classical
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _ (isProbabilistic_offspringSystem hQ)
  set P := (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure
  set W := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
  have ha : Measurable fun (τ : G.Derivation R) (n : ℕ) => derivCensus τ n :=
    Measurable.of_discrete
  have hb : Measurable fun (ω : ℕ → V × ℕ → V → ℕ) (n : ℕ) =>
      generationVector (Pi.single R 1) n ω :=
    measurable_pi_lambda _ fun n => measurable_generationVector _ n
  have hp1 : IsProbabilityMeasure (P.map fun τ n => derivCensus τ n) :=
    Measure.isProbabilityMeasure_map ha.aemeasurable
  have hp2 : IsProbabilityMeasure (W.map fun ω n => generationVector (Pi.single R 1) n ω) :=
    Measure.isProbabilityMeasure_map hb.aemeasurable
  refine measure_ext_of_forall_le _ _ fun n j => ?_
  have hm : MeasurableSet {x : ℕ → V → ℕ | ∀ k ≤ n, x k = j k} := by
    have : {x : ℕ → V → ℕ | ∀ k ≤ n, x k = j k} = ⋂ k ∈ Set.Iic n, {x | x k = j k} := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun k _ =>
      measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  rw [Measure.map_apply ha hm, Measure.map_apply hb hm]
  exact (toMeasure_forall_le_derivCensus_eq_prod hQ hcons R n j).trans
    (measure_forall_le_generationVector_eq _ _ n j).symm

end Path

end PricedGrammars.Skeleton

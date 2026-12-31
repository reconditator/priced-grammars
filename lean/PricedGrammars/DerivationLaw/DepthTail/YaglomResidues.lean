/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.GenFun -- shake: keep
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CyclicClassYaglom
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer

/-!
# Yaglom's theorem on a grammar with a periodic mean matrix

At a proper law with an irreducible critical mean matrix of period `h`, the generation vector at
depth `n` of a derivation from `R` lies on the cyclic class `c R + n` (for the process,
`MultitypeGaltonWatson.ae_generationVector_eq_zero_of_cyclicClass`). Given a node at depth `n`, this
module proves the exponential limit of the generation vector over `n` along each residue class, for
every weighting and in vector form.

## Main results

* `tendsto_cond_lt_height_derivCensus_residue` — the limit of `⟨Z_n, w⟩ / n` given a node at depth
  `n`, along the residue classes.
* `tendsto_cond_lt_height_derivCensus_residue_vector` — the limit law of the vector over `n`.

## Modeling decisions

* The laws are conditional laws of the derivation law from `R`, given `n < height`.
* `u`, `v` are positive fixed vectors of `M_Q` with `u ⬝ v = 1`, and `B` is written from the rows of
  `Q`.

## Scope

* Finite skeletons, proper laws with irreducible mean matrix of radius one and some production of
  positive probability with two references. No rate.

## Tags

Yaglom theorem, grammar, periodic, derivations
-/

@[expose] public section

open Filter MultitypeGaltonWatson ProbabilityTheory MeasureTheory
open scoped Matrix Topology

namespace PricedGrammars.Skeleton

section

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

open PricedGrammars PricedGrammars.Skeleton in
/-- **Yaglom's theorem along residue classes, on a grammar**: at a proper law with irreducible
critical `M_Q` of period `h` and a production of positive probability with two references, given a
node at depth `n`, along `c R + n = j`, `⟨Z_n, w⟩ / n` (`w ≥ 0`) converges to the exponential law of
mean `B_j = (h Σ_{c S = j} u_S w_S) B`: in Laplace transform, and, when `B_j > 0`, against every
bounded continuous function. Here `R` is the rule the derivation starts at, `c` is the cyclic class
map, `u, v > 0` are the left and right fixed vectors of `M_Q` with `u ⬝ v = 1`, and `B` is half the
second factorial moment of the productions read at `v` and averaged by `u`. -/
theorem tendsto_cond_lt_height_derivCensus_residue {G : Skeleton V} {Q : G.ProdFun}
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
    let Bj : ℝ := (h * ∑ S, if c S = j then u S * w S else 0) * B
    let P : ℕ → Measure (G.Derivation R) := fun n => ProbabilityTheory.cond
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ)
        (Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hcrit.le hnl) R).toMeasure
      {τ | n < DerivationLaw.height τ}
    let X : ℕ → G.Derivation R → ℝ := fun n τ =>
      (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ => ∫ τ, Real.exp (-t * X n τ) ∂P n)
      (atTop ⊓ 𝓟 {n : ℕ | c R + n = j}) (𝓝 (1 / (1 + t * Bj)))) ∧
    (0 < Bj → ∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n : ℕ => ∫ τ, f (X n τ) ∂P n)
      (atTop ⊓ 𝓟 {n : ℕ | c R + n = j})
      (𝓝 (∫ x, f x ∂(ProbabilityTheory.expMeasure Bj⁻¹)))) := by
  intro B Bj P X
  have hcons := Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hcrit.le hnl
  set F := G.offspringSystem Q hQ.1 with hFdef
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  set A := offspringArrayLaw F.offspringMeasure
  have hW : ∀ n, IsProbabilityMeasure (A[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]) :=
    fun n => isProbabilityMeasure_cond_generationVector_ne_zero_single _ R
      (iterate_genFun_offspringMeasure_zero_lt_one (F := F) hM hu hv hum hvm huv hnl R n)
  have hL : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
      ((fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
      ∂A[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}])
      (atTop ⊓ 𝓟 {n : ℕ | c R + n = j}) (𝓝 (1 / (1 + t * Bj))) := fun t ht => by
    have := tendsto_integral_cond_exp_cyclicClass (F := F) hM hper hc hu hv hum hvm huv hnl R hw j
      ht
    rw [mul_assoc] at this
    exact this
  refine ⟨fun t ht => (hL t ht).congr fun n => ?_, fun hB f => ?_⟩
  · exact (integral_cond_lt_height_comp_derivCensus hQ hcons R n
      fun j => Real.exp (-t * ((fun S => (j S : ℝ)) ⬝ᵥ w / n))).symm
  · have hm : ∀ n : ℕ, Measurable fun ω =>
        (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n := fun n =>
      (Measurable.of_discrete (f := fun j : V → ℕ => (fun S => (j S : ℝ)) ⬝ᵥ w / n)).comp
        (measurable_generationVector _ n)
    refine tendsto_of_seq_tendsto fun x hx => ?_
    let ν : ℕ → ProbabilityMeasure ℝ := fun k =>
      ⟨(A[|{ω | generationVector (Pi.single R 1) (x k) ω ≠ 0}]).map
        fun ω => (fun S => (generationVector (Pi.single R 1) (x k) ω S : ℝ)) ⬝ᵥ w / (x k : ℕ),
        Measure.isProbabilityMeasure_map (hm (x k)).aemeasurable⟩
    have hν : Tendsto ν atTop (𝓝 (⟨expMeasure Bj⁻¹,
        isProbabilityMeasure_expMeasure (inv_pos.2 hB)⟩ : ProbabilityMeasure ℝ)) := by
      refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg
        (fun k => ?_) (ae_nonneg_expMeasure _) fun t ht => ?_
      · change ∀ᵐ y ∂((A[|{ω | generationVector (Pi.single R 1) (x k) ω ≠ 0}]).map _), 0 ≤ y
        rw [ae_map_iff (hm (x k)).aemeasurable measurableSet_Ici]
        exact ae_of_all _ fun ω => div_nonneg
          (dotProduct_nonneg_of_nonneg (fun S => Nat.cast_nonneg _) hw) (Nat.cast_nonneg _)
      · have hl : ∫ y, Real.exp (-t * y) ∂(expMeasure Bj⁻¹) = 1 / (1 + t * Bj) := by
          rw [integral_exp_neg_mul_expMeasure (inv_pos.2 hB) ht.le]
          field_simp
        change Tendsto _ atTop (𝓝 (∫ y, Real.exp (-t * y) ∂(expMeasure Bj⁻¹)))
        rw [hl]
        refine ((hL t ht.le).comp hx).congr fun k => ?_
        change _ = ∫ y, _ ∂((A[|{ω | generationVector (Pi.single R 1) (x k) ω ≠ 0}]).map _)
        rw [integral_map (hm (x k)).aemeasurable (by fun_prop)]
        rfl
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν f).congr fun k => ?_
    change ∫ y, f y ∂((A[|{ω | generationVector (Pi.single R 1) (x k) ω ≠ 0}]).map _) = _
    rw [integral_map (hm (x k)).aemeasurable f.continuous.aestronglyMeasurable]
    exact (integral_cond_lt_height_comp_derivCensus hQ hcons R (x k)
      fun j => f ((fun S => (j S : ℝ)) ⬝ᵥ w / (x k : ℕ))).symm

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

open PricedGrammars PricedGrammars.Skeleton in
/-- **The vector law on the grammar, periodic critical case.** `Q` is a proper law whose mean matrix
is irreducible of radius one and period `h`, with cyclic classes `c`, and some production of
positive probability has two references. Given a node at depth `n`, along `c R + n = j`, the
generation vector at depth `n` divided by `n` converges in law to `W • u_j`: `u_j S = h * u S` on
the cyclic class `j`, zero off it, and `W` exponential of mean `B`. Here `R` is the rule the
derivation starts at, `u, v > 0` are the left and right fixed vectors of the mean matrix with
`u ⬝ v = 1`, and `B` is half the second factorial moment of the productions read at `v` and averaged
by `u`. -/
theorem tendsto_cond_lt_height_derivCensus_residue_vector {G : Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    {i₀ : V} {h : ℕ} (hper : (G.meanMatrix Q).IsPeriod i₀ h) {c : V → ZMod h}
    (hc : (G.meanMatrix Q).IsCyclicClassMap i₀ h c)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (R : V) (j : ZMod h) :
    let B : ℝ := (∑ T, u T * ∑ p : G.Production T, Q T p *
      ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2
    let uj : V → ℝ := fun S => if c S = j then (h : ℝ) * u S else 0
    let P : ℕ → Measure (G.Derivation R) := fun n => ProbabilityTheory.cond
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ)
        (Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hcrit.le hnl) R).toMeasure
      {τ | n < DerivationLaw.height τ}
    ∀ f : BoundedContinuousFunction (V → ℝ) ℝ, Tendsto (fun n : ℕ =>
        ∫ τ, f ((n : ℝ)⁻¹ • fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ∂P n)
      (atTop ⊓ 𝓟 {n : ℕ | c R + n = j})
      (𝓝 (∫ x, f (x • uj) ∂(ProbabilityTheory.expMeasure B⁻¹))) := by
  intro B uj P f
  have hcons := Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hcrit.le hnl
  set F := G.offspringSystem Q hQ.1 with hFdef
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  set A := offspringArrayLaw F.offspringMeasure
  have hW : ∀ n, IsProbabilityMeasure (A[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]) :=
    fun n => isProbabilityMeasure_cond_generationVector_ne_zero_single _ R
      (iterate_genFun_offspringMeasure_zero_lt_one (F := F) hM hu hv hum hvm huv hnl R n)
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦
      (n : ℝ)⁻¹ • fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ) := fun n ↦
    (Measurable.of_discrete (f := fun x : V → ℕ ↦ (n : ℝ)⁻¹ • fun S ↦ (x S : ℝ))).comp
      (measurable_generationVector _ n)
  let ν : ℕ → ProbabilityMeasure (V → ℝ) := fun n =>
    ⟨(A[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).map
      fun ω => (n : ℝ)⁻¹ • fun S => (generationVector (Pi.single R 1) n ω S : ℝ),
      Measure.isProbabilityMeasure_map (hmeas n).aemeasurable⟩
  have hν := tendsto_cond_inv_natCast_smul_generationVector_residue (F := F) hM hper hc hu hv
    hum hvm huv hnl R j ν (fun n => rfl)
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν f
  have hsm : Measurable fun x : ℝ ↦ x • uj := by fun_prop
  have hlim : ∫ x, f (x • uj) ∂(ProbabilityTheory.expMeasure B⁻¹) =
      ∫ y, f y ∂((expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹).map fun x : ℝ ↦ x • uj) := by
    rw [integral_map hsm.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  rw [hlim]
  refine h1.congr fun n => ?_
  change ∫ y, f y ∂((A[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).map _) = _
  rw [integral_map (hmeas n).aemeasurable f.continuous.aestronglyMeasurable]
  exact (integral_cond_lt_height_comp_derivCensus hQ hcons R n
    fun j => f ((n : ℝ)⁻¹ • fun S => (j S : ℝ))).symm

end

end PricedGrammars.Skeleton

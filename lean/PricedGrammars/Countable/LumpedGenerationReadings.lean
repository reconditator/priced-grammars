/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LumpableReadings
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.Classical.Probability.CondLintegral
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ClassCounts
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.YaglomLaw
import PricedGrammars.Countable.LumpedGenerations

/-!
# Lumpable laws: the quotient's limit theorems read on the derivation tree

For a proper law `Q` on a countable skeleton, lumpable over a partition `π` of the rules into
finitely many classes, the class-count vectors `Y_n` of the generations of the derivation from
`R`, finished or not, have the law of the generations of the quotient process
(`PricedGrammars.CountableSkeleton.IsLumpable.map_productionArrayLaw_classCount_generationVector`).
Every statement about the law of that sequence therefore reads on `Q`. This module reads two of
them: the `L²` martingale limit of the class counts above one, and the conditioned exponential
limit at criticality.

## Main results

* `PricedGrammars.CountableSkeleton.IsLumpable.tendsto_classCount_dotProduct_div` — at a positive
  eigenvector `M_𝔓 v = ρ v` with `ρ > 1` (finitely many productions at every rule, `M_𝔓` with finite
  entries): `W_n = ⟨Y_n, v⟩/ρ^n` has mean `v(π R)`, converges almost surely and in `L²` to `W ≥ 0`,
  `𝔼 W = v(π R)`, and the variance of `W` is the quotient's variance series.
* `PricedGrammars.CountableSkeleton.IsLumpable.tendsto_cond_classCount_dotProduct_div` — at
  criticality (finitely many productions at every rule, `M_𝔓` irreducible with positive Perron
  vectors at one, a production of positive probability with at least two references): given
  `Y_n ≠ 0`, `⟨Y_n, v⟩/n` has Laplace transform tending to `1/(1 + tB)` and tail tending to
  `e^{−x/B}`, where `B = u·𝔉″(𝟙)[v, v]/2` for the positive left and right Perron vectors `u`, `v`
  with `u·v = 1` and the offspring system `𝔉` of the quotient law.
* `CountableSkeleton.IsLumpable.map_productionArrayLaw_classCount_generationVector_apply`,
  `PricedGrammars.CountableSkeleton.IsLumpable.integral_cond_classCount_eq`,
  `PricedGrammars.CountableSkeleton.IsLumpable.measureReal_cond_classCount_eq` — the law of `Y_n`,
  and its conditioned expectations and probabilities, are the quotient's.
* `CountableSkeleton.ProperLaw.map_cond_generationVector`,
  `CountableSkeleton.ProperLaw.map_cond_dotProduct_div`,
  `CountableSkeleton.ProperLaw.integral_cond_generationVector` — on finitely many rules (the
  identity partition), given that generation `n` of the derivation from `R` is not empty, the
  generation `n`, the weighted count `⟨Z_n, w⟩ / n` and the conditioned expectation of any
  function of generation `n` are those of the finite-type process with the offspring laws
  `CountableSkeleton.ProperLaw.offspringMeasure`, given `Z_n ≠ 0`.

## Modeling decisions

* The limit `W` is `limUnder` of `W_n` at each derivation, a measurable function of the
  class-count sequence; on the quotient it agrees almost surely with the martingale limit
  process, which is how each statement transfers along the equality of the laws of the
  sequences. Laws are read, never formed.
* The hypotheses are those of the quotient theorems, together with lumpability (which the
  identification needs) and countably many rules.
* At the identity partition the conditioning events are written as each process writes them: an
  empty set of nodes at depth `n` on the production array, a zero generation on the offspring array;
  they correspond by `MarkedGaltonWatson.generationVector_eq_zero_iff`.

## Scope

* The martingale property of `W_n` is relative to a filtration and is not transferred: equality in
  law of the sequences carries every statement about their law, not one about a filtration of the
  production array.
* The other quotient readings (the depth tails, the size law) are not restated here.

## Tags

lumpable law, class counts, martingale limit, conditioned limit law, derivation tree
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V} {W : Type*} [Fintype W] [DecidableEq W]
  {Q : G.ProperLaw} {π : V → W}

/-- The law of the class-count vector of generation `n` of a lumpable law is the law of the
`n`-th generation of the quotient process. -/
theorem IsLumpable.map_productionArrayLaw_classCount_generationVector_apply [Countable V]
    (h : G.IsLumpable Q.rows π) (R : V) (n : ℕ) :
    Q.productionArrayLaw.map (fun ω => ⇑((generationVector G.mult n R ω).mapDomain π)) =
      (MultitypeGaltonWatson.offspringArrayLaw (Q.lumpedLaw π).offspringMeasure).map
        (MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) n) := by
  have hX : Measurable fun ω (k : ℕ) => ⇑((generationVector G.mult k R ω).mapDomain π) :=
    measurable_pi_lambda _ fun k => measurable_to_countable' fun b => filtration.le k _
      (measurableSet_comp_generation_eq measurableChildren_mult k R
        (fun t => ⇑((∑ u ∈ t, Finsupp.single (typeAt R u) 1).mapDomain π)) b)
  have hZ : Measurable fun ω (k : ℕ) =>
      MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) k ω :=
    measurable_pi_lambda _ fun k => MultitypeGaltonWatson.measurable_generationVector _ k
  have e := congrArg (fun m => m.map (fun x : ℕ → W → ℕ => x n))
    (h.map_productionArrayLaw_classCount_generationVector R)
  simp only [Measure.map_map (measurable_pi_apply n) hX,
    Measure.map_map (measurable_pi_apply n) hZ] at e
  exact e

/-- Conditioned expectations of the class-count vector of generation `n` of a lumpable law are
those of the `n`-th generation of the quotient process. -/
theorem IsLumpable.integral_cond_classCount_eq [Countable V] (h : G.IsLumpable Q.rows π)
    (R : V) (n : ℕ) (s : Set (W → ℕ)) (g : (W → ℕ) → ℝ) :
    ∫ ω, g ⇑((generationVector G.mult n R ω).mapDomain π)
        ∂Q.productionArrayLaw[|(fun ω => ⇑((generationVector G.mult n R ω).mapDomain π)) ⁻¹' s] =
      ∫ ω, g (MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) n ω)
        ∂(MultitypeGaltonWatson.offspringArrayLaw (Q.lumpedLaw π).offspringMeasure)[|
          MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) n ⁻¹' s] := by
  have hY : Measurable fun ω => ⇑((generationVector G.mult n R ω).mapDomain π) :=
    measurable_to_countable' fun b => filtration.le n _
      (measurableSet_comp_generation_eq measurableChildren_mult n R
        (fun t => ⇑((∑ u ∈ t, Finsupp.single (typeAt R u) 1).mapDomain π)) b)
  have hZ := MultitypeGaltonWatson.measurable_generationVector (V := W) (Pi.single (π R) 1) n
  have hs : MeasurableSet s := s.to_countable.measurableSet
  have hg : Measurable g := measurable_of_countable g
  rw [← integral_map hY.aemeasurable hg.aestronglyMeasurable,
    ← integral_map hZ.aemeasurable hg.aestronglyMeasurable, map_cond_preimage _ hY hs,
    map_cond_preimage _ hZ hs, h.map_productionArrayLaw_classCount_generationVector_apply R n]

/-- Conditioned probabilities of the class-count vector of generation `n` of a lumpable law are
those of the `n`-th generation of the quotient process. -/
theorem IsLumpable.measureReal_cond_classCount_eq [Countable V] (h : G.IsLumpable Q.rows π)
    (R : V) (n : ℕ) (s t : Set (W → ℕ)) :
    Q.productionArrayLaw[|(fun ω => ⇑((generationVector G.mult n R ω).mapDomain π)) ⁻¹' s].real
        ((fun ω => ⇑((generationVector G.mult n R ω).mapDomain π)) ⁻¹' t) =
      (MultitypeGaltonWatson.offspringArrayLaw (Q.lumpedLaw π).offspringMeasure)[|
          MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) n ⁻¹' s].real
        (MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) n ⁻¹' t) := by
  have hY : Measurable fun ω => ⇑((generationVector G.mult n R ω).mapDomain π) :=
    measurable_to_countable' fun b => filtration.le n _
      (measurableSet_comp_generation_eq measurableChildren_mult n R
        (fun t => ⇑((∑ u ∈ t, Finsupp.single (typeAt R u) 1).mapDomain π)) b)
  have hZ := MultitypeGaltonWatson.measurable_generationVector (V := W) (Pi.single (π R) 1) n
  have hs : MeasurableSet s := s.to_countable.measurableSet
  have ht : MeasurableSet t := t.to_countable.measurableSet
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hY ht, ← Measure.map_apply hZ ht,
    map_cond_preimage _ hY hs, map_cond_preimage _ hZ hs,
    h.map_productionArrayLaw_classCount_generationVector_apply R n]

omit [DecidableEq W] in
/-- **The conditioned limit law of the class counts at criticality, on the countable law** (the
quotient's conditioned exponential limit read on `Q`): on a skeleton with finitely many productions
at every rule, for a lumpable law whose `M_𝔓` is irreducible with positive left and right
eigenvectors `u`, `v` at eigenvalue one, `u·v = 1`, and some production of positive probability with
at least two references, given that generation `n` of the derivation from `R` is not empty of
classes, `⟨Y_n, v⟩/n` of the class-count vectors `Y_n` has Laplace transform tending to `1/(1 + tB)`
and tail tending to `e^{−x/B}`, where `B = u·𝔉″(𝟙)[v, v]/2` for the offspring system `𝔉` of the
quotient law. -/
theorem IsLumpable.tendsto_cond_classCount_dotProduct_div [Countable V] (hG :
    G.HasFiniteProductions)
    (h : G.IsLumpable Q.rows π) (hirr : (G.lumpedMeanMatrix Q.rows π).toMatrix.IsIrreducible)
    {u v : W → ℝ} (hu : ∀ a, 0 < u a) (hv : ∀ a, 0 < v a)
    (hum : Matrix.vecMul u (G.lumpedMeanMatrix Q.rows π).toMatrix = u)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q.rows R p ∧ 2 ≤ G.refCount p) (R : V) :
    let B := u ⬝ᵥ ((Q.lumpedLaw π).offspringSystem
      (ProperLaw.hasFiniteProductions_lumpedSkeleton hG Q π)).hessianOne v / 2
    let Y : ℕ → Sample G.Production → W → ℕ := fun n ω =>
      ⇑((generationVector G.mult n R ω).mapDomain π)
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S => (Y n ω S : ℝ)) ⬝ᵥ v / n)) ∂Q.productionArrayLaw[|{ω | Y n ω ≠ 0}]) atTop
        (𝓝 (1 / (1 + t * B)))) ∧
      ∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ => Q.productionArrayLaw[|{ω | Y n ω ≠ 0}].real
        {ω | x < (fun S => (Y n ω S : ℝ)) ⬝ᵥ v / n}) atTop (𝓝 (Real.exp (-x / B))) := by
  intro B Y
  classical
  obtain ⟨h1, h2⟩ := IsLumpable.tendsto_cond_dotProduct_div_lumpedLaw hG h hirr hu hv hum hvm
    huv hnl (π R)
  refine ⟨fun t ht => (h1 t ht).congr fun n => ?_, fun x hx => (h2 x hx).congr fun n => ?_⟩
  · exact (h.integral_cond_classCount_eq R n {0}ᶜ
      (fun z => Real.exp (-t * ((fun S => (z S : ℝ)) ⬝ᵥ v / n)))).symm
  · exact (h.measureReal_cond_classCount_eq R n {0}ᶜ
      {z | x < (fun S => (z S : ℝ)) ⬝ᵥ v / n}).symm

/-- **The martingale limit of the class counts above one, on the countable law** (the quotient's
`L²` martingale theorem read on `Q`): on a skeleton with finitely many productions at every rule,
for a lumpable law with `M_𝔓` of finite entries and `v > 0` with `M_𝔓 v = ρ v`, `ρ > 1`, the
normalised class counts `W_n = ⟨Y_n, v⟩/ρ^n` of the generations of the derivation from `R` have mean
`v(π R)`, converge almost surely to their limit `W`, which is nonnegative, converge to it in `L²`,
and `W` has mean `v(π R)` and the quotient's variance series. -/
theorem IsLumpable.tendsto_classCount_dotProduct_div [Countable V] (hG : G.HasFiniteProductions)
    (h : G.IsLumpable Q.rows π) (hfin : ∀ a b, G.lumpedMeanMatrix Q.rows π a b ≠ ⊤)
    {v : W → ℝ} {ρ : ℝ} (hv : ∀ a, 0 < v a)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = ρ • v) (hρ : 1 < ρ) (R : V) :
    let Wn : ℕ → Sample G.Production → ℝ := fun n ω =>
      (fun b => (((generationVector G.mult n R ω).mapDomain π) b : ℝ)) ⬝ᵥ v / ρ ^ n
    let Wlim : Sample G.Production → ℝ := fun ω => limUnder atTop fun n => Wn n ω
    (∀ n, ∫ ω, Wn n ω ∂Q.productionArrayLaw = v (π R)) ∧
      (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => Wn n ω) atTop (𝓝 (Wlim ω))) ∧
      (∀ᵐ ω ∂Q.productionArrayLaw, 0 ≤ Wlim ω) ∧
      Tendsto (fun n => eLpNorm (fun ω => Wn n ω - Wlim ω) 2 Q.productionArrayLaw) atTop (𝓝 0) ∧
      ∫ ω, Wlim ω ∂Q.productionArrayLaw = v (π R) ∧
      HasSum (fun n : ℕ => (Matrix.vecMul (fun b => ((Pi.single (π R) 1 : W → ℕ) b : ℝ))
          ((G.lumpedMeanMatrix Q.rows π).toMatrix ^ n) ⬝ᵥ fun b =>
            variance (fun x => (fun S => (x S : ℝ)) ⬝ᵥ v)
              ((Q.lumpedLaw π).offspringMeasure b)) / ρ ^ (2 * (n + 1)))
        (variance Wlim Q.productionArrayLaw) := by
  intro Wn Wlim
  obtain ⟨-, hmean, hae, hnn, hL2, hint, hvar⟩ :=
    ProperLaw.limitProcess_dotProduct_div_lumpedLaw hG Q π hfin hv hvm hρ (π R)
  set P' := MultitypeGaltonWatson.offspringArrayLaw (Q.lumpedLaw π).offspringMeasure with hP'
  set X : Sample G.Production → ℕ → W → ℕ := fun ω k =>
    ⇑((generationVector G.mult k R ω).mapDomain π) with hXdef
  set Zs : (ℕ → W × ℕ → W → ℕ) → ℕ → W → ℕ := fun ω k =>
    MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) k ω with hZsdef
  have hX : Measurable X :=
    measurable_pi_lambda _ fun k => measurable_to_countable' fun b => filtration.le k _
      (measurableSet_comp_generation_eq measurableChildren_mult k R
        (fun t => ⇑((∑ u ∈ t, Finsupp.single (typeAt R u) 1).mapDomain π)) b)
  have hZ : Measurable Zs :=
    measurable_pi_lambda _ fun k => MultitypeGaltonWatson.measurable_generationVector _ k
  have hlaw : Q.productionArrayLaw.map X = P'.map Zs :=
    h.map_productionArrayLaw_classCount_generationVector R
  set f : ℕ → (ℕ → W → ℕ) → ℝ := fun n x => (fun b => (x n b : ℝ)) ⬝ᵥ v / ρ ^ n with hfdef
  have hf : ∀ n, Measurable (f n) := fun n =>
    (measurable_of_countable (fun z : W → ℕ => (fun b => (z b : ℝ)) ⬝ᵥ v / ρ ^ n)).comp
      (measurable_pi_apply n)
  set L : (ℕ → W → ℕ) → ℝ := fun x => limUnder atTop fun n => f n x with hLdef
  have hL : Measurable L :=
    (StronglyMeasurable.limUnder fun n => (hf n).stronglyMeasurable).measurable
  have hWq : (MultitypeGaltonWatson.filtration (V := W)).limitProcess
      (fun n ω => (fun b => (MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) n ω b :
        ℝ)) ⬝ᵥ v / ρ ^ n) P' =ᵐ[P'] fun ω => L (Zs ω) := by
    filter_upwards [hae] with ω hω
    exact hω.limUnder_eq.symm
  have hint' : ∀ g : (ℕ → W → ℕ) → ℝ, Measurable g →
      ∫ ω, g (X ω) ∂Q.productionArrayLaw = ∫ ω, g (Zs ω) ∂P' := fun g hg => by
    rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, hlaw,
      integral_map hZ.aemeasurable hg.aestronglyMeasurable]
  have hae' : ∀ A : Set (ℕ → W → ℕ), MeasurableSet A → (∀ᵐ ω ∂P', Zs ω ∈ A) →
      ∀ᵐ ω ∂Q.productionArrayLaw, X ω ∈ A := fun A hA hA' => by
    have h' := (ae_map_iff hZ.aemeasurable hA).2 hA'
    rw [← hlaw] at h'
    exact (ae_map_iff hX.aemeasurable hA).1 h'
  have hC : MeasurableSet {x : ℕ → W → ℕ | ∃ c, Tendsto (fun n => f n x) atTop (𝓝 c)} :=
    StronglyMeasurable.measurableSet_exists_tendsto fun n => (hf n).stronglyMeasurable
  refine ⟨fun n => (hint' (f n) (hf n)).trans (hmean n), ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hae' _ hC (by filter_upwards [hae] with ω hω; exact ⟨_, hω⟩)] with ω hω
    exact tendsto_nhds_limUnder hω
  · refine hae' {x | 0 ≤ L x} (measurableSet_le measurable_const hL) ?_
    filter_upwards [hnn, hWq] with ω h1 h2
    exact h2 ▸ h1
  · refine hL2.congr fun n => ?_
    have hg : Measurable fun x => f n x - L x := (hf n).sub hL
    rw [eLpNorm_congr_ae (hWq.mono fun ω hω => by
        simp only at hω ⊢
        rw [hω])]
    change eLpNorm ((fun x => f n x - L x) ∘ Zs) 2 P' =
      eLpNorm ((fun x => f n x - L x) ∘ X) 2 Q.productionArrayLaw
    rw [← eLpNorm_map_measure hg.aestronglyMeasurable hZ.aemeasurable, ← hlaw,
      eLpNorm_map_measure hg.aestronglyMeasurable hX.aemeasurable]
  · rw [hint' L hL, ← hint]
    exact integral_congr_ae hWq.symm
  · convert hvar using 1
    rw [variance_congr hWq]
    change Var[L ∘ X; Q.productionArrayLaw] = Var[L ∘ Zs; P']
    rw [← variance_map hL.aemeasurable hX.aemeasurable, hlaw,
      variance_map hL.aemeasurable hZ.aemeasurable]

end CountableSkeleton

namespace CountableSkeleton

open scoped ProductionSpace
open MarkedGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : CountableSkeleton V}

/-- **The conditioned generation on two spaces**: for a law on a countable skeleton with
finitely many rules, given that generation `n` of the derivation from `R` is not empty, its
generation `n` has the law of generation `n` of the finite-type Galton–Watson process with the
offspring laws `ProperLaw.offspringMeasure`, started from one `R`, given that it is not zero. -/
theorem ProperLaw.map_cond_generationVector (Q : G.ProperLaw) (R : V) (n : ℕ) :
    (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).map
        (fun ω => ⇑(generationVector G.mult n R ω)) =
      ((MultitypeGaltonWatson.offspringArrayLaw Q.offspringMeasure)[|{ω |
          MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω ≠ 0}]).map
        (MultitypeGaltonWatson.generationVector (Pi.single R 1) n) := by
  have hν : ∀ T, (Q.productionMeasure T).map (fun x => ⇑((G.mult T x).mapDomain id)) =
      Q.offspringMeasure T := fun T => by
    simp only [Finsupp.mapDomain_id]
    rw [ProperLaw.productionMeasure, PMF.toMeasure_map _ _ Measurable.of_discrete]
    rfl
  have hX : Measurable fun ω (k : ℕ) => ⇑(generationVector G.mult k R ω) :=
    measurable_pi_lambda _ fun k => measurable_comp_generationVector measurableChildren_mult k R _
  have hZs : Measurable fun ω (k : ℕ) =>
      MultitypeGaltonWatson.generationVector (Pi.single R 1) k ω :=
    measurable_pi_lambda _ fun k => MultitypeGaltonWatson.measurable_generationVector _ k
  have e := congrArg (fun m => m.map (fun x : ℕ → V → ℕ => x n))
    (map_classCount_generationVector_eq Q.productionMeasure id measurableChildren_mult
      (fun T => Measurable.of_discrete) hν R)
  simp only [Finsupp.mapDomain_id, id] at e
  rw [Measure.map_map (measurable_pi_apply n) hX,
    Measure.map_map (measurable_pi_apply n) hZs] at e
  have hY : Measurable fun ω => ⇑(generationVector G.mult n R ω) :=
    (measurable_pi_apply n).comp hX
  have hZ := MultitypeGaltonWatson.measurable_generationVector (V := V) (Pi.single R 1) n
  have hs : MeasurableSet {z : V → ℕ | z ≠ 0} := Set.to_countable _ |>.measurableSet
  have hpre : {ω | generation G.mult n R ω ≠ ∅} =
      (fun ω => ⇑(generationVector G.mult n R ω)) ⁻¹' {z | z ≠ 0} := by
    ext ω
    simp [← generationVector_eq_zero_iff]
  rw [hpre, map_cond_preimage _ hY hs]
  exact (congrArg (fun m => m[|{z : V → ℕ | z ≠ 0}]) e).trans
    (map_cond_preimage _ hZ hs).symm

/-- **The conditioned weighted count on two spaces**: for a law on a countable skeleton with
finitely many rules and any weights `w`, the law of `⟨Z_n, w⟩ / n`, `Z_n` the count vector of
generation `n`, given that generation `n` of the derivation from `R` is not empty is that of the
finite-type process with the offspring laws `ProperLaw.offspringMeasure` given `Z_n ≠ 0`. -/
theorem ProperLaw.map_cond_dotProduct_div (Q : G.ProperLaw) (R : V) (n : ℕ) (w : V → ℝ) :
    (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).map (fun ω =>
        ((generationVector G.mult n R ω).sum fun S k => (k : ℝ) * w S) / n) =
      ((MultitypeGaltonWatson.offspringArrayLaw Q.offspringMeasure)[|{ω |
          MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω ≠ 0}]).map (fun ω =>
        (fun S => (MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w /
          n) := by
  set g : (V → ℕ) → ℝ := fun z => (fun S => (z S : ℝ)) ⬝ᵥ w / n with hgdef
  have hg : Measurable g := measurable_of_countable g
  have hY : Measurable fun ω => ⇑(generationVector G.mult n R ω) :=
    measurable_comp_generationVector measurableChildren_mult n R _
  have hZ := MultitypeGaltonWatson.measurable_generationVector (V := V) (Pi.single R 1) n
  have h1 : (fun ω => ((generationVector G.mult n R ω).sum fun S k => (k : ℝ) * w S) / n) =
      g ∘ fun ω => ⇑(generationVector G.mult n R ω) := by
    funext ω
    simp only [hgdef, Function.comp_apply, dotProduct]
    rw [Finsupp.sum_fintype _ _ (fun S => by simp)]
  rw [h1, ← Measure.map_map hg hY, Q.map_cond_generationVector, Measure.map_map hg hZ]
  rfl

/-- **Conditioned expectations on two spaces**: for a law on a countable skeleton with finitely many
rules, the expectation of any function of the `n`-th generation of the derivation from `R`, given
that generation `n` is not empty, is that of the finite-type process with the offspring laws
`ProperLaw.offspringMeasure`, given that its count vector `Z_n` of generation `n` is not zero. -/
theorem ProperLaw.integral_cond_generationVector (Q : G.ProperLaw) (R : V) (n : ℕ)
    (g : (V → ℕ) → ℝ) :
    ∫ ω, g ⇑(generationVector G.mult n R ω)
        ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}] =
      ∫ ω, g (MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω)
        ∂(MultitypeGaltonWatson.offspringArrayLaw Q.offspringMeasure)[|{ω |
          MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω ≠ 0}] := by
  have hg : Measurable g := measurable_of_countable g
  rw [← integral_map (measurable_comp_generationVector measurableChildren_mult n R _).aemeasurable
    hg.aestronglyMeasurable, ← integral_map
    (MultitypeGaltonWatson.measurable_generationVector _ n).aemeasurable hg.aestronglyMeasurable,
    Q.map_cond_generationVector]

end CountableSkeleton

end PricedGrammars

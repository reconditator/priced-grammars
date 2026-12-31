/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenGenerations
import PricedGrammars.Countable.ChargeTiltReading
import PricedGrammars.Countable.Finishing

/-!
# Generation readings of a proper law on a countable skeleton

The identities of a proper law's generations that hold with no finiteness of rows: read on the law
of the derivation tree (`CountableSkeleton.ProperLaw.productionArrayLaw`), with `Q_R(E)` the mass of
the finished derivations from `R` with a property `E` read as `P(E ∩ finished)` (the finished
derivations carry their derivation masses, `CountableSkeleton.lintegral_finishedDerivation`). The
generating function of a generation on the finished derivations is `T_Q^n(s ⊙ q)`; the branching
identity at a fixed depth; the Perron weights of an eigenvector at eigenvalue one are a law where
every rule finishes with probability one; the additive martingale at every finite eigenvector with a
positive finite eigenvalue; and the exact-size conditionals of every law are those of the
unit-charge tilt and of the conditioned law.

## Main results

Throughout: countably many rules (`[Countable V]`, for the tree law) and `Q` a proper law; no
productivity, no finiteness of the productions at a rule, no irreducibility.

* `CountableSkeleton.generationReadings` — the five statements below, whole, for a proper law.
* `CountableSkeleton.generatingFunction_generation_finished` — `𝔼[Π_{gen n} s; finished] =
  T_Q^n(s ⊙ q)(R)` for every `s ∈ [0, ∞]^V`; `T_Q^n(s)(R)` where `q ≡ 1`; generation `n` empty with
  probability `T_Q^n(0)(R)` (`CountableSkeleton.setLIntegral_extinct_prod_generation` is the first).
* `CountableSkeleton.branching_identity_generationVector` — the branching identity at depth `k`
  with the factor `Π_S q_S^{j_S}`, and its `q ≡ 1` form for "a node at depth `n`"
  (`CountableSkeleton.setLIntegral_generationVector_eq_inter_extinct_prod_generation` is the core).
* `CountableSkeleton.tsum_sum_mul_measure_generationVector_eq` — `q ≡ 1`, `M_Q v = v`,
  `v ∈ [0, ∞]^V`: `Σ_j ⟨j, v⟩ Q_R(gen_k = j) = v(R)`.
* `CountableSkeleton.martingale_and_ae_tendsto_sum_generation_div_mult` — finite `v` with
  `M_Q v = λ v`, `0 < λ < ∞`: `⟨Z_n, v⟩/λ^n` is a martingale converging almost surely.
* `CountableSkeleton.sizeConditional_chargeTiltRows_unitCharge_and_extinctionDualRows` — the
  conditional of `Q` given the size `n` is that of the unit-charge tilt at every `x ∈ (0, ∞)` with
  `L_x` positive and finite at every rule, and that of `Q_fin`;
  `CountableSkeleton.derivMass_extinctionDualRows_eq_div` — `Q_fin(τ) = Q(τ)/q(R)` for every proper
  law, with no positivity hypothesis.

## Modeling decisions

* **Masses of finished derivations as events.** `Q_R(E)` is `P(E ∩ Extinct)` on the production
  array; the generation counts are `MarkedGaltonWatson.generationVector`, a count vector `j` a
  finitely supported `V →₀ ℕ`, and `Π_S x_S^{j_S}` is `j.prod fun S i => x S ^ i`.
* **Values in `[0, ∞]`.** Generating functions, eigenvectors and masses are in `[0, ∞]`; the
  martingale is the real one of `MarkedGaltonWatson.martingale_sum_generation_div`, read at a finite
  eigenvector.
* **The exact-size conditional** of a row function `f` given size `n` at `τ` is
  `f(τ) / Σ_{|σ| = n} f(σ)`, the size of a derivation its node count; the safe law `ℙ^Q_x` is the
  unit-charge tilt `chargeTiltRows unitCharge`, a law where `L_x` is positive and finite at every
  rule; `Q_fin` is `extinctionDualRows`.

## Scope

* The statements on generations are about the counts per rule, not about the shape of the trees.
* The finite-skeleton forms (sums over derivations with the census of a generation) are not
  derived from these here.
* The exact-size conditional of the unit-charge tilt is stated where `L_x` is positive and finite
  at every rule; where it is not, no tilted law exists in the library.

## Tags

countable skeleton, generation, branching identity, generating function, martingale, exact size
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The generating function of a generation on the finished derivations -/

/-- **The generating function of generation `n` on the finished derivations**: the expectation, on
the event that the derivation from `R` finishes, of the product of `s` over the rules of generation
`n` is `T_Q^n(s ⊙ q)(R)`, for a proper law `Q`. -/
theorem setLIntegral_extinct_prod_generation [Countable V] (Q : G.ProperLaw) (s : V → ℝ≥0∞)
    (n : ℕ) (R : V) :
    ∫⁻ ω in Extinct G.mult R, ∏ u ∈ generation G.mult n R ω, s (typeAt R u)
        ∂Q.productionArrayLaw =
      (G.generatingMap Q.rows)^[n] (s * G.extinctionVector Q.rows) R := by
  classical
  have hE := measurableSet_extinct (P := G.Production) measurableChildren_mult
  rw [← lintegral_indicator (hE R)]
  have e : ∀ ω, (Extinct G.mult R).indicator
      (fun ω => ∏ u ∈ generation G.mult n R ω, s (typeAt R u)) ω =
      1 * ∏ u ∈ generation G.mult n R ω,
        (fun (u : Address V) ω' => s (typeAt R u) *
          (Extinct G.mult (typeAt R u)).indicator 1 ω') u (shift u ω) := by
    intro ω
    rw [one_mul]
    by_cases hω : ω ∈ Extinct G.mult R
    · rw [Set.indicator_of_mem hω]
      refine Finset.prod_congr rfl fun u hu => ?_
      beta_reduce
      rw [Set.indicator_of_mem ((mem_extinct_iff_shift n).1 hω u hu), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hω]
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ generation G.mult n R ω,
          shift u ω ∉ Extinct G.mult (typeAt R u) := by
        by_contra h
        push Not at h
        exact hω ((mem_extinct_iff_shift n).2 h)
      exact (Finset.prod_eq_zero hu
        (by beta_reduce; rw [Set.indicator_of_notMem hu', mul_zero])).symm
  simp_rw [e]
  rw [lintegral_mul_prod_generation_shift Q.productionMeasure measurableChildren_mult n R
    measurable_const
    (f := fun (u : Address V) ω' => s (typeAt R u) *
      (Extinct G.mult (typeAt R u)).indicator 1 ω')
    fun u => measurable_const.mul (measurable_one.indicator (hE _))]
  have h2 := lintegral_prod_weight_mul_prod_generation Q.productionMeasure measurableChildren_mult
    (w := 1) (fun _ => measurable_const) (s * G.extinctionVector Q.rows) n R
  simp only [Pi.one_apply, Finset.prod_const_one, one_mul, weightedGenFun_mult_one] at h2
  rw [← h2]
  refine lintegral_congr fun ω => ?_
  rw [one_mul]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hE _)), lintegral_indicator_one (hE _),
    productionArrayLaw_extinct]
  rfl

/-- A product over generation `n` of a function of the nodes' rules is the product over the rules
of its powers at the `n`-th generation. -/
theorem prod_generation_eq_prod_generationVector {M : Type*} [CommMonoid M] (h : V → M) (n : ℕ)
    (R : V) (ω : Sample G.Production) :
    ∏ u ∈ generation G.mult n R ω, h (typeAt R u) =
      (generationVector G.mult n R ω).prod fun S i => h S ^ i :=
  prod_generation_typeAt_eq_prod_generationVector h n R ω

/-- **The branching identity at generation `k` on the finished derivations**: the expectation, on
the event that generation `k` of the derivation from `R` has the count vector `j` and the derivation
finishes, of the product of `s` over generation `k + m` is
`P(gen_k = j) · Π_S (T_Q^m(s ⊙ q)(S))^{j_S}`, for a proper law `Q`. -/
theorem setLIntegral_generationVector_eq_inter_extinct_prod_generation [Countable V]
    (Q : G.ProperLaw) (s : V → ℝ≥0∞) (k m : ℕ) (R : V) (j : V →₀ ℕ) :
    ∫⁻ ω in {ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R,
        ∏ u ∈ generation G.mult (k + m) R ω, s (typeAt R u) ∂Q.productionArrayLaw =
      Q.productionArrayLaw {ω | generationVector G.mult k R ω = j} *
        j.prod fun S i => ((G.generatingMap Q.rows)^[m] (s * G.extinctionVector Q.rows) S) ^ i := by
  classical
  have hE := measurableSet_extinct (P := G.Production) measurableChildren_mult
  have hA := measurableSet_generationVector_eq (P := G.Production) measurableChildren_mult k R j
  set A := {ω : Sample G.Production | generationVector G.mult k R ω = j}
  set f : Address V → Sample G.Production → ℝ≥0∞ := fun u ω' =>
    (Extinct G.mult (typeAt R u)).indicator 1 ω' *
      ∏ v ∈ generation G.mult m (typeAt R u) ω', s (typeAt (typeAt R u) v) with hf
  have hfm : ∀ u, Measurable (f u) := fun u =>
    (measurable_one.indicator (hE _)).mul
      (measurable_prod_generation measurableChildren_mult m _ fun _ => measurable_const)
  have hfi : ∀ u, ∫⁻ ω', f u ω' ∂Q.productionArrayLaw =
      (G.generatingMap Q.rows)^[m] (s * G.extinctionVector Q.rows) (typeAt R u) := by
    intro u
    rw [← setLIntegral_extinct_prod_generation Q s m (typeAt R u), ← lintegral_indicator (hE _)]
    refine lintegral_congr fun ω' => ?_
    by_cases h : ω' ∈ Extinct G.mult (typeAt R u)
    · simp [hf, Set.indicator_of_mem h]
    · simp [hf, Set.indicator_of_notMem h]
  rw [← lintegral_indicator ((filtration.le k _ hA).inter (hE R))]
  have e : ∀ ω, (A ∩ Extinct G.mult R).indicator
      (fun ω => ∏ u ∈ generation G.mult (k + m) R ω, s (typeAt R u)) ω =
      A.indicator 1 ω * ∏ u ∈ generation G.mult k R ω, f u (shift u ω) := by
    intro ω
    have hsplit : ∏ u ∈ generation G.mult (k + m) R ω, s (typeAt R u) =
        ∏ u ∈ generation G.mult k R ω,
          ∏ v ∈ generation G.mult m (typeAt R u) (shift u ω), s (typeAt (typeAt R u) v) := by
      rw [prod_generation_add]
      simp only [typeAt_append]
    by_cases hω : ω ∈ Extinct G.mult R
    · have hall := (mem_extinct_iff_shift k).1 hω
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem (show ω ∈ A ∩ Extinct G.mult R from ⟨hωA, hω⟩),
          Set.indicator_of_mem hωA, Pi.one_apply, one_mul,
          hsplit]
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [hf]
        beta_reduce
        rw [Set.indicator_of_mem (hall u hu), Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem (fun h => hωA h.1), Set.indicator_of_notMem hωA, zero_mul]
    · rw [Set.indicator_of_notMem (fun h => hω h.2)]
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ generation G.mult k R ω,
          shift u ω ∉ Extinct G.mult (typeAt R u) := by
        by_contra h
        push Not at h
        exact hω ((mem_extinct_iff_shift k).2 h)
      rw [Finset.prod_eq_zero hu (by rw [hf]; beta_reduce; rw [Set.indicator_of_notMem hu',
        zero_mul]), mul_zero]
  simp_rw [e]
  rw [lintegral_mul_prod_generation_shift Q.productionMeasure measurableChildren_mult k R
    (g := A.indicator 1) (measurable_const.indicator hA) hfm]
  simp_rw [hfi]
  rw [← lintegral_indicator_one (filtration.le k _ hA), ← lintegral_mul_const _
    (measurable_one.indicator (filtration.le k _ hA))]
  refine lintegral_congr fun ω => ?_
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA, prod_generation_eq_prod_generationVector, hωA]
  · rw [Set.indicator_of_notMem hωA, zero_mul, zero_mul]

/-- **The branching identity at a fixed depth, on the finished derivations**: for a proper law `Q`,
with `Q_R(E) := P(E ∩ finished)` the mass of the finished derivations from `R` with the property
`E`, `Π_S q_S^{j_S} · 𝔼[Π_{gen k+m} s; gen_k = j, finished]` equals
`Q_R(gen_k = j) · Π_S (T_Q^m(s ⊙ q))_S^{j_S}`; and, with `q ≡ 1` and `k ≤ n`,
`Q_R(a node at depth n ∧ gen_k = j) = Q_R(gen_k = j)·(1 − Π_S (T_Q^{n−k}(0))_S^{j_S})`. -/
theorem branching_identity_generationVector [Countable V] (Q : G.ProperLaw) :
    (∀ (s : V → ℝ≥0∞) (k m : ℕ) (R : V) (j : V →₀ ℕ),
      (j.prod fun S i => G.extinctionVector Q.rows S ^ i) *
          ∫⁻ ω in {ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R,
            ∏ u ∈ generation G.mult (k + m) R ω, s (typeAt R u) ∂Q.productionArrayLaw =
        Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) *
          j.prod fun S i =>
            ((G.generatingMap Q.rows)^[m] (s * G.extinctionVector Q.rows) S) ^ i) ∧
    (G.extinctionVector Q.rows = 1 → ∀ (k n : ℕ), k ≤ n → ∀ (R : V) (j : V →₀ ℕ),
      Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩
          {ω | generation G.mult n R ω ≠ ∅} ∩ Extinct G.mult R) =
        Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) *
          (1 - j.prod fun S i => ((G.generatingMap Q.rows)^[n - k] 0 S) ^ i)) := by
  classical
  have hE := measurableSet_extinct (P := G.Production) measurableChildren_mult
  -- the mass of `gen_k = j` on the finished derivations
  have hmass : ∀ k R (j : V →₀ ℕ),
      Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) =
        Q.productionArrayLaw {ω | generationVector G.mult k R ω = j} *
          j.prod fun S i => G.extinctionVector Q.rows S ^ i := by
    intro k R j
    have h := setLIntegral_generationVector_eq_inter_extinct_prod_generation Q 1 k 0 R j
    simp only [Pi.one_apply, Finset.prod_const_one, lintegral_const, Measure.restrict_apply,
      MeasurableSet.univ, Set.univ_inter, one_mul, Function.iterate_zero, id_eq] at h
    rw [← h]
  refine ⟨fun s k m R j => ?_, fun hq k n hkn R j => ?_⟩
  · rw [setLIntegral_generationVector_eq_inter_extinct_prod_generation, hmass]
    ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hA := measurableSet_generationVector_eq (P := G.Production) measurableChildren_mult k R j
    have hAE : MeasurableSet ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) :=
      (filtration.le k _ hA).inter (hE R)
    have hZ : MeasurableSet {ω : Sample G.Production | generation G.mult (k + m) R ω = ∅} :=
      filtration.le _ _ (measurableSet_generation_eq measurableChildren_mult (k + m) R ∅)
    have h0 := setLIntegral_generationVector_eq_inter_extinct_prod_generation Q 0 k m R j
    have hz : ∀ ω, ∏ u ∈ generation G.mult (k + m) R ω, (0 : V → ℝ≥0∞) (typeAt R u) =
        {ω : Sample G.Production | generation G.mult (k + m) R ω = ∅}.indicator 1 ω := by
      intro ω
      by_cases h : generation G.mult (k + m) R ω = ∅
      · rw [h, Finset.prod_empty, Set.indicator_of_mem (show ω ∈ {ω : Sample G.Production |
          generation G.mult (k + m) R ω = ∅} from h)]
        rfl
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 h
        rw [Finset.prod_eq_zero hu rfl, Set.indicator_of_notMem (show ω ∉ {ω : Sample
          G.Production | generation G.mult (k + m) R ω = ∅} from h)]
    simp_rw [hz] at h0
    rw [lintegral_indicator_one hZ, Measure.restrict_apply hZ, zero_mul] at h0
    have hAE' : Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩
        Extinct G.mult R) = Q.productionArrayLaw {ω | generationVector G.mult k R ω = j} := by
      rw [hmass, hq]
      simp [Finsupp.prod]
    have hset : {ω | generationVector G.mult k R ω = j} ∩ {ω | generation G.mult (k + m) R ω ≠ ∅} ∩
        Extinct G.mult R = ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) \
          ({ω | generation G.mult (k + m) R ω = ∅} ∩
            ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R)) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, ne_eq]
      tauto
    rw [hset, measure_sdiff Set.inter_subset_right (hZ.inter hAE).nullMeasurableSet
      (measure_ne_top _ _), h0, hAE', Nat.add_sub_cancel_left,
      ENNReal.mul_sub fun _ _ => measure_ne_top _ _, mul_one]

/-- The product of `0` over a generation is the indicator that the generation is empty. -/
theorem prod_generation_zero_eq_indicator (n : ℕ) (R : V) (ω : Sample G.Production) :
    ∏ u ∈ generation G.mult n R ω, (0 : V → ℝ≥0∞) (typeAt R u) =
      {ω : Sample G.Production | generation G.mult n R ω = ∅}.indicator 1 ω := by
  by_cases h : generation G.mult n R ω = ∅
  · rw [h, Finset.prod_empty, Set.indicator_of_mem (show ω ∈ {ω : Sample G.Production |
      generation G.mult n R ω = ∅} from h)]
    rfl
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 h
    rw [Finset.prod_eq_zero hu rfl, Set.indicator_of_notMem (show ω ∉ {ω : Sample
      G.Production | generation G.mult n R ω = ∅} from h)]

/-- **The generating function of a generation, whole**: for a proper law `Q`, on the finished
derivations from `R`, `𝔼[Π_{gen n} s; finished] = T_Q^n(s ⊙ q)(R)` for every `s ∈ [0, ∞]^V`; where
every rule finishes with probability one (`q ≡ 1`) it is `T_Q^n(s)(R)`; and at `s = 0` it is the
truncation identity: generation `n` is empty (height at most `n`) with probability `T_Q^n(0)(R)`. -/
theorem generatingFunction_generation_finished [Countable V] (Q : G.ProperLaw) :
    (∀ (s : V → ℝ≥0∞) (n : ℕ) (R : V),
      ∫⁻ ω in Extinct G.mult R, ∏ u ∈ generation G.mult n R ω, s (typeAt R u)
          ∂Q.productionArrayLaw =
        (G.generatingMap Q.rows)^[n] (s * G.extinctionVector Q.rows) R) ∧
    (G.extinctionVector Q.rows = 1 → ∀ (s : V → ℝ≥0∞) (n : ℕ) (R : V),
      ∫⁻ ω in Extinct G.mult R, ∏ u ∈ generation G.mult n R ω, s (typeAt R u)
          ∂Q.productionArrayLaw = (G.generatingMap Q.rows)^[n] s R) ∧
    ∀ (n : ℕ) (R : V), Q.productionArrayLaw {ω | generation G.mult n R ω = ∅} =
      (G.generatingMap Q.rows)^[n] 0 R := by
  refine ⟨setLIntegral_extinct_prod_generation Q, fun hq s n R => ?_, fun n R => ?_⟩
  · rw [setLIntegral_extinct_prod_generation, hq, mul_one]
  · have hZ : MeasurableSet {ω : Sample G.Production | generation G.mult n R ω = ∅} :=
      filtration.le _ _ (measurableSet_generation_eq measurableChildren_mult n R ∅)
    have h := setLIntegral_extinct_prod_generation Q 0 n R
    simp_rw [prod_generation_zero_eq_indicator] at h
    rw [lintegral_indicator_one hZ, Measure.restrict_apply hZ, zero_mul] at h
    rw [← h]
    congr 1
    exact (Set.inter_eq_left.2 fun ω (hω : generation G.mult n R ω = ∅) =>
      (⟨n, hω⟩ : ω ∈ Extinct G.mult R)).symm

/-- **The Perron weights are a law**: for a proper law `Q` under which every rule finishes with
probability one (`q ≡ 1`), for every `v ∈ [0, ∞]^V` with `M_Q v = v`,
`Σ_j ⟨j, v⟩ Q_R(gen_k = j) = v(R)` at every `k`, with `Q_R(gen_k = j)` the mass of the finished
derivations from `R` whose generation is `j` at step `k`.
-/
theorem tsum_sum_mul_measure_generationVector_eq [Countable V] (Q : G.ProperLaw)
    (hq : G.extinctionVector Q.rows = 1) {v : V → ℝ≥0∞} (hv : G.meanMatrix Q.rows • v = v)
    (R : V) (k : ℕ) :
    ∑' j : V →₀ ℕ, (j.sum fun S i => (i : ℝ≥0∞) * v S) *
        Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) =
      v R := by
  classical
  have hfin : ∀ j, Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩
      Extinct G.mult R) = Q.productionArrayLaw {ω | generationVector G.mult k R ω = j} := by
    intro j
    have h := setLIntegral_generationVector_eq_inter_extinct_prod_generation Q 1 k 0 R j
    simp only [Pi.one_apply, Finset.prod_const_one, lintegral_const, Measure.restrict_apply,
      MeasurableSet.univ, Set.univ_inter, one_mul, Function.iterate_zero, id_eq, hq] at h
    rw [h]
    simp [Finsupp.prod]
  simp_rw [hfin]
  have hv' : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • v =
      v := by
    rw [meanMatrix_offspringLaw_mult]
    exact hv
  exact MarkedGaltonWatson.tsum_sum_mul_measure_generationVector_eq measurableChildren_mult hv' R k

/-- **The additive martingale at every eigenvector**: for every proper law and every finite
`v ∈ [0, ∞)^V` with `M_Q v = λ v`, `0 < λ < ∞` (`M_Q` reducible included),
`⟨Z_n, v⟩/λ^n` (the sum of `v` over the rules at depth `n` of the derivation from `R`,
divided by `λ^n`) is a martingale for the filtration by depth and converges almost surely. -/
theorem martingale_and_ae_tendsto_sum_generation_div_mult [Countable V] (Q : G.ProperLaw)
    {v : V → ℝ≥0∞} {ρ : ℝ≥0∞} (hv : G.meanMatrix Q.rows • v = ρ • v) (hvtop : ∀ S, v S ≠ ⊤)
    (hρ0 : ρ ≠ 0) (hρtop : ρ ≠ ⊤) (R : V) :
    Martingale (fun n ω => ((∑ u ∈ generation G.mult n R ω, v (typeAt R u)) / ρ ^ n).toReal)
        filtration Q.productionArrayLaw ∧
      ∀ᵐ ω ∂Q.productionArrayLaw, Tendsto
        (fun n => ((∑ u ∈ generation G.mult n R ω, v (typeAt R u)) / ρ ^ n).toReal) atTop
        (𝓝 (filtration.limitProcess (fun n ω =>
          ((∑ u ∈ generation G.mult n R ω, v (typeAt R u)) / ρ ^ n).toReal)
          Q.productionArrayLaw ω)) := by
  rw [← meanMatrix_offspringLaw_mult] at hv
  exact ⟨martingale_sum_generation_div Q.productionMeasure measurableChildren_mult hv hvtop hρ0
    hρtop R, ae_tendsto_limitProcess_sum_generation_div Q.productionMeasure
      measurableChildren_mult hv hvtop hρ0 hρtop R⟩

/-! ### The exact-size conditionals -/

/-- **The conditioned rows give every finished derivation its conditioned mass**, for every proper
law and with no positivity hypothesis: `Q_fin(τ) = Q(τ)/q(R)` (both sides `0` where `q(R) = 0`). -/
theorem derivMass_extinctionDualRows_eq_div (Q : G.ProperLaw) {R : V} (τ : G.Derivation R) :
    G.derivMass (G.extinctionDualRows Q.rows) τ =
      G.derivMass Q.rows τ / G.extinctionVector Q.rows R := by
  set q := G.extinctionVector Q.rows with hq
  have hle : ∀ {T : V} (σ : G.Derivation T), G.derivMass Q.rows σ ≤ q T := fun σ =>
    (ENNReal.le_tsum σ).trans_eq (tsum_derivMass Q.rows _)
  have htop : ∀ T, q T ≠ ⊤ := fun T => ne_top_of_le_ne_top ENNReal.one_ne_top
    (extinctionVector_le_one Q T)
  induction τ with
  | @node R p ch ih =>
    have hfix : Q.rows R p * ((G.mult R p).prod fun S k => q S ^ k) ≤ q R := by
      conv_rhs => rw [hq, ← generatingMap_extinctionVector Q.rows, generatingMap_apply]
      exact ENNReal.le_tsum (f := fun p => Q.rows R p * (G.mult R p).prod fun S k => q S ^ k) p
    rw [derivMass_node, derivMass_node, extinctionDualRows_apply]
    by_cases hqR : q R = 0
    · have h0 : Q.rows R p * ((G.mult R p).prod fun S k => q S ^ k) = 0 :=
        le_antisymm (hfix.trans hqR.le) zero_le
      have h1 := hle (Derivation.node p ch)
      rw [derivMass_node, hqR, nonpos_iff_eq_zero] at h1
      rw [← hq, h0, hqR, h1, ENNReal.zero_div, zero_mul]
    by_cases hS : ∃ S ∈ (G.mult R p).support, q S = 0
    · obtain ⟨S, hSs, hS0⟩ := hS
      have hc : G.mult R p S ≠ 0 := Finsupp.mem_support_iff.1 hSs
      have hprod : ((G.mult R p).prod fun S k => q S ^ k) = 0 :=
        Finset.prod_eq_zero hSs (show q S ^ _ = 0 by rw [hS0, zero_pow hc])
      have hchild : ∏ T ∈ (G.mult R p).support, ∏ i, G.derivMass Q.rows (ch T i) = 0 := by
        refine Finset.prod_eq_zero hSs (Finset.prod_eq_zero (Finset.mem_univ
          ⟨0, Nat.pos_of_ne_zero hc⟩) ?_)
        exact le_antisymm ((hle _).trans hS0.le) zero_le
      rw [← hq, hprod, mul_zero, ENNReal.zero_div, zero_mul, hchild, mul_zero, ENNReal.zero_div]
    · push Not at hS
      have hone : (∏ S ∈ (G.mult R p).support, q S ^ G.mult R p S) *
          ∏ S ∈ (G.mult R p).support, (q S)⁻¹ ^ G.mult R p S = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun S hS' => ?_
        rw [← mul_pow, ENNReal.mul_inv_cancel (hS S hS') (htop S), one_pow]
      have hch : ∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass (G.extinctionDualRows Q.rows)
          (ch S i) = (∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass Q.rows (ch S i)) *
            ∏ S ∈ (G.mult R p).support, (q S)⁻¹ ^ G.mult R p S := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun S _ => ?_
        simp_rw [ih, div_eq_mul_inv]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← hq, hch, Finsupp.prod, div_eq_mul_inv, div_eq_mul_inv]
      calc Q.rows R p * (∏ S ∈ (G.mult R p).support, q S ^ G.mult R p S) * (q R)⁻¹ *
            ((∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass Q.rows (ch S i)) *
              ∏ S ∈ (G.mult R p).support, (q S)⁻¹ ^ G.mult R p S) =
          Q.rows R p * (∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass Q.rows (ch S i)) *
            (q R)⁻¹ * ((∏ S ∈ (G.mult R p).support, q S ^ G.mult R p S) *
              ∏ S ∈ (G.mult R p).support, (q S)⁻¹ ^ G.mult R p S) := by ring
        _ = _ := by rw [hone, mul_one]

/-- Conditioning on a size class is unchanged by a factor constant on the class: if
`m'(σ) = c·m(σ)` on the derivations of size `n`, `c ≠ 0, ⊤`, the conditionals given size `n`
agree. -/
theorem div_tsum_nodeCount_eq_of_eq_mul {R : V} {m m' : G.Derivation R → ℝ≥0∞} {n : ℕ}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (h : ∀ σ : G.Derivation R, σ.nodeCount = n →
      m' σ = m σ * c) {τ : G.Derivation R} (hτ : τ.nodeCount = n) :
    m' τ / ∑' σ : G.Derivation R, (if σ.nodeCount = n then m' σ else 0) =
      m τ / ∑' σ : G.Derivation R, (if σ.nodeCount = n then m σ else 0) := by
  have hs : ∑' σ : G.Derivation R, (if σ.nodeCount = n then m' σ else 0) =
      (∑' σ : G.Derivation R, if σ.nodeCount = n then m σ else 0) * c := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun σ => ?_
    split_ifs with hσ
    · exact h σ hσ
    · rw [zero_mul]
  rw [hs, h τ hτ, ENNReal.mul_div_mul_right _ _ hc0 hct]

/-- **The exact-size conditionals of every law are a safe law's**: for a proper law `Q`, a size `n`
and a derivation `τ` from `R` of size `n`, the conditional mass `Q(τ)/Q(Der_n(R))` equals the
conditional of the unit-charge tilt `ℙ^Q_x = Q^{(x)}` at every `x ∈ (0, ∞)` where `L_x` is positive
and finite at every rule, and equals the conditional of `Q_fin` (no hypothesis). -/
theorem sizeConditional_chargeTiltRows_unitCharge_and_extinctionDualRows (Q : G.ProperLaw)
    {R : V} (n : ℕ) {τ : G.Derivation R} (hτ : τ.nodeCount = n) :
    (∀ x : ℝ≥0∞, x ≠ 0 → x ≠ ⊤ → (∀ S, G.chargeTransform G.unitCharge Q.rows x S ≠ 0) →
      (∀ S, G.chargeTransform G.unitCharge Q.rows x S ≠ ⊤) →
      G.derivMass Q.rows τ / ∑' σ : G.Derivation R,
          (if σ.nodeCount = n then G.derivMass Q.rows σ else 0) =
        G.derivMass (G.chargeTiltRows G.unitCharge Q.rows x) τ / ∑' σ : G.Derivation R,
          (if σ.nodeCount = n then G.derivMass (G.chargeTiltRows G.unitCharge Q.rows x) σ
            else 0)) ∧
    G.derivMass Q.rows τ / ∑' σ : G.Derivation R,
        (if σ.nodeCount = n then G.derivMass Q.rows σ else 0) =
      G.derivMass (G.extinctionDualRows Q.rows) τ / ∑' σ : G.Derivation R,
        (if σ.nodeCount = n then G.derivMass (G.extinctionDualRows Q.rows) σ else 0) := by
  refine ⟨fun x hx0 hxt h0 htop => ?_, ?_⟩
  · have hL0 := h0 R
    have hLt := htop R
    refine (div_tsum_nodeCount_eq_of_eq_mul
      (c := x ^ n / G.chargeTransform G.unitCharge Q.rows x R)
      (ENNReal.div_ne_zero.2 ⟨pow_ne_zero _ hx0, hLt⟩)
      (ENNReal.div_ne_top (ENNReal.pow_ne_top hxt) hL0) (fun σ hσ => ?_) hτ).symm
    rw [derivMass_chargeTiltRows _ h0 htop, Derivation.accumulatedCharge_unitCharge, hσ,
      ENNReal.toReal_natCast, ENNReal.rpow_natCast, mul_div_assoc]
  · by_cases hq0 : G.extinctionVector Q.rows R = 0
    · have hz : ∀ σ : G.Derivation R, G.derivMass Q.rows σ = 0 := fun σ =>
        le_antisymm (((ENNReal.le_tsum σ).trans_eq (tsum_derivMass Q.rows R)).trans hq0.le)
          zero_le
      simp_rw [derivMass_extinctionDualRows_eq_div, hz, hq0, ENNReal.zero_div]
    · refine (div_tsum_nodeCount_eq_of_eq_mul (c := (G.extinctionVector Q.rows R)⁻¹)
        (ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top
          (extinctionVector_le_one Q R))) (ENNReal.inv_ne_top.2 hq0) (fun σ _ => ?_) hτ).symm
      rw [derivMass_extinctionDualRows_eq_div, div_eq_mul_inv]

/-- **What holds at every countable skeleton, whole**: for a proper law, the exact-size conditionals
are those of the unit-charge tilt and of `Q_fin`; the generating function of a generation on the
finished derivations, with its `q ≡ 1` and truncation forms; the branching identity at a fixed
depth; the Perron weights of an eigenvector at eigenvalue one are a law where `q ≡ 1`; and the
additive martingale at every finite eigenvector with a positive finite eigenvalue converges almost
surely. -/
theorem generationReadings [Countable V] (Q : G.ProperLaw) :
    (∀ (R : V) (n : ℕ) (τ : G.Derivation R), τ.nodeCount = n →
      (∀ x : ℝ≥0∞, x ≠ 0 → x ≠ ⊤ → (∀ S, G.chargeTransform G.unitCharge Q.rows x S ≠ 0) →
        (∀ S, G.chargeTransform G.unitCharge Q.rows x S ≠ ⊤) →
        G.derivMass Q.rows τ / ∑' σ : G.Derivation R,
            (if σ.nodeCount = n then G.derivMass Q.rows σ else 0) =
          G.derivMass (G.chargeTiltRows G.unitCharge Q.rows x) τ / ∑' σ : G.Derivation R,
            (if σ.nodeCount = n then G.derivMass (G.chargeTiltRows G.unitCharge Q.rows x) σ
              else 0)) ∧
      G.derivMass Q.rows τ / ∑' σ : G.Derivation R,
          (if σ.nodeCount = n then G.derivMass Q.rows σ else 0) =
        G.derivMass (G.extinctionDualRows Q.rows) τ / ∑' σ : G.Derivation R,
          (if σ.nodeCount = n then G.derivMass (G.extinctionDualRows Q.rows) σ else 0)) ∧
    ((∀ (s : V → ℝ≥0∞) (n : ℕ) (R : V),
      ∫⁻ ω in Extinct G.mult R, ∏ u ∈ generation G.mult n R ω, s (typeAt R u)
          ∂Q.productionArrayLaw =
        (G.generatingMap Q.rows)^[n] (s * G.extinctionVector Q.rows) R) ∧
    (G.extinctionVector Q.rows = 1 → ∀ (s : V → ℝ≥0∞) (n : ℕ) (R : V),
      ∫⁻ ω in Extinct G.mult R, ∏ u ∈ generation G.mult n R ω, s (typeAt R u)
          ∂Q.productionArrayLaw = (G.generatingMap Q.rows)^[n] s R) ∧
    ∀ (n : ℕ) (R : V), Q.productionArrayLaw {ω | generation G.mult n R ω = ∅} =
      (G.generatingMap Q.rows)^[n] 0 R) ∧
    ((∀ (s : V → ℝ≥0∞) (k m : ℕ) (R : V) (j : V →₀ ℕ),
      (j.prod fun S i => G.extinctionVector Q.rows S ^ i) *
          ∫⁻ ω in {ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R,
            ∏ u ∈ generation G.mult (k + m) R ω, s (typeAt R u) ∂Q.productionArrayLaw =
        Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) *
          j.prod fun S i =>
            ((G.generatingMap Q.rows)^[m] (s * G.extinctionVector Q.rows) S) ^ i) ∧
    (G.extinctionVector Q.rows = 1 → ∀ (k n : ℕ), k ≤ n → ∀ (R : V) (j : V →₀ ℕ),
      Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩
          {ω | generation G.mult n R ω ≠ ∅} ∩ Extinct G.mult R) =
        Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) *
          (1 - j.prod fun S i => ((G.generatingMap Q.rows)^[n - k] 0 S) ^ i))) ∧
    (G.extinctionVector Q.rows = 1 → ∀ (v : V → ℝ≥0∞), G.meanMatrix Q.rows • v = v →
      ∀ (R : V) (k : ℕ),
      ∑' j : V →₀ ℕ, (j.sum fun S i => (i : ℝ≥0∞) * v S) *
          Q.productionArrayLaw ({ω | generationVector G.mult k R ω = j} ∩ Extinct G.mult R) =
        v R) ∧
    ∀ (v : V → ℝ≥0∞) (ρ : ℝ≥0∞), G.meanMatrix Q.rows • v = ρ • v → (∀ S, v S ≠ ⊤) →
      ρ ≠ 0 → ρ ≠ ⊤ → ∀ R : V,
      Martingale (fun n ω => ((∑ u ∈ generation G.mult n R ω, v (typeAt R u)) / ρ ^ n).toReal)
          filtration Q.productionArrayLaw ∧
        ∀ᵐ ω ∂Q.productionArrayLaw, Tendsto
          (fun n => ((∑ u ∈ generation G.mult n R ω, v (typeAt R u)) / ρ ^ n).toReal) atTop
          (𝓝 (filtration.limitProcess (fun n ω =>
            ((∑ u ∈ generation G.mult n R ω, v (typeAt R u)) / ρ ^ n).toReal)
            Q.productionArrayLaw ω)) :=
  ⟨fun _ n _ hτ => sizeConditional_chargeTiltRows_unitCharge_and_extinctionDualRows Q n hτ,
    generatingFunction_generation_finished Q, branching_identity_generationVector Q,
    fun hq _ hv R k => tsum_sum_mul_measure_generationVector_eq Q hq hv R k,
    fun _ _ hv hvtop hρ0 hρtop R =>
      martingale_and_ae_tendsto_sum_generation_div_mult Q hv hvtop hρ0 hρtop R⟩

end CountableSkeleton

end PricedGrammars

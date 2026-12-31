/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne

/-!
# A marked branching process confined to finitely many types

Let a marked branching process (`MarkedGaltonWatson.markArrayLaw`, countably many types) be read
on finitely many of its types through an injection `ι : T → V`, and suppose that a node of type
`ι t` has, almost surely, all its children of types `ι t'`. Then the generations from `ι t` are
those of the finite-type Galton–Watson process with the offspring laws read on `T`, as far as
emptiness goes: the iterates of the generating function count the empty generations, and the
extinction vector of the finite-type process is the extinction probability of the marked process.

## Main results

Countably many types, measurable children counts, probability mark laws, `ι` injective, the
confinement hypothesis.

* `MarkedGaltonWatson.iterate_genFun_offspringLawComp` — `(genFun ν)^[n] 0 t` is the probability
  that generation `n` from `ι t` is empty.
* `MarkedGaltonWatson.extinctionVector_offspringLawComp` — `extinctionVector ν t` is the extinction
  probability from `ι t`.
* `MarkedGaltonWatson.lmeanMatrix_offspringLawComp` — the mean matrix of `ν` is the matrix of mean
  children counts (no confinement needed).
* `MarkedGaltonWatson.finsuppProd_pow_eq_prod_comp` — a product of powers over an offspring vector
  supported in the range of `ι` is a product over `T`.

## Modeling decisions

* `MarkedGaltonWatson.offspringLawComp` reads `MarkedGaltonWatson.offspringLaw` on `T`: the law of
  `t' ↦ c (ι t) x (ι t')`; the children of types outside the range of `ι` are dropped, which the
  confinement hypothesis makes harmless almost surely.
* Probabilities are compared in `ℝ` (the finite-type layer's generating function is real-valued),
  through `ENNReal.toReal`.

## Scope

* Only extinction is transferred; the generation vectors are not identified in law.
* Types outside the range of `ι` are not described.

## Tags

branching process, finite type, extinction, generating function, multitype
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)] [Countable V]
  {T : Type*} [Fintype T] {ι : T → V}

omit [∀ R, MeasurableSpace (P R)] [Countable V] in
/-- A product of powers over the types of an offspring vector supported in the range of an
injection `ι` from a finite set is the product over that set. -/
theorem finsuppProd_pow_eq_prod_comp (hι : Function.Injective ι) {f : V →₀ ℕ}
    (hf : ∀ S, f S ≠ 0 → S ∈ Set.range ι) (q : V → ℝ≥0∞) :
    (f.prod fun S k => q S ^ k) = ∏ t, q (ι t) ^ f (ι t) := by
  classical
  rw [Finsupp.prod, show (∏ t, q (ι t) ^ f (ι t)) = ∏ S ∈ Finset.univ.map ⟨ι, hι⟩, q S ^ f S
    from (Finset.prod_map Finset.univ ⟨ι, hι⟩ fun S => q S ^ f S).symm]
  refine Finset.prod_subset (fun S hS => ?_) fun S _ hS => ?_
  · obtain ⟨t, rfl⟩ := hf S (Finsupp.mem_support_iff.1 hS)
    exact Finset.mem_map_of_mem _ (Finset.mem_univ t)
  · rw [Finsupp.notMem_support_iff.1 hS, pow_zero]

variable (ι) in
/-- The **offspring laws read on `T`**: the law of the counts over `T` of the children of a
type-`ι t` node. -/
abbrev offspringLawComp (c : ∀ R, P R → V →₀ ℕ) : T → Measure (T → ℕ) :=
  fun t => (offspringLaw c μ (ι t)).map fun f => f ∘ ι

/-- **The iterates of the generating function count the empty generations**: for a marked process
whose type-`ι t` nodes have almost surely all their children of types `ι t'`, the `n`-th iterate
from `0` of the generating function of the offspring laws on `T` is the probability that generation
`n` from `ι t` is empty. Here `ι` is injective and every `μ R` is a probability law. -/
theorem iterate_genFun_offspringLawComp (hι : Function.Injective ι) (hc : MeasurableChildren c)
    (hconf : ∀ t, ∀ᵐ x ∂μ (ι t), ∀ S, c (ι t) x S ≠ 0 → S ∈ Set.range ι) (n : ℕ) (t : T) :
    (MultitypeGaltonWatson.genFun (offspringLawComp μ ι c))^[n] 0 t =
      (markArrayLaw μ {ω | generation c n (ι t) ω = ∅}).toReal := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    set q : V → ℝ≥0∞ := fun S => markArrayLaw μ {ω | generation c n S ω = ∅} with hq
    have hqm : ∀ (m : ℕ) S, MeasurableSet {ω : Sample P | generation c m S ω = ∅} := fun m S =>
      filtration.le m _ (measurableSet_generation_eq hc m S ∅)
    have hq1 : ∀ S, q S ≤ 1 := fun S => prob_le_one
    have hgen : ∀ ω : Sample P, {ω | generation c (n + 1) (ι t) ω = ∅}.indicator 1 ω =
        (1 : ℝ≥0∞) * ∏ s ∈ slots (c (ι t) (ω [] (ι t))),
          {ω' | generation c n s.1 ω' = ∅}.indicator 1 (shift [s] ω) := by
      intro ω
      rw [one_mul]
      by_cases h : generation c (n + 1) (ι t) ω = ∅
      · rw [Set.indicator_of_mem (show ω ∈ {ω | generation c (n + 1) (ι t) ω = ∅} from h)]
        refine (Finset.prod_eq_one fun s hs => ?_).symm
        refine Set.indicator_of_mem (s := {ω' : Sample P | generation c n s.1 ω' = ∅})
          (show generation c n s.1 (shift [s] ω) = ∅ from
            Finset.eq_empty_of_forall_notMem fun v hv => ?_) _
        have := (mem_generation_add (m := 1) (n := n)).2
          ⟨[s], mem_generation_one.2 ⟨s, hs, rfl⟩, v, hv, rfl⟩
        rw [show 1 + n = n + 1 by omega, h] at this
        simp at this
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | generation c (n + 1) (ι t) ω = ∅} from h)]
        obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 h
        obtain ⟨u, hu, v, hv, rfl⟩ := (mem_generation_add (m := 1) (n := n)).1
          (by rwa [show 1 + n = n + 1 by omega])
        obtain ⟨s, hs, rfl⟩ := mem_generation_one.1 hu
        refine (Finset.prod_eq_zero hs (Set.indicator_of_notMem
          (s := {ω' : Sample P | generation c n s.1 ω' = ∅})
          (show ¬ generation c n s.1 (shift [s] ω) = ∅ from fun h' => ?_) _)).symm
        have hv' : v ∈ generation c n s.1 (shift [s] ω) := hv
        rw [h'] at hv'
        simp at hv'
    have hP : markArrayLaw μ {ω | generation c (n + 1) (ι t) ω = ∅} =
        ∫⁻ x, ∏ t', q (ι t') ^ c (ι t) x (ι t') ∂μ (ι t) := by
      rw [← lintegral_indicator_one (hqm (n + 1) (ι t)), lintegral_congr hgen]
      refine (lintegral_mul_prod_slots μ hc (ι t) (g := fun _ => (1 : ℝ≥0∞)) measurable_const
        (f := fun s ω' => {ω' : Sample P | generation c n s.1 ω' = ∅}.indicator 1 ω')
        fun s => measurable_one.indicator (hqm n s.1)).trans ?_
      refine lintegral_congr_ae ?_
      filter_upwards [hconf t] with x hx
      simp only [one_mul, lintegral_indicator_one (hqm _ _)]
      rw [prod_slots (c (ι t) x) q, finsuppProd_pow_eq_prod_comp hι hx]
    have hcomp : Measurable fun f : V → ℕ => f ∘ ι :=
      measurable_pi_lambda _ fun t' => measurable_pi_apply (ι t')
    have hmap' : Measurable fun x : P (ι t) => (⇑(c (ι t) x) : V → ℕ) :=
      measurable_pi_lambda _ fun S => hc (ι t) S
    rw [Function.iterate_succ_apply', MultitypeGaltonWatson.genFun, offspringLawComp,
      offspringLaw, Measure.map_map hcomp hmap', integral_map (hcomp.comp hmap').aemeasurable
        (Finset.measurable_prod _ fun t' _ => measurable_const.pow
          (measurable_pi_apply t')).aestronglyMeasurable, hP]
    simp only [Function.comp_apply, ih]
    refine (integral_eq_lintegral_of_nonneg_ae ?_ ?_).trans ?_
    · exact ae_of_all _ fun x => Finset.prod_nonneg fun _ _ => pow_nonneg ENNReal.toReal_nonneg _
    · exact (Finset.measurable_prod _ fun t' _ =>
        measurable_const.pow (hc (ι t) (ι t'))).aestronglyMeasurable
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => pow_nonneg ENNReal.toReal_nonneg _]
    refine Finset.prod_congr rfl fun t' _ => ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hq1 _))]

/-- **The extinction vector of a marked process confined to finitely many types**: for an injective
`ι` whose range almost surely holds every child of a type in it, the extinction vector of the
finite-type process with the offspring laws on `T` is the extinction probability of the marked
process from `ι t`. Here every `μ R` is a probability law. -/
theorem extinctionVector_offspringLawComp (hι : Function.Injective ι) (hc : MeasurableChildren c)
    (hconf : ∀ t, ∀ᵐ x ∂μ (ι t), ∀ S, c (ι t) x S ≠ 0 → S ∈ Set.range ι) (t : T) :
    MultitypeGaltonWatson.extinctionVector (offspringLawComp μ ι c) t =
      (markArrayLaw μ (Extinct c (ι t))).toReal := by
  rw [MultitypeGaltonWatson.extinctionVector_apply]
  simp_rw [iterate_genFun_offspringLawComp μ hι hc hconf]
  rw [← ENNReal.toReal_iSup fun _ => measure_ne_top _ _]
  congr 1
  have hmono : Monotone fun n => {ω : Sample P | generation c n (ι t) ω = ∅} :=
    fun m n hmn ω h => generation_eq_empty_of_le hmn h
  rw [← hmono.measure_iUnion]
  congr 1
  ext ω
  simp [Extinct]

omit [∀ R, IsProbabilityMeasure (μ R)] [Countable V] [Fintype T] in
/-- The mean matrix of the offspring laws on `T`: the mean number of type-`ι t'` children of a
type-`ι t` node. Here every `μ R` is a probability law. -/
theorem lmeanMatrix_offspringLawComp (hc : MeasurableChildren c) (t t' : T) :
    MultitypeGaltonWatson.lmeanMatrix (offspringLawComp μ ι c) t t' =
      ∫⁻ x, (c (ι t) x (ι t') : ℝ≥0∞) ∂μ (ι t) := by
  rw [MultitypeGaltonWatson.lmeanMatrix_apply, offspringLawComp,
    lintegral_map (f := fun x : T → ℕ => (x t' : ℝ≥0∞)) (g := fun f : V → ℕ => f ∘ ι)
      ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply t'))
      (measurable_pi_lambda _ fun t'' => measurable_pi_apply (ι t'')), offspringLaw,
    lintegral_map (f := fun x : V → ℕ => ((x ∘ ι) t' : ℝ≥0∞)) (g := fun x : P (ι t) => ⇑(c (ι t) x))
      ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply (ι t')))
      (measurable_pi_lambda _ fun S => hc (ι t) S)]
  rfl

end MarkedGaltonWatson

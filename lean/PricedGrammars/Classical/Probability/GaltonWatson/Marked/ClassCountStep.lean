/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Basic
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Probability.Independence.InfinitePi
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ClassCounts

/-!
# Lumpable class counts of a marked branching process form a Markov chain

Let the types of a marked branching process (`MarkedGaltonWatson.markArrayLaw`, countably many
types) be sorted by a map `π : V → W` into classes, finitely or countably many, and suppose that
the class-count vector of the children of a type-`T` node, a finitely supported vector in
`W →₀ ℕ`, takes the value `z` with a probability `ν (π T) z` that depends on `T` only through its
class. Then the class-count vectors `Z_n` of the generations of the tree from `R₀` form the Markov
chain on `W →₀ ℕ` started at the one-node vector of the class of `R₀`, whose one-step kernel is
the **class step** `MarkedGaltonWatson.classStep ν`: from `x`, each of the `x a` members of every
class `a` draws a child-count vector from `ν a`, independently, and the next vector is their sum.
In particular the law of `Z_n` is the `n`-step row of the class step. With `W = V` and `π = id`
these are the generation vectors themselves.

## Main definitions

* `MarkedGaltonWatson.classStep` — the class step, a kernel on `W →₀ ℕ`.

## Main results

* `MarkedGaltonWatson.measure_sum_classCount_eq_classStep` — over a finite set `t` of addresses,
  the sum of the class-count vectors of the children takes the value `y` with probability
  `classStep ν z y`, `z` the class-count vector of the types of `t`.
* `MarkedGaltonWatson.measure_inter_classCount_succ_eq` — the Markov property: for an event `E`
  known at time `n` on which `Z_n = z`, `ℙ(E ∩ {Z_{n+1} = y}) = classStep ν z y · ℙ(E)`.
* `MarkedGaltonWatson.measure_forall_classCount_eq_succ_classStep` — the path form: the
  probability of the first `n + 2` vectors is that of the first `n + 1` times the one-step entry.
* `MarkedGaltonWatson.measure_classCount_eq_pow_classStep` — the law of `Z_n` is the `n`-step row
  of the class step from the one-node vector of the class of `R₀`.

## Modeling decisions

* The class step is written as a series over the draws of a child-count vector at every slot
  `(a, i)`, `i < x a`, of `x` (`MarkedGaltonWatson.slots`), weighted by the product of the
  probabilities `ν a`; at the zero vector it is the point mass at the zero vector. It is a
  `NonnegKernel` on `W →₀ ℕ`, so its powers are that type's.
* The hypothesis on the children is stated on events: `{p | (c T p).mapDomain π = z}` is
  measurable and has probability `ν (π T) z`. No σ-algebra on `W →₀ ℕ` is introduced.
* Countably many classes (`[Countable W]`) and countably many types are assumed.

## Scope

* Only the class counts are identified; the types within a class are not.
* The class step is a kernel of probabilities only when every `ν a` sums to one; this is not
  assumed in its definition.

## Tags

branching process, Markov chain, class counts, lumping, generation vector
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace MarkedGaltonWatson

variable {W : Type*}

open Classical in
/-- **The class step** on finitely supported class counts: from `x`, every slot `(a, i)` of `x`
(`i < x a`) draws a child-count vector `b (a, i)` with probability `ν a (b (a, i))`, independently;
the entry at `y` is the mass of the draws whose sum is `y`. -/
def classStep (ν : W → (W →₀ ℕ) → ℝ≥0∞) : NonnegKernel (W →₀ ℕ) := fun x y =>
  ∑' b : (slots x → W →₀ ℕ), if ∑ s, b s = y then ∏ s, ν s.1.1 (b s) else 0

open Classical in
theorem classStep_apply (ν : W → (W →₀ ℕ) → ℝ≥0∞) (x y : W →₀ ℕ) :
    classStep ν x y =
      ∑' b : (slots x → W →₀ ℕ), if ∑ s, b s = y then ∏ s, ν s.1.1 (b s) else 0 := rfl

open Classical in
/-- The series of the class step is unchanged when its finite set of draws is replaced by another in
bijection with it, each draw keeping its class. -/
theorem tsum_draws_eq_of_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (κ : J → W)
    (ν : W → (W →₀ ℕ) → ℝ≥0∞) (y : W →₀ ℕ) :
    (∑' b : (J → W →₀ ℕ), if ∑ j, b j = y then ∏ j, ν (κ j) (b j) else 0) =
      ∑' b : (I → W →₀ ℕ), if ∑ i, b i = y then ∏ i, ν (κ (e i)) (b i) else 0 := by
  rw [← (e.arrowCongr (Equiv.refl (W →₀ ℕ))).tsum_eq]
  refine tsum_congr fun f => ?_
  have hs : ∑ j, (e.arrowCongr (Equiv.refl (W →₀ ℕ))) f j = ∑ i, f i := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    exact Equiv.sum_comp e.symm f
  have hp : ∏ j, ν (κ j) ((e.arrowCongr (Equiv.refl (W →₀ ℕ))) f j) =
      ∏ i, ν (κ (e i)) (f i) := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    exact Fintype.prod_equiv e.symm _ _ fun j => by simp
  rw [hs, hp]

/-- The slots of `x` of class `a` are `x a` many: their bijection with `Fin (x a)`. -/
def slotsFiberEquiv (x : W →₀ ℕ) (a : W) :
    {s : slots x // s.1.1 = a} ≃ Fin (x a) where
  toFun s := ⟨s.1.1.2, by have := mem_slots.1 s.1.2; rwa [s.2] at this⟩
  invFun i := ⟨⟨(a, i.1), mem_slots.2 i.2⟩, rfl⟩
  left_inv s := by
    obtain ⟨⟨⟨a', i⟩, hs⟩, rfl⟩ := s
    rfl
  right_inv i := rfl

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)] (π : V → W)
  {ν : W → (W →₀ ℕ) → ℝ≥0∞}

omit [∀ R, MeasurableSpace (P R)] in
/-- A finite set `t` of addresses and the slots of the class-count vector of its types are in
bijection, class by class. -/
theorem exists_equiv_slots (R₀ : V) (t : Finset (Address V)) :
    ∃ e : t ≃ slots ((∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π),
      ∀ u, (e u).1.1 = π (typeAt R₀ u.1) := by
  classical
  set z := (∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π
  have hf : ∀ a, {u : t // π (typeAt R₀ u.1) = a} ≃
      {s : slots z // s.1.1 = a} := fun a =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_congr (slotsFiberEquiv z a), Fintype.card_fin]
      exact card_subtype_class_eq π R₀ t a)
  exact ⟨Equiv.ofFiberEquiv hf, fun u => Equiv.ofFiberEquiv_map hf u⟩

/-- **The class counts over a finite set of addresses**: if `{p | (c T p).mapDomain π = z}` has
probability `ν (π T) z`, the sum over a finite set `t` of addresses of the class-count vectors of
the children takes the value `y` with probability `classStep ν z y`, where `z` is the class-count
vector of the types of `t`. Here every `μ R` is a probability law. -/
theorem measure_sum_classCount_eq_classStep [Countable W]
    (hcc : ∀ T z, MeasurableSet {p : P T | (c T p).mapDomain π = z})
    (hν : ∀ T z, μ T {p | (c T p).mapDomain π = z} = ν (π T) z) (R₀ : V)
    (t : Finset (Address V)) (y : W →₀ ℕ) :
    markArrayLaw μ {ω | ∑ u ∈ t, (c (typeAt R₀ u) (ω u (typeAt R₀ u))).mapDomain π = y} =
      classStep ν ((∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π) y := by
  classical
  -- the marks at the addresses of `t`
  set Φ : Sample P → ∀ u : t, P (typeAt R₀ u.1) := fun ω u => ω u.1 (typeAt R₀ u.1) with hΦ
  have hΦm : Measurable Φ :=
    measurable_pi_lambda _ fun u => (measurable_pi_apply _).comp (measurable_pi_apply u.1)
  have hlaw : (markArrayLaw μ).map Φ = Measure.pi fun u : t => μ (typeAt R₀ u.1) := by
    have hg : Measurable fun (x : t → ∀ R, P R) (u : t) => x u (typeAt R₀ u.1) :=
      measurable_pi_lambda _ fun u => (measurable_pi_apply _).comp (measurable_pi_apply u)
    have hf : Measurable fun (ω : Sample P) (u : t) => ω u.1 :=
      measurable_pi_lambda _ fun u => measurable_pi_apply u.1
    have h1 := Measure.map_map (μ := markArrayLaw μ) hg hf
    rw [show Φ = (fun (x : t → ∀ R, P R) (u : t) => x u (typeAt R₀ u.1)) ∘
        (fun ω (u : t) => ω u.1) from rfl, ← h1, markArrayLaw,
      Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective]
    have h2 := Measure.infinitePi_map_pi (fun _ : t => Measure.infinitePi μ)
      (f := fun (u : t) (x : ∀ R, P R) => x (typeAt R₀ u.1))
      (fun u => measurable_pi_apply (typeAt R₀ u.1))
    rw [h2]
    simp_rw [Measure.infinitePi_map_eval]
    exact Measure.infinitePi_eq_pi _
  set g : ∀ u : t, P (typeAt R₀ u.1) → W →₀ ℕ := fun u p => (c (typeAt R₀ u.1) p).mapDomain π
  set A : (t → W →₀ ℕ) → Set (∀ u : t, P (typeAt R₀ u.1)) := fun v =>
    if ∑ u, v u = y then Set.univ.pi fun u => {p | g u p = v u} else ∅ with hA
  have hAm : ∀ v, MeasurableSet (A v) := fun v => by
    simp only [hA]
    split_ifs
    · exact MeasurableSet.univ_pi fun u => hcc _ _
    · exact MeasurableSet.empty
  have hAd : Pairwise (Function.onFun Disjoint A) := fun v v' hvv' => by
    refine Set.disjoint_left.2 fun w hw hw' => hvv' (funext fun u => ?_)
    simp only [hA] at hw hw'
    split_ifs at hw hw'
    all_goals first
      | exact hw.elim
      | exact hw'.elim
      | exact (Set.mem_univ_pi.1 hw u).symm.trans (Set.mem_univ_pi.1 hw' u)
  have hset : {ω | ∑ u ∈ t, (c (typeAt R₀ u) (ω u (typeAt R₀ u))).mapDomain π = y} =
      Φ ⁻¹' ⋃ v, A v := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨fun u => g u (Φ ω u), ?_⟩
      simp only [hA]
      rw [if_pos]
      · exact Set.mem_univ_pi.2 fun u => rfl
      · rw [← h, ← Finset.sum_coe_sort t]
    · rintro ⟨v, hv⟩
      simp only [hA] at hv
      split_ifs at hv with hsum
      · rw [Set.mem_univ_pi] at hv
        rw [← hsum, ← Finset.sum_coe_sort t]
        exact Finset.sum_congr rfl fun u _ => hv u
      · exact hv.elim
  have hstep : markArrayLaw μ
      {ω | ∑ u ∈ t, (c (typeAt R₀ u) (ω u (typeAt R₀ u))).mapDomain π = y} =
      ∑' v : (t → W →₀ ℕ), if ∑ u, v u = y then ∏ u, ν (π (typeAt R₀ u.1)) (v u) else 0 := by
    rw [hset, ← Measure.map_apply hΦm (MeasurableSet.iUnion hAm), hlaw,
      measure_iUnion hAd hAm]
    refine tsum_congr fun v => ?_
    simp only [hA]
    split_ifs
    · rw [Measure.pi_pi]
      exact Finset.prod_congr rfl fun u _ => hν _ _
    · exact measure_empty
  rw [hstep]
  obtain ⟨e, he⟩ := exists_equiv_slots π R₀ t
  rw [classStep_apply, tsum_draws_eq_of_equiv e (fun s => s.1.1) ν y]
  simp_rw [he]

/-- The class-count map of the children, read as a function into `W → ℕ`, is measurable when, for
every type and every count vector `z`, the marks whose class counts are `z` form a measurable set.
-/
theorem measurable_coe_mapDomain [Countable W]
    (hcc : ∀ T z, MeasurableSet {p : P T | (c T p).mapDomain π = z}) (T : V) :
    Measurable fun p : P T => ⇑((c T p).mapDomain π) := by
  refine measurable_pi_iff.2 fun a => measurable_to_countable' fun k => ?_
  have h : (fun p : P T => ⇑((c T p).mapDomain π) a) ⁻¹' {k} =
      ⋃ z ∈ {z : W →₀ ℕ | z a = k}, {p | (c T p).mapDomain π = z} := by
    ext p
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun z _ => hcc T z

/-- **The Markov property of the class counts**: for an event `E` known at time `n` on which the
class-count vector of generation `n` is `z`, the probability of `E` and of the class-count vector
`y` at generation `n + 1` is `classStep ν z y · ℙ(E)`. Here the children of a type-`T` node have
class-count vector `b` with probability `ν (π T) b`, and every `μ R` is a probability law. -/
theorem measure_inter_classCount_succ_eq [Countable V] [Countable W] (hc : MeasurableChildren c)
    (hcc : ∀ T z, MeasurableSet {p : P T | (c T p).mapDomain π = z})
    (hν : ∀ T z, μ T {p | (c T p).mapDomain π = z} = ν (π T) z) (R₀ : V) (n : ℕ)
    {E : Set (Sample P)} (hE : MeasurableSet[filtration n] E) {z : W →₀ ℕ}
    (hEz : ∀ ω ∈ E, (generationVector c n R₀ ω).mapDomain π = z) (y : W →₀ ℕ) :
    markArrayLaw μ (E ∩ {ω | (generationVector c (n + 1) R₀ ω).mapDomain π = y}) =
      classStep ν z y * markArrayLaw μ E := by
  classical
  have hcc' := measurable_coe_mapDomain π hcc
  set h : Address V → ({u : Address V | u.length = n} → Sample P) → W → ℕ := fun u η =>
    if hu : u.length = n then ⇑((c (typeAt R₀ u) (η ⟨u, hu⟩ [] (typeAt R₀ u))).mapDomain π)
    else 0 with hh
  have hhm : ∀ u, Measurable (h u) := fun u => by
    by_cases hu : u.length = n
    · simp only [hh, dif_pos hu]
      exact (hcc' _).comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp
        (measurable_pi_apply (⟨u, hu⟩ : {u : Address V | u.length = n}))))
    · simp only [hh, dif_neg hu]
      exact measurable_const
  set F : Finset (Address V) → ({u : Address V | u.length = n} → Sample P) → ℝ≥0∞ :=
    fun t η => {w : W → ℕ | w = ⇑y}.indicator 1 (∑ u ∈ t, h u η) with hF
  have hFm : ∀ t, Measurable (F t) := fun t =>
    (measurable_one.indicator (measurableSet_singleton _)).comp
      (Finset.measurable_sum _ fun u _ => hhm u)
  have hhω : ∀ ω (ω' : Sample P), ∀ u ∈ generation c n R₀ ω,
      h u (subtreeSamples {u | u.length = n} ω') =
        ⇑((c (typeAt R₀ u) (ω' u (typeAt R₀ u))).mapDomain π) := fun ω ω' u hu => by
    have hl : u.length = n := (mem_generation.1 hu).1
    simp [hh, dif_pos hl, subtreeSamples]
  have hYs : ∀ ω, ⇑((generationVector c (n + 1) R₀ ω).mapDomain π) =
      ∑ u ∈ generation c n R₀ ω, ⇑((c (typeAt R₀ u) (ω u (typeAt R₀ u))).mapDomain π) :=
    fun ω => by
      simp only [generationVector_succ_eq_sum, Finsupp.mapDomain_finsetSum,
        Finsupp.coe_finsetSum]
  have hAm : MeasurableSet (E ∩ {ω | (generationVector c (n + 1) R₀ ω).mapDomain π = y}) :=
    (filtration.le n _ hE).inter (filtration.le (n + 1) _
      (measurableSet_comp_generation_eq hc (n + 1) R₀
        (fun t => (∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π) y))
  have h1 : markArrayLaw μ (E ∩ {ω | (generationVector c (n + 1) R₀ ω).mapDomain π = y}) =
      ∫⁻ ω, E.indicator 1 ω * F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω)
        ∂markArrayLaw μ := by
    rw [← lintegral_indicator_one hAm]
    refine lintegral_congr fun ω => ?_
    have hFω : F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω) =
        {w : W →₀ ℕ | w = y}.indicator 1
          ((generationVector c (n + 1) R₀ ω).mapDomain π) := by
      change {w : W → ℕ | w = ⇑y}.indicator 1
        (∑ u ∈ generation c n R₀ ω, h u (subtreeSamples {u | u.length = n} ω)) = _
      rw [Finset.sum_congr rfl fun u hu => hhω ω ω u hu, ← hYs]
      simp only [Set.indicator, Set.mem_ofPred_eq, DFunLike.coe_fn_eq, Pi.one_apply]
    rw [hFω]
    by_cases hω : ω ∈ E
    · by_cases hy : (generationVector c (n + 1) R₀ ω).mapDomain π = y
      · rw [Set.indicator_of_mem (show ω ∈ E ∩ _ from ⟨hω, hy⟩), Set.indicator_of_mem hω,
          Set.indicator_of_mem (show _ ∈ {w : W →₀ ℕ | w = y} from hy)]
        simp
      · rw [Set.indicator_of_notMem (show ω ∉ E ∩ _ from fun h' => hy h'.2),
          Set.indicator_of_notMem (show _ ∉ {w : W →₀ ℕ | w = y} from hy), mul_zero]
    · rw [Set.indicator_of_notMem (show ω ∉ E ∩ _ from fun h' => hω h'.1),
        Set.indicator_of_notMem hω, zero_mul]
  have hg : Measurable[filtration n] (E.indicator (1 : Sample P → ℝ≥0∞)) :=
    Measurable.indicator (@measurable_const _ _ _ (filtration n) _) hE
  have hin : ∀ ω, ∫⁻ ω', F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω')
      ∂markArrayLaw μ = classStep ν ((generationVector c n R₀ ω).mapDomain π) y := fun ω => by
    have hset : ∀ ω' : Sample P, F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω')
        = {ω' : Sample P | ∑ u ∈ generation c n R₀ ω,
          (c (typeAt R₀ u) (ω' u (typeAt R₀ u))).mapDomain π = y}.indicator 1 ω' :=
      fun ω' => by
        change {w : W → ℕ | w = ⇑y}.indicator 1
          (∑ u ∈ generation c n R₀ ω, h u (subtreeSamples {u | u.length = n} ω')) = _
        rw [Finset.sum_congr rfl fun u hu => hhω ω ω' u hu, ← Finsupp.coe_finsetSum]
        simp only [Set.indicator, Set.mem_ofPred_eq, DFunLike.coe_fn_eq, Pi.one_apply]
    have hmeas : MeasurableSet {ω' : Sample P | ∑ u ∈ generation c n R₀ ω,
        (c (typeAt R₀ u) (ω' u (typeAt R₀ u))).mapDomain π = y} := by
      have hm : Measurable fun ω' : Sample P => ∑ u ∈ generation c n R₀ ω,
          ⇑((c (typeAt R₀ u) (ω' u (typeAt R₀ u))).mapDomain π) :=
        Finset.measurable_sum _ fun u _ =>
          (hcc' _).comp ((measurable_pi_apply _).comp (measurable_pi_apply u))
      convert hm (measurableSet_singleton (⇑y : W → ℕ)) using 1
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        ← Finsupp.coe_finsetSum]
      exact DFunLike.coe_fn_eq.symm
    rw [lintegral_congr hset, lintegral_indicator_one hmeas]
    exact measure_sum_classCount_eq_classStep μ π hcc hν R₀ _ y
  rw [h1, lintegral_mul_comp_generation_subtreeSamples μ hc n R₀ hg hFm]
  have h2 : ∀ ω, E.indicator 1 ω * ∫⁻ ω', F (generation c n R₀ ω)
      (subtreeSamples {u | u.length = n} ω') ∂markArrayLaw μ =
        E.indicator 1 ω * classStep ν z y := fun ω => by
    by_cases hω : ω ∈ E
    · rw [hin, hEz ω hω]
    · simp [Set.indicator_of_notMem hω]
  rw [lintegral_congr h2, lintegral_mul_const _ (hg.mono (filtration.le n) le_rfl),
    lintegral_indicator_one (filtration.le n _ hE), mul_comm]

/-- **The class counts are a Markov chain, path by path**: the probability that the class-count
vectors of the first `n + 2` generations are `y 0, …, y (n + 1)` is the probability for the first
`n + 1` times the entry `classStep ν (y n) (y (n + 1))`. Here the children of a type-`T` node have
class-count vector `b` with probability `ν (π T) b`, and every `μ R` is a probability law. -/
theorem measure_forall_classCount_eq_succ_classStep [Countable V] [Countable W]
    (hc : MeasurableChildren c)
    (hcc : ∀ T z, MeasurableSet {p : P T | (c T p).mapDomain π = z})
    (hν : ∀ T z, μ T {p | (c T p).mapDomain π = z} = ν (π T) z) (R₀ : V) (n : ℕ)
    (y : ℕ → W →₀ ℕ) :
    markArrayLaw μ {ω | ∀ k ≤ n + 1, (generationVector c k R₀ ω).mapDomain π = y k} =
      classStep ν (y n) (y (n + 1)) *
        markArrayLaw μ {ω | ∀ k ≤ n, (generationVector c k R₀ ω).mapDomain π = y k} := by
  classical
  have hE : MeasurableSet[filtration n]
      {ω : Sample P | ∀ k ≤ n, (generationVector c k R₀ ω).mapDomain π = y k} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun hk => filtration.mono hk _
      (measurableSet_comp_generation_eq hc k R₀
        (fun t => (∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π) (y k))
  rw [← measure_inter_classCount_succ_eq μ π hc hcc hν R₀ n hE (fun ω hω => hω n le_rfl)]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h'
    exact ⟨fun k hk => h' k (hk.trans n.le_succ), h' (n + 1) le_rfl⟩
  · rintro ⟨h', h''⟩ k hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact h' k (Nat.lt_succ_iff.1 hk)
    · exact h''

/-- **The law of the class counts at depth `n` is the `n`-step row of the class step**: the
class-count vector of generation `n` of the tree from `R₀` is `y` with probability
`(classStep ν ^ n) (single (π R₀) 1) y`. Here the children of a type-`T` node have class-count
vector `b` with probability `ν (π T) b`, and every `μ R` is a probability law. -/
theorem measure_classCount_eq_pow_classStep [Countable V] [Countable W]
    (hc : MeasurableChildren c)
    (hcc : ∀ T z, MeasurableSet {p : P T | (c T p).mapDomain π = z})
    (hν : ∀ T z, μ T {p | (c T p).mapDomain π = z} = ν (π T) z) (R₀ : V) (n : ℕ)
    (y : W →₀ ℕ) :
    markArrayLaw μ {ω | (generationVector c n R₀ ω).mapDomain π = y} =
      (classStep ν ^ n) (Finsupp.single (π R₀) 1) y := by
  classical
  induction n generalizing y with
  | zero =>
    simp only [generationVector_zero, Finsupp.mapDomain_single, pow_zero,
      NonnegKernel.one_apply]
    by_cases hy : Finsupp.single (π R₀) 1 = y
    · simp [hy]
    · simp [hy]
  | succ n ih =>
    have hEm : ∀ z : W →₀ ℕ, MeasurableSet[filtration n]
        {ω : Sample P | (generationVector c n R₀ ω).mapDomain π = z} := fun z =>
      measurableSet_comp_generation_eq hc n R₀
        (fun t => (∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π) z
    have hsplit : {ω : Sample P | (generationVector c (n + 1) R₀ ω).mapDomain π = y} =
        ⋃ z, ({ω | (generationVector c n R₀ ω).mapDomain π = z} ∩
          {ω | (generationVector c (n + 1) R₀ ω).mapDomain π = y}) := by
      ext ω
      simp
    have hdisj : Pairwise (Function.onFun Disjoint fun z : W →₀ ℕ =>
        {ω : Sample P | (generationVector c n R₀ ω).mapDomain π = z} ∩
          {ω | (generationVector c (n + 1) R₀ ω).mapDomain π = y}) := fun z z' hzz' =>
      Set.disjoint_left.2 fun ω h h' => hzz' (h.1.symm.trans h'.1)
    have hmeas : ∀ z : W →₀ ℕ, MeasurableSet
        ({ω : Sample P | (generationVector c n R₀ ω).mapDomain π = z} ∩
          {ω | (generationVector c (n + 1) R₀ ω).mapDomain π = y}) := fun z =>
      (filtration.le n _ (hEm z)).inter (filtration.le (n + 1) _
        (measurableSet_comp_generation_eq hc (n + 1) R₀
          (fun t => (∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π) y))
    rw [hsplit, measure_iUnion hdisj hmeas, pow_succ, NonnegKernel.mul_apply]
    refine tsum_congr fun z => ?_
    rw [measure_inter_classCount_succ_eq μ π hc hcc hν R₀ n (hEm z) (fun ω hω => hω) y, ih,
      mul_comm]

end MarkedGaltonWatson

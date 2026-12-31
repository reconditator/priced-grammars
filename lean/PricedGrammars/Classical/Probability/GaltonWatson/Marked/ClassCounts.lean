/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Probability.Independence.InfinitePi
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# Lumping a marked branching process: the class counts of the generations

Let the types of a marked branching process (`MarkedGaltonWatson.markArrayLaw`, countably many
types) be sorted by a map `π` into finitely many classes, and suppose that the vector of class
counts of the children of a type-`T` node has a law `ν (π T)` that depends on `T` only through its
class. Then the class-count vectors of the generations of the tree from `R₀` form, in law, the
finite-type Galton–Watson process with offspring laws `ν` (`MultitypeGaltonWatson`) started from
one individual of class `π R₀`: their finite-dimensional laws agree, and so do their laws as
sequences.

## Main results

* `MarkedGaltonWatson.measure_sum_classCount_eq` — over any finite set of addresses, the sum of
  the class-count vectors of the children has the law of a sum of independent draws, `z a` of them
  from `ν a`, where `z a` counts the addresses of class `a`.
* `MarkedGaltonWatson.measure_forall_classCount_eq_succ`,
  `MultitypeGaltonWatson.measure_forall_generationVector_eq_succ` — on both sides, the probability
  of the first `n + 2` vectors is that of the first `n + 1` times the same transition probability.
* `MarkedGaltonWatson.measure_forall_classCount_eq` — the finite-dimensional laws agree.
* `MarkedGaltonWatson.map_classCount_generationVector_eq` — the laws of the sequences agree.
* `ProbabilityTheory.map_eq_map_of_measure_forall_le_eq` — two random sequences in a countable
  space whose initial segments have equal laws have equal laws.
* Tools: `MarkedGaltonWatson.generationVector_one`,
  `MarkedGaltonWatson.generationVector_succ_eq_sum`, `MarkedGaltonWatson.card_subtype_class_eq`.

## Modeling decisions

* The class-count vector of an offspring vector `f : V →₀ ℕ` is `⇑(f.mapDomain π) : W → ℕ`, the
  state space of the finite-type process; the hypothesis on the children is stated as an equality
  of image measures, with the class-count map measurable (automatic for discrete marks).
* The transition probability is written as a measure of the product law
  `Measure.infinitePi (fun j : W × ℕ => ν j.1)` of independent draws `ξ (a, i)`, the first `z a`
  of each class `a` summed; no transition kernel is named.
* Countably many types are assumed, as for the measurability of the generations.

## Scope

* The classes are finitely many (`[Fintype W]`); lumping onto infinitely many classes is not
  covered.
* Only the class counts are identified; the types within a class, and functionals that read
  them, are not.

## Tags

branching process, lumping, multitype Galton–Watson process, Markov chain, class counts
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

/-- **A law of sequences in a countable space is fixed by its initial segments**: two random
sequences whose first `n + 1` terms take every given value with equal probabilities, for every
`n`, have the same law on sequences (the first measure a probability measure, which forces the
second to be one). -/
theorem ProbabilityTheory.map_eq_map_of_measure_forall_le_eq {Ω Ω' β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {X : ℕ → Ω → β} {X' : ℕ → Ω' → β} (hX : ∀ k, Measurable (X k))
    (hX' : ∀ k, Measurable (X' k))
    (h : ∀ n (y : ℕ → β), P {ω | ∀ k ≤ n, X k ω = y k} = P' {ω | ∀ k ≤ n, X' k ω = y k}) :
    P.map (fun ω k => X k ω) = P'.map (fun ω k => X' k ω) := by
  classical
  have hm : Measurable fun ω k => X k ω := measurable_pi_lambda _ hX
  have hm' : Measurable fun ω k => X' k ω := measurable_pi_lambda _ hX'
  have : IsProbabilityMeasure (P.map fun ω k => X k ω) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hJ : ∀ N, (P.map fun ω k => X k ω).map (Finset.range (N + 1)).restrict =
      (P'.map fun ω k => X' k ω).map (Finset.range (N + 1)).restrict := fun N => by
    refine Measure.ext_iff_singleton.2 fun x => ?_
    have hr : Measurable ((Finset.range (N + 1)).restrict : (ℕ → β) → _) :=
      Finset.measurable_restrict _
    rw [Measure.map_apply hr (measurableSet_singleton x), Measure.map_apply hr
      (measurableSet_singleton x), Measure.map_apply hm (hr (measurableSet_singleton x)),
      Measure.map_apply hm' (hr (measurableSet_singleton x))]
    set y : ℕ → β := fun k => if hk : k < N + 1 then x ⟨k, Finset.mem_range.2 hk⟩
      else x ⟨0, by simp⟩ with hy
    have hiff : ∀ g : ℕ → β, (Finset.range (N + 1)).restrict g = x ↔ ∀ k ≤ N, g k = y k :=
      fun g => by
        simp only [funext_iff, Finset.restrict, Subtype.forall, Finset.mem_range, hy]
        constructor
        · intro h' k hk
          have hk' : k < N + 1 := Nat.lt_succ_of_le hk
          rw [dif_pos hk']
          exact h' k hk'
        · intro h' k hk
          have := h' k (Nat.lt_succ_iff.1 hk)
          rwa [dif_pos hk] at this
    have e1 : (fun ω k => X k ω) ⁻¹' ((Finset.range (N + 1)).restrict ⁻¹' {x}) =
        {ω | ∀ k ≤ N, X k ω = y k} := by
      ext ω
      exact hiff _
    have e2 : (fun ω k => X' k ω) ⁻¹' ((Finset.range (N + 1)).restrict ⁻¹' {x}) =
        {ω | ∀ k ≤ N, X' k ω = y k} := by
      ext ω
      exact hiff _
    rw [e1, e2, h N y]
  refine IsProjectiveLimit.unique (P := fun I => (P.map fun ω k => X k ω).map I.restrict)
    (fun I => rfl) fun I => ?_
  dsimp only
  obtain ⟨N, hN⟩ : ∃ N, I ⊆ Finset.range (N + 1) :=
    ⟨I.sup id, fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  rw [← Finset.restrict₂_comp_restrict hN, ← Measure.map_map (Finset.measurable_restrict₂ hN)
    (Finset.measurable_restrict _), ← Measure.map_map (Finset.measurable_restrict₂ hN)
    (Finset.measurable_restrict _), hJ N]

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
  {W : Type*} [Fintype W] [DecidableEq W] (π : V → W) {ν : W → Measure (W → ℕ)}
  [∀ a, IsProbabilityMeasure (ν a)]

omit [∀ R, MeasurableSpace (P R)] in
/-- Generation one of the tree from `T` has generation vector the offspring vector of the root. -/
theorem generationVector_one (T : V) (ω : Sample P) :
    generationVector c 1 T ω = c T (ω [] T) := by
  rw [generationVector_succ]
  simp only [generationVector_zero]
  rw [sum_slots (g := fun S => Finsupp.single S (1 : ℕ))]
  exact (Finsupp.sum_congr fun S _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]).trans
    (Finsupp.sum_single _)

omit [∀ R, MeasurableSpace (P R)] in
/-- Generation `n + 1` counts the offspring vectors of the nodes of generation `n`. -/
theorem generationVector_succ_eq_sum (n : ℕ) (R₀ : V) (ω : Sample P) :
    generationVector c (n + 1) R₀ ω =
      ∑ u ∈ generation c n R₀ ω, c (typeAt R₀ u) (ω u (typeAt R₀ u)) := by
  rw [generationVector_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [generationVector_one]
  simp

omit [∀ R, MeasurableSpace (P R)] [Fintype W] in
/-- The number of addresses of class `a` in a finite set `t` is the `a`-entry of the class-count
vector of their types. -/
theorem card_subtype_class_eq (R₀ : V) (t : Finset (Address V)) (a : W) :
    Fintype.card {x : t // π (typeAt R₀ x.1) = a} =
      (∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π a := by
  rw [Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply, Fintype.card_subtype,
    Finset.card_filter, Finset.sum_coe_sort t (fun i => if π (typeAt R₀ i) = a then 1 else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finsupp.mapDomain_single, Finsupp.single_apply]

/-- **The class counts over a finite set of addresses**: if the class-count vector of the children
of a type-`T` node has law `ν (π T)`, then the sum of the class-count vectors of the children over a
finite set `t` of addresses has the law of the sum of `z a` independent draws from `ν a` over the
classes `a`, where `z a` is the number of addresses of `t` of class `a`. Here every `μ R` and every
`ν a` is a probability law. -/
theorem measure_sum_classCount_eq (hcc : ∀ T, Measurable fun x : P T => ⇑((c T x).mapDomain π))
    (hν : ∀ T, (μ T).map (fun x => ⇑((c T x).mapDomain π)) = ν (π T)) (R₀ : V)
    (t : Finset (Address V)) {z : W → ℕ}
    (hz : ∀ a, Fintype.card {x : t // π (typeAt R₀ x.1) = a} = z a) (y : W → ℕ) :
    markArrayLaw μ {ω | ∑ u ∈ t, ⇑((c (typeAt R₀ u) (ω u (typeAt R₀ u))).mapDomain π) = y} =
      Measure.infinitePi (fun j : W × ℕ => ν j.1)
        {ξ | (fun b => ∑ a, ∑ i ∈ range (z a), ξ (a, i) b) = y} := by
  set f : t → W := fun x => π (typeAt R₀ x.1) with hf
  let σ : (Σ a : W, Fin (z a)) ≃ t :=
    (Equiv.sigmaCongrRight fun a => (Fintype.equivFinOfCardEq (hz a)).symm).trans
      (Equiv.sigmaFiberEquiv f)
  have hσ : ∀ k, f (σ k) = k.1 := fun k => by
    simp only [σ, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
    exact ((Fintype.equivFinOfCardEq (hz k.1)).symm k.2).2
  set e : (Σ a : W, Fin (z a)) → Address V := fun k => (σ k).1 with he
  have he_inj : Function.Injective e := Subtype.val_injective.comp σ.injective
  have hS : MeasurableSet {w : (Σ a : W, Fin (z a)) → W → ℕ | ∑ k, w k = y} :=
    (measurableSet_singleton y).preimage (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
  -- the left side as a product over the classes
  have hL : markArrayLaw μ {ω | ∑ u ∈ t, ⇑((c (typeAt R₀ u) (ω u (typeAt R₀ u))).mapDomain π) = y}
      = Measure.infinitePi (fun k : (Σ a : W, Fin (z a)) => ν k.1)
          {w | ∑ k, w k = y} := by
    have hsum : ∀ ω : Sample P,
        ∑ u ∈ t, ⇑((c (typeAt R₀ u) (ω u (typeAt R₀ u))).mapDomain π) =
          ∑ k, ⇑((c (typeAt R₀ (e k)) (ω (e k) (typeAt R₀ (e k)))).mapDomain π) := fun ω => by
      rw [← Finset.sum_coe_sort t]
      exact (Equiv.sum_comp σ (fun x : t =>
        ⇑((c (typeAt R₀ x.1) (ω x.1 (typeAt R₀ x.1))).mapDomain π))).symm
    simp_rw [hsum]
    set G : ∀ k : (Σ a : W, Fin (z a)), (∀ R, P R) → W → ℕ := fun k x =>
      ⇑((c (typeAt R₀ (e k)) (x (typeAt R₀ (e k)))).mapDomain π) with hG
    have hGm : ∀ k, Measurable (G k) := fun k =>
      (hcc (typeAt R₀ (e k))).comp (measurable_pi_apply (typeAt R₀ (e k)))
    have hGν : ∀ k, (Measure.infinitePi μ).map (G k) = ν k.1 := fun k => by
      rw [show G k = (fun x : P (typeAt R₀ (e k)) => ⇑((c _ x).mapDomain π)) ∘
          (fun x : ∀ R, P R => x (typeAt R₀ (e k))) from rfl,
        ← Measure.map_map (hcc _) (measurable_pi_apply _), Measure.infinitePi_map_eval, hν]
      exact congrArg ν (hσ k)
    have hΦ : Measurable fun (ω : Sample P) (k : Σ a : W, Fin (z a)) => ω (e k) :=
      measurable_pi_lambda _ fun k => measurable_pi_apply (e k)
    have hΨ : Measurable fun (x : (Σ a : W, Fin (z a)) → ∀ R, P R) k => G k (x k) :=
      measurable_pi_lambda _ fun k => (hGm k).comp (measurable_pi_apply k)
    change markArrayLaw μ ((fun x k => G k (x k)) ∘ (fun ω k => ω (e k)) ⁻¹'
      {w | ∑ k, w k = y}) = _
    rw [← Measure.map_apply (hΨ.comp hΦ) hS, ← Measure.map_map hΨ hΦ, markArrayLaw,
      Measure.map_infinitePi_infinitePi_of_inj he_inj, Measure.infinitePi_map_pi _ hGm]
    simp_rw [hGν]
  rw [hL]
  set ι : (Σ a : W, Fin (z a)) → W × ℕ := fun k => (k.1, k.2.val) with hι
  have hι_inj : Function.Injective ι := fun k k' h => by
    obtain ⟨a, i⟩ := k
    obtain ⟨a', i'⟩ := k'
    simp only [hι, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
  have hset : {ξ : W × ℕ → W → ℕ | (fun b => ∑ a, ∑ i ∈ range (z a), ξ (a, i) b) = y} =
      (fun (ξ : W × ℕ → W → ℕ) k => ξ (ι k)) ⁻¹' {w | ∑ k, w k = y} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Fintype.sum_sigma]
    refine Eq.congr_left (funext fun b => ?_)
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range (fun i => ξ (a, i) b)]
  have hι' : Measurable fun (ξ : W × ℕ → W → ℕ) k => ξ (ι k) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (ι k)
  rw [hset, ← Measure.map_apply hι' hS, Measure.map_infinitePi_infinitePi_of_inj hι_inj]


omit [DecidableEq W] in
/-- **The class counts of the generations are a Markov chain**: if the class-count vector of the
children of a type-`T` node has law `ν (π T)`, the probability that the class-count vectors of the
first `n + 2` generations are `y 0, …, y (n + 1)` is the probability for the first `n + 1`, times
the probability that the children of `y n a` independent individuals of each class `a` (laws `ν a`)
number `y (n + 1)`. Here every `μ R` and every `ν a` is a probability law. -/
theorem measure_forall_classCount_eq_succ [Countable V] (hc : MeasurableChildren c)
    (hcc : ∀ T, Measurable fun x : P T => ⇑((c T x).mapDomain π))
    (hν : ∀ T, (μ T).map (fun x => ⇑((c T x).mapDomain π)) = ν (π T)) (R₀ : V) (n : ℕ)
    (y : ℕ → W → ℕ) :
    markArrayLaw μ {ω | ∀ k ≤ n + 1, ⇑((generationVector c k R₀ ω).mapDomain π) = y k} =
      Measure.infinitePi (fun j : W × ℕ => ν j.1)
          {ξ | (fun b => ∑ a, ∑ i ∈ range (y n a), ξ (a, i) b) = y (n + 1)} *
        markArrayLaw μ {ω | ∀ k ≤ n, ⇑((generationVector c k R₀ ω).mapDomain π) = y k} := by
  classical
  set Y : ℕ → Sample P → W → ℕ := fun k ω => ⇑((generationVector c k R₀ ω).mapDomain π)
    with hY
  have hYm : ∀ k b, MeasurableSet[filtration k] {ω | Y k ω = b} := fun k b =>
    measurableSet_comp_generation_eq hc k R₀
      (fun t => ⇑((∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π)) b
  set E : Set (Sample P) := {ω | ∀ k ≤ n, Y k ω = y k} with hE
  have hEm : ∀ m, n ≤ m → MeasurableSet[filtration m] E := fun m hm => by
    rw [hE, Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun hk => filtration.mono (hk.trans hm) _ (hYm k (y k))
  -- the next class counts as a function of the generation and the subtree samples
  set h : Address V → ({u : Address V | u.length = n} → Sample P) → W → ℕ := fun u η =>
    if hu : u.length = n then ⇑((c (typeAt R₀ u) (η ⟨u, hu⟩ [] (typeAt R₀ u))).mapDomain π)
    else 0 with hh
  have hhm : ∀ u, Measurable (h u) := fun u => by
    by_cases hu : u.length = n
    · simp only [hh, dif_pos hu]
      exact (hcc _).comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp
        (measurable_pi_apply (⟨u, hu⟩ : {u : Address V | u.length = n}))))
    · simp only [hh, dif_neg hu]
      exact measurable_const
  set F : Finset (Address V) → ({u : Address V | u.length = n} → Sample P) → ℝ≥0∞ :=
    fun t η => {w : W → ℕ | w = y (n + 1)}.indicator 1 (∑ u ∈ t, h u η) with hF
  have hFm : ∀ t, Measurable (F t) := fun t =>
    (measurable_one.indicator (measurableSet_singleton _)).comp
      (Finset.measurable_sum _ fun u _ => hhm u)
  have hhω : ∀ ω (ω' : Sample P), ∀ u ∈ generation c n R₀ ω,
      h u (subtreeSamples {u | u.length = n} ω') =
        ⇑((c (typeAt R₀ u) (ω' u (typeAt R₀ u))).mapDomain π) := fun ω ω' u hu => by
    have hl : u.length = n := (mem_generation.1 hu).1
    simp [hh, dif_pos hl, subtreeSamples]
  have hYs : ∀ ω, Y (n + 1) ω =
      ∑ u ∈ generation c n R₀ ω, ⇑((c (typeAt R₀ u) (ω u (typeAt R₀ u))).mapDomain π) :=
    fun ω => by
      simp only [hY, generationVector_succ_eq_sum, Finsupp.mapDomain_finsetSum,
        Finsupp.coe_finsetSum]
  have hA : MeasurableSet {ω : Sample P | ∀ k ≤ n + 1, Y k ω = y k} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => filtration.le k _ (hYm k (y k))
  have h1 : markArrayLaw μ {ω | ∀ k ≤ n + 1, Y k ω = y k} =
      ∫⁻ ω, E.indicator 1 ω * F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω)
        ∂markArrayLaw μ := by
    rw [← lintegral_indicator_one hA]
    refine lintegral_congr fun ω => ?_
    have hFω : F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω) =
        {w : W → ℕ | w = y (n + 1)}.indicator 1 (Y (n + 1) ω) := by
      change {w : W → ℕ | w = y (n + 1)}.indicator 1
        (∑ u ∈ generation c n R₀ ω, h u (subtreeSamples {u | u.length = n} ω)) = _
      rw [Finset.sum_congr rfl fun u hu => hhω ω ω u hu, ← hYs]
    rw [hFω]
    have hiff : (∀ k ≤ n + 1, Y k ω = y k) ↔ ω ∈ E ∧ Y (n + 1) ω = y (n + 1) := by
      simp only [hE, Set.mem_ofPred_eq]
      constructor
      · intro h'
        exact ⟨fun k hk => h' k (hk.trans n.le_succ), h' (n + 1) le_rfl⟩
      · rintro ⟨h', h''⟩ k hk
        rcases Nat.lt_or_eq_of_le hk with hk | rfl
        · exact h' k (Nat.lt_succ_iff.1 hk)
        · exact h''
    by_cases h' : ∀ k ≤ n + 1, Y k ω = y k
    · obtain ⟨hE', hS'⟩ := hiff.1 h'
      rw [Set.indicator_of_mem (show ω ∈ {ω | ∀ k ≤ n + 1, Y k ω = y k} from h'),
        Set.indicator_of_mem hE', Set.indicator_of_mem (show Y (n + 1) ω ∈
          {w : W → ℕ | w = y (n + 1)} from hS')]
      simp
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∀ k ≤ n + 1, Y k ω = y k} from h')]
      by_cases hE' : ω ∈ E
      · have hS' : Y (n + 1) ω ∉ {w : W → ℕ | w = y (n + 1)} := fun hS' =>
          h' (hiff.2 ⟨hE', hS'⟩)
        rw [Set.indicator_of_notMem hS', mul_zero]
      · simp [Set.indicator_of_notMem hE']
  have hg : Measurable[filtration n] (E.indicator (1 : Sample P → ℝ≥0∞)) :=
    Measurable.indicator (@measurable_const _ _ _ (filtration n) _) (hEm n le_rfl)
  have hin : ∀ ω, ∫⁻ ω', F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω')
      ∂markArrayLaw μ = Measure.infinitePi (fun j : W × ℕ => ν j.1)
        {ξ | (fun b => ∑ a, ∑ i ∈ range (Y n ω a), ξ (a, i) b) = y (n + 1)} := fun ω => by
    have hset : ∀ ω' : Sample P, F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω')
        = {ω' : Sample P | ∑ u ∈ generation c n R₀ ω,
          ⇑((c (typeAt R₀ u) (ω' u (typeAt R₀ u))).mapDomain π) = y (n + 1)}.indicator 1 ω' :=
      fun ω' => by
        change {w : W → ℕ | w = y (n + 1)}.indicator 1
          (∑ u ∈ generation c n R₀ ω, h u (subtreeSamples {u | u.length = n} ω')) = _
        rw [Finset.sum_congr rfl fun u hu => hhω ω ω' u hu]
        rfl
    have hmeas : MeasurableSet {ω' : Sample P | ∑ u ∈ generation c n R₀ ω,
        ⇑((c (typeAt R₀ u) (ω' u (typeAt R₀ u))).mapDomain π) = y (n + 1)} :=
      (measurableSet_singleton _).preimage (Finset.measurable_sum _ fun u _ =>
        (hcc _).comp ((measurable_pi_apply _).comp (measurable_pi_apply u)))
    rw [lintegral_congr hset, lintegral_indicator_one hmeas]
    exact measure_sum_classCount_eq μ π hcc hν R₀ _
      (fun a => card_subtype_class_eq π R₀ _ a) _
  rw [h1, lintegral_mul_comp_generation_subtreeSamples μ hc n R₀ hg hFm]
  have h2 : ∀ ω, E.indicator 1 ω * ∫⁻ ω', F (generation c n R₀ ω)
      (subtreeSamples {u | u.length = n} ω') ∂markArrayLaw μ = E.indicator 1 ω *
        Measure.infinitePi (fun j : W × ℕ => ν j.1)
          {ξ | (fun b => ∑ a, ∑ i ∈ range (y n a), ξ (a, i) b) = y (n + 1)} := fun ω => by
    by_cases hω : ω ∈ E
    · rw [hin, show Y n ω = y n from hω n le_rfl]
    · simp [Set.indicator_of_notMem hω]
  rw [lintegral_congr h2, lintegral_mul_const _ (hg.mono (filtration.le n) le_rfl),
    lintegral_indicator_one (filtration.le n _ (hEm n le_rfl)), mul_comm]

end MarkedGaltonWatson

namespace MultitypeGaltonWatson

variable {W : Type*} [Fintype W] (ν : W → Measure (W → ℕ)) [∀ a, IsProbabilityMeasure (ν a)]

/-- **The generation vectors of a finite-type process are a Markov chain**: the probability that
the first `n + 2` generation vectors are `y 0, …, y (n + 1)` is the probability that the first
`n + 1` are `y 0, …, y n`, times the probability that the children of `y n a` independent
individuals of each type `a` (offspring laws `ν a`) number `y (n + 1)`. -/
theorem measure_forall_generationVector_eq_succ (z₀ : W → ℕ) (n : ℕ) (y : ℕ → W → ℕ) :
    offspringArrayLaw ν {ω | ∀ k ≤ n + 1, generationVector z₀ k ω = y k} =
      Measure.infinitePi (fun j : W × ℕ => ν j.1)
          {ξ | (fun b => ∑ a, ∑ i ∈ range (y n a), ξ (a, i) b) = y (n + 1)} *
        offspringArrayLaw ν {ω | ∀ k ≤ n, generationVector z₀ k ω = y k} := by
  set S : (W → ℕ) → Set (W × ℕ → W → ℕ) := fun z =>
    {ξ | (fun b => ∑ a, ∑ i ∈ range (z a), ξ (a, i) b) = y (n + 1)} with hSdef
  have hSm : ∀ z, MeasurableSet (S z) := fun z =>
    (measurableSet_singleton _).preimage (measurable_pi_lambda _ fun b =>
      Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply b).comp (measurable_pi_apply (a, i)))
  set E : Set (ℕ → W × ℕ → W → ℕ) := {ω | ∀ k ≤ n, generationVector z₀ k ω = y k} with hE
  have hEm : MeasurableSet[filtration n] E := by
    rw [hE, Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun hk => ?_
    exact ((measurable_generationVector_filtration z₀ k).mono (filtration.mono hk) le_rfl)
      (measurableSet_singleton (y k))
  have hA : MeasurableSet {ω : ℕ → W × ℕ → W → ℕ | ∀ k ≤ n + 1, generationVector z₀ k ω = y k} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      (measurable_generationVector z₀ k) (measurableSet_singleton (y k))
  have h1 : offspringArrayLaw ν {ω | ∀ k ≤ n + 1, generationVector z₀ k ω = y k} =
      ∫⁻ ω, E.indicator 1 ω * (S (generationVector z₀ n ω)).indicator 1 (ω n)
        ∂offspringArrayLaw ν := by
    rw [← lintegral_indicator_one hA]
    refine lintegral_congr fun ω => ?_
    have hiff : (∀ k ≤ n + 1, generationVector z₀ k ω = y k) ↔
        ω ∈ E ∧ ω n ∈ S (generationVector z₀ n ω) := by
      simp only [hE, hSdef, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨fun k hk => h k (hk.trans n.le_succ), by
          rw [← h (n + 1) le_rfl]; rfl⟩
      · rintro ⟨h, h'⟩ k hk
        rcases Nat.lt_or_eq_of_le hk with hk | rfl
        · exact h k (Nat.lt_succ_iff.1 hk)
        · rw [← h']; rfl
    by_cases h : ∀ k ≤ n + 1, generationVector z₀ k ω = y k
    · obtain ⟨hE', hS'⟩ := hiff.1 h
      simp [Set.indicator_of_mem (show ω ∈ {ω | ∀ k ≤ n + 1, generationVector z₀ k ω = y k}
        from h), Set.indicator_of_mem hE', Set.indicator_of_mem hS']
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∀ k ≤ n + 1, generationVector z₀ k ω = y k}
        from h)]
      by_cases hE' : ω ∈ E
      · have hS' : ω n ∉ S (generationVector z₀ n ω) := fun hS' => h (hiff.2 ⟨hE', hS'⟩)
        simp [Set.indicator_of_notMem hS']
      · simp [Set.indicator_of_notMem hE']
  have hT : ∀ b, MeasurableSet[filtration n] {ω | generationVector z₀ n ω = b} := fun b =>
    (measurable_generationVector_filtration z₀ n) (measurableSet_singleton b)
  have hg : Measurable[filtration n] (E.indicator (1 : (ℕ → W × ℕ → W → ℕ) → ℝ≥0∞)) :=
    Measurable.indicator (@measurable_const _ _ _ (filtration n) _) hEm
  rw [h1, lintegral_mul_comp_eq_of_indep (filtration.le n) (measurable_pi_apply n)
    (indep_filtration_row ν n) hT hg (F := fun z ξ => (S z).indicator 1 ξ)
    fun z => measurable_one.indicator (hSm z)]
  have hin : ∀ z, ∫⁻ ω', (S z).indicator 1 (ω' n) ∂offspringArrayLaw ν =
      Measure.infinitePi (fun j : W × ℕ => ν j.1) (S z) := fun z => by
    rw [← lintegral_map (measurable_one.indicator (hSm z)) (measurable_pi_apply n),
      offspringArrayLaw, Measure.infinitePi_map_eval, lintegral_indicator_one (hSm z)]
  have h2 : ∀ ω, E.indicator 1 ω * ∫⁻ ω', (S (generationVector z₀ n ω)).indicator 1 (ω' n)
      ∂offspringArrayLaw ν = E.indicator 1 ω * Measure.infinitePi (fun j : W × ℕ => ν j.1)
        (S (y n)) := fun ω => by
    by_cases hω : ω ∈ E
    · rw [hin, show generationVector z₀ n ω = y n from hω n le_rfl]
    · simp [Set.indicator_of_notMem hω]
  rw [lintegral_congr h2, lintegral_mul_const _ (hg.mono (filtration.le n) le_rfl),
    lintegral_indicator_one (filtration.le n _ hEm), mul_comm]

end MultitypeGaltonWatson

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
  {W : Type*} [Fintype W] [DecidableEq W] (π : V → W) {ν : W → Measure (W → ℕ)}
  [∀ a, IsProbabilityMeasure (ν a)]

/-- **Lumping in law, path by path**: if the class-count vector of the children of a type-`T` node
has law `ν (π T)`, the class-count vectors of the first `n + 1` generations of the tree from `R₀`
take the values `y 0, …, y n` with the probability that the generation vectors of the finite-type
process with offspring laws `ν`, started from one individual of class `π R₀`, do. Here every `μ R`
and every `ν a` is a probability law. -/
theorem measure_forall_classCount_eq [Countable V] (hc : MeasurableChildren c)
    (hcc : ∀ T, Measurable fun x : P T => ⇑((c T x).mapDomain π))
    (hν : ∀ T, (μ T).map (fun x => ⇑((c T x).mapDomain π)) = ν (π T)) (R₀ : V) (n : ℕ)
    (y : ℕ → W → ℕ) :
    markArrayLaw μ {ω | ∀ k ≤ n, ⇑((generationVector c k R₀ ω).mapDomain π) = y k} =
      MultitypeGaltonWatson.offspringArrayLaw ν {ω | ∀ k ≤ n,
        MultitypeGaltonWatson.generationVector (Pi.single (π R₀) 1) k ω = y k} := by
  classical
  induction n with
  | zero =>
    have h0 : ∀ ω : Sample P, ⇑((generationVector c 0 R₀ ω).mapDomain π) =
        (Pi.single (π R₀) 1 : W → ℕ) := fun ω => by
      rw [generationVector_zero, Finsupp.mapDomain_single, Finsupp.single_eq_pi_single]
    simp only [Nat.le_zero, forall_eq, h0, MultitypeGaltonWatson.generationVector_zero]
    by_cases hy : (Pi.single (π R₀) 1 : W → ℕ) = y 0
    · simp [hy]
    · simp [hy]
  | succ n ih =>
    rw [measure_forall_classCount_eq_succ μ π hc hcc hν R₀ n y, ih,
      MultitypeGaltonWatson.measure_forall_generationVector_eq_succ]

/-- **Lumping in law**: if the class-count vector of the children of a type-`T` node has law
`ν (π T)`, the sequence of class-count vectors of the generations of the tree from `R₀` has the law
of the sequence of generation vectors of the finite-type process with offspring laws `ν`, started
from one individual of class `π R₀`. Here every `μ R` and every `ν a` is a probability law. -/
theorem map_classCount_generationVector_eq [Countable V] (hc : MeasurableChildren c)
    (hcc : ∀ T, Measurable fun x : P T => ⇑((c T x).mapDomain π))
    (hν : ∀ T, (μ T).map (fun x => ⇑((c T x).mapDomain π)) = ν (π T)) (R₀ : V) :
    (markArrayLaw μ).map (fun ω k => ⇑((generationVector c k R₀ ω).mapDomain π)) =
      (MultitypeGaltonWatson.offspringArrayLaw ν).map
        (fun ω k => MultitypeGaltonWatson.generationVector (Pi.single (π R₀) 1) k ω) :=
  ProbabilityTheory.map_eq_map_of_measure_forall_le_eq
    (fun k => measurable_to_countable' fun b => filtration.le k _
      (measurableSet_comp_generation_eq hc k R₀
        (fun t => ⇑((∑ u ∈ t, Finsupp.single (typeAt R₀ u) 1).mapDomain π)) b))
    (fun k => MultitypeGaltonWatson.measurable_generationVector _ k)
    (measure_forall_classCount_eq μ π hc hcc hν R₀)

end MarkedGaltonWatson

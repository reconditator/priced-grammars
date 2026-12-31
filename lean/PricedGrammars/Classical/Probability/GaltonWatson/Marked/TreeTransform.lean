/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Multiplicative
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Probability.Independence.InfinitePi
import PricedGrammars.Classical.MeasureTheory.SigmaMeasurable
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The tree law of the marks conditioned by a fixed point

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types and
measurable children counts, let `s ≤ 1` be a fixed point of the tree system and let `μ'` be mark
laws with `s R • μ' R = ∏_S s(S)^{c R x S} · μ R` at every type with `s R > 0` (at such a type the
density `∏_S s(S)^{c R x S} / s R` has mean one). This module proves that the law of the labelled
tree under `μ'` is the law of the labelled tree under `μ` with density `F / s R` (where `s R > 0`),
`F` the limit of the product martingale of `s` (`MarkedGaltonWatson.prodGenerationLimit`): an
identity of two laws on the space of labelled trees, checked on the square cylinders, which
determine a finite measure. It also proves that a process whose marks of types in a set `A` have,
almost surely, no child outside `A` is, from a root in `A`, the process on `A` (children outside `A`
dropped), read over all types.

## Main definitions

* `MarkedGaltonWatson.restrictChildren` — the children on a set `A` of types.
* `MarkedGaltonWatson.restrictSample` — the sample read at the addresses and types of `A`.
* `MarkedGaltonWatson.extendTree` — a labelled tree over the types of `A` read over all types.

## Main results

Throughout: countably many types, measurable children counts, probability mark laws.

* `MarkedGaltonWatson.smul_treeLaw_eq_map_withDensity` — for a fixed point `s ≤ 1` and marks
  `μ'` as above, `s R • treeLaw c μ' R` is the image under the tree map of the law of the sample
  under `μ` with density `prodGenerationLimit c s R`; for every type `R`.
* `MarkedGaltonWatson.lintegral_prod_indicator_tree_mul_prod_generation` — the finite-depth form:
  for a cylinder at addresses of depth `< n`, `s R` times its probability under `μ'` is its
  expectation under `μ` weighted by `∏_{u ∈ generation n} s (type u)`.
* `MarkedGaltonWatson.map_extendTree_treeLaw` — if every mark of a type of `A` has almost surely
  no child outside `A`, then from a root in `A` the tree law of the process on `A`, read over all
  types, is the tree law of the process.
* `MarkedGaltonWatson.measurePreserving_restrictSample` — the sample read on `A` has the law of
  the sample of the process on `A`.

## Modeling decisions

* The hypothesis on `μ'` is asked only where `s R > 0`; where `s R = 0` the fixed-point equation
  forces the density to vanish almost everywhere (`MarkedGaltonWatson.smul_eq_withDensity_of_pos`),
  so `μ'` is unconstrained there and the identity holds at every type, both sides being zero at a
  type with `s R = 0`.
* The identity is stated as `s R • (law under μ') = (image of μ with density F)`, with no division;
  where `s R > 0` it reads as density `F / s R`.
* The process on `A` has the marks of the types of `A` and drops every child outside `A`;
  `MarkedGaltonWatson.extendTree` reads its trees over `V`, with `none` at every address that
  leaves `A`.

## Scope

* Only the conditioning by a fixed point of the unweighted tree system is treated; the weighted
  tree systems are not.
* The laws are compared on the labelled trees (types and marks at the nodes), not on the whole
  sample: off the tree the marks under `μ'` keep the laws `μ'`.

## References

* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972.

## Tags

branching process, Doob transform, fixed point, multiplicative martingale, conditioned tree
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} {c : ∀ R, P R → V →₀ ℕ}

/-! ### Cylinder weights of the labelled tree, split at the root -/

open Classical in
/-- **A cylinder weight of the labelled tree, split at the root**: the product over a finite set
`I` of addresses of the indicators `𝟙_{C u}` at the tree from `R` is a factor read from the root's
mark (the root's own indicator and the indicators of the addresses below absent children) times
the product over the root's child slots `x` of the cylinder weights of the subtree at `x`, at the
addresses `v` with `x :: v ∈ I`. -/
theorem prod_indicator_tree_eq (I : Finset (Address V)) (C : Address V → Set (Option (Σ R, P R)))
    (R : V) (ω : Sample P) :
    ∏ u ∈ I, (C u).indicator (1 : Option (Σ R, P R) → ℝ≥0∞) (tree c R ω u) =
      (∏ u ∈ I, if hu : u = [] then (C []).indicator 1 (some ⟨R, ω [] R⟩)
        else if u.head hu ∈ slots (c R (ω [] R)) then 1 else (C u).indicator 1 none) *
      ∏ x ∈ slots (c R (ω [] R)), ∏ v ∈ I.preimage (x :: ·) List.cons_injective.injOn,
        (C (x :: v)).indicator 1 (tree c x.1 (shift [x] ω) v) := by
  set g : Address V → ℝ≥0∞ := fun u => if hu : u = [] then 1
    else if u.head hu ∈ slots (c R (ω [] R)) then
      (C u).indicator 1 (tree c (u.head hu).1 (shift [u.head hu] ω) u.tail) else 1 with hg
  have hsplit : ∀ u ∈ I, (C u).indicator (1 : Option (Σ R, P R) → ℝ≥0∞) (tree c R ω u) =
      (if hu : u = [] then (C []).indicator 1 (some ⟨R, ω [] R⟩)
        else if u.head hu ∈ slots (c R (ω [] R)) then 1 else (C u).indicator 1 none) * g u := by
    rintro (_ | ⟨⟨S, i⟩, v⟩) _
    · simp [hg]
    · by_cases hx : (S, i) ∈ slots (c R (ω [] R))
      · have hx' : i < c R (ω [] R) S := mem_slots.1 hx
        simp [hg, hx, tree_cons, hx']
      · have hx' : ¬ i < c R (ω [] R) S := fun h => hx (mem_slots.2 h)
        simp [hg, hx, tree_cons, hx']
  rw [prod_congr rfl hsplit, prod_mul_distrib]
  congr 1
  set K := (slots (c R (ω [] R))).sigma fun x => I.preimage (x :: ·) List.cons_injective.injOn
  have hinj : Set.InjOn (fun p : (Σ _ : V × ℕ, Address V) => p.1 :: p.2) K := by
    rintro ⟨x, v⟩ _ ⟨x', v'⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  calc ∏ u ∈ I, g u = ∏ u ∈ K.image fun p => p.1 :: p.2, g u := by
        refine (prod_subset ?_ ?_).symm
        · intro u hu
          obtain ⟨⟨x, v⟩, hp, rfl⟩ := mem_image.1 hu
          simp only [K, mem_sigma, mem_preimage] at hp
          exact hp.2
        · rintro (_ | ⟨x, v⟩) hu hnot
          · simp [hg]
          · have hx : x ∉ slots (c R (ω [] R)) := fun hx => hnot (mem_image.2
              ⟨⟨x, v⟩, mem_sigma.2 ⟨hx, mem_preimage.2 hu⟩, rfl⟩)
            have hx' : ¬ x.2 < c R (ω [] R) x.1 := fun h => hx (mem_slots.2 h)
            simp [hg, hx']
    _ = ∏ p ∈ K, g (p.1 :: p.2) := prod_image hinj
    _ = ∏ p ∈ K, (C (p.1 :: p.2)).indicator 1 (tree c p.1.1 (shift [p.1] ω) p.2) := by
        refine prod_congr rfl fun p hp => ?_
        simp only [K, mem_sigma] at hp
        simp [hg, mem_slots.1 hp.1]
    _ = _ := by
        rw [prod_sigma']

/-! ### The tree law of the marks conditioned by a fixed point -/

section Transform

variable [∀ R, MeasurableSpace (P R)] (μ μ' : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
  [∀ R, IsProbabilityMeasure (μ' R)] {s : V → ℝ≥0∞}

/-- A cylinder weight of the labelled tree is measurable. -/
theorem measurable_prod_indicator_tree (hc : MeasurableChildren c) (I : Finset (Address V))
    {C : Address V → Set (Option (Σ R, P R))} (hC : ∀ u, MeasurableSet (C u)) (R : V) :
    Measurable fun ω : Sample P =>
      ∏ u ∈ I, (C u).indicator (1 : Option (Σ R, P R) → ℝ≥0∞) (tree c R ω u) :=
  Finset.measurable_prod _ fun u _ =>
    (measurable_one.indicator (hC u)).comp ((measurable_pi_apply u).comp (measurable_tree hc R))

omit [∀ R, IsProbabilityMeasure (μ R)] [∀ R, IsProbabilityMeasure (μ' R)] in
/-- At a fixed point `s` of the tree system, the identity `s R • μ' R = ∏_S s(S)^{c R x S} · μ R`
asked at the types where `s > 0` holds at every type: where `s R = 0` the density vanishes almost
everywhere. -/
theorem smul_eq_withDensity_of_pos [Countable V] (hc : MeasurableChildren c)
    (hfix : weightedGenFun c μ 1 s = s)
    (hμ' : ∀ R, 0 < s R → s R • μ' R = (μ R).withDensity fun x => (c R x).prod fun S k => s S ^ k)
    (R : V) : s R • μ' R = (μ R).withDensity fun x => (c R x).prod fun S k => s S ^ k := by
  rcases (zero_le (a := s R)).eq_or_lt with h | h
  · rw [← h, zero_smul]
    have h0 : ∫⁻ x, (c R x).prod (fun S k => s S ^ k) ∂μ R = 0 := by
      have h1 := congrFun hfix R
      rw [weightedGenFun_apply] at h1
      simpa only [Pi.one_apply, one_mul, ← h] using h1
    rw [lintegral_eq_zero_iff (measurable_finsuppProd_pow hc R s)] at h0
    rw [withDensity_congr_ae h0, withDensity_zero]
  · exact hμ' R h

open Classical in
/-- **The cylinder identity**: for marks `μ'` with `s R • μ' R = ∏_S s(S)^{c R x S} · μ R` and a
cylinder weight at addresses of depth `< n`, the mean of the weight under `μ'`, times `s R`, is the
mean under `μ` of the weight times the product of `s` over generation `n`. -/
theorem lintegral_prod_indicator_tree_mul_prod_generation [Countable V]
    (hc : MeasurableChildren c)
    (hμ' : ∀ R, s R • μ' R = (μ R).withDensity fun x => (c R x).prod fun S k => s S ^ k)
    (n : ℕ) (R : V) (I : Finset (Address V)) {C : Address V → Set (Option (Σ R, P R))}
    (hC : ∀ u, MeasurableSet (C u)) (hI : ∀ u ∈ I, u.length < n) :
    ∫⁻ ω, (∏ u ∈ I, (C u).indicator 1 (tree c R ω u)) *
        ∏ u ∈ generation c n R ω, s (typeAt R u) ∂markArrayLaw μ =
      s R * ∫⁻ ω, ∏ u ∈ I, (C u).indicator 1 (tree c R ω u) ∂markArrayLaw μ' := by
  induction n generalizing R I C with
  | zero =>
    have hI0 : I = ∅ := eq_empty_of_forall_notMem fun u hu => Nat.not_lt_zero _ (hI u hu)
    subst hI0
    simp
  | succ n ih =>
    set Ix : V × ℕ → Finset (Address V) := fun x => I.preimage (x :: ·)
      List.cons_injective.injOn with hIx_def
    set G : V × ℕ → Sample P → ℝ≥0∞ := fun x ω' =>
      ∏ v ∈ Ix x, (C (x :: v)).indicator 1 (tree c x.1 ω' v) with hG
    set W : (V →₀ ℕ) → P R → ℝ≥0∞ := fun f y => ∏ u ∈ I, if hu : u = [] then
      (C []).indicator 1 (some ⟨R, y⟩) else if u.head hu ∈ slots f then 1
        else (C u).indicator 1 none with hW_def
    have hWf : ∀ f, Measurable (W f) := fun f => Finset.measurable_prod _ fun u _ => by
      by_cases hu : u = []
      · subst hu
        simp only [dif_pos]
        exact (measurable_one.indicator (hC [])).comp (measurable_some.comp (measurable_sigmaMk R))
      · simp only [dif_neg hu]
        exact measurable_const
    have hW : Measurable fun y : P R => W (c R y) y :=
      measurable_apply_of_measurableSet_eq measurable_id (hc.measurableSet_eq R id) (F := W) hWf
    have hGm : ∀ x, Measurable (G x) := fun x =>
      measurable_prod_indicator_tree hc (Ix x) (fun v => hC _) x.1
    have hMm : ∀ x : V × ℕ,
        Measurable fun ω' => ∏ v ∈ generation c n x.1 ω', s (typeAt x.1 v) := fun x =>
      measurable_prod_generation hc n x.1 fun _ => measurable_const
    have hIx : ∀ x, ∀ v ∈ Ix x, v.length < n := fun x v hv => by
      have h := hI _ (mem_preimage.1 hv)
      simp only [List.length_cons] at h
      omega
    have hstep : ∀ x : V × ℕ, ∫⁻ ω', G x ω' * ∏ v ∈ generation c n x.1 ω', s (typeAt x.1 v)
        ∂markArrayLaw μ = s x.1 * ∫⁻ ω', G x ω' ∂markArrayLaw μ' := fun x =>
      ih x.1 (Ix x) (fun v => hC _) (hIx x)
    have hK : ∀ K : V × ℕ → ℝ≥0∞,
        Measurable fun y : P R => W (c R y) y * ∏ x ∈ slots (c R y), K x := fun K =>
      measurable_apply_of_measurableSet_eq measurable_id (hc.measurableSet_eq R id)
        (F := fun f y => W f y * ∏ x ∈ slots f, K x) fun f => (hWf f).mul measurable_const
    calc ∫⁻ ω, (∏ u ∈ I, (C u).indicator 1 (tree c R ω u)) *
          ∏ u ∈ generation c (n + 1) R ω, s (typeAt R u) ∂markArrayLaw μ
        = ∫⁻ ω, W (c R (ω [] R)) (ω [] R) * ∏ x ∈ slots (c R (ω [] R)),
            G x (shift [x] ω) * ∏ v ∈ generation c n x.1 (shift [x] ω), s (typeAt x.1 v)
            ∂markArrayLaw μ := by
          refine lintegral_congr fun ω => ?_
          rw [prod_indicator_tree_eq, prod_generation_succ, mul_assoc, ← prod_mul_distrib]
          rfl
      _ = ∫⁻ y, W (c R y) y * ∏ x ∈ slots (c R y), (s x.1 * ∫⁻ ω', G x ω' ∂markArrayLaw μ')
            ∂μ R := by
          rw [lintegral_mul_prod_slots μ hc R hW
            (f := fun x ω' => G x ω' * ∏ v ∈ generation c n x.1 ω', s (typeAt x.1 v))
            fun x => (hGm x).mul (hMm x)]
          simp_rw [hstep]
      _ = ∫⁻ y, (c R y).prod (fun S k => s S ^ k) *
            (W (c R y) y * ∏ x ∈ slots (c R y), ∫⁻ ω', G x ω' ∂markArrayLaw μ') ∂μ R := by
          refine lintegral_congr fun y => ?_
          rw [prod_mul_distrib, ← prod_slots (c R y) s]
          ring
      _ = ∫⁻ y, W (c R y) y * ∏ x ∈ slots (c R y), ∫⁻ ω', G x ω' ∂markArrayLaw μ'
            ∂(μ R).withDensity fun x => (c R x).prod fun S k => s S ^ k := by
          rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_finsuppProd_pow hc R s) (hK _)]
          rfl
      _ = s R * ∫⁻ y, W (c R y) y * ∏ x ∈ slots (c R y), ∫⁻ ω', G x ω' ∂markArrayLaw μ'
            ∂μ' R := by
          rw [← hμ' R, lintegral_smul_measure]
          rfl
      _ = s R * ∫⁻ ω, ∏ u ∈ I, (C u).indicator 1 (tree c R ω u) ∂markArrayLaw μ' := by
          congr 1
          rw [← lintegral_mul_prod_slots μ' hc R hW (f := G) hGm]
          refine lintegral_congr fun ω => ?_
          rw [prod_indicator_tree_eq]

/-- **The tree law of the marks conditioned by a fixed point**: let `s ≤ 1` be a fixed point of the
tree system of `(c, μ)` and let the marks `μ'` satisfy `s R • μ' R = ∏_S s(S)^{c R x S} · μ R` at
every type with `s R > 0`. Then the law of the labelled tree from `R` under `μ'`, times `s R`, is
the image of the law of the sample under `μ` with density the limit `F` of the product martingale:
the tree law of `μ'` is the tree law of `μ` with density `F / s R` where `s R > 0`. -/
theorem smul_treeLaw_eq_map_withDensity [Countable V] (hc : MeasurableChildren c)
    (hs : ∀ S, s S ≤ 1) (hfix : weightedGenFun c μ 1 s = s)
    (hμ' : ∀ R, 0 < s R → s R • μ' R = (μ R).withDensity fun x => (c R x).prod fun S k => s S ^ k)
    (R : V) :
    s R • treeLaw c μ' R =
      ((markArrayLaw μ).withDensity (prodGenerationLimit c s R)).map (tree c R) := by
  have hμ'' := smul_eq_withDensity_of_pos μ μ' hc hfix hμ'
  have hF := measurable_prodGenerationLimit (P := P) (s := s) hc R
  have hT := measurable_tree (P := P) hc R
  have : IsFiniteMeasure ((markArrayLaw μ).withDensity (prodGenerationLimit c s R)) :=
    isFiniteMeasure_withDensity (by
      rw [lintegral_prodGenerationLimit μ hc hs hfix R]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hs R))
  have key : ∀ (I : Finset (Address V)) (t : Address V → Set (Option (Σ R, P R))),
      (∀ u, MeasurableSet (t u)) →
      ((markArrayLaw μ).withDensity (prodGenerationLimit c s R)).map (tree c R)
          ((I : Set (Address V)).pi t) =
        (s R • treeLaw c μ' R) ((I : Set (Address V)).pi t) := by
    intro I t ht
    have hS : MeasurableSet ((I : Set (Address V)).pi t) :=
      MeasurableSet.pi I.countable_toSet fun u _ => ht u
    set w : Sample P → ℝ≥0∞ := fun ω =>
      ∏ u ∈ I, (t u).indicator (1 : Option (Σ R, P R) → ℝ≥0∞) (tree c R ω u) with hw
    have hwm : Measurable w := measurable_prod_indicator_tree hc I ht R
    have hw1 : ∀ ω, w ω ≤ 1 := fun ω => prod_le_one' fun u _ =>
      Set.indicator_le_self' (fun _ _ => zero_le) _ |>.trans (by simp)
    have hind : (tree c R ⁻¹' (I : Set (Address V)).pi t).indicator 1 = w := by
      funext ω
      exact Set.indicator_pi_one_apply I t (tree c R ω)
    rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), Measure.smul_apply, treeLaw,
      Measure.map_apply hT hS, smul_eq_mul, ← lintegral_indicator (hT hS),
      ← lintegral_indicator_one (hT hS)]
    have e1 : (tree c R ⁻¹' (I : Set (Address V)).pi t).indicator (prodGenerationLimit c s R) =
        fun ω => w ω * prodGenerationLimit c s R ω := by
      funext ω
      classical
      rw [← hind, Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp
    rw [e1, hind]
    set N := I.sup List.length + 1
    have hlim : Tendsto (fun m => ∫⁻ ω, w ω * ∏ u ∈ generation c m R ω, s (typeAt R u)
        ∂markArrayLaw μ) atTop (𝓝 (∫⁻ ω, w ω * prodGenerationLimit c s R ω ∂markArrayLaw μ)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ => 1)
        (fun m => hwm.mul (measurable_prod_generation hc m R fun _ => measurable_const))
        (fun m => ae_of_all _ fun ω => mul_le_one' (hw1 ω) (prod_le_one' fun _ _ => hs _))
        (by simp)
        (by
          filter_upwards [ae_tendsto_prodGenerationLimit μ hc hs hfix R] with ω h
          exact ENNReal.Tendsto.const_mul h
            (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hw1 ω))))
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (lintegral_prod_indicator_tree_mul_prod_generation μ μ' hc hμ'' m R I ht
      fun u hu => lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup hu)) hm).symm
  refine (ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => MeasurableSet.univ) ?_ ?_).symm
  · rintro S ⟨I, t, ht, rfl⟩
    exact key I t fun u => ht u (Set.mem_univ u)
  · have h := key ∅ (fun _ => Set.univ) fun _ => MeasurableSet.univ
    simpa using h

end Transform

/-! ### The process on a set of types it never leaves -/

section Restrict

variable (A : Set V)

variable (c) in
/-- **The children on a set `A` of types**: the offspring vector of a mark of a type of `A`, with
the children of types outside `A` dropped. -/
def restrictChildren : ∀ R : A, P R.1 → A →₀ ℕ := fun R x => (c R.1 x).subtypeDomain (· ∈ A)

/-- An address over the types of `A` read as an address over `V`. -/
abbrev valAddress : Address A → Address V := List.map fun x => (x.1.1, x.2)

theorem valAddress_injective : Function.Injective (valAddress (V := V) A) :=
  List.map_injective_iff.2 fun x y h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2

/-- **The sample read on the types of `A`**: the mark of a type `R ∈ A` at an address over `A` is
the mark of `R` at the same address read over `V`. -/
def restrictSample : Sample P → Sample (fun R : A => P R.1) :=
  fun ω w R => ω (valAddress A w) R.1

open Classical in
/-- **A labelled tree over the types of `A` read as a labelled tree over `V`**: at an address
over `V` whose types all lie in `A`, the node (with its type read in `V`) of the tree at the same
address over `A`; `none` at the other addresses. -/
def extendTree (t : Address A → Option (Σ R : A, P R.1)) : Address V → Option (Σ R, P R) :=
  fun w => if h : ∃ w', valAddress A w' = w then
    (t h.choose).map fun p => ⟨p.1.1, p.2⟩ else none

theorem extendTree_valAddress (t : Address A → Option (Σ R : A, P R.1)) (w : Address A) :
    extendTree A t (valAddress A w) = (t w).map fun p => ⟨p.1.1, p.2⟩ := by
  have h : ∃ w', valAddress A w' = valAddress A w := ⟨w, rfl⟩
  rw [extendTree, dif_pos h, valAddress_injective A h.choose_spec]

theorem extendTree_of_notMem_range (t : Address A → Option (Σ R : A, P R.1)) {w : Address V}
    (h : ¬ ∃ w', valAddress A w' = w) : extendTree A t w = none := by
  rw [extendTree, dif_neg h]

theorem typeAt_valAddress (R : A) (w : Address A) :
    typeAt R.1 (valAddress A w) = (typeAt R w).1 := by
  induction w generalizing R with
  | nil => rfl
  | cons x w ih => exact ih x.1

theorem restrictSample_shift_singleton (ω : Sample P) (x : A × ℕ) :
    shift [x] (restrictSample A ω) = restrictSample A (shift [(x.1.1, x.2)] ω) := rfl

theorem isNode_restrictChildren_iff (R : A) (ω : Sample P) (w : Address A) :
    IsNode (restrictChildren c A) R (restrictSample A ω) w ↔ IsNode c R.1 ω (valAddress A w) := by
  induction w generalizing R ω with
  | nil => simp
  | cons x w ih =>
    obtain ⟨S, i⟩ := x
    change _ ↔ IsNode c R.1 ω ((S.1, i) :: valAddress A w)
    rw [isNode_cons, isNode_cons, restrictSample_shift_singleton, ih]
    rfl

theorem typeAt_mem_of_forall_mem {R : V} (hR : R ∈ A) {w : Address V}
    (hw : ∀ x ∈ w, x.1 ∈ A) : typeAt R w ∈ A := by
  induction w generalizing R with
  | nil => exact hR
  | cons x w ih =>
    exact ih (hw x List.mem_cons_self) fun y hy => hw y (List.mem_cons_of_mem _ hy)

theorem exists_valAddress_eq_iff {w : Address V} :
    (∃ w', valAddress A w' = w) ↔ ∀ x ∈ w, x.1 ∈ A := by
  induction w with
  | nil => exact ⟨fun _ => by simp, fun _ => ⟨[], rfl⟩⟩
  | cons x w ih =>
    constructor
    · rintro ⟨_ | ⟨y, w'⟩, h⟩
      · simp at h
      · simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact y.1.2
        · exact ih.1 ⟨w', rfl⟩ z hz
    · intro h
      obtain ⟨w', hw'⟩ := ih.2 fun z hz => h z (List.mem_cons_of_mem _ hz)
      exact ⟨(⟨x.1, h x List.mem_cons_self⟩, x.2) :: w', by simp [hw']⟩

variable [∀ R, MeasurableSpace (P R)]

/-- Reading the type of a pair over `V` is measurable. -/
theorem measurable_sigmaVal :
    Measurable fun p : (Σ R : A, P R.1) => (⟨p.1.1, p.2⟩ : Σ R, P R) := by
  intro B hB
  simp only [MeasurableSpace.measurableSet_iInf] at hB ⊢
  intro a
  exact hB a.1

omit [∀ R, MeasurableSpace (P R)] in
/-- `Option.map` of a measurable map is measurable for the σ-algebra adjoining `none`. -/
theorem measurable_option_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : α → β}
    (hg : Measurable g) : Measurable (Option.map g) :=
  fun _ hB => hg hB

/-- Reading a labelled tree over `A` over all types is measurable. -/
theorem measurable_extendTree : Measurable (extendTree (P := P) A) := by
  classical
  refine measurable_pi_lambda _ fun w => ?_
  by_cases h : ∃ w', valAddress A w' = w
  · simp only [extendTree, dif_pos h]
    exact (measurable_option_map (measurable_sigmaVal A)).comp (measurable_pi_apply h.choose)
  · simp only [extendTree, dif_neg h]
    exact measurable_const

theorem measurable_restrictSample : Measurable (restrictSample (P := P) A) :=
  measurable_pi_lambda _ fun w => measurable_pi_lambda _ fun R =>
    (measurable_pi_apply R.1).comp (measurable_pi_apply (valAddress A w))

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The sample read on `A` has the law of the sample of the process on `A`.** -/
theorem measurePreserving_restrictSample :
    MeasurePreserving (restrictSample (P := P) A) (markArrayLaw μ)
      (markArrayLaw fun R : A => μ R.1) := by
  refine ⟨measurable_restrictSample A, ?_⟩
  have h1 : (markArrayLaw μ).map (fun ω (w : Address A) => ω (valAddress A w)) =
      Measure.infinitePi fun _ : Address A => Measure.infinitePi μ :=
    Measure.map_infinitePi_infinitePi_of_inj (valAddress_injective A)
  have h2 : (Measure.infinitePi fun _ : Address A => Measure.infinitePi μ).map
      (fun ω (w : Address A) (R : A) => ω w R.1) =
        markArrayLaw fun R : A => μ R.1 := by
    refine (Measure.infinitePi_map_pi (fun _ : Address A => Measure.infinitePi μ)
      (f := fun _ (x : ∀ R, P R) (R : A) => x R.1)
      fun _ => measurable_pi_lambda _ fun (R : A) => measurable_pi_apply R.1).trans ?_
    unfold markArrayLaw
    congr 1
    funext w
    exact Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
  have hg2 : Measurable fun (ω : Address A → ∀ R, P R) (w : Address A) (R : A) => ω w R.1 :=
    measurable_pi_lambda _ fun w => measurable_pi_lambda _ fun (R : A) =>
      (measurable_pi_apply R.1).comp (measurable_pi_apply w)
  have hg1 : Measurable fun (ω : Sample P) (w : Address A) => ω (valAddress A w) :=
    measurable_pi_lambda _ fun w => measurable_pi_apply (valAddress A w)
  rw [← h2, ← h1]
  exact (Measure.map_map hg2 hg1).symm

/-- **A process that never leaves `A` is the process on `A`**: if every mark of a type of `A`
has, almost surely, no child outside `A`, then from a root in `A` the labelled tree is almost
surely the tree of the process on `A`, read over `V`, and so the law of the tree of the process on
`A`, read over `V`, is the law of the tree. -/
theorem map_extendTree_treeLaw [Countable V] (hc : MeasurableChildren c)
    (hA : ∀ R : A, ∀ᵐ x ∂μ R.1, ∀ S, c R.1 x S ≠ 0 → S ∈ A) (R : A) :
    (treeLaw (restrictChildren c A) (fun R : A => μ R.1) R).map (extendTree A) =
      treeLaw c μ R.1 := by
  have hc' : MeasurableChildren (restrictChildren c A) := fun R S => hc R.1 S.1
  have hgood : ∀ w : Address V, ∀ᵐ ω ∂markArrayLaw μ,
      IsNode c R.1 ω w → ∀ x ∈ w, x.1 ∈ A := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ae_of_all _ fun _ _ x hx => absurd hx List.not_mem_nil
    | append_singleton w x ih =>
      by_cases hT : typeAt R.1 w ∈ A
      · have hroot : MeasurePreserving (fun ω : Sample P => ω w (typeAt R.1 w))
            (markArrayLaw μ) (μ (typeAt R.1 w)) :=
          (measurePreserving_eval_infinitePi μ _).comp (measurePreserving_eval_infinitePi _ w)
        filter_upwards [ih, hroot.quasiMeasurePreserving.ae (hA ⟨_, hT⟩)] with ω h1 h2 hn y hy
        rw [isNode_append] at hn
        rcases List.mem_append.1 hy with hy | hy
        · exact h1 hn.1 y hy
        · rw [List.mem_singleton.1 hy]
          obtain ⟨S, i⟩ := x
          have hi := ((isNode_cons _ _ _ _ _).1 hn.2).1
          simp only [shift_apply, List.append_nil] at hi
          exact h2 S (by omega)
      · filter_upwards [ih] with ω h1 hn
        exact (hT (typeAt_mem_of_forall_mem A R.2 (h1 (isNode_of_isNode_append hn)))).elim
  have hae : ∀ᵐ ω ∂markArrayLaw μ,
      extendTree A (tree (restrictChildren c A) R (restrictSample A ω)) = tree c R.1 ω := by
    filter_upwards [ae_all_iff.2 hgood] with ω hω
    funext w
    by_cases h : ∃ w', valAddress A w' = w
    · obtain ⟨w', rfl⟩ := h
      rw [extendTree_valAddress]
      by_cases hn : IsNode c R.1 ω (valAddress A w')
      · rw [tree_of_isNode ((isNode_restrictChildren_iff A R ω w').2 hn), tree_of_isNode hn]
        simp only [Option.map_some, markAt, restrictSample]
        rw [typeAt_valAddress]
      · rw [tree_of_not_isNode (fun h => hn ((isNode_restrictChildren_iff A R ω w').1 h)),
          tree_of_not_isNode hn]
        rfl
    · rw [extendTree_of_notMem_range A _ h, tree_of_not_isNode fun hn =>
        h ((exists_valAddress_eq_iff A).2 (hω w hn))]
  rw [treeLaw, ← (measurePreserving_restrictSample A μ).map_eq, Measure.map_map
    (measurable_tree hc' R) (measurable_restrictSample A), Measure.map_map
    (measurable_extendTree A) ((measurable_tree hc' R).comp (measurable_restrictSample A)),
    treeLaw]
  exact Measure.map_congr hae

end Restrict

end MarkedGaltonWatson

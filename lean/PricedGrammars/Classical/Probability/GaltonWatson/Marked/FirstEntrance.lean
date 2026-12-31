/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.StoppingLine
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The Markov property at a possibly infinite stopping line, and the embedded tree of `A`-nodes

For the marked branching process of
`PricedGrammars/Classical/Probability/GaltonWatson/Marked/Process.lean`, a stopping line of nodes is
a random set `L` of nodes, possibly infinite, prefix-free, whose events `{u ∈ L}` are decided by the
marks at the strict prefixes of `u` (Jagers). Its cut-offs at depth `n` are finite stopping lines,
and on the event that `L` is finite the Markov property of
`PricedGrammars/Classical/Probability/GaltonWatson/Marked/StoppingLine.lean` passes to `L` by
monotone convergence along the cut-offs. The entrance line into a set `A` of types and the
successive generations of `A`-nodes are stopping lines of nodes, and from a root of type `o` with
`A = {o}` the sizes of these generations satisfy the generating-function recursion of a one-type
branching process whose offspring count is the size of the entrance line, on the event that the
current generation is finite.

## Main definitions

* `MarkedGaltonWatson.IsNodeStoppingLine` — a stopping line of nodes, possibly infinite.
* `MarkedGaltonWatson.lineUpTo`, `MarkedGaltonWatson.withinDepth` — the line cut off at depth
  `n`, and the event that the line lies within depth `n`.
* `MarkedGaltonWatson.IsNodeStoppingLine.measurableSpace` — the σ-algebra before the line: the
  events `B` with `B ∩ withinDepth L n` before the cut-off line at depth `n`, for every `n`.
* `MarkedGaltonWatson.entranceLine`, `MarkedGaltonWatson.entranceGeneration` — the first nodes
  strictly below the root with type in `A`, and the generations of `A`-nodes.
* `MarkedGaltonWatson.powENat` — `s ^ n` for `n : ℕ∞`, with `s ^ ⊤ = 0`.

## Main results

Countably many types where stated; the mark laws are probability measures.

* `MarkedGaltonWatson.IsNodeStoppingLine.isStoppingLine_lineUpTo`,
  `MarkedGaltonWatson.IsNodeStoppingLine.measurableSet_withinDepth` — the cut-offs are stopping
  lines, and lying within depth `n` is known before the cut-off at depth `n`.
* `MarkedGaltonWatson.IsNodeStoppingLine.lintegral_finite_mul_prod_shift` — **the Markov
  property on the event that the line is finite**: for `G ≥ 0` measurable before the line and
  measurable `f u ≥ 0`, `𝔼[G · ∏_{u ∈ L} f u (shift u ω); L finite] =
  𝔼[G · ∏_{u ∈ L} 𝔼[f u]; L finite]`.
* `MarkedGaltonWatson.IsNodeStoppingLine.measurableSet_encard_eq`,
  `MarkedGaltonWatson.IsNodeStoppingLine.measurable_powENat_encard` — the size of the line
  (in `ℕ∞`) has measurable fibres.
* `MarkedGaltonWatson.isNodeStoppingLine_entranceLine`,
  `MarkedGaltonWatson.isNodeStoppingLine_entranceGeneration` (measurable children counts) — the
  entrance line and the generations of `A`-nodes are stopping lines of nodes.
* `MarkedGaltonWatson.encard_entranceGeneration_succ` — on a finite generation `k` that is
  prefix-free at every sample, the size of generation `k + 1` is the sum of the sizes of the
  entrance lines of the subtrees.
* `MarkedGaltonWatson.lintegral_powENat_entranceGeneration_succ` — **the embedded one-type tree**:
  from a root of type `o` with `A = {o}`, `𝔼[s ^ Z (k + 1); Z k < ∞] = 𝔼[φ(s) ^ Z k; Z k < ∞]`
  for every `s`, where `Z k` is the size of generation `k` of `o`-nodes, `φ(s) = 𝔼[s ^ N]`, `N`
  the size of the entrance line into `{o}`, and `s ^ ∞ = 0`.

## Modeling decisions

* The σ-algebra before a possibly infinite line is defined through the cut-offs; it says nothing
  about events on the set where the line is infinite, and the Markov property is stated on the
  event that the line is finite.
* Products over the line are `finprod`s, which are the finite products where the line is finite.
* Sizes are `Set.encard` in `ℕ∞`; the generating-function term of a size is `powENat s`, with the
  convention `s ^ ∞ = 0`, so that `φ(1)` is the probability that the entrance line is finite.

## Scope

* The Markov property on the event that the line is infinite is not stated: products over
  infinite lines (as infima of finite products, for `f ≤ 1`) are not treated.
* The embedded tree is stated through its generating-function recursion on `{Z k < ∞}`; no
  statement identifies the law of the sequence `(Z k)` with a Galton–Watson process on a common
  probability space, and no mean statement is made here.

## References

* P. Jagers, *General branching processes as Markov fields*, Stochastic Process. Appl. 32 (1989).

## Tags

branching process, stopping line, strong Markov property, first entrance, embedded process
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

variable (c) in
/-- A **stopping line of nodes**, possibly infinite: a random set of nodes of the tree from
`R₀`, prefix-free for every sample, whose events `{u ∈ L}` are decided by the marks at the strict
prefixes of `u` (Jagers' stopping line). -/
def IsNodeStoppingLine (R₀ : V) (L : Sample P → Set (Address V)) : Prop :=
  (∀ ω, IsPrefixFree (L ω)) ∧ (∀ ω u, u ∈ L ω → IsNode c R₀ ω u) ∧
    ∀ u, MeasurableSet[marksAt {w | w <+: u ∧ w ≠ u}] {ω : Sample P | u ∈ L ω}

variable (c) in
open Classical in
/-- The **line cut off at depth `n`**: the nodes of `L` at depth at most `n`, a finite set. -/
def lineUpTo (R₀ : V) (L : Sample P → Set (Address V)) (n : ℕ) (ω : Sample P) :
    Finset (Address V) :=
  (Finset.range (n + 1)).biUnion fun k => (generation c k R₀ ω).filter (· ∈ L ω)

omit [∀ R, MeasurableSpace (P R)] in
theorem mem_lineUpTo {R₀ : V} {L : Sample P → Set (Address V)} {n : ℕ} {ω : Sample P}
    {u : Address V} :
    u ∈ lineUpTo c R₀ L n ω ↔ u ∈ L ω ∧ u.length ≤ n ∧ IsNode c R₀ ω u := by
  simp only [lineUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_generation]
  constructor
  · rintro ⟨k, hk, ⟨rfl, hn⟩, hL⟩
    exact ⟨hL, by omega, hn⟩
  · rintro ⟨hL, hl, hn⟩
    exact ⟨u.length, by omega, ⟨rfl, hn⟩, hL⟩

/-- The samples whose line lies within depth `n`. -/
def withinDepth (L : Sample P → Set (Address V)) (n : ℕ) : Set (Sample P) :=
  {ω | ∀ u ∈ L ω, u.length ≤ n}

namespace IsNodeStoppingLine

variable {R₀ : V} {L : Sample P → Set (Address V)}

theorem mem_lineUpTo_iff (hL : IsNodeStoppingLine c R₀ L) {n : ℕ} {ω : Sample P}
    {u : Address V} : u ∈ lineUpTo c R₀ L n ω ↔ u ∈ L ω ∧ u.length ≤ n :=
  mem_lineUpTo.trans ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hL.2.1 ω u h.1⟩⟩

/-- The line cut off at depth `n` of a stopping line of nodes is a (finite) stopping line. -/
theorem isStoppingLine_lineUpTo [Countable V] (hL : IsNodeStoppingLine c R₀ L) (n : ℕ) :
    IsStoppingLine (lineUpTo c R₀ L n) := by
  refine IsStoppingLine.of_forall_mem (fun ω u hu u' hu' hp =>
    hL.1 ω (hL.mem_lineUpTo_iff.1 hu).1 (hL.mem_lineUpTo_iff.1 hu').1 hp) fun u => ?_
  by_cases hl : u.length ≤ n
  · convert hL.2.2 u using 1
    ext ω
    simp [hL.mem_lineUpTo_iff, hl]
  · convert @MeasurableSet.empty _ (marksAt {w : Address V | w <+: u ∧ w ≠ u}) using 1
    ext ω
    simp [hL.mem_lineUpTo_iff, hl]

theorem eq_coe_lineUpTo (hL : IsNodeStoppingLine c R₀ L) {n : ℕ} {ω : Sample P}
    (hω : ω ∈ withinDepth L n) : L ω = ↑(lineUpTo c R₀ L n ω) := by
  ext u
  rw [Finset.mem_coe, hL.mem_lineUpTo_iff]
  exact ⟨fun h => ⟨h, hω u h⟩, fun h => h.1⟩

theorem finite_iff_exists_withinDepth (hL : IsNodeStoppingLine c R₀ L) {ω : Sample P} :
    (L ω).Finite ↔ ∃ n, ω ∈ withinDepth L n := by
  constructor
  · intro hfin
    exact ⟨hfin.toFinset.sup List.length, fun u hu =>
      Finset.le_sup (f := List.length) (hfin.mem_toFinset.2 hu)⟩
  · rintro ⟨n, hn⟩
    rw [hL.eq_coe_lineUpTo hn]
    exact Finset.finite_toSet _

/-- **Lying within depth `n` is known before the line cut off at depth `n`**, for a stopping line of
nodes. -/
theorem measurableSet_withinDepth [Countable V] (hL : IsNodeStoppingLine c R₀ L) (n : ℕ) :
    MeasurableSet[(hL.isStoppingLine_lineUpTo n).measurableSpace] (withinDepth L n) := by
  intro t
  have h : withinDepth L n ∩ {ω | lineUpTo c R₀ L n ω = t} =
      {ω | lineUpTo c R₀ L n ω = t} ∩
        ⋂ w ∈ outside (t : Set (Address V)), ⋂ (_ : n < w.length), {ω | w ∉ L ω} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hW, hJ⟩
      exact ⟨hJ, fun w _ hlt hwL => absurd (hW w hwL) (not_le.2 hlt)⟩
    · rintro ⟨hJ, h2⟩
      refine ⟨fun u hu => ?_, hJ⟩
      by_contra hlt
      rw [not_le] at hlt
      by_cases hout : u ∈ outside (t : Set (Address V))
      · exact h2 u hout hlt hu
      · simp only [mem_outside, not_forall, not_not] at hout
        obtain ⟨u', hu't, hp⟩ := hout
        rw [← hJ, Finset.mem_coe, hL.mem_lineUpTo_iff] at hu't
        have := hL.1 ω hu't.1 hu hp
        subst this
        omega
  rw [h]
  refine ((hL.isStoppingLine_lineUpTo n).2 t).inter
    (MeasurableSet.biInter (Set.to_countable _) fun w hw => MeasurableSet.iInter fun _ => ?_)
  refine (marksAt_mono ?_ _ (hL.2.2 w)).compl
  rintro w' ⟨hp, -⟩
  exact mem_outside.2 fun u hu hp' => mem_outside.1 hw u hu (hp'.trans hp)

/-- The **σ-algebra before a stopping line of nodes**: the events `B` such that, for every `n`,
`B ∩ {the line lies within depth n}` is an event before the line cut off at depth `n`. It
controls events on the set where the line is finite. -/
@[instance_reducible] def measurableSpace [Countable V] (hL : IsNodeStoppingLine c R₀ L) :
    MeasurableSpace (Sample P) where
  MeasurableSet' B := ∀ n,
    MeasurableSet[(hL.isStoppingLine_lineUpTo n).measurableSpace] (B ∩ withinDepth L n)
  measurableSet_empty n := by simp
  measurableSet_compl B hB n := by
    rw [show Bᶜ ∩ withinDepth L n = withinDepth L n \ (B ∩ withinDepth L n) by
      ext; simp; tauto]
    exact (hL.measurableSet_withinDepth n).diff (hB n)
  measurableSet_iUnion f hf n := by
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun i => hf i n

theorem measurable_indicator_withinDepth [Countable V] (hL : IsNodeStoppingLine c R₀ L)
    {G : Sample P → ℝ≥0∞} (hG : Measurable[hL.measurableSpace] G) (n : ℕ) :
    Measurable[(hL.isStoppingLine_lineUpTo n).measurableSpace] ((withinDepth L n).indicator G) := by
  intro B hB
  rw [Set.indicator_preimage, Set.ite]
  refine MeasurableSet.union (hG hB n) ?_
  by_cases h0 : (0 : Sample P → ℝ≥0∞) ⁻¹' B = Set.univ
  · rw [h0]
    convert (hL.measurableSet_withinDepth n).compl using 1
    ext
    simp
  · have : (0 : Sample P → ℝ≥0∞) ⁻¹' B = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Pi.zero_apply, Set.mem_empty_iff_false, iff_false]
      intro hB0
      exact h0 (Set.eq_univ_of_forall fun _ => hB0)
    rw [this, Set.empty_sdiff]
    exact @MeasurableSet.empty _ (hL.isStoppingLine_lineUpTo n).measurableSpace

theorem indicator_mul_finprod_eq_iSup (hL : IsNodeStoppingLine c R₀ L) (G : Sample P → ℝ≥0∞)
    (F : Address V → Sample P → ℝ≥0∞) (ω : Sample P) :
    {ω | (L ω).Finite}.indicator G ω * ∏ᶠ u ∈ L ω, F u ω =
      ⨆ n, (withinDepth L n).indicator G ω * ∏ u ∈ lineUpTo c R₀ L n ω, F u ω := by
  by_cases hfin : (L ω).Finite
  · obtain ⟨N, hN⟩ := hL.finite_iff_exists_withinDepth.1 hfin
    rw [Set.indicator_of_mem (show ω ∈ {ω | (L ω).Finite} from hfin)]
    refine le_antisymm ?_ (iSup_le fun n => ?_)
    · refine le_iSup_of_le N (le_of_eq ?_)
      rw [Set.indicator_of_mem hN, hL.eq_coe_lineUpTo hN, finprod_mem_coe_finset]
    · by_cases hn : ω ∈ withinDepth L n
      · rw [Set.indicator_of_mem hn, hL.eq_coe_lineUpTo hn, finprod_mem_coe_finset]
      · rw [Set.indicator_of_notMem hn, zero_mul]
        exact bot_le
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | (L ω).Finite} from hfin), zero_mul]
    refine (ENNReal.iSup_eq_zero.2 fun n => ?_).symm
    have hn : ω ∉ withinDepth L n := fun hn => hfin (hL.finite_iff_exists_withinDepth.2 ⟨n, hn⟩)
    rw [Set.indicator_of_notMem hn, zero_mul]

theorem monotone_indicator_mul_prod (hL : IsNodeStoppingLine c R₀ L) (G : Sample P → ℝ≥0∞)
    (F : Address V → Sample P → ℝ≥0∞) :
    Monotone fun n ω => (withinDepth L n).indicator G ω * ∏ u ∈ lineUpTo c R₀ L n ω, F u ω := by
  intro n m hnm ω
  by_cases hn : ω ∈ withinDepth L n
  · have hm : ω ∈ withinDepth L m := fun u hu => (hn u hu).trans hnm
    have hJ : lineUpTo c R₀ L n ω = lineUpTo c R₀ L m ω :=
      Finset.coe_injective ((hL.eq_coe_lineUpTo hn).symm.trans (hL.eq_coe_lineUpTo hm))
    simp only
    rw [Set.indicator_of_mem hn, Set.indicator_of_mem hm, hJ]
  · simp only
    rw [Set.indicator_of_notMem hn, zero_mul]
    exact bot_le

/-- **The Markov property at a stopping line of nodes, on the event that the line is finite**: for
`G ≥ 0` measurable before the line and measurable `f u ≥ 0`,
`𝔼[G · ∏_{u ∈ L} f u (shift u ω); L finite] = 𝔼[G · ∏_{u ∈ L} 𝔼[f u]; L finite]`. Here every `μ R`
is a probability law. -/
theorem lintegral_finite_mul_prod_shift [Countable V] (μ : ∀ R, Measure (P R))
    [∀ R, IsProbabilityMeasure (μ R)] (hL : IsNodeStoppingLine c R₀ L)
    {G : Sample P → ℝ≥0∞} (hG : Measurable[hL.measurableSpace] G)
    {f : Address V → Sample P → ℝ≥0∞} (hf : ∀ u, Measurable (f u)) :
    ∫⁻ ω, {ω | (L ω).Finite}.indicator G ω * ∏ᶠ u ∈ L ω, f u (shift u ω) ∂markArrayLaw μ =
      ∫⁻ ω, {ω | (L ω).Finite}.indicator G ω * ∏ᶠ u ∈ L ω, ∫⁻ ω', f u ω' ∂markArrayLaw μ
        ∂markArrayLaw μ := by
  have hmeas : ∀ (F : Address V → Sample P → ℝ≥0∞), (∀ u, Measurable (F u)) → ∀ n,
      Measurable fun ω => (withinDepth L n).indicator G ω * ∏ u ∈ lineUpTo c R₀ L n ω, F u ω :=
    fun F hF n => ((hL.measurable_indicator_withinDepth hG n).mono
      (hL.isStoppingLine_lineUpTo n).measurableSpace_le le_rfl).mul
      (measurable_apply_of_measurableSet_eq measurable_id
        (fun t => marksAt_le _ _ ((hL.isStoppingLine_lineUpTo n).2 t))
        (F := fun t ω => ∏ u ∈ t, F u ω) fun _ => Finset.measurable_prod _ fun u _ => hF u)
  rw [lintegral_congr fun ω =>
      hL.indicator_mul_finprod_eq_iSup G (fun u ω => f u (shift u ω)) ω,
    lintegral_congr fun ω =>
      hL.indicator_mul_finprod_eq_iSup G (fun u _ => ∫⁻ ω', f u ω' ∂markArrayLaw μ) ω,
    lintegral_iSup (hmeas (fun u ω => f u (shift u ω)) fun u => (hf u).comp (measurable_shift u))
      (hL.monotone_indicator_mul_prod G (fun u ω => f u (shift u ω))),
    lintegral_iSup (hmeas (fun u _ => ∫⁻ ω', f u ω' ∂markArrayLaw μ) fun _ => measurable_const)
      (hL.monotone_indicator_mul_prod G (fun u _ => ∫⁻ ω', f u ω' ∂markArrayLaw μ))]
  congr 1
  funext n
  exact (hL.isStoppingLine_lineUpTo n).lintegral_mul_prod_shift μ
    (hL.measurable_indicator_withinDepth hG n) hf

end IsNodeStoppingLine

/-! ### The entrance line and the generations of `A`-nodes -/

variable (c) in
/-- The **entrance line** into a set `A` of types: the nodes strictly below the root with type in
`A` none of whose strict ancestors other than the root has its type in `A`. -/
def entranceLine (A : Set V) (R₀ : V) (ω : Sample P) : Set (Address V) :=
  {u | u ≠ [] ∧ IsNode c R₀ ω u ∧ typeAt R₀ u ∈ A ∧
    ∀ k, 0 < k → k < u.length → typeAt R₀ (u.take k) ∉ A}

/-- **The entrance line into `A` is a stopping line of nodes**, when the children counts are
measurable in the mark. -/
theorem isNodeStoppingLine_entranceLine (hc : MeasurableChildren c) (A : Set V) (R₀ : V) :
    IsNodeStoppingLine c R₀ (entranceLine (P := P) c A R₀) := by
  refine ⟨fun ω u hu u' hu' hp => ?_, fun ω u hu => hu.2.1, fun u => ?_⟩
  · by_contra hne
    have hlt : u.length < u'.length :=
      lt_of_le_of_ne hp.length_le fun h => hne (hp.eq_of_length h)
    have h3 := hu'.2.2.2 u.length (List.length_pos_iff.2 hu.1) hlt
    rw [← (List.prefix_iff_eq_take.1 hp)] at h3
    exact h3 hu.2.2.1
  · by_cases hD : u ≠ [] ∧ typeAt R₀ u ∈ A ∧ ∀ k, 0 < k → k < u.length → typeAt R₀ (u.take k) ∉ A
    · convert measurableSet_isNode_strictPrefixes hc R₀ u using 1
      ext ω
      simp only [entranceLine, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2.1, fun h => ⟨hD.1, h, hD.2⟩⟩
    · convert @MeasurableSet.empty _ (marksAt {w : Address V | w <+: u ∧ w ≠ u}) using 1
      ext ω
      simp only [entranceLine, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hD ⟨h.1, h.2.2⟩

variable (c) in
/-- The **generations of `A`-nodes**: generation `0` is the root; generation `k + 1` is the union,
over the nodes `u` of generation `k`, of the entrance lines into `A` of the subtrees at `u`. From
a root of type in `A`, these are the nodes of type in `A` with exactly `k` strict ancestors of
type in `A`. -/
def entranceGeneration (A : Set V) (R₀ : V) : ℕ → Sample P → Set (Address V)
  | 0, _ => {[]}
  | k + 1, ω => ⋃ u ∈ entranceGeneration A R₀ k ω,
      (u ++ ·) '' entranceLine c A (typeAt R₀ u) (shift u ω)

omit [∀ R, MeasurableSpace (P R)] in
theorem mem_entranceGeneration_succ {A : Set V} {R₀ : V} {k : ℕ} {ω : Sample P} {w : Address V} :
    w ∈ entranceGeneration c A R₀ (k + 1) ω ↔ ∃ u ∈ entranceGeneration c A R₀ k ω,
      ∃ v ∈ entranceLine c A (typeAt R₀ u) (shift u ω), w = u ++ v := by
  simp only [entranceGeneration, Set.mem_iUnion, Set.mem_image, exists_prop]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨u, hu, v, hv, h.symm⟩,
    fun ⟨u, hu, v, hv, h⟩ => ⟨u, hu, v, hv, h.symm⟩⟩

/-- **The generations of `A`-nodes are stopping lines of nodes.** -/
theorem isNodeStoppingLine_entranceGeneration (hc : MeasurableChildren c) (A : Set V) (R₀ : V)
    (k : ℕ) : IsNodeStoppingLine c R₀ (entranceGeneration (P := P) c A R₀ k) := by
  induction k with
  | zero =>
    refine ⟨fun ω u hu u' hu' _ => ?_, fun ω u hu => ?_, fun u => ?_⟩
    · simp only [entranceGeneration, Set.mem_singleton_iff] at hu hu'
      rw [hu, hu']
    · simp only [entranceGeneration, Set.mem_singleton_iff] at hu
      rw [hu]; trivial
    · by_cases hu : u = []
      · convert @MeasurableSet.univ _ (marksAt {w : Address V | w <+: u ∧ w ≠ u}) using 1
        ext ω; simp [entranceGeneration, hu]
      · convert @MeasurableSet.empty _ (marksAt {w : Address V | w <+: u ∧ w ≠ u}) using 1
        ext ω; simp [entranceGeneration, hu]
  | succ k ih =>
    have hE := fun T => isNodeStoppingLine_entranceLine (P := P) hc A T
    refine ⟨fun ω w hw w' hw' hp => ?_, fun ω w hw => ?_, fun w => ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_entranceGeneration_succ.1 hw
      obtain ⟨u', hu', v', hv', rfl⟩ := mem_entranceGeneration_succ.1 hw'
      obtain rfl : u = u' := ih.1 ω |>.eq_of_prefix hu hu' ((List.prefix_append u v).trans hp)
        (List.prefix_append u' v')
      rw [(hE _).1 _ hv hv' ((List.prefix_append_right_inj u).1 hp)]
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_entranceGeneration_succ.1 hw
      exact (isNode_append _ _ _ _).2 ⟨ih.2.1 ω u hu, (hE _).2.1 _ v hv⟩
    · have h : {ω : Sample P | w ∈ entranceGeneration c A R₀ (k + 1) ω} =
          ⋃ j ∈ Finset.range w.length, {ω | w.take j ∈ entranceGeneration c A R₀ k ω} ∩
            shift (w.take j) ⁻¹' {ω' | w.drop j ∈ entranceLine c A (typeAt R₀ (w.take j)) ω'} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Finset.mem_range, exists_prop, mem_entranceGeneration_succ]
        constructor
        · rintro ⟨u, hu, v, hv, rfl⟩
          have hv0 : 0 < v.length := List.length_pos_iff.2 hv.1
          refine ⟨u.length, by simp; omega, ?_, ?_⟩
          · rwa [List.take_left]
          · rwa [List.take_left, List.drop_left]
        · rintro ⟨j, -, h1, h2⟩
          exact ⟨_, h1, _, h2, (List.take_append_drop j w).symm⟩
      rw [h]
      refine MeasurableSet.biUnion (Set.to_countable _) fun j hj => ?_
      have hj' : j < w.length := Finset.mem_range.1 hj
      refine MeasurableSet.inter (marksAt_mono ?_ _ (ih.2.2 (w.take j))) ?_
      · rintro w' ⟨hp, hne⟩
        refine ⟨hp.trans (List.take_prefix j w), fun h => hne ?_⟩
        subst h
        have := hp.length_le
        simp at this
        omega
      · refine marksAt_mono ?_ _ (comap_shift_marksAt_le (w.take j) _ _
          ⟨_, (hE (typeAt R₀ (w.take j))).2.2 (w.drop j), rfl⟩)
        rintro _ ⟨w', ⟨hp, hne⟩, rfl⟩
        refine ⟨?_, fun h => hne ?_⟩
        · have := (List.prefix_append_right_inj (w.take j)).2 hp
          rwa [List.take_append_drop] at this
        · have h' := h.trans (List.take_append_drop j w).symm
          exact List.append_cancel_left h'

/-! ### The count of the entrance line and the embedded one-type tree -/

/-- `s ^ n` for `n : ℕ∞`, with `s ^ ⊤ = 0`: the generating-function term of a count that may be
infinite. -/
def powENat (s : ℝ≥0∞) (n : ℕ∞) : ℝ≥0∞ := ENat.recTopCoe 0 (fun k : ℕ => s ^ k) n

@[simp] theorem powENat_top (s : ℝ≥0∞) : powENat s ⊤ = 0 := rfl

@[simp] theorem powENat_coe (s : ℝ≥0∞) (n : ℕ) : powENat s n = s ^ n := rfl

theorem powENat_add (s : ℝ≥0∞) (a b : ℕ∞) : powENat s (a + b) = powENat s a * powENat s b := by
  induction a using ENat.recTopCoe with
  | top => simp
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => simp
    | coe b => rw [← Nat.cast_add, powENat_coe, powENat_coe, powENat_coe, pow_add]

theorem powENat_sum {ι : Type*} (s : ℝ≥0∞) (t : Finset ι) (N : ι → ℕ∞) :
    powENat s (∑ i ∈ t, N i) = ∏ i ∈ t, powENat s (N i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact pow_zero s
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, powENat_add, ih]

theorem encard_biUnion_finset {ι α : Type*} (t : Finset ι) (S : ι → Set α)
    (hS : (t : Set ι).PairwiseDisjoint S) : (⋃ i ∈ t, S i).encard = ∑ i ∈ t, (S i).encard := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.encard_union_eq, ih
      (hS.subset (by simp))]
    refine Set.disjoint_iUnion₂_right.2 fun i hi => hS (by simp) (by simp [hi]) ?_
    rintro rfl
    exact ha hi

namespace IsNodeStoppingLine

variable {R₀ : V} {L : Sample P → Set (Address V)}

/-- The number of nodes of a stopping line of nodes has measurable fibres. -/
theorem measurableSet_encard_eq [Countable V] (hL : IsNodeStoppingLine c R₀ L) (m : ℕ∞) :
    MeasurableSet {ω : Sample P | (L ω).encard = m} := by
  have hfin : ∀ k : ℕ, MeasurableSet {ω : Sample P | (L ω).encard = k} := by
    intro k
    have h : {ω : Sample P | (L ω).encard = k} = ⋃ n, withinDepth L n ∩
        ⋃ t ∈ {t : Finset (Address V) | t.card = k}, {ω | lineUpTo c R₀ L n ω = t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := hL.finite_iff_exists_withinDepth.1 (Set.finite_of_encard_eq_coe h)
        rw [hL.eq_coe_lineUpTo hn, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at h
        exact ⟨n, hn, _, h, rfl⟩
      · rintro ⟨n, hn, t, ht, hJ⟩
        rw [hL.eq_coe_lineUpTo hn, hJ, Set.encard_coe_eq_coe_finsetCard, ht]
    rw [h]
    exact MeasurableSet.iUnion fun n => ((hL.isStoppingLine_lineUpTo n).measurableSpace_le _
      (hL.measurableSet_withinDepth n)).inter (MeasurableSet.biUnion (Set.to_countable _)
        fun t _ => marksAt_le _ _ ((hL.isStoppingLine_lineUpTo n).2 t))
  induction m using ENat.recTopCoe with
  | top =>
    have h : {ω : Sample P | (L ω).encard = ⊤} = (⋃ k : ℕ, {ω | (L ω).encard = k})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact ⟨fun h k hk => by simp [h] at hk, fun h => ENat.eq_top_iff_forall_ne.2 fun k hk =>
        h k hk.symm⟩
    rw [h]
    exact (MeasurableSet.iUnion hfin).compl
  | coe k => exact hfin k

/-- **The generating-function term of the size of a stopping line `L` of nodes is measurable**: the
map `ω ↦ s ^ (L ω).encard`, with `s ^ ∞ = 0`, is measurable. -/
theorem measurable_powENat_encard [Countable V] (hL : IsNodeStoppingLine c R₀ L) (s : ℝ≥0∞) :
    Measurable fun ω : Sample P => powENat s (L ω).encard :=
  measurable_apply_of_measurableSet_eq measurable_id (hL.measurableSet_encard_eq)
    (F := fun m (_ : Sample P) => powENat s m) fun _ => measurable_const

end IsNodeStoppingLine

omit [∀ R, MeasurableSpace (P R)] in
theorem typeAt_mem_of_mem_entranceGeneration {A : Set V} {R₀ : V} {k : ℕ} {ω : Sample P}
    {u : Address V} (hu : u ∈ entranceGeneration c A R₀ (k + 1) ω) : typeAt R₀ u ∈ A := by
  obtain ⟨u, -, v, hv, rfl⟩ := mem_entranceGeneration_succ.1 hu
  rw [typeAt_append]
  exact hv.2.2.1

omit [∀ R, MeasurableSpace (P R)] in
/-- **The size of generation `k + 1` of `A`-nodes** is the sum, over generation `k`, of the sizes of
the entrance lines of the subtrees, when generation `k` is finite at the sample and is prefix-free
at every sample. -/
theorem encard_entranceGeneration_succ {A : Set V} {R₀ : V} {k : ℕ} {ω : Sample P}
    (hL : ∀ ω, IsPrefixFree (entranceGeneration c A R₀ k ω))
    (hfin : (entranceGeneration c A R₀ k ω).Finite) :
    (entranceGeneration c A R₀ (k + 1) ω).encard =
      ∑ u ∈ hfin.toFinset, (entranceLine c A (typeAt R₀ u) (shift u ω)).encard := by
  have h : entranceGeneration c A R₀ (k + 1) ω = ⋃ u ∈ hfin.toFinset,
      (u ++ ·) '' entranceLine c A (typeAt R₀ u) (shift u ω) := by
    simp only [entranceGeneration, Set.Finite.mem_toFinset]
  rw [h, encard_biUnion_finset]
  · exact Finset.sum_congr rfl fun u _ =>
      (Set.InjOn.encard_image fun _ _ _ _ h => List.append_cancel_left h)
  · intro u hu u' hu' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨v', -, h⟩
    have h' : u' ++ v' = u ++ v := h
    exact hne ((hL ω).eq_of_prefix (hfin.mem_toFinset.1 hu) (hfin.mem_toFinset.1 hu')
      (List.prefix_append u v) (h' ▸ List.prefix_append u' v'))

/-- **The embedded one-type branching tree of `o`-nodes**, generating-function form: started from a
node of type `o`, let `Z k` be the number of nodes of type `o` with exactly `k` strict ancestors of
type `o`, and `N` the number of first `o`-nodes strictly below the root (each possibly infinite).
Then for every `s`, on the event that `Z k` is finite,
`𝔼[s ^ Z (k + 1); Z k < ∞] = 𝔼[φ(s) ^ Z k; Z k < ∞]`, with `φ(s) = 𝔼[s ^ N]` and `s ^ ∞ = 0`. Here
every `μ R` is a probability law. -/
theorem lintegral_powENat_entranceGeneration_succ [Countable V] (μ : ∀ R, Measure (P R))
    [∀ R, IsProbabilityMeasure (μ R)] (hc : MeasurableChildren c) (o : V) (k : ℕ) (s : ℝ≥0∞) :
    ∫⁻ ω, {ω | (entranceGeneration c {o} o k ω).Finite}.indicator
        (fun ω => powENat s (entranceGeneration c {o} o (k + 1) ω).encard) ω ∂markArrayLaw μ =
      ∫⁻ ω, {ω | (entranceGeneration c {o} o k ω).Finite}.indicator
        (fun ω => powENat (∫⁻ ω', powENat s (entranceLine c {o} o ω').encard ∂markArrayLaw μ)
          (entranceGeneration c {o} o k ω).encard) ω ∂markArrayLaw μ := by
  have hL := isNodeStoppingLine_entranceGeneration (P := P) hc {o} o k
  have htype : ∀ ω, ∀ u ∈ entranceGeneration c {o} o k ω, typeAt o u = o := by
    intro ω u hu
    cases k with
    | zero =>
      simp only [entranceGeneration, Set.mem_singleton_iff] at hu
      rw [hu, typeAt_nil]
    | succ k => exact typeAt_mem_of_mem_entranceGeneration hu
  set φ := ∫⁻ ω', powENat s (entranceLine c {o} o ω').encard ∂markArrayLaw μ
  have key := hL.lintegral_finite_mul_prod_shift μ (G := fun _ => 1) measurable_const
    (f := fun _ ω' => powENat s (entranceLine c {o} o ω').encard)
    fun _ => (isNodeStoppingLine_entranceLine hc {o} o).measurable_powENat_encard s
  refine (lintegral_congr fun ω => ?_).trans (key.trans (lintegral_congr fun ω => ?_))
  · by_cases hfin : (entranceGeneration c {o} o k ω).Finite
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (entranceGeneration c {o} o k ω).Finite} from hfin),
        Set.indicator_of_mem (show ω ∈ {ω | (entranceGeneration c {o} o k ω).Finite} from hfin),
        one_mul, encard_entranceGeneration_succ hL.1 hfin, powENat_sum,
        finprod_mem_eq_finite_toFinset_prod _ hfin]
      exact Finset.prod_congr rfl fun u hu => by rw [htype ω u (hfin.mem_toFinset.1 hu)]
    · have hω : ω ∉ {ω | (entranceGeneration c {o} o k ω).Finite} := hfin
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
  · by_cases hfin : (entranceGeneration c {o} o k ω).Finite
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (entranceGeneration c {o} o k ω).Finite} from hfin),
        Set.indicator_of_mem (show ω ∈ {ω | (entranceGeneration c {o} o k ω).Finite} from hfin),
        one_mul, finprod_mem_eq_finite_toFinset_prod _ hfin, Finset.prod_const,
        hfin.encard_eq_coe_toFinset_card, powENat_coe]
    · have hω : ω ∉ {ω | (entranceGeneration c {o} o k ω).Finite} := hfin
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]

end MarkedGaltonWatson

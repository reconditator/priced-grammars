/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.InfiniteLines
public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Countable.DerivationTreeLaw

/-!
# The piece cut at a core rule set, as events of the derivation tree

Under the production array of a proper law `Q` (`ProperLaw.productionArrayLaw`), the derivation
from a rule `R`, finished or not, is the tree read from the array from `R`. Its *piece* cut at a
set `V₀` of rules is the part of the tree from the root down to the first nodes of rules of `V₀`
on each line, those nodes being its core-rule leaves: it is the tree of the killed region at `V₀`
read from the same array (`isNode_killedRegion_iff`). This module reads the row mass, the
unfinished mass and its block split, the open-block bit and the first-entrance means of a core
rule set (`CountableSkeleton.rowMass`, `CountableSkeleton.unfinishedMass`,
`CountableSkeleton.HasOpenBlock`, `CountableSkeleton.pieceExpectedCharge`) as probabilities and
expectations of events of the piece, and proves Kőnig's lemma on it.

## Main results

* `CountableSkeleton.isNode_killedRegion_iff` — the nodes of the piece are the nodes of the tree
  none of whose slots is of a rule of `V₀`; no hypothesis.
* `CountableSkeleton.productionArrayLaw_extinct_killedRegion` — the row mass `rm_{V₀}(R)` is the
  probability that the piece is finite; no hypothesis.
* `CountableSkeleton.productionArrayLaw_compl_extinct_killedRegion`,
  `CountableSkeleton.rowMass_add_productionArrayLaw_compl_extinct_killedRegion` — the unfinished
  mass is the probability that the piece is infinite, and the two add to one; `[Countable V]`.
* `CountableSkeleton.productionArrayLaw_finite_coreLeaves_diff_extinct_killedRegion`,
  `CountableSkeleton.productionArrayLaw_compl_finite_coreLeaves` — the finite-leaf unfinished mass
  is the probability that the piece is infinite with finitely many core-rule leaves, the
  infinite-leaf unfinished mass that it has infinitely many; `[Countable V]`.
* `CountableSkeleton.hasOpenBlock_iff` — the open-block bit holds iff from some rule of `V₀` the
  first of these events has positive probability; `[Countable V]`.
* `CountableSkeleton.exists_isInfiniteLine_notMem_iff_notMem_extinct_killedRegion` — Kőnig's lemma
  on the piece: it is infinite iff the tree has an infinite line meeting no rule of `V₀` below its
  root; sample by sample, no hypothesis.
* `CountableSkeleton.forall_mem_extinct_killedRegion_iff` — every piece below a node of a rule of
  `V₀` is finite iff every infinite line meets `V₀` again after each node of a rule of `V₀`;
  sample by sample.
* `CountableSkeleton.forall_rowMass_eq_one_iff_ae_isInfiniteLine` — the row mass is one on `V₀`
  iff, from every start, almost surely every infinite line that meets `V₀` meets it again after
  each visit; `[Countable V]`, any proper law. From the rules of `V₀` alone,
  `CountableSkeleton.forall_rowMass_eq_one_iff_ae_infinite_of_mem`: iff every infinite line visits
  `V₀` infinitely often, almost surely.
* `CountableSkeleton.lintegral_tsum_sum_generation_killedRegion_mult`,
  `CountableSkeleton.lintegral_tsum_sum_generation_killedRegion_charge` — the first-entrance mean
  matrix `M^{V₀}(R, S)` is the expected number of `S`-leaves of the piece from `R`, and the
  expected charge of the piece `d^{V₀}(R)` the mean of its accumulated charge, infinite pieces
  included, in `[0, ∞]`; `[Countable V]`.

## Modeling decisions

* **The piece on the same array.** The killed region has the productions of `G`, so its law is the
  same production array; the piece is not a new random object but the tree of the killed region
  read from the array. "The piece is finite" is `Extinct (G.killedRegion V₀).mult R`.
* **Core-rule leaves through the nodes that carry them.** "The piece has finitely many core-rule
  leaves" is the event that finitely many nodes of the piece reference a rule of `V₀`, the event of
  `productionArrayLaw_toKilledRegion_finite`; every production having finitely many references, it
  is the same as finitely many leaves.
* **Lines.** An infinite line is `MarkedGaltonWatson.IsInfiniteLine` (a node at every depth, each
  the parent of the next); "visits `V₀` infinitely often" is stated as "after every visit there is
  a later one", which for a line through a node of `V₀` is the same. No event of the lines is
  formed: the almost-sure statement is a null-set statement.
* **`[Countable V]`** where an event's measurability needs it (as in
  `MarkedGaltonWatson.measurableSet_extinct`); the rules of a grammar are countable.

## Scope

The core-rule nodes of a derivation are not shown to form a branching tree of their own (that
needs the Markov property at the full first-entrance line, which may be infinite). The law of the
image of a derivation on the inlined grammar (the tree of blocks of an infinite
derivation every piece of which is finite) is not built. The independence of the start of the
open-block bit and the zero-one statements are not treated here.

## Tags

countable skeleton, core rule set, piece, killed region, unfinished mass, open block, Kőnig's lemma
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The piece is the tree of the killed region -/

/-- **The piece is the part of the tree reached without crossing into `V₀`**: an address is a node
of the tree of the killed region at `V₀` iff it is a node of the tree and none of its slots is of
a rule of `V₀`. -/
theorem isNode_killedRegion_iff (V₀ : Set V) {R : V} {ω : Sample G.Production}
    {u : Address V} :
    IsNode (G.killedRegion V₀).mult R ω u ↔ IsNode G.mult R ω u ∧ ∀ s ∈ u, s.1 ∉ V₀ := by
  classical
  induction u generalizing R ω with
  | nil => simp
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    rw [isNode_cons, isNode_cons, ih, killedRegion_mult_apply]
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases hS : S ∈ V₀
    · simp [hS]
    · simp only [hS, if_false, not_false_eq_true, true_and]
      tauto

/-! ### The piece finite and infinite: the row mass and the unfinished mass -/

/-- **The row mass is the probability that the piece is finite**: under the production array of a
proper law, the tree of the killed region at `V₀` from `R` is finite with probability
`rm_{V₀}(R)`. -/
theorem productionArrayLaw_extinct_killedRegion (Q : G.ProperLaw) (V₀ : Set V) (R : V) :
    Q.productionArrayLaw (Extinct (G.killedRegion V₀).mult R) = G.rowMass Q.rows V₀ R := by
  rw [rowMass_eq_extinctionVector]
  exact productionArrayLaw_extinct (Q.toKilledRegion V₀) R

/-- **The unfinished mass of a proper law is the probability that the piece is infinite.** -/
theorem productionArrayLaw_compl_extinct_killedRegion [Countable V] (Q : G.ProperLaw)
    (V₀ : Set V) (R : V) :
    Q.productionArrayLaw (Extinct (G.killedRegion V₀).mult R)ᶜ = G.unfinishedMass Q.rows V₀ R := by
  rw [prob_compl_eq_one_sub (measurableSet_extinct
    (measurableChildren_mult (G := G.killedRegion V₀)) R),
    productionArrayLaw_extinct_killedRegion]
  rfl

/-- **For a proper law the row mass and the probability that the piece is infinite add to one.** -/
theorem rowMass_add_productionArrayLaw_compl_extinct_killedRegion [Countable V]
    (Q : G.ProperLaw) (V₀ : Set V) (R : V) :
    G.rowMass Q.rows V₀ R + Q.productionArrayLaw (Extinct (G.killedRegion V₀).mult R)ᶜ = 1 := by
  rw [← productionArrayLaw_extinct_killedRegion]
  exact prob_add_prob_compl (measurableSet_extinct
    (measurableChildren_mult (G := G.killedRegion V₀)) R)

/-! ### The block split: finitely many core-rule leaves -/

open Classical in
/-- **Finitely many core-rule leaves is an event**: the nodes of the piece from `R` whose
production references a rule of `V₀` are finitely many on a measurable set of production arrays. -/
theorem measurableSet_finite_coreLeaves [Countable V] (V₀ : Set V) (R : V) :
    MeasurableSet {ω : Sample G.Production | {u : Address V |
      IsNode (G.killedRegion V₀).mult R ω u ∧
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite} := by
  have hL : ∀ n, Measurable fun ω : Sample G.Production =>
      ∑ m ∈ Finset.range n, ∑ u ∈ generation (G.killedRegion V₀).mult m R ω,
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree := fun n =>
    measurable_sum_range_sum_generation (measurableChildren_mult (G := G.killedRegion V₀))
      (a := fun T p => ((G.mult T p).filter (· ∈ V₀)).degree) (fun _ => Measurable.of_discrete)
      n R
  have hset : {ω : Sample G.Production | {u : Address V |
      IsNode (G.killedRegion V₀).mult R ω u ∧
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite} =
      ⋃ N : ℕ, ⋂ n : ℕ, (fun ω : Sample G.Production =>
        ∑ m ∈ Finset.range n, ∑ u ∈ generation (G.killedRegion V₀).mult m R ω,
          ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree) ⁻¹' Set.Iic N := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    exact finite_setOf_isNode_ne_zero_iff (c := (G.killedRegion V₀).mult)
      (fun T p => ((G.mult T p).filter (· ∈ V₀)).degree) R ω
  rw [hset]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => hL n measurableSet_Iic

open Classical in
/-- A finite piece has finitely many core-rule leaves. -/
theorem extinct_killedRegion_subset_finite_coreLeaves (V₀ : Set V) (R : V) :
    Extinct (G.killedRegion V₀).mult R ⊆ {ω : Sample G.Production | {u : Address V |
      IsNode (G.killedRegion V₀).mult R ω u ∧
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite} :=
  fun _ h => (mem_extinct_iff_finite.1 h).subset fun _ hu => hu.1

open Classical in
/-- **The finite-leaf unfinished mass is the probability that the piece is infinite with finitely
many core-rule leaves**:
`em^fin_{V₀}(R) = P(the piece from R is infinite and finitely many of its nodes reference V₀)`. Here
`em^fin_{V₀}` and the probability are those of a proper law. -/
theorem productionArrayLaw_finite_coreLeaves_diff_extinct_killedRegion [Countable V]
    (Q : G.ProperLaw) (V₀ : Set V) (R : V) :
    Q.productionArrayLaw ({ω : Sample G.Production | {u : Address V |
      IsNode (G.killedRegion V₀).mult R ω u ∧
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite} \
          Extinct (G.killedRegion V₀).mult R) = G.finiteLeafUnfinishedMass Q.rows V₀ R := by
  rw [measure_sdiff (extinct_killedRegion_subset_finite_coreLeaves V₀ R)
    (measurableSet_extinct (measurableChildren_mult (G := G.killedRegion V₀)) R).nullMeasurableSet
    (measure_ne_top _ _), productionArrayLaw_extinct_killedRegion]
  exact congrArg (· - G.rowMass Q.rows V₀ R) (productionArrayLaw_toKilledRegion_finite Q V₀ R)

open Classical in
/-- **The infinite-leaf unfinished mass is the probability that the piece has infinitely many
core-rule leaves**: `em^∞_{V₀}(R) = P(infinitely many nodes of the piece from R reference V₀)`. Here
`em^∞_{V₀}` and the probability are those of a proper law. -/
theorem productionArrayLaw_compl_finite_coreLeaves [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (R : V) :
    Q.productionArrayLaw {ω : Sample G.Production | {u : Address V |
      IsNode (G.killedRegion V₀).mult R ω u ∧
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite}ᶜ =
      G.infiniteLeafUnfinishedMass Q.rows V₀ R := by
  rw [prob_compl_eq_one_sub (measurableSet_finite_coreLeaves V₀ R)]
  exact congrArg (1 - ·) (productionArrayLaw_toKilledRegion_finite Q V₀ R)

open Classical in
/-- **The open-block bit as an event**: for a proper law, `HasOpenBlock` holds exactly when, from
some rule of `V₀`, the piece is infinite with finitely many core-rule leaves with positive
probability. -/
theorem hasOpenBlock_iff [Countable V] (Q : G.ProperLaw) (V₀ : Set V) :
    G.HasOpenBlock Q.rows V₀ ↔ ∃ R ∈ V₀, 0 < Q.productionArrayLaw
      ({ω : Sample G.Production | {u : Address V | IsNode (G.killedRegion V₀).mult R ω u ∧
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite} \
          Extinct (G.killedRegion V₀).mult R) := by
  refine exists_congr fun R => and_congr_right fun _ => ?_
  rw [productionArrayLaw_finite_coreLeaves_diff_extinct_killedRegion, pos_iff_ne_zero]

/-! ### Infinite lines and the pieces (Kőnig) -/

/-- **An infinite line of the tree that meets no rule of `V₀` after depth `m` is, below its
depth-`m` node, an infinite line of the piece there.** -/
theorem isInfiniteLine_killedRegion_drop {V₀ : Set V} {R₀ : V} {ω : Sample G.Production}
    {l : ℕ → Address V} (hl : IsInfiniteLine G.mult R₀ ω l) (m : ℕ)
    (hm : ∀ n, m < n → typeAt R₀ (l n) ∉ V₀) :
    IsInfiniteLine (G.killedRegion V₀).mult (typeAt R₀ (l m)) (shift (l m) ω)
      fun k => (l (m + k)).drop m := by
  intro k
  have hlen := (hl (m + k)).1
  have hx : l (m + k) = l m ++ (l (m + k)).drop m := by
    conv_lhs => rw [← List.take_append_drop m (l (m + k))]
    rw [← hl.eq_take (by omega)]
  refine ⟨by rw [List.length_drop, hlen]; omega, (isNode_killedRegion_iff V₀).2 ⟨?_, ?_⟩, ?_⟩
  · have h := (hl (m + k)).2.1
    rw [hx] at h
    exact ((isNode_append R₀ ω _ _).1 h).2
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
    rw [List.length_drop, hlen] at hj
    rw [List.getElem_drop, ← typeAt_take_succ R₀ (by omega), ← hl.eq_take (by omega)]
    exact hm _ (by omega)
  · obtain ⟨t, ht⟩ := (hl (m + k)).2.2
    refine ⟨t, ?_⟩
    change (l (m + k)).drop m ++ t = (l (m + k + 1)).drop m
    rw [← ht, List.drop_append_of_le_length (by omega)]

/-- An infinite line of the piece from `T` is an infinite line of the tree from `T` meeting no rule
of `V₀` below its root. -/
theorem isInfiniteLine_of_killedRegion {V₀ : Set V} {T : V} {ω : Sample G.Production}
    {l : ℕ → Address V} (hl : IsInfiniteLine (G.killedRegion V₀).mult T ω l) :
    IsInfiniteLine G.mult T ω l ∧ ∀ n, 0 < n → typeAt T (l n) ∉ V₀ := by
  refine ⟨fun n => ⟨(hl n).1, ((isNode_killedRegion_iff V₀).1 (hl n).2.1).1, (hl n).2.2⟩,
    fun n hn => ?_⟩
  have hne : l n ≠ [] := List.ne_nil_of_length_pos (by rw [(hl n).1]; exact hn)
  rw [typeAt_eq_getLast T hne]
  exact ((isNode_killedRegion_iff V₀).1 (hl n).2.1).2 _ (List.getLast_mem hne)

/-- **Kőnig's lemma on the piece** (every production has finitely many references): the piece from
`T` is infinite iff the tree from `T` has an infinite line that meets no rule of `V₀` below its
root. -/
theorem exists_isInfiniteLine_notMem_iff_notMem_extinct_killedRegion (V₀ : Set V) {T : V}
    {ω : Sample G.Production} :
    (∃ l, IsInfiniteLine G.mult T ω l ∧ ∀ n, 0 < n → typeAt T (l n) ∉ V₀) ↔
      ω ∉ Extinct (G.killedRegion V₀).mult T := by
  rw [← exists_isInfiniteLine_iff_notMem_extinct]
  constructor
  · rintro ⟨l, hl, hV⟩
    refine ⟨fun k => (l (0 + k)).drop 0, ?_⟩
    have h := isInfiniteLine_killedRegion_drop hl 0 hV
    have h0 : l 0 = [] := List.length_eq_zero_iff.1 (hl 0).1
    rwa [h0, typeAt_nil, shift_nil] at h
  · rintro ⟨l, hl⟩
    exact ⟨l, isInfiniteLine_of_killedRegion hl⟩

/-- **Every piece is finite iff every infinite line meets `V₀` again after each visit**: in the
tree from `R₀`, the piece below every node of a rule of `V₀` is finite exactly when every infinite
line, after each node of a rule of `V₀`, meets a rule of `V₀` again (so a line that meets `V₀`
meets it infinitely often). Sample by sample, by Kőnig's lemma. -/
theorem forall_mem_extinct_killedRegion_iff (V₀ : Set V) {R₀ : V} {ω : Sample G.Production} :
    (∀ u, IsNode G.mult R₀ ω u → typeAt R₀ u ∈ V₀ →
        shift u ω ∈ Extinct (G.killedRegion V₀).mult (typeAt R₀ u)) ↔
      ∀ l, IsInfiniteLine G.mult R₀ ω l → ∀ m, typeAt R₀ (l m) ∈ V₀ →
        ∃ n, m < n ∧ typeAt R₀ (l n) ∈ V₀ := by
  constructor
  · intro h l hl m hm
    by_contra hno
    simp only [not_exists, not_and] at hno
    exact exists_isInfiniteLine_iff_notMem_extinct.1 ⟨_, isInfiniteLine_killedRegion_drop hl m hno⟩
      (h _ (hl m).2.1 hm)
  · intro h u hu hV
    by_contra hext
    obtain ⟨l', hl'⟩ := exists_isInfiniteLine_iff_notMem_extinct.2 hext
    obtain ⟨hlG, hlV⟩ := isInfiniteLine_of_killedRegion hl'
    have hL := hlG.append hu
    obtain ⟨n, hn, hnV⟩ := h _ hL u.length (by
      rw [Nat.sub_self, List.take_left' rfl]
      exact hV)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [show u.length + k + 1 = u.length + (k + 1) by omega, take_append_length_add hlG,
      typeAt_append] at hnV
    exact hlV (k + 1) (Nat.succ_pos k) hnV

/-- **The rows of the inlined grammar are proper iff every infinite line that meets `V₀` meets it
infinitely often, almost surely**: for a proper law, the row mass is one at every rule of `V₀`
exactly when, from every start rule, almost surely every infinite line of the derivation tree meets
a rule of `V₀` again after each node of a rule of `V₀` (so infinitely often once it meets `V₀`; from
a rule of `V₀`, infinitely often). -/
theorem forall_rowMass_eq_one_iff_ae_isInfiniteLine [Countable V] (Q : G.ProperLaw)
    (V₀ : Set V) :
    (∀ R ∈ V₀, G.rowMass Q.rows V₀ R = 1) ↔
      ∀ R₀, ∀ᵐ ω ∂Q.productionArrayLaw, ∀ l, IsInfiniteLine G.mult R₀ ω l →
        ∀ m, typeAt R₀ (l m) ∈ V₀ → ∃ n, m < n ∧ typeAt R₀ (l n) ∈ V₀ := by
  constructor
  · intro h R₀
    have hu : ∀ u : Address V, ∀ᵐ ω ∂Q.productionArrayLaw, typeAt R₀ u ∈ V₀ →
        shift u ω ∈ Extinct (G.killedRegion V₀).mult (typeAt R₀ u) := by
      intro u
      by_cases hV : typeAt R₀ u ∈ V₀
      · have hnull : Q.productionArrayLaw
            (shift u ⁻¹' (Extinct (G.killedRegion V₀).mult (typeAt R₀ u))ᶜ) = 0 := by
          rw [(measurePreserving_shift Q.productionMeasure u).measure_preimage
            (measurableSet_extinct (measurableChildren_mult (G := G.killedRegion V₀))
              _).compl.nullMeasurableSet,
            productionArrayLaw_compl_extinct_killedRegion, unfinishedMass, h _ hV, tsub_self]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω _
        simpa using hω
      · exact Filter.Eventually.of_forall fun ω h => absurd h hV
    filter_upwards [ae_all_iff.2 hu] with ω hω
    exact (forall_mem_extinct_killedRegion_iff V₀).1 fun u _ hV => hω u hV
  · intro h R hR
    have hnull : Q.productionArrayLaw (Extinct (G.killedRegion V₀).mult R)ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h R] with ω hω
      rw [Set.mem_compl_iff, not_not]
      by_contra hext
      obtain ⟨l, hl, hlV⟩ :=
        (exists_isInfiniteLine_notMem_iff_notMem_extinct_killedRegion V₀).2 hext
      have h0 : l 0 = [] := List.length_eq_zero_iff.1 (hl 0).1
      obtain ⟨n, hn, hnV⟩ := hω l hl 0 (by rw [h0]; exact hR)
      exact hlV n hn hnV
    have h1 := rowMass_add_productionArrayLaw_compl_extinct_killedRegion Q V₀ R
    rwa [hnull, add_zero] at h1

/-- **From the rules of `V₀`: the rows of the inlined grammar are proper iff every infinite line
visits `V₀` infinitely often, almost surely**: for a proper law, the row mass is one at every rule
of `V₀` exactly when, from every rule of `V₀`, almost surely every infinite line of the derivation
tree meets rules of `V₀` at infinitely many depths. -/
theorem forall_rowMass_eq_one_iff_ae_infinite_of_mem [Countable V] (Q : G.ProperLaw)
    (V₀ : Set V) :
    (∀ R ∈ V₀, G.rowMass Q.rows V₀ R = 1) ↔
      ∀ R ∈ V₀, ∀ᵐ ω ∂Q.productionArrayLaw, ∀ l, IsInfiniteLine G.mult R ω l →
        {n | typeAt R (l n) ∈ V₀}.Infinite := by
  constructor
  · intro h R hR
    filter_upwards [(forall_rowMass_eq_one_iff_ae_isInfiniteLine Q V₀).1 h R] with ω hω l hl
    have h0 : 0 ∈ {n | typeAt R (l n) ∈ V₀} := by
      change typeAt R (l 0) ∈ V₀
      rw [List.length_eq_zero_iff.1 (hl 0).1]
      exact hR
    have hge : ∀ a, ∃ b ∈ {n | typeAt R (l n) ∈ V₀}, a ≤ b := by
      intro a
      induction a with
      | zero => exact ⟨0, h0, le_rfl⟩
      | succ a ih =>
        obtain ⟨b, hb, hab⟩ := ih
        obtain ⟨n, hn, hnV⟩ := hω l hl b hb
        exact ⟨n, hnV, by omega⟩
    exact Set.infinite_of_forall_exists_gt fun a => by
      obtain ⟨b, hb, hab⟩ := hge (a + 1)
      exact ⟨b, hb, by omega⟩
  · intro h R hR
    have hnull : Q.productionArrayLaw (Extinct (G.killedRegion V₀).mult R)ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h R hR] with ω hω
      rw [Set.mem_compl_iff, not_not]
      by_contra hext
      obtain ⟨l, hl, hlV⟩ :=
        (exists_isInfiniteLine_notMem_iff_notMem_extinct_killedRegion V₀).2 hext
      obtain ⟨n, hnV, hn⟩ := (hω l hl).exists_gt 0
      exact hlV n hn hnV
    have h1 := rowMass_add_productionArrayLaw_compl_extinct_killedRegion Q V₀ R
    rwa [hnull, add_zero] at h1

/-! ### The first-entrance means as expectations over the piece -/

/-- **The first-entrance mean matrix is the expected number of core-rule leaves of the piece**: for
a proper law and `R, S ∈ V₀`, the expected number of references to `S` made by the nodes of the
piece from `R`, counted over all its generations, is `M^{V₀}(R, S)`, in `[0, ∞]` — the leaves of an
infinite piece included. -/
theorem lintegral_tsum_sum_generation_killedRegion_mult [Countable V] (Q : G.ProperLaw)
    (V₀ : Set V) (R S : V₀) :
    ∫⁻ ω, ∑' n, ∑ u ∈ generation (G.killedRegion V₀).mult n R ω,
        (G.mult (typeAt (R : V) u) (markAt (R : V) ω u) S : ℝ≥0∞) ∂Q.productionArrayLaw =
      (G.meanMatrix Q.rows).firstEntranceKernel V₀ R S := by
  have h := lintegral_tsum_sum_generation (Q.toKilledRegion V₀).productionMeasure
    (measurableChildren_mult (G := G.killedRegion V₀))
    (f := fun T p => (G.mult T p S : ℝ≥0∞)) (fun _ => Measurable.of_discrete) (R : V)
  rw [meanMatrix_offspringLaw_mult, ProperLaw.toKilledRegion_rows, meanMatrix_killedRegion] at h
  refine h.trans ?_
  rw [NonnegKernel.firstEntranceKernel_apply, NonnegKernel.potential_apply]
  refine tsum_congr fun n => ?_
  rw [NonnegKernel.smul_apply, NonnegKernel.mul_apply]
  refine tsum_congr fun T => congrArg _ ?_
  rw [ProperLaw.lintegral_productionMeasure, meanMatrix_apply]
  rfl

/-- **The expected charge of the piece is the mean of its accumulated charge**: for a proper law,
`R ∈ V₀` and every charge `γ`, the expected sum of `γ` over the nodes of the piece from `R` is
`d^{V₀}(R)`, in `[0, ∞]` — the charges of an infinite piece included. -/
theorem lintegral_tsum_sum_generation_killedRegion_charge [Countable V] (Q : G.ProperLaw)
    (γ : ∀ R, G.Production R → NNReal) (V₀ : Set V) (R : V₀) :
    ∫⁻ ω, ∑' n, ∑ u ∈ generation (G.killedRegion V₀).mult n R ω,
        (γ (typeAt (R : V) u) (markAt (R : V) ω u) : ℝ≥0∞) ∂Q.productionArrayLaw =
      G.pieceExpectedCharge γ Q.rows V₀ R := by
  have h := lintegral_tsum_sum_generation_charge (Q.toKilledRegion V₀) γ (R : V)
  rw [expectedCharge, ProperLaw.toKilledRegion_rows, meanMatrix_killedRegion] at h
  exact h

end CountableSkeleton

end PricedGrammars

end

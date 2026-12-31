/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import Mathlib.Topology.Path
import PricedGrammars.Countable.SolvedChargesMonotoneArc

/-!
# When the arc between two solved charges is the only one

Between two ordered solved charges runs a continuous monotone arc of solved charges whose image is a
maximal chain. Such an arc can be taken through any solved charge between the two, so the arcs have
one image exactly when the solved charges between the two form a chain.

## Main results

* `CountableSkeleton.exists_monotone_arc_isSolvedCharge_mem` — the arc between two solved charges
  through a given solved charge between them.
* `CountableSkeleton.forall_range_arc_eq_iff_isChain` — the arcs between two solved charges have
  one image iff the solved charges between them form a chain.

## Modeling decisions

* An arc is `CountableSkeleton.IsSolvedChargeArc`: a map of `unitInterval` into the solved charges,
  continuous and monotone, with the two solved charges at its ends, whose image is a maximal chain
  of the solved charges between them.

## Scope

* Every rule has a production of positive charge, the shares are unnormalised and the rules are
  countable, as in `CountableSkeleton.exists_monotone_arc_isSolvedCharge`.
* A grammar with two arcs of different images is given by
  `CountableSkeleton.CoupledPassStopChainsWitness.exists_arcs_range_ne`.

## Tags

countable skeleton, solved charge, monotone arc, maximal chain
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x x' z : V → ℝ≥0∞}

variable (G) in
/-- **A monotone arc of solved charges** from `x` to `x'`: a map of the unit interval into the
solved charges, continuous and monotone, with `x` at `0` and `x'` at `1`, whose image is a maximal
chain of the solved charges between `x` and `x'`. -/
structure IsSolvedChargeArc (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x x' : V → ℝ≥0∞) (p : unitInterval → V → ℝ≥0∞) : Prop where
  /-- The arc is continuous. -/
  continuous : Continuous p
  /-- The arc is monotone. -/
  monotone : Monotone p
  /-- The arc begins at `x`. -/
  zero : p 0 = x
  /-- The arc ends at `x'`. -/
  one : p 1 = x'
  /-- Every point of the arc is a solved charge. -/
  isSolvedCharge : ∀ t, G.IsSolvedCharge γ m (p t)
  /-- The image is a maximal chain of the solved charges between `x` and `x'`. -/
  maximal : ∀ C ⊆ {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'}, IsChain (· ≤ ·) C →
    range p ⊆ C → C ⊆ range p

/-- Every point of an arc lies between its ends. -/
theorem IsSolvedChargeArc.mem_between {p : unitInterval → V → ℝ≥0∞}
    (hp : G.IsSolvedChargeArc γ m x x' p) (t : unitInterval) : x ≤ p t ∧ p t ≤ x' :=
  ⟨hp.zero ▸ hp.monotone unitInterval.nonneg', hp.one ▸ hp.monotone unitInterval.le_one'⟩

/-- The image of an arc is a chain. -/
theorem IsSolvedChargeArc.isChain_range {p : unitInterval → V → ℝ≥0∞}
    (hp : G.IsSolvedChargeArc γ m x x' p) : IsChain (· ≤ ·) (range p) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  exact (le_total s t).imp (fun h => hp.monotone h) fun h => hp.monotone h

/-- **Two arcs glue at a common end**: an arc from `x` to `z` followed by an arc from `z` to `x'` is
an arc from `x` to `x'`, and its image is the union of the two images. -/
theorem IsSolvedChargeArc.trans {p q : unitInterval → V → ℝ≥0∞}
    (hp : G.IsSolvedChargeArc γ m x z p) (hq : G.IsSolvedChargeArc γ m z x' q) :
    ∃ r, G.IsSolvedChargeArc γ m x x' r ∧ range r = range p ∪ range q := by
  let P : Path x z := ⟨⟨p, hp.continuous⟩, hp.zero, hp.one⟩
  let Q : Path z x' := ⟨⟨q, hq.continuous⟩, hq.zero, hq.one⟩
  have hr : range (P.trans Q) = range p ∪ range q := Path.trans_range P Q
  have hval : ∀ t, P.trans Q t ∈ range p ∪ range q := fun t => hr ▸ mem_range_self t
  refine ⟨P.trans Q, ⟨(P.trans Q).continuous, ?_, (P.trans Q).source, (P.trans Q).target,
    fun t => ?_, fun C hC hch hrC c hc => ?_⟩, hr⟩
  · intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    simp only [Path.trans_apply]
    split_ifs with h1 h2 h2
    · exact hp.monotone (Subtype.mk_le_mk.mpr (by linarith))
    · exact (hp.mem_between _).2.trans (hq.mem_between _).1
    · exact absurd (hst'.trans h2) h1
    · exact hq.monotone (Subtype.mk_le_mk.mpr (by linarith))
  · rcases hval t with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hu ▸ hp.isSolvedCharge u
    · exact hu ▸ hq.isSolvedCharge u
  · rw [hr] at hrC ⊢
    have hz : z ∈ C := hrC (Or.inl ⟨1, hp.one⟩)
    have hcz : c ≤ z ∨ z ≤ c := by
      rcases eq_or_ne c z with h | h
      · exact Or.inl h.le
      · exact hch hc hz h
    rcases hcz with h | h
    · refine Or.inl (hp.maximal (C ∩ {y | y ≤ z}) (fun y hy => ⟨(hC hy.1).1, (hC hy.1).2.1, hy.2⟩)
        (hch.mono inter_subset_left) ?_ ⟨hc, h⟩)
      rintro _ ⟨u, rfl⟩
      exact ⟨hrC (Or.inl ⟨u, rfl⟩), (hp.mem_between u).2⟩
    · refine Or.inr (hq.maximal (C ∩ {y | z ≤ y}) (fun y hy => ⟨(hC hy.1).1, hy.2, (hC hy.1).2.2⟩)
        (hch.mono inter_subset_left) ?_ ⟨hc, h⟩)
      rintro _ ⟨u, rfl⟩
      exact ⟨hrC (Or.inr ⟨u, rfl⟩), (hq.mem_between u).1⟩

/-- **An arc through a given solved charge**: at unnormalised shares, where every rule has a
production of positive charge, for solved charges `x ≤ z ≤ x'` there is a monotone arc of solved
charges from `x` to `x'` through `z`. -/
theorem exists_monotone_arc_isSolvedCharge_mem [Countable V] (hγ : ∀ R, ∃ q, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x')
    (hz : G.IsSolvedCharge γ m z) (hxz : x ≤ z) (hzx' : z ≤ x') :
    ∃ p, G.IsSolvedChargeArc γ m x x' p ∧ z ∈ range p := by
  obtain ⟨p, hpc, hpm, hp0, hp1, hps, hpx, -⟩ := exists_monotone_arc_isSolvedCharge hγ hm hx hz hxz
  obtain ⟨q, hqc, hqm, hq0, hq1, hqs, hqx, -⟩ :=
    exists_monotone_arc_isSolvedCharge hγ hm hz hx' hzx'
  obtain ⟨r, hr, hrange⟩ := (IsSolvedChargeArc.mk hpc hpm hp0 hp1 hps hpx).trans
    ⟨hqc, hqm, hq0, hq1, hqs, hqx⟩
  exact ⟨r, hr, hrange ▸ Or.inl ⟨1, hp1⟩⟩

/-- **When the arc is the only one**: at unnormalised shares, where every rule has a production of
positive charge, for solved charges `x` and `x'`: the monotone arcs of solved charges from `x` to
`x'` all have one image iff the solved charges between `x` and `x'` form a chain. -/
theorem forall_range_arc_eq_iff_isChain [Countable V] (hγ : ∀ R, ∃ q, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x') :
    (∀ p q, G.IsSolvedChargeArc γ m x x' p → G.IsSolvedChargeArc γ m x x' q →
        range p = range q) ↔
      IsChain (· ≤ ·) {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} := by
  constructor
  · rintro h y ⟨hy, hxy, hyx'⟩ y' ⟨hy', hxy', hy'x'⟩ hne
    obtain ⟨p, hp, hyp⟩ := exists_monotone_arc_isSolvedCharge_mem hγ hm hx hx' hy hxy hyx'
    obtain ⟨q, hq, hyq⟩ := exists_monotone_arc_isSolvedCharge_mem hγ hm hx hx' hy' hxy' hy'x'
    exact hp.isChain_range hyp (h p q hp hq ▸ hyq) hne
  · intro h p q hp hq
    have key : ∀ {r}, G.IsSolvedChargeArc γ m x x' r →
        range r = {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} := fun {r} hr => by
      have hsub : range r ⊆ {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} := by
        rintro _ ⟨t, rfl⟩
        exact ⟨hr.isSolvedCharge t, hr.mem_between t⟩
      exact hsub.antisymm (hr.maximal _ subset_rfl h hsub)
    rw [key hp, key hq]

end CountableSkeleton

end PricedGrammars

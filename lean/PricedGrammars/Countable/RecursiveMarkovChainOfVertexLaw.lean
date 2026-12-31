/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.PricedLawUnderFloor
public import PricedGrammars.Countable.RecursiveMarkovChain

/-!
# The chain read from a law on the vertex skeleton, and the priced chain

A law `Q` on the vertex skeleton of a recursive Markov chain `𝔠` gives a chain with the same
vertices, routines, kinds, inlets and return vertices as `𝔠`, whose row at an ordinary vertex is
`Q`'s row read on the vertices it steps to. When `Q` is strictly positive this chain has the same
vertex skeleton as `𝔠` (its rows reach the same vertices), and its vertex law is `Q`. At the law
priced by a share profile on a productive vertex skeleton under a charge floor, this is the chain
whose transition rows at the ordinary vertices are the pricing output: the reading of the chain's
vertex law applies to the priced law.

## Main definitions

* `RecursiveMarkovChain.ofVertexLaw` — the chain read from a law on the vertex skeleton.

## Main results

* `RecursiveMarkovChain.ofVertexLaw_transition_ordinary` — at an ordinary vertex its row at a
  step is the law's probability of that production; no hypothesis on the law.
* `RecursiveMarkovChain.isVertexStep_ofVertexLaw_iff`,
  `RecursiveMarkovChain.vertexSkeleton_ofVertexLaw` — at a strictly positive law it has the same
  steps, hence the same vertex skeleton (an equality of skeletons).
* `RecursiveMarkovChain.vertexLaw_ofVertexLaw_rows`, `RecursiveMarkovChain.vertexLaw_ofVertexLaw`
  — its vertex law reads the law's rows at every production (any law), and is the law, as a
  heterogeneous equality across the equal skeletons (strictly positive law).
* `RecursiveMarkovChain.ofVertexLaw_pricedLaw` — on a productive vertex skeleton, at a share
  profile and a charge with a charge floor: the chain read from the priced law has `𝔠`'s
  routines, kinds, inlets and return vertices, the pricing output as its rows at ordinary
  vertices, `𝔠`'s vertex skeleton, and the priced law as its vertex law.
* `RecursiveMarkovChain.isVertexStep_of_ofVertexLaw_transition_ne_zero`,
  `RecursiveMarkovChain.tsum_ofVertexLaw_transition_mul` — at an ordinary vertex the chain read
  from any law steps only along steps of `𝔠`, and a series against its row is the series over the
  productions of the vertex skeleton against the law's row.

## Modeling decisions

* **Rows at ordinary vertices only.** The structure carries a row `transition v` at every vertex,
  read only at an ordinary vertex; at an outlet or a call vertex the new chain keeps `𝔠`'s field,
  which nothing reads.
* **The row is the law pushed to the vertices**: `Q`'s row at `v` is a law on the productions
  `⟨v′⟩`, one per possible step, and the chain's row is its image under `⟨v′⟩ ↦ v′`.
* **Equal skeletons, equal laws across them.** The two vertex skeletons are equal as structures;
  the two laws live on them, so their identity is stated as `HEq` together with the row identity
  `RecursiveMarkovChain.vertexLaw_ofVertexLaw_rows`, which names the matching production.
* **Read, never installed.** The new chain's rows are read from a law on the skeleton (the
  pricing output, in the priced case); nothing edits `𝔠`'s rows.

## Scope

* Without strict positivity of the law, the new chain may lose steps, and its vertex skeleton need
  not be `𝔠`'s; stated at any law are the row reading
  `RecursiveMarkovChain.ofVertexLaw_transition_ordinary`, the series
  `RecursiveMarkovChain.tsum_ofVertexLaw_transition_mul`, the steps
  `RecursiveMarkovChain.isVertexStep_of_ofVertexLaw_transition_ne_zero` and the vertex law's rows
  `RecursiveMarkovChain.vertexLaw_ofVertexLaw_rows`.
* With several outlets in a routine the vertex skeleton reads one chosen outlet per call
  (`RecursiveMarkovChain.callReturnMult`); the identities hold at every chain, and the vertex
  skeleton is the chain's encoding only under `RecursiveMarkovChain.AtMostOneOutlet`.
* No run of the recursive program is treated here; the return of the chain read
  from a priced law at every outlet is
  `PricedGrammars.RecursiveMarkovChain.pricedLaw_everyOutlet_returns`.

## Tags

recursive Markov chain, vertex skeleton, vertex law, priced law, pricing output, share profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} [Countable V] (𝔠 : RecursiveMarkovChain V Rt)

/-- **The chain read from a law `Q` on the vertex skeleton** of `𝔠`: the vertices, routines,
kinds, inlets and return vertices of `𝔠`; at an ordinary vertex `v` the row giving each step `v′`
the probability `Q(⟨v′⟩|v)`; elsewhere `𝔠`'s row, which is read nowhere. -/
def ofVertexLaw (Q : 𝔠.vertexSkeleton.ProperLaw) : RecursiveMarkovChain V Rt where
  routine := 𝔠.routine
  kind := 𝔠.kind
  transition v := open scoped Classical in
    if 𝔠.kind v = .ordinary then
      PMF.map (fun p : 𝔠.vertexSkeleton.Production v => (p.1 : V)) (Q.productionLaw v)
    else 𝔠.transition v
  inlet := 𝔠.inlet
  returnVertex := 𝔠.returnVertex
  transition_routine v hv v' h := by
    simp only [hv, if_true] at h
    obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    rcases p.2 with hp | hp
    · exact 𝔠.transition_routine v hv _ hp.2
    · exact absurd hv hp.1
  returnVertex_routine := 𝔠.returnVertex_routine

variable {𝔠}

/-- At an ordinary vertex the row of the chain read from `Q` at a step is `Q`'s probability of
that production. -/
theorem ofVertexLaw_transition_ordinary (Q : 𝔠.vertexSkeleton.ProperLaw) {v : V}
    (hv : 𝔠.kind v = .ordinary) (p : 𝔠.vertexSkeleton.Production v) :
    (𝔠.ofVertexLaw Q).transition v p.1 = Q.rows v p := by
  classical
  simp only [ofVertexLaw, hv, if_true, PMF.map_apply]
  rw [tsum_eq_single p]
  · simp [ProperLaw.rows]
  · intro q hq
    rw [if_neg]
    exact fun h => hq (Subtype.ext h.symm)

/-- At a strictly positive law the chain read from it has the same steps as `𝔠`. -/
theorem isVertexStep_ofVertexLaw_iff (Q : 𝔠.vertexSkeleton.ProperLaw) (hQ : IsPositiveLaw Q)
    (v v' : V) : (𝔠.ofVertexLaw Q).IsVertexStep v v' ↔ 𝔠.IsVertexStep v v' := by
  classical
  constructor
  · rintro (⟨hk, h⟩ | ⟨hk, rfl⟩)
    · change 𝔠.kind v = .ordinary at hk
      simp only [ofVertexLaw, hk, if_true] at h
      obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact p.2
    · exact Or.inr ⟨hk, rfl⟩
  · rintro (⟨hk, h⟩ | ⟨hk, rfl⟩)
    · refine Or.inl ⟨hk, ?_⟩
      have := ofVertexLaw_transition_ordinary Q hk ⟨v', Or.inl ⟨hk, h⟩⟩
      rw [this]
      exact (hQ v _).ne'
    · exact Or.inr ⟨hk, rfl⟩

/-- **At a strictly positive law the chain read from it has `𝔠`'s vertex skeleton.** -/
theorem vertexSkeleton_ofVertexLaw (Q : 𝔠.vertexSkeleton.ProperLaw) (hQ : IsPositiveLaw Q) :
    (𝔠.ofVertexLaw Q).vertexSkeleton = 𝔠.vertexSkeleton := by
  have h : (𝔠.ofVertexLaw Q).IsVertexStep = 𝔠.IsVertexStep :=
    funext fun v => funext fun v' => propext (isVertexStep_ofVertexLaw_iff Q hQ v v')
  have key : ∀ {P P' : V → V → Prop}, P = P' → ∀ c n c' n',
      (CountableSkeleton.mk (fun v => {v' // P v v'}) c n fun v p => 𝔠.vertexMult v p.1) =
        CountableSkeleton.mk (fun v => {v' // P' v v'}) c' n' fun v p => 𝔠.vertexMult v p.1 := by
    intro P P' hP c n c' n'
    subst hP
    rfl
  exact key h _ _ _ _

/-- The vertex law of the chain read from `Q` gives each production the probability `Q` gives the
production of `𝔠`'s vertex skeleton with the same target. -/
theorem vertexLaw_ofVertexLaw_rows (Q : 𝔠.vertexSkeleton.ProperLaw) (v : V)
    (p : (𝔠.ofVertexLaw Q).vertexSkeleton.Production v) (hp : 𝔠.IsVertexStep v p.1) :
    (𝔠.ofVertexLaw Q).vertexLaw.rows v p = Q.rows v ⟨p.1, hp⟩ := by
  by_cases hk : 𝔠.kind v = .ordinary
  · rw [vertexLaw_rows_ordinary (𝔠 := 𝔠.ofVertexLaw Q) hk]
    exact ofVertexLaw_transition_ordinary Q hk ⟨p.1, hp⟩
  · rw [vertexLaw_rows_of_not_ordinary (𝔠 := 𝔠.ofVertexLaw Q) hk]
    have hsum := Q.tsum_rows v
    rw [tsum_eq_single (f := Q.rows v) (⟨p.1, hp⟩ : 𝔠.vertexSkeleton.Production v)] at hsum
    · exact hsum.symm
    · rintro ⟨w, hw⟩ hne
      exfalso
      rcases hw with hw | ⟨_, rfl⟩
      · exact hk hw.1
      · rcases hp with hp | ⟨_, hp⟩
        · exact hk hp.1
        · exact hne (Subtype.ext hp.symm)

/-- **At a strictly positive law the vertex law of the chain read from it is the law**, across the
equal vertex skeletons. -/
theorem vertexLaw_ofVertexLaw (Q : 𝔠.vertexSkeleton.ProperLaw) (hQ : IsPositiveLaw Q) :
    (𝔠.ofVertexLaw Q).vertexLaw ≍ Q := by
  have h : (𝔠.ofVertexLaw Q).IsVertexStep = 𝔠.IsVertexStep :=
    funext fun v => funext fun v' => propext (isVertexStep_ofVertexLaw_iff Q hQ v v')
  have hr := vertexLaw_ofVertexLaw_rows Q
  have key : ∀ {P P' : V → V → Prop} (hP : P = P') (c n c' n')
      (L : (CountableSkeleton.mk (fun v => {v' // P v v'}) c n
        fun v p => 𝔠.vertexMult v p.1).ProperLaw)
      (Q' : (CountableSkeleton.mk (fun v => {v' // P' v v'}) c' n'
        fun v p => 𝔠.vertexMult v p.1).ProperLaw),
      (∀ v v' (h : P v v') (h' : P' v v'), L.rows v ⟨v', h⟩ = Q'.rows v ⟨v', h'⟩) → L ≍ Q' := by
    intro P P' hP c n c' n' L Q' hLQ
    subst hP
    refine heq_of_eq ?_
    cases L with | mk L =>
    cases Q' with | mk Q' =>
    congr 1
    funext v
    ext ⟨v', hv'⟩
    exact hLQ v v' hv' hv'
  exact key h _ _ _ _ _ _ fun v v' h1 h2 => hr v ⟨v', h1⟩ h2

/-- **The priced law is the vertex law of a chain**: on a productive vertex skeleton, at a share
profile `sp` and a charge with a charge floor, the chain read from the law priced at the solved
charge `Γ̄_sp` has the routines, kinds, inlets and return vertices of `𝔠`, the pricing output as its
row at every ordinary vertex, the vertex skeleton of `𝔠`, and the priced law as its vertex law. -/
theorem ofVertexLaw_pricedLaw (hP : 𝔠.vertexSkeleton.Productive)
    {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0} (hfl : 𝔠.vertexSkeleton.HasChargeFloor γ)
    {sp : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0∞}
    (hsp : 𝔠.vertexSkeleton.IsShareProfile sp) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp hfl
    (𝔠.ofVertexLaw h.pricedLaw).routine = 𝔠.routine ∧
    (𝔠.ofVertexLaw h.pricedLaw).kind = 𝔠.kind ∧
    (𝔠.ofVertexLaw h.pricedLaw).inlet = 𝔠.inlet ∧
    (𝔠.ofVertexLaw h.pricedLaw).returnVertex = 𝔠.returnVertex ∧
    (∀ v, 𝔠.kind v = .ordinary → ∀ p : 𝔠.vertexSkeleton.Production v,
      (𝔠.ofVertexLaw h.pricedLaw).transition v p.1 =
        𝔠.vertexSkeleton.pricingOutput γ sp (𝔠.vertexSkeleton.chargedLfp γ sp) v p) ∧
    (𝔠.ofVertexLaw h.pricedLaw).vertexSkeleton = 𝔠.vertexSkeleton ∧
    (𝔠.ofVertexLaw h.pricedLaw).vertexLaw ≍ h.pricedLaw := by
  intro h
  have hpos := h.isPositiveLaw_pricedLaw hsp.1
  refine ⟨rfl, rfl, rfl, rfl, fun v hv p => ?_, vertexSkeleton_ofVertexLaw _ hpos,
    vertexLaw_ofVertexLaw _ hpos⟩
  rw [ofVertexLaw_transition_ordinary _ hv p, h.pricedLaw_rows]

/-- At an ordinary vertex the chain read from a law on the vertex skeleton steps only along steps
of the chain. -/
theorem isVertexStep_of_ofVertexLaw_transition_ne_zero {Q : 𝔠.vertexSkeleton.ProperLaw}
    {v w : V} (hv : 𝔠.kind v = .ordinary) (hw : (𝔠.ofVertexLaw Q).transition v w ≠ 0) :
    𝔠.IsVertexStep v w := by
  classical
  simp only [ofVertexLaw, hv, if_true] at hw
  obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  exact p.2

/-- At an ordinary vertex a series against the row of the chain read from a law is the series over
the productions of the vertex skeleton against the law's row. -/
theorem tsum_ofVertexLaw_transition_mul {Q : 𝔠.vertexSkeleton.ProperLaw} {v : V}
    (hv : 𝔠.kind v = .ordinary) (f : V → ℝ≥0∞) :
    ∑' w, (𝔠.ofVertexLaw Q).transition v w * f w =
      ∑' p : 𝔠.vertexSkeleton.Production v, Q.rows v p * f p.1 := by
  rw [← tsum_subtype_eq_of_support_subset (s := {w | 𝔠.IsVertexStep v w})
    (f := fun w => (𝔠.ofVertexLaw Q).transition v w * f w) ?_]
  · exact tsum_congr fun p => by rw [ofVertexLaw_transition_ordinary Q hv p]
  · intro w hw
    exact isVertexStep_of_ofVertexLaw_transition_ne_zero hv (left_ne_zero_of_mul hw)

end RecursiveMarkovChain

end PricedGrammars

end

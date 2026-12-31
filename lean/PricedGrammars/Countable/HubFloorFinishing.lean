/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FixedPointDichotomy
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Countable.ComponentFirstReturnFinishing
import PricedGrammars.Countable.ComponentLocalExtinction
import PricedGrammars.Countable.CoreRuleSetEvents
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LocalSurvivalIrreducible

/-!
# Hub floors and finishing

The zero-one law of avoidance read on the derivation tree of a proper law (the law of
`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`). If from every rule the derivation
tree meets a rule set `A` with probability bounded below, then on survival it meets `A` at
infinitely many depths, almost surely. Three consequences are drawn. A hub floor at `o` leaves no
open block at `o`, so either the derivation from `o` cut at `{o}` finishes or the first-return mass
`frm_o(1)` is infinite. On a productive skeleton at a strictly positive law, a hub floor at `o`
makes finishing from a rule reachable from `o` the local condition `frm_o(1) ≤ 1`; at an irreducible
such law it empties cell 6, and cell 4 where every rule has finitely many productions. Under uniform
return to a finite rule set with boundedly many references per production, an irreducible strictly
positive law on a productive skeleton finishes exactly at local rate at most one. A last group reads
local extinction as extinction when the pieces cut at `A` finish, and so at block growth rate below
one at `{o}`.

## Main results

* `PricedGrammars.CountableSkeleton.ae_mem_extinct_or_not_mem_locallyExtinct_of_avoidanceVector_le`,
  `PricedGrammars.CountableSkeleton.localExtinctionProb_eq_extinctionVector_of_avoidanceVector_le`
  — under `avoidanceVector Q.rows A ≤ q < 1` everywhere: almost surely finished or `A` at
  infinitely many depths, and `q(R, A) = q(R)`.
* `PricedGrammars.CountableSkeleton.ae_mem_extinct_killedRegion_of_finite`,
  `PricedGrammars.CountableSkeleton.finiteLeafUnfinishedMass_eq_zero_of_avoidanceVector_le` —
  under the same floor at `V₀`, a piece cut at `V₀` with finitely many core references is finite
  almost surely, and the finite-leaf unfinished mass vanishes.
* `PricedGrammars.CountableSkeleton.unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_hubFloor`
  — a hub floor at `o` gives `em_{{o}}(o) = 0` or `frm_o(1) = ∞`.
* `PricedGrammars.CountableSkeleton.extinctionVector_eq_one_iff_firstReturnMass_le_one_of_hubFloor`
  — productive skeleton, strictly positive law, hub floor at `o`, `R` reachable from `o`:
  `q_R = 1` iff `frm_o(1) ≤ 1` iff some finite positive `y` on the component of `o` has
  `M_Q|_{C(o)} y ≤ y`; rules may have infinitely many productions and unboundedly many references
  per production.
* `PricedGrammars.CountableSkeleton.not_isCell4_of_hubFloor` (finitely many productions at every
  rule), `PricedGrammars.CountableSkeleton.not_isCell6_of_hubFloor` — at an irreducible strictly
  positive law on a productive skeleton with a hub floor, cells 4 and 6 are empty.
* `PricedGrammars.CountableSkeleton.div_add_avoidanceVector_le_one_of_uniformReturn`,
  `PricedGrammars.CountableSkeleton.isFinishing_iff_localRate_le_one_of_uniformReturn` — at most
  `bd` references per production and expected `V₀`-mass at least `c` within `n₀` generations from
  every rule give a floor `c / Σ_{k<n₀} bd^k` on meeting `V₀`; for a finite `V₀` at an irreducible
  strictly positive law on a productive skeleton, the law finishes iff `ρ_loc(o) ≤ 1`.
* `PricedGrammars.CountableSkeleton.localExtinctionProb_eq_extinctionVector_of_killedRegion`,
  `CountableSkeleton.localExtinctionProb_singleton_eq_of_blockGrowthRate_lt_one`
  — if the killed region at `A` finishes from every rule then `q(R, A) = q(R)`; at an irreducible
  strictly positive law with `ρ_blk(o) < 1`, `q(R, {o}) = q(R)` at every rule.

## Modeling decisions

* Every event is an event of the production array of the law (one sample space for every start
  rule); the piece cut at `V₀` is the tree of the killed region at `V₀` read from the same array.
* A hub floor is taken in the library's form `c + avoidanceVector Q.rows {o} R ≤ 1`
  (`CountableSkeleton.HasHubFloor`), the avoidance vector being the probability of never meeting `o`
  (`CountableSkeleton.productionArrayLaw_avoidsFrom_zero`).
* Uniform return is stated through the mean matrix: the expected number of nodes of rules of `V₀`
  in the first `n₀` generations is `Σ_{k<n₀} Σ'_S V₀.indicator ((M_Q^k) R) S`.
* The readings assume countably many rules (`[Countable V]`), which the measurability of the events
  of infinitely many generations needs.
* The fact that two children maps agreeing on a tree have the same nodes is
  `MarkedGaltonWatson.isNode_iff_of_forall_isNode`, in
  `PricedGrammars/Classical/Probability/GaltonWatson/Marked/Process.lean`.

## Scope

* Only cells 4 and 6 are treated here; cell 5 is not treated here.
* For uniform return, the equality of the global and local rates is not proved here; only the
  floor, the zero-one consequence and the finishing criterion are.
* At `ρ_blk(o) < 1` strong local survival is proved here at the single set `{o}`; the equality
  `q(R, A) = q(R)` at every finite nonempty `A` is
  `CountableSkeleton.hasStrongLocalSurvival_of_blockGrowthRate_lt_one_of_isIrreducible`.
* Read at one start, strong local survival can depend on the start where no rule can finish
  (`PricedGrammars/Witness/CountableBranchingClimbWitness.lean`).

## Tags

hub floor, zero-one law, local survival, finishing, open block, killed region, branching process
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The zero-one law of avoidance at the grammar's data -/

/-- **A floor on avoidance forces visits on survival**: if from every rule the derivation tree
avoids `A` with probability at most `q < 1`, then almost surely the tree from `R` finishes or
meets `A` at infinitely many depths. -/
theorem ae_mem_extinct_or_not_mem_locallyExtinct_of_avoidanceVector_le [Countable V]
    (Q : G.ProperLaw) (A : Set V) {q : ℝ≥0∞} (hq : q < 1)
    (hfloor : ∀ S, G.avoidanceVector Q.rows A S ≤ q) (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw, ω ∈ Extinct G.mult R ∨ ω ∉ LocallyExtinct G.mult A R :=
  ae_mem_extinct_or_not_mem_locallyExtinct Q.productionMeasure measurableChildren_mult A R hq
    fun S => (productionArrayLaw_avoidsFrom_zero Q A S).trans_le (hfloor S)

/-- **Under a floor on avoidance, local extinction is extinction**: if from every rule the
derivation tree avoids `A` with probability at most `q < 1`, then `q(R, A) = q(R)` at every rule. -/
theorem localExtinctionProb_eq_extinctionVector_of_avoidanceVector_le [Countable V]
    (Q : G.ProperLaw) (A : Set V) {q : ℝ≥0∞} (hq : q < 1)
    (hfloor : ∀ S, G.avoidanceVector Q.rows A S ≤ q) (R : V) :
    G.localExtinctionProb Q.rows A R = G.extinctionVector Q.rows R := by
  rw [← productionArrayLaw_locallyExtinct_diff_extinct_add Q A R]
  have h0 : Q.productionArrayLaw (LocallyExtinct G.mult A R \ Extinct G.mult R) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_mem_extinct_or_not_mem_locallyExtinct_of_avoidanceVector_le Q A hq hfloor R]
      with ω h hω
    rcases h with h | h
    · exact hω.2 h
    · exact h hω.1
  rw [h0, zero_add]

/-! ### The piece cut at a rule set under a floor -/

open Classical in
/-- A production without references into `V₀` keeps its references in the killed region at `V₀`. -/
theorem killedRegion_mult_eq_of_degree_eq_zero (V₀ : Set V) {T : V} (p : G.Production T)
    (h : ((G.mult T p).filter (· ∈ V₀)).degree = 0) :
    (G.killedRegion V₀).mult T p = G.mult T p := by
  rw [Finsupp.degree_eq_zero_iff] at h
  ext S
  have hS := DFunLike.congr_fun h S
  simp only [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply] at hS ⊢
  split_ifs at hS ⊢ <;> simp_all

open Classical in
/-- Below the root, a node of the killed region at `V₀` has its rule outside `V₀`. -/
theorem typeAt_notMem_of_isNode_killedRegion {V₀ : Set V} {R : V} {ω : Sample G.Production}
    {u : Address V} (hu : IsNode (G.killedRegion V₀).mult R ω u) (hne : u ≠ []) :
    typeAt R u ∉ V₀ := by
  induction u generalizing R ω with
  | nil => exact absurd rfl hne
  | cons s v ih =>
    obtain ⟨S, i⟩ := s
    rw [isNode_cons] at hu
    rcases v with _ | ⟨s', v⟩
    · change S ∉ V₀
      intro hS
      have h1 := hu.1
      simp [hS] at h1
    · exact ih hu.2 (List.cons_ne_nil _ _)

open Classical in
/-- **Where survival forces infinitely many visits, a piece with finitely many core references is
finite**: if from every rule the derivation tree almost surely finishes or meets `V₀` at infinitely
many depths, then almost surely the tree of the killed region at `V₀` from `R` is finite as soon as
finitely many of its nodes draw a production referencing `V₀`. -/
theorem ae_mem_extinct_killedRegion_of_finite_of_ae [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (h : ∀ S, ∀ᵐ ω ∂Q.productionArrayLaw,
      ω ∈ Extinct G.mult S ∨ ω ∉ LocallyExtinct G.mult V₀ S) (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw, {u : Address V | IsNode (G.killedRegion V₀).mult R ω u ∧
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite →
      ω ∈ Extinct (G.killedRegion V₀).mult R := by
  have h1 : ∀ u T, ∀ᵐ ω ∂Q.productionArrayLaw,
      shift u ω ∈ Extinct G.mult T ∨ shift u ω ∉ LocallyExtinct G.mult V₀ T := fun u T =>
    (measurePreserving_shift Q.productionMeasure u).quasiMeasurePreserving.ae (h T)
  filter_upwards [ae_all_iff.2 fun u => ae_all_iff.2 fun T => h1 u T] with ω hω hfin
  by_contra hne
  obtain ⟨u, hu, hsu⟩ : ∃ u ∈ generation (G.killedRegion V₀).mult
      (hfin.toFinset.sup List.length + 1) R ω,
      shift u ω ∉ Extinct (G.killedRegion V₀).mult (typeAt R u) := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hne ((mem_extinct_iff_shift _).2 h)
  obtain ⟨hlen, hunode⟩ := mem_generation.1 hu
  have hune : u ≠ [] := by
    rintro rfl
    simp at hlen
  have hagree : ∀ v, IsNode (G.killedRegion V₀).mult (typeAt R u) (shift u ω) v →
      G.mult (typeAt (typeAt R u) v) (shift u ω v (typeAt (typeAt R u) v)) =
        (G.killedRegion V₀).mult (typeAt (typeAt R u) v)
          (shift u ω v (typeAt (typeAt R u) v)) := by
    intro v hv
    have huv : IsNode (G.killedRegion V₀).mult R ω (u ++ v) :=
      (isNode_append R ω u v).2 ⟨hunode, hv⟩
    have hdeg :
        ((G.mult (typeAt R (u ++ v)) (markAt R ω (u ++ v))).filter (· ∈ V₀)).degree = 0 := by
      by_contra hd
      have hm := Finset.le_sup (f := List.length) (hfin.mem_toFinset.2 ⟨huv, hd⟩)
      simp only [List.length_append] at hm
      omega
    rw [shift_apply, ← typeAt_append]
    exact (killedRegion_mult_eq_of_degree_eq_zero V₀ _ hdeg).symm
  have hiff := isNode_iff_of_forall_isNode hagree
  refine (hω u (typeAt R u)).elim (fun hE => hsu ?_) fun hL => hL ⟨0, fun m _ v hv => ?_⟩
  · rw [mem_extinct_iff_finite] at hE ⊢
    simpa only [hiff] using hE
  · have hv' := (hiff v).1 (mem_generation.1 hv).2
    have huv : IsNode (G.killedRegion V₀).mult R ω (u ++ v) :=
      (isNode_append R ω u v).2 ⟨hunode, hv'⟩
    have := typeAt_notMem_of_isNode_killedRegion huv (by simp [hune])
    rwa [typeAt_append] at this

open Classical in
/-- **Under a floor on avoidance, a piece with finitely many core references is finite**: if from
every rule the derivation tree avoids `V₀` with probability at most `q < 1`, then almost surely the
tree of the killed region at `V₀` from `R` is finite as soon as finitely many of its nodes draw a
production referencing `V₀`. -/
theorem ae_mem_extinct_killedRegion_of_finite [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    {q : ℝ≥0∞} (hq : q < 1) (hfloor : ∀ S, G.avoidanceVector Q.rows V₀ S ≤ q) (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw, {u : Address V | IsNode (G.killedRegion V₀).mult R ω u ∧
        ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite →
      ω ∈ Extinct (G.killedRegion V₀).mult R :=
  ae_mem_extinct_killedRegion_of_finite_of_ae Q V₀
    (ae_mem_extinct_or_not_mem_locallyExtinct_of_avoidanceVector_le Q V₀ hq hfloor) R

open Classical in
/-- **Where survival forces infinitely many visits there is no open block**: if from every rule the
derivation tree almost surely finishes or meets `V₀` at infinitely many depths, the finite-leaf
unfinished mass at `V₀` is zero at every rule. -/
theorem finiteLeafUnfinishedMass_eq_zero_of_ae [Countable V] (Q : G.ProperLaw) (V₀ : Set V)
    (h : ∀ S, ∀ᵐ ω ∂Q.productionArrayLaw,
      ω ∈ Extinct G.mult S ∨ ω ∉ LocallyExtinct G.mult V₀ S) (R : V) :
    G.finiteLeafUnfinishedMass Q.rows V₀ R = 0 := by
  rw [finiteLeafUnfinishedMass, tsub_eq_zero_iff_le, ← productionArrayLaw_toKilledRegion_finite,
    rowMass_eq_extinctionVector, ← ProperLaw.toKilledRegion_rows Q V₀,
    ← productionArrayLaw_extinct]
  refine measure_mono_ae ?_
  filter_upwards [ae_mem_extinct_killedRegion_of_finite_of_ae Q V₀ h R] with ω h hfin
  exact h hfin

open Classical in
/-- **Under a floor on avoidance there is no open block**: if from every rule the derivation tree
avoids `V₀` with probability at most `q < 1`, the finite-leaf unfinished mass at `V₀` is zero at
every rule. -/
theorem finiteLeafUnfinishedMass_eq_zero_of_avoidanceVector_le [Countable V] (Q : G.ProperLaw)
    (V₀ : Set V) {q : ℝ≥0∞} (hq : q < 1) (hfloor : ∀ S, G.avoidanceVector Q.rows V₀ S ≤ q)
    (R : V) : G.finiteLeafUnfinishedMass Q.rows V₀ R = 0 :=
  finiteLeafUnfinishedMass_eq_zero_of_ae Q V₀
    (ae_mem_extinct_or_not_mem_locallyExtinct_of_avoidanceVector_le Q V₀ hq hfloor) R

/-! ### A hub floor -/

/-- The floor of a hub floor on avoidance: `c + avoidanceVector ≤ 1` with `c > 0` bounds the
avoidance vector by `1 - c < 1`. -/
theorem avoidanceVector_le_one_sub_of_hubFloor {Q : ∀ R, G.Production R → ℝ≥0∞} {A : Set V}
    {c : ℝ≥0∞} (hc : 0 < c) (hfloor : ∀ R, c + G.avoidanceVector Q A R ≤ 1) :
    1 - c < 1 ∧ ∀ R, G.avoidanceVector Q A R ≤ 1 - c := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne', fun R => hV.elim R⟩
  obtain ⟨R⟩ := hV
  have hc1 : c ≤ 1 := le_trans le_self_add (hfloor R)
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  exact ⟨ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne',
    fun R => ENNReal.le_sub_of_add_le_left hct (hfloor R)⟩

/-- **A hub floor makes every rule reach the hub.** -/
theorem reach_of_hubFloor (Q : G.ProperLaw) {o : V} {c : ℝ≥0∞} (hc : 0 < c)
    (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) (R : V) : G.Reach R o := by
  by_contra h
  have h1 := hfloor R
  rw [avoidanceVector_eq_one_of_not_reach Q h] at h1
  have h2 : c + 1 ≤ 0 + 1 := by rwa [zero_add]
  exact hc.ne' (le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h2) bot_le)

/-- **A hub floor: no open block or an infinite first-return mass**: with a hub floor at `o`,
either the derivation from `o` cut at `{o}` finishes with probability one, or the first-return
mass `frm_o(1)` is infinite. -/
theorem unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_hubFloor [Countable V]
    (Q : G.ProperLaw) {o : V} {c : ℝ≥0∞} (hc : 0 < c)
    (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) :
    G.unfinishedMass Q.rows {o} o = 0 ∨ G.firstReturnMass Q.rows o = ⊤ := by
  by_cases hf : G.firstReturnMass Q.rows o = ⊤
  · exact Or.inr hf
  left
  obtain ⟨hq, hle⟩ := avoidanceVector_le_one_sub_of_hubFloor (A := {o}) hc hfloor
  have hfin := finiteLeafUnfinishedMass_eq_zero_of_avoidanceVector_le Q {o} hq hle o
  have hinf : G.infiniteLeafUnfinishedMass Q.rows {o} o = 0 := by
    refine infiniteLeafUnfinishedMass_eq_zero Q {o} ?_
    rw [potential_taboo_apply_eq_firstEntranceKernel_smul Q.rows {o} ⟨o, Set.mem_singleton o⟩,
      NonnegKernel.smul_apply, tsum_eq_single ⟨o, Set.mem_singleton o⟩ fun j hj =>
        absurd (Subtype.ext (Set.mem_singleton_iff.1 j.2)) hj,
      mul_one, NonnegKernel.firstEntranceKernel_singleton_apply_self]
    exact hf
  have h := rowMass_add_finiteLeafUnfinishedMass_add_infiniteLeafUnfinishedMass Q {o} o
  rw [hfin, hinf, add_zero, add_zero] at h
  exact (rowMass_eq_one_iff_unfinishedMass_eq_zero Q {o} o).1 h

/-- **Finishing as a local fact under a hub floor**: with a hub floor at `o`, at every rule `R`
reachable from `o`, the law finishes from `R` iff `frm_o(1) ≤ 1`, iff some finite positive `y` on
the component of `o` has `M_Q|_{C(o)} y ≤ y`. Rules may have infinitely many productions;
productions may have unboundedly many references. Here `G` is productive and `Q` is strictly
positive. -/
theorem extinctionVector_eq_one_iff_firstReturnMass_le_one_of_hubFloor [Countable V]
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o : V} {c : ℝ≥0∞}
    (hc : 0 < c) (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) {R : V}
    (hR : G.Reach o R) :
    (G.extinctionVector Q.rows R = 1 ↔ G.firstReturnMass Q.rows o ≤ 1) ∧
      (G.firstReturnMass Q.rows o ≤ 1 ↔ ∃ y : G.component o → ℝ≥0∞, (∀ S, 0 < y S) ∧
        (∀ S, y S ≠ ⊤) ∧ (G.meanMatrix Q.rows).restrict (G.component o) • y ≤ y) := by
  have hy := (firstReturnMass_le_one_iff_localRate_le_one Q.rows o).trans
    (localRate_le_one_iff_exists_restrict_smul_le hQ o)
  refine ⟨?_, hy⟩
  have hRC : R ∈ G.component o := mem_component_iff.2 ⟨hR, reach_of_hubFloor Q hc hfloor R⟩
  rw [extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_exists_restrict_smul_le hG hQ o hRC,
    ← hy]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine (unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_hubFloor Q hc hfloor).resolve_right
    fun ht => ?_
  rw [ht] at h
  exact absurd h (by simp)

/-- **Under a hub floor a law that does not finish has local rate above one**: at an irreducible
strictly positive law with a hub floor at `o`, if the law fails to finish from some rule, then
`ρ_loc(o) > 1`. Here `G` is productive. -/
theorem one_lt_localRate_of_hubFloor [Countable V] (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} {c : ℝ≥0∞}
    (hc : 0 < c) (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1)
    (hfin : ¬ G.IsFinishing Q.rows) : 1 < G.localRate Q.rows o := by
  rw [← not_le, ← firstReturnMass_le_one_iff_localRate_le_one]
  intro h
  refine hfin (funext fun R => ?_)
  exact ((extinctionVector_eq_one_iff_firstReturnMass_le_one_of_hubFloor hG hQ hc hfloor
    (reach_of_isIrreducible hQ hirr o R)).1).2 h

/-- **A hub floor empties cell 6**: at an irreducible strictly positive law with a hub floor, the
law is not in cell 6 (no global survival at local rate at most one). Here `G` is productive. -/
theorem not_isCell6_of_hubFloor [Countable V] (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} {c : ℝ≥0∞}
    (hc : 0 < c) (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) :
    ¬ G.IsCell6 Q.rows := fun h =>
  absurd (h.2.2 o) (not_le.2 (one_lt_localRate_of_hubFloor hG hQ hirr hc hfloor h.2.1))

/-- **A hub floor empties cell 4**: at an irreducible strictly positive law on a skeleton with
finitely many productions at every rule with a hub floor, the law is not in cell 4 (no global
survival at global rate one). Here `G` is productive. -/
theorem not_isCell4_of_hubFloor [Countable V] (hG : G.Productive) (hrow : G.HasFiniteProductions)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    {o : V} {c : ℝ≥0∞} (hc : 0 < c) (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) :
    ¬ G.IsCell4 Q.rows := fun h => by
  have h1 := one_lt_localRate_of_hubFloor hG hQ hirr hc hfloor h.2
  have h2 := localRate_le_globalRate_of_leastShareScale hrow Q hirr o
  rw [h.1 o] at h2
  exact absurd h2 (not_le.2 h1)

/-! ### Uniform return to a finite rule set -/

/-- With at most `bd` references per production, generation `n` of the derivation tree has at most
`bd ^ n` nodes. -/
theorem card_generation_le_pow {bd : ℕ} (hbd : G.RefsBoundedBy bd) (n : ℕ) (R : V)
    (ω : Sample G.Production) : (generation G.mult n R ω).card ≤ bd ^ n :=
  MarkedGaltonWatson.card_generation_le_pow hbd n R ω

/-- **Uniform return gives a floor on avoidance**: with at most `bd` references per production, if
from every rule the expected number of nodes of rules of `V₀` in the first `n₀` generations is at
least `c`, then from every rule the derivation tree meets `V₀` with probability at least
`c / Σ_{k < n₀} bd^k`, a constant depending only on `c`, `n₀` and `bd`. -/
theorem div_add_avoidanceVector_le_one_of_uniformReturn [Countable V] (Q : G.ProperLaw)
    (V₀ : Set V) {bd n₀ : ℕ} (hbd : G.RefsBoundedBy bd) {c : ℝ≥0∞}
    (hmass : ∀ R, c ≤ ∑ k ∈ Finset.range n₀, ∑' S, V₀.indicator ((G.meanMatrix Q.rows ^ k) R) S)
    (R : V) :
    c / ∑ k ∈ Finset.range n₀, (bd : ℝ≥0∞) ^ k + G.avoidanceVector Q.rows V₀ R ≤ 1 := by
  classical
  set B : ℝ≥0∞ := ∑ k ∈ Finset.range n₀, (bd : ℝ≥0∞) ^ k with hB
  set N : Sample G.Production → ℝ≥0∞ := fun ω => ∑ k ∈ Finset.range n₀,
    ∑ u ∈ generation G.mult k R ω, V₀.indicator 1 (typeAt R u) with hN
  have hNm : Measurable N := Finset.measurable_sum _ fun k _ =>
    measurable_sum_generation measurableChildren_mult k R fun _ => measurable_const
  have hEN : ∫⁻ ω, N ω ∂Q.productionArrayLaw =
      ∑ k ∈ Finset.range n₀, ∑' S, V₀.indicator ((G.meanMatrix Q.rows ^ k) R) S := by
    rw [lintegral_finsetSum _ fun k _ =>
      measurable_sum_generation measurableChildren_mult k R fun _ => measurable_const]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := lintegral_sum_generation Q.productionMeasure measurableChildren_mult
      (f := fun S _ => V₀.indicator 1 S) (fun _ => measurable_const) k R
    simp only [lintegral_const, measure_univ, mul_one] at h
    rw [ProperLaw.productionArrayLaw, h, meanMatrix_offspringLaw_mult, NonnegKernel.smul_apply]
    refine tsum_congr fun S => ?_
    by_cases hS : S ∈ V₀ <;> simp [hS]
  have hNB : ∀ ω, N ω ≤ B * {ω | N ω ≠ 0}.indicator 1 ω := by
    intro ω
    by_cases h0 : N ω = 0
    · rw [h0]
      exact zero_le
    rw [Set.indicator_of_mem (show ω ∈ {ω | N ω ≠ 0} from h0), Pi.one_apply, mul_one, hB]
    refine Finset.sum_le_sum fun k _ => ?_
    calc ∑ u ∈ generation G.mult k R ω, V₀.indicator 1 (typeAt R u)
        ≤ ∑ u ∈ generation G.mult k R ω, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun u _ => Set.indicator_le_self' (fun _ _ => zero_le) _
      _ = ((generation G.mult k R ω).card : ℝ≥0∞) := by simp
      _ ≤ (bd : ℝ≥0∞) ^ k := by exact_mod_cast card_generation_le_pow hbd k R ω
  have hmeasNe : MeasurableSet {ω | N ω ≠ 0} := (hNm (measurableSet_singleton 0)).compl
  have h1 : c ≤ B * Q.productionArrayLaw {ω | N ω ≠ 0} := by
    calc c ≤ ∫⁻ ω, N ω ∂Q.productionArrayLaw := (hmass R).trans hEN.ge
      _ ≤ ∫⁻ ω, B * {ω | N ω ≠ 0}.indicator 1 ω ∂Q.productionArrayLaw := lintegral_mono hNB
      _ = B * Q.productionArrayLaw {ω | N ω ≠ 0} := by
          rw [lintegral_const_mul B (measurable_one.indicator hmeasNe),
            lintegral_indicator_one hmeasNe]
  have h2 : Q.productionArrayLaw {ω | N ω ≠ 0} + G.avoidanceVector Q.rows V₀ R ≤ 1 := by
    have hd : Disjoint {ω | N ω ≠ 0} (AvoidsFrom G.mult V₀ 0 R) := by
      refine Set.disjoint_left.2 fun ω hω hA => (show N ω ≠ 0 from hω) ?_
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u hu => ?_
      exact Set.indicator_of_notMem (hA k (Nat.zero_le k) u hu) _
    rw [← productionArrayLaw_avoidsFrom_zero Q V₀ R,
      ← measure_union hd (measurableSet_avoidsFrom measurableChildren_mult V₀ 0 R)]
    exact prob_le_one
  rw [mul_comm] at h1
  refine le_trans ?_ h2
  gcongr
  exact ENNReal.div_le_of_le_mul h1

/-- **Under uniform return to a finite rule set, finishing is local rate at most one**: at an
irreducible strictly positive law on a productive skeleton with at most `bd` references per
production, if a finite rule set `V₀`, `n₀` and `c > 0` give expected `V₀`-mass at least `c` within
`n₀` generations from every rule, then the law finishes from every rule iff `ρ_loc(o) ≤ 1`. -/
theorem isFinishing_iff_localRate_le_one_of_uniformReturn [Countable V] (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    {V₀ : Set V} (hV₀ : V₀.Finite) {bd n₀ : ℕ} (hbd : G.RefsBoundedBy bd) {c : ℝ≥0∞}
    (hc : 0 < c)
    (hmass : ∀ R, c ≤ ∑ k ∈ Finset.range n₀, ∑' S, V₀.indicator ((G.meanMatrix Q.rows ^ k) R) S)
    (o : V) : G.IsFinishing Q.rows ↔ G.localRate Q.rows o ≤ 1 := by
  constructor
  · intro hfin
    by_contra hlt
    obtain ⟨R⟩ : Nonempty V := ⟨o⟩
    have := extinctionVector_lt_one_of_one_lt_localRate hG hQ hirr (not_le.1 hlt) R
    rw [hfin] at this
    exact lt_irrefl _ this
  · intro ho
    have hB : (∑ k ∈ Finset.range n₀, (bd : ℝ≥0∞) ^ k) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun k _ => ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd)
    obtain ⟨hq, hle⟩ := avoidanceVector_le_one_sub_of_hubFloor (A := V₀)
      (ENNReal.div_pos hc.ne' hB) (div_add_avoidanceVector_le_one_of_uniformReturn Q V₀ hbd hmass)
    funext R
    rw [← localExtinctionProb_eq_extinctionVector_of_avoidanceVector_le Q V₀ hq hle R]
    exact localExtinctionProb_eq_one_of_finite hG hQ hirr ho hV₀ R

/-! ### Finished pieces and local extinction -/

/-- **If avoiding `A` forces finishing, finitely many visits force finishing**: if from every rule,
almost surely, a derivation tree with no node of a rule of `A` is finite, then `q(R, A) = q(R)` at
every rule. -/
theorem localExtinctionProb_eq_extinctionVector_of_ae_avoidsFrom [Countable V]
    (Q : G.ProperLaw) (A : Set V)
    (h : ∀ S, ∀ᵐ ω ∂Q.productionArrayLaw, ω ∈ AvoidsFrom G.mult A 0 S → ω ∈ Extinct G.mult S)
    (R : V) : G.localExtinctionProb Q.rows A R = G.extinctionVector Q.rows R := by
  have h1 : ∀ u S, ∀ᵐ ω ∂Q.productionArrayLaw,
      shift u ω ∈ AvoidsFrom G.mult A 0 S → shift u ω ∈ Extinct G.mult S := fun u S =>
    (measurePreserving_shift Q.productionMeasure u).quasiMeasurePreserving.ae (h S)
  rw [← productionArrayLaw_locallyExtinct_diff_extinct_add Q A R]
  have h0 : Q.productionArrayLaw (LocallyExtinct G.mult A R \ Extinct G.mult R) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_all_iff.2 fun u => ae_all_iff.2 fun S => h1 u S] with ω hω hmem
    obtain ⟨hL, hE⟩ := hmem
    rw [locallyExtinct_eq_iUnion_avoidsFrom, Set.mem_iUnion] at hL
    obtain ⟨n, hn⟩ := hL
    exact hE ((mem_extinct_iff_shift n).2 fun u hu =>
      hω u _ (mem_avoidsFrom_iff_shift.1 hn u hu))
  rw [h0, zero_add]

open Classical in
/-- **A tree that never meets `V₀` is its killed-region tree**: if no node of the derivation tree
from `S` has its rule in `V₀`, the trees of `G` and of the killed region at `V₀` from `S` have the
same nodes. -/
theorem isNode_iff_isNode_killedRegion_of_mem_avoidsFrom {V₀ : Set V} {S : V}
    {ω : Sample G.Production} (hω : ω ∈ AvoidsFrom G.mult V₀ 0 S) (v : Address V) :
    IsNode G.mult S ω v ↔ IsNode (G.killedRegion V₀).mult S ω v := by
  refine isNode_iff_of_forall_isNode (fun w hw => ?_) v
  refine (killedRegion_mult_eq_of_degree_eq_zero V₀ _ ?_).symm
  rw [Finsupp.degree_eq_zero_iff]
  ext T
  simp only [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hT
  · by_contra hne
    have hnode : IsNode G.mult S ω (w ++ [(T, 0)]) :=
      (isNode_append S ω w _).2 ⟨((isNode_killedRegion_iff V₀).1 hw).1,
        (isNode_cons _ _ _ _ _).2
          ⟨Nat.pos_of_ne_zero (by rw [shift_apply, List.append_nil]; exact hne), trivial⟩⟩
    refine hω (w ++ [(T, 0)]).length (Nat.zero_le _) _ (mem_generation.2 ⟨rfl, hnode⟩) ?_
    rw [typeAt_append]
    exact hT
  · rfl

/-- **Finished pieces give local extinction as extinction**: if the killed region at `A` finishes
from every rule (the piece cut at `A` is finite with probability one from every rule), then
`q(R, A) = q(R)` at every rule. -/
theorem localExtinctionProb_eq_extinctionVector_of_killedRegion [Countable V] (Q : G.ProperLaw)
    (A : Set V) (hA : ∀ S, (G.killedRegion A).extinctionVector Q.rows S = 1) (R : V) :
    G.localExtinctionProb Q.rows A R = G.extinctionVector Q.rows R := by
  refine localExtinctionProb_eq_extinctionVector_of_ae_avoidsFrom Q A (fun S => ?_) R
  have hK : (Q.toKilledRegion A).productionArrayLaw (Extinct (G.killedRegion A).mult S)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_extinct measurableChildren_mult S),
      productionArrayLaw_extinct, ProperLaw.toKilledRegion_rows, hA S, tsub_self]
  have hK' : ∀ᵐ ω ∂Q.productionArrayLaw, ω ∉ (Extinct (G.killedRegion A).mult S)ᶜ :=
    measure_eq_zero_iff_ae_notMem.1 hK
  filter_upwards [hK'] with ω hω hav
  rw [Set.mem_compl_iff, not_not] at hω
  rw [mem_extinct_iff_finite] at hω ⊢
  simpa only [isNode_iff_isNode_killedRegion_of_mem_avoidsFrom hav] using hω

open Classical in
/-- Every rule reached from `o` is reached from `o` in the killed region at `{o}`. -/
theorem reach_killedRegion_singleton {o S : V} (h : G.Reach o S) :
    (G.killedRegion {o}).Reach o S := by
  have key : ∀ T, G.Reach o T → T = o ∨ (G.killedRegion {o}).Reach o T := by
    intro T hT
    induction hT with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      by_cases hc : c = o
      · exact Or.inl hc
      have hk : (G.killedRegion {o}).Refs b c := by
        obtain ⟨p, hp⟩ := hbc
        refine ⟨p, ?_⟩
        simp only [Finsupp.filter_apply, Set.mem_singleton_iff]
        rwa [if_pos hc]
      rcases ih with rfl | ih
      · exact Or.inr (Relation.ReflTransGen.single hk)
      · exact Or.inr (ih.tail hk)
  rcases key S h with rfl | h'
  · exact Relation.ReflTransGen.refl
  · exact h'

/-- **Below block growth rate one, local survival at the rule is strong**: at an irreducible
strictly positive law with `ρ_blk(o) < 1`, the local extinction probability at `{o}` is the
finishing probability at every rule, `q(R, {o}) = q(R)`. -/
theorem localExtinctionProb_singleton_eq_of_blockGrowthRate_lt_one
    [Countable V] {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (ho : G.blockGrowthRate Q.rows o < 1)
    (R : V) : G.localExtinctionProb Q.rows {o} R = G.extinctionVector Q.rows R := by
  refine localExtinctionProb_eq_extinctionVector_of_killedRegion Q {o} (fun S => ?_) R
  have hem : G.unfinishedMass Q.rows {o} o = 0 := by
    by_contra hne
    exact absurd ho (not_lt.2 (one_le_blockGrowthRate Q hne))
  have ho1 : (G.killedRegion {o}).extinctionVector Q.rows o = 1 := by
    rw [← rowMass_eq_extinctionVector]
    exact (rowMass_eq_one_iff_unfinishedMass_eq_zero Q {o} o).2 hem
  have hpos : IsPositiveLaw (Q.toKilledRegion {o}) := hQ
  have := extinctionVector_eq_one_of_reach hpos
    (reach_killedRegion_singleton (reach_of_isIrreducible hQ hirr o S))
    (by rw [ProperLaw.toKilledRegion_rows]; exact ho1)
  rwa [ProperLaw.toKilledRegion_rows] at this

end CountableSkeleton

end PricedGrammars

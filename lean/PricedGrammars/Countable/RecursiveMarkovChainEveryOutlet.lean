/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOfVertexLaw
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes

/-!
# The vertex skeleton at every outlet of a recursive Markov chain

On a recursive Markov chain a call vertex runs its callee and continues from the return vertex of
the outlet by which the callee returns. The vertex skeleton of the chain reads one chosen outlet
per call, and is the chain's encoding only with at most one outlet per routine. This module prices
a call as if it ran its callee and then *every* continuation the callee could return to: the
*vertex skeleton at every outlet* has the vertices as rules, the productions of the vertex
skeleton, and at a call vertex `c` the references `⟨il(c)⟩ + Σ_x ⟨rv(c, x)⟩` over the outlets `x` by
which a run from the inlet can return, read from the steps of the chain alone.

## Main definitions

* `RecursiveMarkovChain.CanReturnBy` — a run from `v` can return by the outlet `x`, read from the
  steps of the chain (its positive row entries, its inlets and return vertices) alone.
* `RecursiveMarkovChain.FiniteReturns` — every call's callee can return by finitely many outlets.
* `RecursiveMarkovChain.everyOutletMult`, `RecursiveMarkovChain.everyOutletSkeleton` — the
  references and the vertex skeleton at every outlet.
* `RecursiveMarkovChain.everyOutletLawToVertex` — a law on it read on the vertex skeleton (the two
  skeletons have the same productions).
* `RecursiveMarkovChain.everyOutletOutcomeCharge` — a charge on it read on the outcome skeleton
  of a chain on the same vertices: each production at the charge of the vertex production it
  reads.

## Main results

* `RecursiveMarkovChain.mem_outlets_of_canReturnBy` — an outlet a run can return by is an outlet
  of the routine of the start.
* `RecursiveMarkovChain.vertexSkeleton_eq_everyOutletSkeleton` — with at most one outlet per
  routine and a productive vertex skeleton, the vertex skeleton is the vertex skeleton at every
  outlet (an equality of skeletons); `RecursiveMarkovChain.finiteReturns_of_atMostOneOutlet` —
  at most one outlet per routine gives finitely many returnable outlets.
* `RecursiveMarkovChain.canReturnBy_of_outcomeTotal_ne_zero` — a pair `(v, x)` of positive
  outcome total is one where the run can return by `x`; any chain.
* `RecursiveMarkovChain.CanReturnBy.of_ofVertexLaw` — a run of the chain read from a law on the
  vertex skeleton that can return by `x` is one of the chain itself; any law.

## Modeling decisions

* **Returnable outlets from the steps alone.** `RecursiveMarkovChain.CanReturnBy` is the least
  relation closed under: an outlet returns by itself; an ordinary vertex returns by `x` when a
  vertex its row reaches with positive probability does; a call `c` returns by `x` when its inlet
  returns by some outlet `x′` and the return vertex `rv(c, x′)` returns by `x`. No probability
  beyond the positivity of row entries is read.
* **Finitely many returnable outlets.** A reference multiset of a countable skeleton is finitely
  supported, so the reference multiset `⟨il(c)⟩ + Σ_x ⟨rv(c, x)⟩` is formed under
  `RecursiveMarkovChain.FiniteReturns`, a hypothesis on the called inlets only (a routine may have
  infinitely many outlets). Two outlets with one return vertex give that vertex twice in the
  reference multiset.
* **The productions are those of the vertex skeleton**, so a law on either skeleton is a law on
  the other (`RecursiveMarkovChain.everyOutletLawToVertex`), and the chain read from it is the
  chain of `RecursiveMarkovChain.ofVertexLaw`: its rows are read, never installed in the chain.
* **The charge read on the outcome skeleton.** A production `some w` of an ordinary pair reads the
  vertex production `⟨w⟩`, every production of a call or outlet pair the single vertex production
  of its vertex; a production that reads no vertex production of the chain (a junk value, never
  met at a production of positive weight of the chain read from a positive law) is charged zero.

## Scope

* The vertex skeleton at every outlet is formed only under `RecursiveMarkovChain.FiniteReturns`;
  a call whose callee can return by infinitely many outlets has no finite reference multiset, and
  nothing is formed there.
* With several outlets in a routine it is not the chain's encoding: it prices every continuation
  of a call, where a run takes one. The comparison with the run, and the statements on the run of
  the priced chain, are in the modules that import this one.

## Tags

recursive Markov chain, outlet, call vertex, vertex skeleton, every outlet, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} (𝔠 : RecursiveMarkovChain V Rt)

/-- **A run from `v` can return by the outlet `x`**, read from the steps of the chain alone: an
outlet returns by itself; an ordinary vertex returns by `x` when a vertex its row reaches does; a
call `c` returns by `x` when its inlet returns by an outlet `x′` of the called routine and the
return vertex `rv(c, x′)` returns by `x`. -/
inductive CanReturnBy : V → V → Prop
  /-- An outlet returns by itself. -/
  | outlet {x : V} : 𝔠.kind x = .outlet → CanReturnBy x x
  /-- An ordinary vertex returns by `x` through a vertex its row reaches. -/
  | ordinary {v w x : V} : 𝔠.kind v = .ordinary → 𝔠.transition v w ≠ 0 → CanReturnBy w x →
      CanReturnBy v x
  /-- A call returns by `x` through an outlet `x′` of its callee and the return vertex of `x′`. -/
  | call {c x' x : V} : 𝔠.kind c = .call → x' ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)) →
      CanReturnBy (𝔠.inlet c) x' → CanReturnBy (𝔠.returnVertex c x') x → CanReturnBy c x

/-- **Finitely many returnable outlets at every call**: for every call vertex `c`, the outlets by
which a run from the inlet `il(c)` can return form a finite set. -/
def FiniteReturns : Prop :=
  ∀ c, 𝔠.kind c = .call → {x | 𝔠.CanReturnBy (𝔠.inlet c) x}.Finite

variable {𝔠}

/-- An outlet by which a run from `v` can return is an outlet of the routine of `v`. -/
theorem mem_outlets_of_canReturnBy {v x : V} (h : 𝔠.CanReturnBy v x) :
    x ∈ 𝔠.outlets (𝔠.routine v) := by
  induction h with
  | outlet hx => exact ⟨hx, rfl⟩
  | ordinary hv hw _ ih => rwa [← 𝔠.transition_routine _ hv _ hw]
  | call hc hx' _ _ _ ih2 => rwa [← routine_returnVertex hc hx']

variable (𝔠)

open scoped Classical in
/-- **The reference multiset at every outlet** of the production `⟨v′⟩` of `v`: at a call vertex `c`
the reference multiset `⟨il(c)⟩ + Σ_x ⟨rv(c, x)⟩` over the outlets `x` by which a run from `il(c)`
can return; elsewhere the reference multiset of the vertex skeleton. Here every call has finitely
many returnable outlets. -/
def everyOutletMult (h𝔣 : 𝔠.FiniteReturns) (v v' : V) : V →₀ ℕ :=
  if hc : 𝔠.kind v = .call then
    Finsupp.single (𝔠.inlet v) 1 +
      ∑ x ∈ (h𝔣 v hc).toFinset, Finsupp.single (𝔠.returnVertex v x) 1
  else 𝔠.vertexMult v v'

/-- **The vertex skeleton at every outlet**: the vertices as rules, the productions of the vertex
skeleton (`⟨v′⟩` for every step of an ordinary vertex, one production at an outlet or a call), and
the reference multisets `RecursiveMarkovChain.everyOutletMult`. Here every call has finitely many
returnable outlets. -/
def everyOutletSkeleton [Countable V] (h𝔣 : 𝔠.FiniteReturns) : CountableSkeleton V where
  Production v := {v' : V // 𝔠.IsVertexStep v v'}
  countable _ := inferInstance
  nonempty v := 𝔠.vertexSkeleton.nonempty v
  mult v p := 𝔠.everyOutletMult h𝔣 v p.1

variable [Countable V]

/-- **A law on the vertex skeleton at every outlet read on the vertex skeleton**: the two skeletons
have the same productions, and the law keeps its rows. Here every call has finitely many returnable
outlets. -/
def everyOutletLawToVertex (h𝔣 : 𝔠.FiniteReturns) (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw) :
    𝔠.vertexSkeleton.ProperLaw :=
  ⟨Q.productionLaw⟩

open scoped Classical in
/-- **A charge on the vertex skeleton at every outlet read on the outcome skeleton** of a chain `𝔡`
on the same vertices: a production `some w` of a pair of an ordinary vertex `v` at the charge of the
vertex production `⟨w⟩` of `v`, every production of a pair of a call vertex or an outlet `v` at the
charge of the single vertex production of `v`; zero where the production read is not one of `𝔠` (a
junk value). Here every call has finitely many returnable outlets. -/
def everyOutletOutcomeCharge (h𝔣 : 𝔠.FiniteReturns) (𝔡 : RecursiveMarkovChain V Rt)
    (γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0) (R : 𝔡.OutcomePair)
    (p : 𝔡.outcomeSkeleton.Production R) : ℝ≥0 :=
  if h : 𝔠.IsVertexStep R.1.1 (if 𝔡.kind R.1.1 = .ordinary then p.1.getD R.1.1 else R.1.1) then
    γ R.1.1 ⟨_, h⟩
  else 0

variable {𝔠}

/-! ### The reference multisets -/

theorem everyOutletSkeleton_mult (h𝔣 : 𝔠.FiniteReturns) (v : V)
    (p : (𝔠.everyOutletSkeleton h𝔣).Production v) :
    (𝔠.everyOutletSkeleton h𝔣).mult v p = 𝔠.everyOutletMult h𝔣 v p.1 := rfl

open scoped Classical in
/-- At a call vertex the reference multiset at every outlet is `⟨il(c)⟩` plus one `⟨rv(c, x)⟩` for
every returnable outlet `x`. Here every call has finitely many returnable outlets. -/
theorem everyOutletSkeleton_mult_call (h𝔣 : 𝔠.FiniteReturns) {c : V} (hc : 𝔠.kind c = .call)
    (p : (𝔠.everyOutletSkeleton h𝔣).Production c) :
    (𝔠.everyOutletSkeleton h𝔣).mult c p = Finsupp.single (𝔠.inlet c) 1 +
      ∑ x ∈ (h𝔣 c hc).toFinset, Finsupp.single (𝔠.returnVertex c x) 1 := by
  rw [everyOutletSkeleton_mult, everyOutletMult, dif_pos hc]

/-- Away from call vertices the reference multiset at every outlet is the reference multiset of the
vertex skeleton. Here every call has finitely many returnable outlets. -/
theorem everyOutletSkeleton_mult_of_ne_call (h𝔣 : 𝔠.FiniteReturns) {v : V}
    (hv : 𝔠.kind v ≠ .call) (p : (𝔠.everyOutletSkeleton h𝔣).Production v) :
    (𝔠.everyOutletSkeleton h𝔣).mult v p = 𝔠.vertexMult v p.1 := by
  rw [everyOutletSkeleton_mult, everyOutletMult, dif_neg hv]

/-- The rows of a law read on the vertex skeleton are its rows. Here every call has finitely many
returnable outlets. -/
theorem everyOutletLawToVertex_rows (h𝔣 : 𝔠.FiniteReturns)
    (Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw) (v : V)
    (p : (𝔠.everyOutletSkeleton h𝔣).Production v) :
    (everyOutletLawToVertex 𝔠 h𝔣 Q).rows v p = Q.rows v p := rfl

/-- A strictly positive law stays strictly positive read on the vertex skeleton. Here every call has
finitely many returnable outlets. -/
theorem isPositiveLaw_everyOutletLawToVertex (h𝔣 : 𝔠.FiniteReturns)
    {Q : (𝔠.everyOutletSkeleton h𝔣).ProperLaw} (hQ : IsPositiveLaw Q) :
    IsPositiveLaw (everyOutletLawToVertex 𝔠 h𝔣 Q) :=
  hQ

/-! ### At most one outlet per routine -/

omit [Countable V] in
/-- **With at most one outlet per routine, every call has finitely many returnable outlets.** -/
theorem finiteReturns_of_atMostOneOutlet (h1 : 𝔠.AtMostOneOutlet) : 𝔠.FiniteReturns :=
  fun c _ => (h1 (𝔠.routine (𝔠.inlet c))).finite.subset fun _ hx => mem_outlets_of_canReturnBy hx

/-- With at most one outlet per routine, a run from a productive vertex of the vertex skeleton can
return by some outlet. -/
theorem exists_canReturnBy_of_isProductive (h1 : 𝔠.AtMostOneOutlet) {v : V}
    (hv : 𝔠.vertexSkeleton.IsProductive v) : ∃ x, 𝔠.CanReturnBy v x := by
  induction hv with
  | @step R p _ ih =>
    rcases hk : 𝔠.kind R with _ | _ | _
    · exact ⟨R, .outlet hk⟩
    · have hp : 𝔠.IsVertexStep R p.1 := p.2
      have hstep : 𝔠.transition R p.1 ≠ 0 := by
        rcases hp with hp | hp
        · exact hp.2
        · exact absurd hk hp.1
      obtain ⟨x, hx⟩ := ih p.1 (by
        rw [vertexSkeleton_mult_ordinary hk]
        simp)
      exact ⟨x, .ordinary hk hstep hx⟩
    · obtain ⟨x', hx'⟩ := ih (𝔠.inlet R) (by
        rw [vertexSkeleton_mult_call hk]
        simp)
      have hmem := mem_outlets_of_canReturnBy hx'
      obtain ⟨x, hx⟩ := ih (𝔠.returnVertex R x') (by
        rw [vertexSkeleton_mult_call hk, callReturnMult_eq_of_mem h1 hmem]
        simp)
      exact ⟨x, .call hk hmem hx' hx⟩

/-- **At one outlet per routine the vertex skeleton is the vertex skeleton at every outlet**: on
a productive vertex skeleton with at most one outlet per routine every called inlet returns by the
outlet of its routine, so the two skeletons are equal. -/
theorem vertexSkeleton_eq_everyOutletSkeleton (h𝔣 : 𝔠.FiniteReturns) (h1 : 𝔠.AtMostOneOutlet)
    (hP : 𝔠.vertexSkeleton.Productive) : 𝔠.vertexSkeleton = 𝔠.everyOutletSkeleton h𝔣 := by
  have hb : ∀ v v', 𝔠.vertexMult v v' = 𝔠.everyOutletMult h𝔣 v v' := by
    intro v v'
    classical
    by_cases hc : 𝔠.kind v = .call
    · rw [everyOutletMult, dif_pos hc, vertexMult, hc]
      obtain ⟨x, hx⟩ := exists_canReturnBy_of_isProductive h1 (hP (𝔠.inlet v))
      have hmem := mem_outlets_of_canReturnBy hx
      have hset : {y | 𝔠.CanReturnBy (𝔠.inlet v) y} = {x} := by
        ext y
        refine ⟨fun hy => h1 _ (mem_outlets_of_canReturnBy hy) hmem, fun hy => ?_⟩
        rw [Set.mem_singleton_iff.mp hy]
        exact hx
      have hfin : (h𝔣 v hc).toFinset = {x} := by
        ext y
        rw [Set.Finite.mem_toFinset, hset]
        simp
      simp only [hfin, Finset.sum_singleton, callReturnMult_eq_of_mem h1 hmem]
    · rw [everyOutletMult, dif_neg hc]
  unfold vertexSkeleton everyOutletSkeleton
  congr 1
  funext v p
  exact hb v p.1

/-! ### Returnable outlets of the chain read from a law, and of positive outcome totals -/

/-- **A run of the chain read from a law that can return by `x` is a run of the chain**: the chain
read from a law on the vertex skeleton steps only along steps of the chain. -/
theorem CanReturnBy.of_ofVertexLaw {Q : 𝔠.vertexSkeleton.ProperLaw} {v x : V}
    (h : (𝔠.ofVertexLaw Q).CanReturnBy v x) : 𝔠.CanReturnBy v x := by
  classical
  induction h with
  | outlet hx => exact .outlet hx
  | @ordinary v w x hv hw _ ih =>
    change 𝔠.kind v = .ordinary at hv
    have hw' : (𝔠.ofVertexLaw Q).transition v w ≠ 0 := hw
    simp only [ofVertexLaw, hv, if_true] at hw'
    obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw'
    rcases p.2 with hp | hp
    · exact .ordinary hv hp.2 ih
    · exact absurd hv hp.1
  | call hc hx' _ _ ih1 ih2 => exact .call hc hx' ih1 ih2

/-- An iterate of the tree system of the outcome table from zero vanishes at the pair of `v` and
an `x` that is not an outlet of its routine (that pair is the no-return pair). -/
theorem iterate_outcomeTable_pair_eq_zero_of_not_mem {v x : V}
    (hx : x ∉ 𝔠.outlets (𝔠.routine v)) (n : ℕ) :
    (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 (𝔠.pair v (some x)) = 0 := by
  have hpair : 𝔠.pair v (some x) = 𝔠.pair v none := by
    rw [pair_none]
    unfold pair
    exact dif_neg (show ¬𝔠.IsOutcome v (some x) from hx)
  refine le_antisymm ?_ zero_le
  calc _ ≤ 𝔠.outcomeTotal (𝔠.pair v (some x)) :=
        iterate_generatingMap_zero_le 𝔠.outcomeTable n _
    _ = 0 := by
        rw [hpair]
        exact outcomeTotal_noReturn (by simp)

/-- **Where an iterate of the outcome table is positive the run can return**: if the `n`-th
iterate of the tree system of the outcome table from zero is positive at `(v, x)`, a run from `v`
can return by `x`. -/
theorem canReturnBy_of_iterate_ne_zero (n : ℕ) {v x : V}
    (h : (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 (𝔠.pair v (some x)) ≠ 0) :
    𝔠.CanReturnBy v x := by
  classical
  induction n generalizing v x with
  | zero => exact absurd rfl h
  | succ n ih =>
    have hx : x ∈ 𝔠.outlets (𝔠.routine v) := by
      by_contra hx
      exact h (iterate_outcomeTable_pair_eq_zero_of_not_mem hx _)
    rw [Function.iterate_succ_apply'] at h
    rcases hk : 𝔠.kind v with _ | _ | _
    · rw [generatingMap_outcomeTable_outlet (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some hx] at h
      by_cases hxv : x = v
      · subst hxv
        exact .outlet hk
      · exact absurd (if_neg (by simpa using hxv)) h
    · rw [generatingMap_outcomeTable_ordinary (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some hx] at h
      obtain ⟨w, hw⟩ := not_forall.mp (mt ENNReal.tsum_eq_zero.mpr h)
      exact .ordinary hk (left_ne_zero_of_mul hw) (ih (right_ne_zero_of_mul hw))
    · rw [generatingMap_outcomeTable_call (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some hx, if_neg (by simp), zero_add] at h
      obtain ⟨x', hx'⟩ := not_forall.mp (mt ENNReal.tsum_eq_zero.mpr h)
      exact .call hk x'.2 (ih (left_ne_zero_of_mul hx')) (ih (right_ne_zero_of_mul hx'))

/-- **Where the outcome total is positive the run can return**: if the tree total of the outcome
table is positive at `(v, x)`, a run from `v` can return by `x`. -/
theorem canReturnBy_of_outcomeTotal_ne_zero {v x : V}
    (h : 𝔠.outcomeTotal (𝔠.pair v (some x)) ≠ 0) : 𝔠.CanReturnBy v x := by
  rw [outcomeTotal, extinctionVector_apply_eq_iSup] at h
  obtain ⟨n, hn⟩ := not_forall.mp (mt ENNReal.iSup_eq_zero.mpr h)
  exact canReturnBy_of_iterate_ne_zero n hn

end RecursiveMarkovChain

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairStart
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes

/-!
# Which laws on the returnable pairs are the pair law of a chain

A law on the skeleton of returnable pairs of a recursive Markov chain is not always the pair law of
a chain: the rows at the pairs `(v, x)`, one for each outlet `x`, must fit together. This module
states the fit as a condition on the law and a table of return probabilities. For a strictly
positive law that finishes from every returnable pair, the condition holds exactly when the law is
the pair law of a chain with the same steps that returns with probability one from every vertex with
these return probabilities, and that chain is read back from the law and the table.

## Main definitions

* `RecursiveMarkovChain.IsProgramTable` — the condition: a table, positive exactly at the returnable
  pairs, with unit rows, for which the step probability read at `(v, x)` is the same at every `x`
  and the table is multiplicative at the calls.
* `RecursiveMarkovChain.IsProgramTable.program` — the chain read from the law and the table.

## Main results

* `RecursiveMarkovChain.exists_program_iff` — for a strictly positive finishing law `P` and a table
  `h`, the condition holds iff some chain with the same steps returns with probability one from
  every vertex, has the return probabilities `h` and has the pair law `P`.
* `RecursiveMarkovChain.IsProgramTable.returnProb_program` — the return probabilities of the chain
  read back are the table, when the law finishes from every returnable pair.

## Modeling decisions

* The condition is on a pair of a law and a table: the pair law does not hold how often a run
  returns by each outlet.
* The chain read back keeps the routines, the kinds, the inlets and the return vertices of the given
  one; only the rows of the ordinary vertices are read from the law and the table.
* The names `IsProgramTable`, `programRow` and `program` call a recursive Markov chain a program.

## Scope

The vertices are countable; a routine may have any number of outlets. Whether a given law has such a
table is not decided here, and no algorithm is given.

## Tags

recursive Markov chain, returnable pair, pair law, return probability
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-! ### Rows on the returnable pairs, read on the names of the productions -/

open scoped Classical in
/-- A row function on the skeleton of returnable pairs, read on the names of the productions and
zero off them. -/
def rowAt (P : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0∞) (v x : V) (s : Option V) : ℝ≥0∞ :=
  if h : 𝔠.CanReturnBy v x ∧ 𝔠.IsReturnStep v x s then P ⟨(v, x), h.1⟩ (returnStep h.1 s h.2) else 0

theorem rowAt_of_isReturnStep (P : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0∞) {v x : V}
    {s : Option V} (h : 𝔠.CanReturnBy v x) (hs : 𝔠.IsReturnStep v x s) :
    rowAt P v x s = P ⟨(v, x), h⟩ (returnStep h s hs) := dif_pos ⟨h, hs⟩

theorem isReturnStep_of_rowAt_ne_zero {P : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0∞} {v x : V}
    {s : Option V} (h : rowAt P v x s ≠ 0) : 𝔠.CanReturnBy v x ∧ 𝔠.IsReturnStep v x s := by
  by_contra hs; exact h (dif_neg hs)

/-- The tree system of a row function on the skeleton of returnable pairs, as a sum over the
names. -/
theorem generatingMap_returnPairSkeleton (P : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0∞)
    (f : V × V → ℝ≥0∞) (r : 𝔠.ReturnPair) :
    𝔠.returnPairSkeleton.generatingMap P (fun q => f q.1) r =
      rowAt P r.1.1 r.1.2 none + ∑' w, rowAt P r.1.1 r.1.2 (some w) *
        (𝔠.returnMult r.1.1 r.1.2 (some w)).prod fun S k => f S ^ k := by
  classical
  rw [generatingMap_apply]
  let F : Option V → ℝ≥0∞ := fun s => rowAt P r.1.1 r.1.2 s *
    (𝔠.returnMult r.1.1 r.1.2 s).prod fun S k => f S ^ k
  have hF : ∀ p : 𝔠.returnPairSkeleton.Production r, P r p *
      (𝔠.returnPairSkeleton.mult r p).prod (fun S k => f S.1 ^ k) = F p.1 := by
    intro p
    rw [prod_returnPairSkeleton_mult f]
    simp only [F]
    rw [rowAt_of_isReturnStep P r.2 p.2]
    rfl
  refine (tsum_congr hF).trans ((tsum_returnPairSkeleton_production r F fun s hs => ?_).trans ?_)
  · exact (isReturnStep_of_rowAt_ne_zero (mul_ne_zero_iff.1 hs).1).2
  · simp [F, returnMult]

theorem tsum_rowAt (P : 𝔠.returnPairSkeleton.ProperLaw) {v x : V} (h : 𝔠.CanReturnBy v x) :
    rowAt P.rows v x none + ∑' w, rowAt P.rows v x (some w) = 1 := by
  have h1 := congrFun (generatingMap_one P) (⟨(v, x), h⟩ : 𝔠.ReturnPair)
  have h2 := generatingMap_returnPairSkeleton P.rows (fun _ => 1) ⟨(v, x), h⟩
  simp only [one_pow, Finsupp.prod_fun_one, mul_one] at h2
  exact h2.symm.trans h1

/-- The conditions for a law `P` on the returnable pairs to be the pair law of a chain, with the
table `h` of the probabilities of returning by each outlet: `h` is positive exactly at the
returnable pairs, its rows sum to one, at an ordinary vertex `v` the number
`P((v,x) → (w,x))·h(v,x)/h(w,x)` does not depend on the outlet `x`, and at a call vertex `c` the
product `h(il(c), y)·h(rv(c,y), x)` is `P((c,x) → y)·h(c,x)`. -/
structure IsProgramTable (P : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0∞)
    (h : V → V → ℝ≥0∞) : Prop where
  /-- The table is positive exactly at the returnable pairs. -/
  ne_zero_iff : ∀ v x, h v x ≠ 0 ↔ 𝔠.CanReturnBy v x
  /-- Every row of the table sums to one. -/
  tsum_eq : ∀ v, ∑' x, h v x = 1
  /-- The probability of a step does not depend on the outlet. -/
  ordinary : ∀ v, 𝔠.kind v = .ordinary → ∀ w x y, 𝔠.CanReturnBy w x → 𝔠.CanReturnBy w y →
    rowAt P v x (some w) * h v x * h w y = rowAt P v y (some w) * h v y * h w x
  /-- A call returns through the outlets of its callee. -/
  call : ∀ c, 𝔠.kind c = .call → ∀ y x,
    h (𝔠.inlet c) y * h (𝔠.returnVertex c y) x = rowAt P c x (some y) * h c x

namespace IsProgramTable

variable {P : 𝔠.returnPairSkeleton.ProperLaw} {h : V → V → ℝ≥0∞}

theorem le_one {P : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0∞} (hh : IsProgramTable P h)
    (v x : V) : h v x ≤ 1 := (ENNReal.le_tsum x).trans_eq (hh.tsum_eq v)

theorem ne_top {P : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0∞} (hh : IsProgramTable P h)
    (v x : V) : h v x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hh.le_one v x)

/-- At an ordinary vertex `v`, for a table `h` that meets with the law the conditions of
`RecursiveMarkovChain.IsProgramTable`, the step probability to `w` read from the two, times
`h(w, x)`, is the law's probability of that step at `(v, x)` times `h(v, x)`. -/
theorem tsum_mul_eq (hh : IsProgramTable P.rows h) {v : V} (hv : 𝔠.kind v = .ordinary) (w x : V) :
    (∑' y, rowAt P.rows v y (some w) * h v y) * h w x = rowAt P.rows v x (some w) * h v x := by
  by_cases hx : 𝔠.CanReturnBy w x
  · rw [← ENNReal.tsum_mul_right]
    have : ∀ y, rowAt P.rows v y (some w) * h v y * h w x =
        rowAt P.rows v x (some w) * h v x * h w y := by
      intro y
      by_cases hy : 𝔠.CanReturnBy w y
      · exact hh.ordinary v hv w y x hy hx
      · have h1 : rowAt P.rows v y (some w) = 0 := by
          by_contra h0
          exact hy ((isReturnStep_of_rowAt_ne_zero h0).2.transition_ne_zero hv).2
        have h2 : h w y = 0 := by by_contra h0; exact hy ((hh.ne_zero_iff _ _).1 h0)
        rw [h1, h2, zero_mul, zero_mul, mul_zero]
    rw [tsum_congr this, ENNReal.tsum_mul_left, hh.tsum_eq, mul_one]
  · have h1 : rowAt P.rows v x (some w) = 0 := by
      by_contra h0
      exact hx ((isReturnStep_of_rowAt_ne_zero h0).2.transition_ne_zero hv).2
    have h2 : h w x = 0 := by by_contra h0; exact hx ((hh.ne_zero_iff _ _).1 h0)
    rw [h1, h2, zero_mul, mul_zero]

theorem tsum_tsum_eq_one (hh : IsProgramTable P.rows h) {v : V} (hv : 𝔠.kind v = .ordinary) :
    ∑' w, ∑' y, rowAt P.rows v y (some w) * h v y = 1 := by
  rw [ENNReal.tsum_comm, ← hh.tsum_eq v]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_right]
  by_cases hy : 𝔠.CanReturnBy v y
  · have h1 := tsum_rowAt P hy
    have h2 : rowAt P.rows v y none = 0 := by
      by_contra h0
      have h3 : 𝔠.kind v = .outlet := (isReturnStep_of_rowAt_ne_zero h0).2
      rw [hv] at h3; cases h3
    rw [h2, zero_add] at h1
    rw [h1, one_mul]
  · have : h v y = 0 := by by_contra h0; exact hy ((hh.ne_zero_iff _ _).1 h0)
    rw [this, mul_zero]

/-- The row of an ordinary vertex read from a law on the returnable pairs and its table:
`tr(v, w) = Σ_y P((v,y) → (w,y))·h(v,y)`. -/
def programRow (hh : IsProgramTable P.rows h) {v : V} (hv : 𝔠.kind v = .ordinary) : PMF V :=
  ⟨fun w => ∑' y, rowAt P.rows v y (some w) * h v y,
    hh.tsum_tsum_eq_one hv ▸ ENNReal.summable.hasSum⟩

theorem programRow_apply (hh : IsProgramTable P.rows h) {v : V} (hv : 𝔠.kind v = .ordinary)
    (w : V) : hh.programRow hv w = ∑' y, rowAt P.rows v y (some w) * h v y := rfl

theorem transition_ne_zero_of_programRow (hh : IsProgramTable P.rows h) {v : V}
    (hv : 𝔠.kind v = .ordinary) {w : V} (hw : hh.programRow hv w ≠ 0) : 𝔠.transition v w ≠ 0 := by
  rw [programRow_apply] at hw
  obtain ⟨y, hy⟩ : ∃ y, rowAt P.rows v y (some w) * h v y ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hw (ENNReal.tsum_eq_zero.2 hne)
  exact ((isReturnStep_of_rowAt_ne_zero (mul_ne_zero_iff.1 hy).1).2.transition_ne_zero hv).1

open scoped Classical in
/-- **The chain read from a law on the returnable pairs and its table**: the steps of `𝔠`, with
the probabilities `tr(v, w) = Σ_y P((v,y) → (w,y))·h(v,y)` at the ordinary vertices. -/
def program (hh : IsProgramTable P.rows h) : RecursiveMarkovChain V Rt where
  routine := 𝔠.routine
  kind := 𝔠.kind
  transition v := if hv : 𝔠.kind v = .ordinary then hh.programRow hv else 𝔠.transition v
  inlet := 𝔠.inlet
  returnVertex := 𝔠.returnVertex
  transition_routine v hv w hw := by
    rw [dif_pos hv] at hw
    exact 𝔠.transition_routine v hv w (hh.transition_ne_zero_of_programRow hv hw)
  returnVertex_routine := 𝔠.returnVertex_routine

theorem program_transition (hh : IsProgramTable P.rows h) {v : V} (hv : 𝔠.kind v = .ordinary)
    (w : V) : hh.program.transition v w = ∑' y, rowAt P.rows v y (some w) * h v y := by
  rw [← programRow_apply hh hv]
  change (if hv : 𝔠.kind v = .ordinary then hh.programRow hv else 𝔠.transition v) w = _
  rw [dif_pos hv]

theorem sameSteps_program (hh : IsProgramTable P.rows h) (hP : IsPositiveLaw P) :
    SameSteps 𝔠 hh.program := by
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun v hv w => ?_⟩
  rw [program_transition hh hv]
  refine ⟨fun hw h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, h w x ≠ 0 := by
      by_contra hne
      push Not at hne
      exact one_ne_zero ((hh.tsum_eq w).symm.trans (ENNReal.tsum_eq_zero.2 hne))
    have hx' := (hh.ne_zero_iff w x).1 hx
    have hvx : 𝔠.CanReturnBy v x := .ordinary hv hw hx'
    have h1 := ENNReal.tsum_eq_zero.1 h0 x
    have hst : 𝔠.IsReturnStep v x (some w) := Or.inl ⟨hv, hw, hx'⟩
    rw [rowAt_of_isReturnStep _ hvx hst] at h1
    exact mul_ne_zero (hP _ _).ne' ((hh.ne_zero_iff _ _).2 hvx) h1
  · exact hh.transition_ne_zero_of_programRow hv h0

/-- The return probabilities of the chain read back are at most the table. -/
theorem returnProb_program_le (hh : IsProgramTable P.rows h) (v x : V) :
    hh.program.returnProb v x ≤ h v x := by
  by_cases hx : hh.program.CanReturnBy v x
  · have hm := mem_outlets_of_canReturnBy hx
    rw [returnProb_of_mem hm]
    refine IsReturnSolution.outcomeTotal_le (s := h) ?_ hm
    have hself : ∀ x, 𝔠.kind x = .outlet → ∀ y, y ≠ x → h x y = 0 := by
      intro x hk y hne
      by_contra h0
      exact hne ((canReturnBy_outlet_iff hk).1 ((hh.ne_zero_iff _ _).1 h0))
    refine ⟨fun v hv x _ => ?_, fun x hk => ?_, fun x hk y _ hne => hself x hk y hne,
      fun c hc x _ => ?_⟩
    · have : ∀ w, hh.program.transition v w * h w x = rowAt P.rows v x (some w) * h v x := by
        intro w; rw [program_transition hh hv, hh.tsum_mul_eq hv]
      rw [tsum_congr this, ENNReal.tsum_mul_right]
      by_cases hvx : 𝔠.CanReturnBy v x
      · have h1 := tsum_rowAt P hvx
        have h2 : rowAt P.rows v x none = 0 := by
          by_contra h0
          have h3 : 𝔠.kind v = .outlet := (isReturnStep_of_rowAt_ne_zero h0).2
          have hv' : 𝔠.kind v = .ordinary := hv
          rw [hv'] at h3; cases h3
        rw [h2, zero_add] at h1
        rw [h1, one_mul]
      · have : h v x = 0 := by by_contra h0; exact hvx ((hh.ne_zero_iff _ _).1 h0)
        rw [this, mul_zero]
    · rw [← hh.tsum_eq x, tsum_eq_single x fun y hy => hself x hk y hy]
    · have h1 : ∑' y : hh.program.outlets (hh.program.routine (hh.program.inlet c)),
          h (hh.program.inlet c) y.1 * h (hh.program.returnVertex c y.1) x =
          ∑' y, h (𝔠.inlet c) y * h (𝔠.returnVertex c y) x :=
        tsum_subtype_eq_of_support_subset
          (f := fun y => h (𝔠.inlet c) y * h (𝔠.returnVertex c y) x) fun y hy =>
          mem_outlets_of_canReturnBy (𝔠 := 𝔠) ((hh.ne_zero_iff _ _).1 (mul_ne_zero_iff.1 hy).1)
      rw [h1, tsum_congr fun y => hh.call c hc y x, ENNReal.tsum_mul_right]
      by_cases hvx : 𝔠.CanReturnBy c x
      · have h1 := tsum_rowAt P hvx
        have h2 : rowAt P.rows c x none = 0 := by
          by_contra h0
          have h3 : 𝔠.kind c = .outlet := (isReturnStep_of_rowAt_ne_zero h0).2
          have hc' : 𝔠.kind c = .call := hc
          rw [hc'] at h3; cases h3
        rw [h2, zero_add] at h1
        rw [h1, one_mul]
      · have : h c x = 0 := by by_contra h0; exact hvx ((hh.ne_zero_iff _ _).1 h0)
        rw [this, mul_zero]
  · rw [returnProb_eq_zero hx]; exact zero_le

/-- **The table is the table of the probabilities of returning by each outlet** of the chain read
back, when the law finishes from every returnable pair. -/
theorem returnProb_program (hh : IsProgramTable P.rows h)
    (hfin : 𝔠.returnPairSkeleton.IsFinishing P.rows) (v x : V) :
    hh.program.returnProb v x = h v x := by
  refine le_antisymm (hh.returnProb_program_le v x) ?_
  by_cases hvx : 𝔠.CanReturnBy v x
  swap
  · have : h v x = 0 := by by_contra h0; exact hvx ((hh.ne_zero_iff _ _).1 h0)
    rw [this]; exact zero_le
  let u : V × V → ℝ≥0∞ := fun q => hh.program.returnProb q.1 q.2 / h q.1 q.2
  have hu : ∀ v x, h v x * u (v, x) = hh.program.returnProb v x := by
    intro v x
    by_cases h0 : h v x = 0
    · have := hh.returnProb_program_le v x
      rw [h0] at this ⊢
      rw [zero_mul, le_antisymm this zero_le]
    · exact ENNReal.mul_div_cancel h0 (hh.ne_top _ _)
  have hle : 𝔠.returnPairSkeleton.generatingMap P.rows (fun q => u q.1) ≤ fun q => u q.1 := by
    rintro ⟨⟨v, x⟩, hvx⟩
    have hne := (hh.ne_zero_iff v x).2 hvx
    rw [generatingMap_returnPairSkeleton P.rows u]
    refine le_of_eq ((ENNReal.mul_right_inj hne (hh.ne_top _ _)).1 ?_)
    change h v x * (rowAt P.rows v x none + ∑' w, rowAt P.rows v x (some w) *
      (𝔠.returnMult v x (some w)).prod fun S k => u S ^ k) = h v x * u (v, x)
    rw [hu, mul_add, ← ENNReal.tsum_mul_left]
    have hnone : 𝔠.kind v ≠ .outlet → rowAt P.rows v x none = 0 := fun hk => by
      by_contra h0; exact hk (isReturnStep_of_rowAt_ne_zero h0).2
    rcases hk : 𝔠.kind v with _ | _ | _
    · have h1 : ∀ w, rowAt P.rows v x (some w) = 0 := by
        intro w
        by_contra h0
        have := (isReturnStep_of_rowAt_ne_zero h0).2
        simp [IsReturnStep, hk] at this
      have h2 := tsum_rowAt P hvx
      simp only [h1, tsum_zero, add_zero] at h2
      have hxv := (canReturnBy_outlet_iff hk).1 hvx
      simp only [h1, h2, zero_mul, mul_zero, tsum_zero, add_zero, mul_one]
      rw [returnProb_outlet (𝔠 := hh.program) hk, if_pos hxv, ← hh.tsum_eq v, tsum_eq_single x]
      intro y hy
      by_contra h0
      exact hy (((canReturnBy_outlet_iff hk).1 ((hh.ne_zero_iff _ _).1 h0)).trans hxv.symm)
    · rw [hnone (by rw [hk]; exact nofun), mul_zero, zero_add,
        returnProb_ordinary (𝔠 := hh.program) hk]
      refine tsum_congr fun w => ?_
      rw [returnMult_ordinary hk, program_transition hh hk, ← hu w x, ← mul_assoc, ← mul_assoc,
        hh.tsum_mul_eq hk]
      simp only [pow_zero, Finsupp.prod_single_index, pow_one]
      ring
    · rw [hnone (by rw [hk]; exact nofun), mul_zero, zero_add,
        returnProb_call (𝔠 := hh.program) hk]
      refine tsum_congr fun y => ?_
      rw [returnMult_call hk, prod_single_add_single]
      change _ = hh.program.returnProb (𝔠.inlet v) y * hh.program.returnProb (𝔠.returnVertex v y) x
      rw [← hu, ← hu]
      calc _ = rowAt P.rows v x (some y) * h v x *
            (u (𝔠.inlet v, y) * u (𝔠.returnVertex v y, x)) := by ring
        _ = _ := by rw [← hh.call v hk y x]; ring
  have h1 := extinctionVector_le_of_generatingMap_le hle ⟨(v, x), hvx⟩
  rw [show 𝔠.returnPairSkeleton.extinctionVector P.rows = 1 from hfin] at h1
  calc h v x = h v x * 1 := (mul_one _).symm
    _ ≤ h v x * u (v, x) := by gcongr; exact h1
    _ = _ := hu v x

end IsProgramTable

/-- **Which laws on the returnable pairs are the pair law of a chain**: a strictly positive law `P`
that finishes from every returnable pair is the pair law of a chain with the steps of `𝔠` that
returns with probability one from every vertex exactly when some table `h` on the pairs of vertices
satisfies the conditions of `IsProgramTable`; the table is then the table of the probabilities of
returning by each outlet. -/
theorem exists_program_iff {P : 𝔠.returnPairSkeleton.ProperLaw} (hP : IsPositiveLaw P)
    (hfin : 𝔠.returnPairSkeleton.IsFinishing P.rows) (h : V → V → ℝ≥0∞) :
    IsProgramTable P.rows h ↔ ∃ 𝔡 : RecursiveMarkovChain V Rt, SameSteps 𝔠 𝔡 ∧
      (∀ v, ∑' x, 𝔡.returnProb v x = 1) ∧ (∀ v x, 𝔡.returnProb v x = h v x) ∧
      ∀ v x (hx : 𝔠.CanReturnBy v x) s (hs : 𝔠.IsReturnStep v x s),
        P.rows ⟨(v, x), hx⟩ (returnStep hx s hs) = 𝔡.pairProb v x s := by
  constructor
  · intro hh
    have hS := hh.sameSteps_program hP
    have hr := hh.returnProb_program hfin
    refine ⟨hh.program, hS, fun v => ?_, hr, fun v x hx s hs => ?_⟩
    · rw [tsum_congr fun x => hr v x, hh.tsum_eq]
    · have hne := (hh.ne_zero_iff v x).2 hx
      refine (ENNReal.mul_left_inj hne (hh.ne_top _ _)).1 ?_
      rw [← rowAt_of_isReturnStep P.rows hx hs]
      cases s with
      | none =>
        have hk : 𝔠.kind v = .outlet := hs
        have h1 : ∀ w, rowAt P.rows v x (some w) = 0 := by
          intro w
          by_contra h0
          have := (isReturnStep_of_rowAt_ne_zero h0).2
          simp [IsReturnStep, hk] at this
        have h2 := tsum_rowAt P hx
        simp only [h1, tsum_zero, add_zero] at h2
        have h3 : hh.program.returnProb v x = 1 := by
          rw [returnProb_outlet (𝔠 := hh.program) hk, if_pos ((canReturnBy_outlet_iff hk).1 hx)]
        rw [h2]
        simp [pairProb, returnWeight, returnMult, h3]
      | some w =>
        rw [← hr v x]
        rcases hs with ⟨hk, -⟩ | ⟨hk, -⟩
        · rw [pairProb_ordinary_mul (𝔠 := hh.program) hk, hr, hr, hh.program_transition hk,
            hh.tsum_mul_eq hk]
        · rw [pairProb_call_mul (𝔠 := hh.program) hk, hr, hr, hr]
          exact (hh.call v hk w x).symm
  · rintro ⟨𝔡, hS, hsum, hr, hrow⟩
    have hrow' : ∀ v x w, 𝔠.kind v ≠ .outlet → rowAt P.rows v x (some w) * h v x =
        𝔡.pairProb v x (some w) * 𝔡.returnProb v x := by
      intro v x w hkv
      rw [hr]
      by_cases hs : 𝔠.CanReturnBy v x ∧ 𝔠.IsReturnStep v x (some w)
      · rw [rowAt_of_isReturnStep _ hs.1 hs.2, hrow]
      · rw [show rowAt P.rows v x (some w) = 0 from dif_neg hs, zero_mul, ← hr, eq_comm]
        by_contra h0
        have h1 : 𝔠.CanReturnBy v x := hS.canReturnBy_iff.2
          (returnProb_ne_zero_iff.1 (mul_ne_zero_iff.1 h0).2)
        have hns : ¬𝔠.IsReturnStep v x (some w) := fun h2 => hs ⟨h1, h2⟩
        rcases hk : 𝔠.kind v with _ | _ | _
        · exact hkv hk
        · rw [pairProb_ordinary_mul (hS.kind ▸ hk)] at h0
          have h3 := mul_ne_zero_iff.1 h0
          exact hns (Or.inl ⟨hk, (hS.transition v hk w).2 h3.1,
            hS.canReturnBy_iff.2 (returnProb_ne_zero_iff.1 h3.2)⟩)
        · rw [pairProb_call_mul (hS.kind ▸ hk), hS.returnProb_mul_eq hk] at h0
          have h3 := mul_ne_zero_iff.1 h0
          have h4 := hS.canReturnBy_iff.2 (returnProb_ne_zero_iff.1 h3.1)
          exact hns (Or.inr ⟨hk, mem_outlets_of_canReturnBy h4, h4,
            hS.canReturnBy_iff.2 (returnProb_ne_zero_iff.1 h3.2)⟩)
    refine ⟨fun v x => ?_, fun v => ?_, fun v hv w x y hx hy => ?_, fun c hc y x => ?_⟩
    · rw [← hr, returnProb_ne_zero_iff, hS.canReturnBy_iff]
    · rw [← hsum v]; exact tsum_congr fun x => (hr v x).symm
    · have hne : 𝔠.kind v ≠ .outlet := by rw [hv]; exact nofun
      rw [hrow' v x w hne, hrow' v y w hne, pairProb_ordinary_mul (hS.kind ▸ hv),
        pairProb_ordinary_mul (hS.kind ▸ hv),
        hr, hr]
      ring
    · rw [hrow' c x y (by rw [hc]; exact nofun), pairProb_call_mul (hS.kind ▸ hc),
        hS.returnProb_mul_eq hc, hr, hr]

end RecursiveMarkovChain

end PricedGrammars

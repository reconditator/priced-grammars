/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairSkeleton
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes

/-!
# The pair law and the start row determine the chain

The pair law of a recursive Markov chain holds the rows of the run given the outlet it returns by,
and not how often it returns by each outlet. This module says what must be kept beside it: the
*start row*, the probabilities of returning by each outlet from one start `s`. Let two chains have
the same steps, the same pair law at the vertices reached from `s` and the same start row, and let
them return with probability one from `s`. Then they have the same return probabilities at every
vertex reached from `s`, and the same rows at the ordinary vertices reached.

## Main definitions

* `RecursiveMarkovChain.SameSteps` — two chains with the same steps, whatever their probabilities.
* `RecursiveMarkovChain.pairProb` — the pair law read on the names of the productions, so that the
  pair laws of two chains with the same steps can be compared.
* `RecursiveMarkovChain.ReachedFrom` — the vertices a run from the start comes to.

## Main results

* `RecursiveMarkovChain.returnProb_eq_of_pairProb_eq` — among chains with the same steps, the pair
  law and the start row of a chain that returns with probability one from the start give the return
  probabilities at every vertex reached from the start and the rows at the ordinary vertices
  reached.
* `RecursiveMarkovChain.tsum_returnProb_eq_one_iff_forall_reachedFrom` — a chain returns with
  probability one from the start iff it does from every vertex reached from it.
* `RecursiveMarkovChain.pairProb_ordinary_mul`, `RecursiveMarkovChain.pairProb_call_mul` — the pair
  law multiplied back by the return probabilities.

## Modeling decisions

* Agreement of the pair laws is asked only at the vertices reached from the start.
* Return with probability one is asked of one of the two chains; the other has it because the start
  rows agree.
* `pairProb` names a production by an `Option V`, as `RecursiveMarkovChain.IsReturnStep` does; at a
  name that is no production it is a dummy value.

## Scope

The vertices are countable; a routine may have any number of outlets. Which laws on the returnable
pairs are the pair law of a chain is not treated here.

## Tags

recursive Markov chain, returnable pair, pair law, start row, return with probability one
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 𝔡 : RecursiveMarkovChain V Rt}

/-! ### Chains with the same steps -/

/-- Two chains **with the same steps**: the same routines and kinds, at every call vertex the same
inlet and the same return vertex at every outlet of the called routine, and at every ordinary vertex
the same steps of positive probability. The probabilities may differ. -/
structure SameSteps (𝔠 𝔡 : RecursiveMarkovChain V Rt) : Prop where
  /-- The routines agree. -/
  routine : 𝔠.routine = 𝔡.routine
  /-- The kinds agree. -/
  kind : 𝔠.kind = 𝔡.kind
  /-- The inlets named by the call vertices agree. -/
  inlet : ∀ c, 𝔠.kind c = .call → 𝔠.inlet c = 𝔡.inlet c
  /-- The return vertices of the call vertices agree at the outlets of the called routine. -/
  returnVertex : ∀ c, 𝔠.kind c = .call → ∀ y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)),
    𝔠.returnVertex c y = 𝔡.returnVertex c y
  /-- The steps of positive probability agree. -/
  transition : ∀ v, 𝔠.kind v = .ordinary → ∀ w, 𝔠.transition v w ≠ 0 ↔ 𝔡.transition v w ≠ 0

theorem SameSteps.symm (h : SameSteps 𝔠 𝔡) : SameSteps 𝔡 𝔠 :=
  ⟨h.routine.symm, h.kind.symm, fun c hc => (h.inlet c (by rw [h.kind]; exact hc)).symm,
    fun c hc y hy => (h.returnVertex c (by rw [h.kind]; exact hc) y (by
      rw [h.inlet c (by rw [h.kind]; exact hc)]
      simpa only [outlets, h.kind, h.routine] using hy)).symm,
    fun v hv w => (h.transition v (by rw [h.kind]; exact hv) w).symm⟩

theorem SameSteps.canReturnBy (h : SameSteps 𝔠 𝔡) {v x : V} (hx : 𝔠.CanReturnBy v x) :
    𝔡.CanReturnBy v x := by
  induction hx with
  | outlet hx => exact .outlet (h.kind ▸ hx)
  | ordinary hv hw _ ih => exact .ordinary (h.kind ▸ hv) ((h.transition _ hv _).1 hw) ih
  | @call c y x hc hy _ _ ih1 ih2 =>
    rw [h.inlet c hc] at ih1
    rw [h.returnVertex c hc y hy] at ih2
    exact .call (h.kind ▸ hc) (mem_outlets_of_canReturnBy ih1) ih1 ih2

/-- Chains with the same steps have the same returnable pairs. -/
theorem SameSteps.canReturnBy_iff (h : SameSteps 𝔠 𝔡) {v x : V} :
    𝔠.CanReturnBy v x ↔ 𝔡.CanReturnBy v x := ⟨h.canReturnBy, h.symm.canReturnBy⟩

/-- Chains with the same steps have the same productions on the returnable pairs. -/
theorem SameSteps.isReturnStep_iff (h : SameSteps 𝔠 𝔡) {v x : V} {s : Option V} :
    𝔠.IsReturnStep v x s ↔ 𝔡.IsReturnStep v x s := by
  cases s with
  | none => simp only [IsReturnStep, h.kind]
  | some w =>
    simp only [IsReturnStep, ← h.canReturnBy_iff, ← h.kind]
    refine or_congr (and_congr_right fun hv => ?_) (and_congr_right fun hc => ?_)
    · rw [h.transition v hv w]
    · rw [← h.inlet v hc, show 𝔡.outlets (𝔡.routine (𝔠.inlet v)) =
        𝔠.outlets (𝔠.routine (𝔠.inlet v)) by simp only [outlets, h.kind, h.routine]]
      exact and_congr_right fun hw => by rw [h.returnVertex v hc w hw]

/-! ### The pair law as a table on names -/

variable [Countable V]

variable (𝔠) in
/-- The **probability of a production at `(v, x)` under the pair law**, read on the names of the
productions. At a name that is no production the value has no meaning; the quotient is read in
`[0, ∞]`, so where `ot(v, x) = 0` it is `0` or `∞`. -/
def pairProb (v x : V) (s : Option V) : ℝ≥0∞ :=
  𝔠.returnWeight v s * ((𝔠.returnMult v x s).prod fun S k => 𝔠.returnProb S.1 S.2 ^ k) /
    𝔠.returnProb v x

theorem pairLaw_rows_eq_pairProb (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r) :
    𝔠.pairLaw.rows r p = 𝔠.pairProb r.1.1 r.1.2 p.1 := pairLaw_rows r p

/-- **The pair law multiplied back at an ordinary vertex** `v`: the probability of the step to `w`
under the pair law at `(v, x)`, times `ot(v, x)`, is `tr(v, w)·ot(w, x)`. -/
theorem pairProb_ordinary_mul {v : V} (hv : 𝔠.kind v = .ordinary) (w x : V) :
    𝔠.pairProb v x (some w) * 𝔠.returnProb v x = 𝔠.transition v w * 𝔠.returnProb w x := by
  unfold pairProb
  rw [returnMult_ordinary hv]
  by_cases h : 𝔠.returnProb v x = 0
  · rw [h, mul_zero, eq_comm]
    by_contra h0
    have h1 := mul_ne_zero_iff.1 h0
    exact returnProb_ne_zero_iff.2 (.ordinary hv h1.1 (returnProb_ne_zero_iff.1 h1.2)) h
  · rw [ENNReal.div_mul_cancel h (returnProb_ne_top _ _)]
    simp [returnWeight, hv]

/-- At a returnable pair with one production, that production has probability one under the pair
law. -/
theorem pairProb_eq_one_of_unique {V Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}
    {v x : V} (h : 𝔠.CanReturnBy v x) {s : Option V} (hs : 𝔠.IsReturnStep v x s)
    (hu : ∀ s', 𝔠.IsReturnStep v x s' → s' = s) : 𝔠.pairProb v x s = 1 := by
  have h1 := 𝔠.pairLaw.tsum_rows ⟨(v, x), h⟩
  rw [tsum_eq_single (returnStep h s hs) fun p hp =>
    absurd (Subtype.ext (hu p.1 p.2)) hp, pairLaw_rows] at h1
  exact h1

/-- **The pair law multiplied back at a call vertex** `c`: the probability under the pair law at
`(c, x)` of the call returning by `y`, times `ot(c, x)`, is `ot(il(c), y)·ot(rv(c, y), x)`. -/
theorem pairProb_call_mul {c : V} (hc : 𝔠.kind c = .call) (y x : V) :
    𝔠.pairProb c x (some y) * 𝔠.returnProb c x =
      𝔠.returnProb (𝔠.inlet c) y * 𝔠.returnProb (𝔠.returnVertex c y) x := by
  classical
  unfold pairProb
  rw [returnMult_call hc, prod_single_add_single (𝔠.inlet c, y) (𝔠.returnVertex c y, x)
    (fun q : V × V => 𝔠.returnProb q.1 q.2)]
  by_cases h : 𝔠.returnProb c x = 0
  · rw [h, mul_zero, eq_comm]
    by_contra h0
    have h1 := mul_ne_zero_iff.1 h0
    have h2 := returnProb_ne_zero_iff.1 h1.1
    exact returnProb_ne_zero_iff.2
      (.call hc (mem_outlets_of_canReturnBy h2) h2 (returnProb_ne_zero_iff.1 h1.2)) h
  · rw [ENNReal.div_mul_cancel h (returnProb_ne_top _ _)]
    simp [returnWeight, hc]

/-! ### The start row determines the chain -/

variable (𝔠) in
/-- The vertices **reached from `s`**: by the steps of the ordinary vertices, into the called
routines, and to the return vertices of the outlets returnable from the inlet. -/
inductive ReachedFrom (s : V) : V → Prop
  /-- The start is reached. -/
  | start : ReachedFrom s s
  /-- A step of an ordinary vertex. -/
  | ordinary {v w : V} : ReachedFrom s v → 𝔠.kind v = .ordinary → 𝔠.transition v w ≠ 0 →
      ReachedFrom s w
  /-- Into the called routine. -/
  | inlet {c : V} : ReachedFrom s c → 𝔠.kind c = .call → ReachedFrom s (𝔠.inlet c)
  /-- To the return vertex of an outlet returnable from the inlet. -/
  | returnVertex {c y : V} : ReachedFrom s c → 𝔠.kind c = .call → 𝔠.CanReturnBy (𝔠.inlet c) y →
      ReachedFrom s (𝔠.returnVertex c y)

theorem transition_mul_returnProb_eq (h : SameSteps 𝔠 𝔡)
    {v : V} (hP : ∀ x s, 𝔠.CanReturnBy v x → 𝔠.IsReturnStep v x s →
      𝔠.pairProb v x s = 𝔡.pairProb v x s)
    (hv : 𝔠.kind v = .ordinary) (hrow : ∀ x, 𝔠.returnProb v x = 𝔡.returnProb v x)
    (w x : V) :
    𝔠.transition v w * 𝔠.returnProb w x = 𝔡.transition v w * 𝔡.returnProb w x := by
  by_cases hs : 𝔠.transition v w ≠ 0 ∧ 𝔠.CanReturnBy w x
  · rw [← pairProb_ordinary_mul hv, ← pairProb_ordinary_mul (h.kind ▸ hv), ← hrow,
      hP x (some w) (.ordinary hv hs.1 hs.2) (Or.inl ⟨hv, hs⟩)]
  · have h1 : 𝔠.transition v w * 𝔠.returnProb w x = 0 := by
      by_contra h0
      have h1 := mul_ne_zero_iff.1 h0
      exact hs ⟨h1.1, returnProb_ne_zero_iff.1 h1.2⟩
    have h2 : 𝔡.transition v w * 𝔡.returnProb w x = 0 := by
      by_contra h0
      have h1 := mul_ne_zero_iff.1 h0
      exact hs ⟨(h.transition v hv w).2 h1.1, h.canReturnBy_iff.2 (returnProb_ne_zero_iff.1 h1.2)⟩
    rw [h1, h2]

/-- For two chains with the same steps, the product of the two return probabilities of the second
chain at a call is the same read at the inlet and return vertex of the first chain as at its own. -/
theorem SameSteps.returnProb_mul_eq (h : SameSteps 𝔠 𝔡) {c : V} (hc : 𝔠.kind c = .call) (y x : V) :
    𝔡.returnProb (𝔡.inlet c) y * 𝔡.returnProb (𝔡.returnVertex c y) x =
      𝔡.returnProb (𝔠.inlet c) y * 𝔡.returnProb (𝔠.returnVertex c y) x := by
  rw [← h.inlet c hc]
  by_cases hy : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))
  · rw [h.returnVertex c hc y hy]
  · rw [returnProb_eq_zero fun h' => hy (mem_outlets_of_canReturnBy (h.canReturnBy_iff.2 h')),
      zero_mul, zero_mul]

theorem returnProb_mul_returnProb_eq (h : SameSteps 𝔠 𝔡)
    {c : V} (hP : ∀ x s, 𝔠.CanReturnBy c x → 𝔠.IsReturnStep c x s →
      𝔠.pairProb c x s = 𝔡.pairProb c x s)
    (hc : 𝔠.kind c = .call) (hrow : ∀ x, 𝔠.returnProb c x = 𝔡.returnProb c x) (y x : V) :
    𝔠.returnProb (𝔠.inlet c) y * 𝔠.returnProb (𝔠.returnVertex c y) x =
      𝔡.returnProb (𝔠.inlet c) y * 𝔡.returnProb (𝔠.returnVertex c y) x := by
  have hd := pairProb_call_mul (𝔠 := 𝔡) (c := c) (h.kind ▸ hc) y x
  rw [← h.inlet c hc] at hd
  by_cases hy : y ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))
  swap
  · have h0 : ¬𝔠.CanReturnBy (𝔠.inlet c) y := fun h' => hy (mem_outlets_of_canReturnBy h')
    rw [returnProb_eq_zero h0, returnProb_eq_zero (h.canReturnBy_iff.not.1 h0), zero_mul, zero_mul]
  rw [← h.returnVertex c hc y hy] at hd
  by_cases hs : 𝔠.CanReturnBy (𝔠.inlet c) y ∧ 𝔠.CanReturnBy (𝔠.returnVertex c y) x
  · have hm := mem_outlets_of_canReturnBy hs.1
    rw [← pairProb_call_mul hc, ← hd, ← hrow,
      hP x (some y) (.call hc hm hs.1 hs.2) (Or.inr ⟨hc, hm, hs⟩)]
  · have h1 : 𝔠.returnProb (𝔠.inlet c) y * 𝔠.returnProb (𝔠.returnVertex c y) x = 0 := by
      by_contra h0
      have h1 := mul_ne_zero_iff.1 h0
      exact hs ⟨returnProb_ne_zero_iff.1 h1.1, returnProb_ne_zero_iff.1 h1.2⟩
    have h2 : 𝔡.returnProb (𝔠.inlet c) y * 𝔡.returnProb (𝔠.returnVertex c y) x = 0 := by
      by_contra h0
      have h1 := mul_ne_zero_iff.1 h0
      exact hs ⟨h.canReturnBy_iff.2 (returnProb_ne_zero_iff.1 h1.1),
        h.canReturnBy_iff.2 (returnProb_ne_zero_iff.1 h1.2)⟩
    rw [h1, h2]

omit [Countable V] in
theorem SameSteps.reachedFrom (h : SameSteps 𝔠 𝔡) {s v : V} (hv : 𝔠.ReachedFrom s v) :
    𝔡.ReachedFrom s v := by
  induction hv with
  | start => exact .start
  | @ordinary v w _ hk hw ih => exact .ordinary ih (h.kind ▸ hk) ((h.transition v hk w).1 hw)
  | @inlet c _ hk ih => rw [h.inlet c hk]; exact .inlet ih (h.kind ▸ hk)
  | @returnVertex c y _ hk hy ih =>
    rw [h.returnVertex c hk y (mem_outlets_of_canReturnBy hy)]
    exact .returnVertex ih (h.kind ▸ hk) (h.inlet c hk ▸ h.canReturnBy hy)

/-- **Return with probability one passes to every vertex reached**: a chain that returns with
probability one from `s` returns with probability one from every vertex reached from `s`. -/
theorem ReachedFrom.tsum_returnProb_eq_one {s v : V} (hv : 𝔠.ReachedFrom s v)
    (hs : ∑' x, 𝔠.returnProb s x = 1) : ∑' x, 𝔠.returnProb v x = 1 := by
  have hcall : ∀ c, 𝔠.kind c = .call → ∑' x, 𝔠.returnProb c x = 1 →
      ∑' y, 𝔠.returnProb (𝔠.inlet c) y * ∑' x, 𝔠.returnProb (𝔠.returnVertex c y) x = 1 := by
    intro c hk h
    rw [← h]
    simp_rw [returnProb_call hk]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun y => ENNReal.tsum_mul_left.symm
  induction hv with
  | start => exact hs
  | @ordinary v w _ hk hw ih =>
    have h1 : ∑' w, 𝔠.transition v w * ∑' x, 𝔠.returnProb w x = 1 := by
      rw [← ih]
      simp_rw [returnProb_ordinary hk]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun y => ENNReal.tsum_mul_left.symm
    exact (ENNReal.eq_one_of_tsum_mul_eq_one (PMF.tsum_coe _).le (fun w => tsum_returnProb_le_one w)
      h1).2 w hw
  | @inlet c _ hk ih =>
    exact (ENNReal.eq_one_of_tsum_mul_eq_one (tsum_returnProb_le_one _)
      (fun y => tsum_returnProb_le_one _) (hcall c hk ih)).1
  | @returnVertex c y _ hk hy ih =>
    exact (ENNReal.eq_one_of_tsum_mul_eq_one (tsum_returnProb_le_one _)
      (fun y => tsum_returnProb_le_one _) (hcall c hk ih)).2 y (returnProb_ne_zero_iff.2 hy)

/-- **A chain returns with probability one from `s` exactly when it returns with probability one
from every vertex reached from `s`.** -/
theorem tsum_returnProb_eq_one_iff_forall_reachedFrom {s : V} :
    ∑' x, 𝔠.returnProb s x = 1 ↔ ∀ v, 𝔠.ReachedFrom s v → ∑' x, 𝔠.returnProb v x = 1 :=
  ⟨fun h _ hv => hv.tsum_returnProb_eq_one h, fun h => h s .start⟩

/-- **The pair law and the start row determine the chain where it is reached**: let two chains have
the same steps and the same pair law at the vertices reached from `s`, and let one return with
probability one from `s`. If the probabilities of returning by each outlet agree at the one vertex
`s`, they agree at every vertex reached from `s`, and so do the rows of the ordinary vertices
reached. -/
theorem returnProb_eq_of_pairProb_eq (h : SameSteps 𝔠 𝔡)
    {s : V} (hP : ∀ v, 𝔠.ReachedFrom s v → ∀ x s, 𝔠.CanReturnBy v x → 𝔠.IsReturnStep v x s →
      𝔠.pairProb v x s = 𝔡.pairProb v x s)
    (hcs : ∑' x, 𝔠.returnProb s x = 1) (hs : ∀ x, 𝔠.returnProb s x = 𝔡.returnProb s x) {v : V}
    (hv : 𝔠.ReachedFrom s v) :
    (∀ x, 𝔠.returnProb v x = 𝔡.returnProb v x) ∧
      (𝔠.kind v = .ordinary → 𝔠.transition v = 𝔡.transition v) := by
  have hc : ∀ v, 𝔠.ReachedFrom s v → ∑' x, 𝔠.returnProb v x = 1 := fun v hv =>
    hv.tsum_returnProb_eq_one hcs
  have hd : ∀ v, 𝔠.ReachedFrom s v → ∑' x, 𝔡.returnProb v x = 1 := fun v hv =>
    (h.reachedFrom hv).tsum_returnProb_eq_one ((tsum_congr fun x => (hs x).symm).trans hcs)
  have hord : ∀ v, 𝔠.ReachedFrom s v → 𝔠.kind v = .ordinary →
      (∀ x, 𝔠.returnProb v x = 𝔡.returnProb v x) → 𝔠.transition v = 𝔡.transition v := by
    intro v hv hk hrow
    ext w
    by_cases hw : 𝔠.transition v w = 0
    · rw [hw, eq_comm]
      by_contra h0
      exact (h.transition v hk w).2 h0 hw
    · have hr := ReachedFrom.ordinary hv hk hw
      have := tsum_congr (L := .unconditional V)
        (transition_mul_returnProb_eq h (hP v hv) hk hrow w)
      rwa [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hc w hr, hd w hr, mul_one,
        mul_one] at this
  suffices hrow : ∀ x, 𝔠.returnProb v x = 𝔡.returnProb v x from
    ⟨hrow, fun hk => hord v hv hk hrow⟩
  induction hv with
  | start => exact hs
  | @ordinary v w hv hk hw ih =>
    intro x
    have h1 := transition_mul_returnProb_eq h (hP v hv) hk ih w x
    rw [← hord v hv hk ih] at h1
    exact (ENNReal.mul_right_inj hw (PMF.apply_ne_top _ _)).1 h1
  | @inlet c hv hk ih =>
    intro y
    by_cases hy : 𝔠.CanReturnBy (𝔠.inlet c) y
    · have hr := ReachedFrom.returnVertex hv hk hy
      have := tsum_congr (L := .unconditional V)
        (returnProb_mul_returnProb_eq h (hP c hv) hk ih y)
      rwa [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hc _ hr, hd _ hr, mul_one, mul_one] at this
    · rw [returnProb_eq_zero hy, returnProb_eq_zero fun h' => hy (h.canReturnBy_iff.2 h')]
  | @returnVertex c y hv hk hy ih =>
    intro x
    have hr := ReachedFrom.returnVertex hv hk hy
    have h0 := tsum_congr (L := .unconditional V) (returnProb_mul_returnProb_eq h (hP c hv) hk ih y)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hc _ hr, hd _ hr, mul_one, mul_one] at h0
    have h1 := returnProb_mul_returnProb_eq h (hP c hv) hk ih y x
    rw [← h0] at h1
    exact (ENNReal.mul_right_inj (returnProb_ne_zero_iff.2 hy) (returnProb_ne_top _ _)).1 h1

end RecursiveMarkovChain

end PricedGrammars

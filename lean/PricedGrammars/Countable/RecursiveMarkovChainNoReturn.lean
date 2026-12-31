/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.MarkArraySlots
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.PathProbability

/-!
# The runs of a recursive Markov chain that never return

Let `𝔠` be a recursive Markov chain on countably many vertices, `ω^oc` its outcome table and
`ot` its outcome probabilities (`RecursiveMarkovChain.outcomeProb`). This module studies the
*outcome law* `Q^oc` (`RecursiveMarkovChain.outcomeLaw`), the table's conditioned law at `ot` on
the pairs with `ot > 0`, at the no-return pairs `(v, nr)`.

`ot` is a fixed point of the tree system of `ω^oc` in `[0, 1]` that differs from the least
solution exactly at the pairs `(v, nr)` with `ot(v, nr) > 0`. The rows of `Q^oc` sum to one, and
on the outlet part they are the rows conditioned by the tree total (the chain conditioned on its
outlet). At a no-return pair every production of positive probability references exactly one
no-return pair, so the tree from `(v, nr)` is infinite and carries a single *no-return line*;
every other node heads a finite tree almost surely. The vertices along the line are a Markov
chain with the kernel `nk` (`RecursiveMarkovChain.noReturnKernel`), and given the productions
applied along the line the returned calls hanging off it are independent, each with the law of
the tree from its pair. The local rate of `Q^oc` at `(v, nr)` is the local rate of `nk` at `v`,
at most one, and `nk` is stochastic with global rate one at every vertex with `ot(v, nr) > 0`.

## Main definitions

* `RecursiveMarkovChain.noReturnRef` — the reference to the no-return child of a production.
* `RecursiveMarkovChain.noReturnLineVertex` — the vertices of the no-return line of a sample.
* `RecursiveMarkovChain.offLineRefs` — the references of the returned calls of a production.
* `RecursiveMarkovChain.noReturnLineCylinder`, `RecursiveMarkovChain.offLineProd` — the event
  that the productions along the line are given ones and the returned calls lie in given events,
  and the product of the probabilities of those events.

## Main results

* `RecursiveMarkovChain.outcomeProb_fixedPoint_not_least` — `ot` is a fixed point in `[0, 1]`,
  with the chain's no-return equations, other than the least exactly where `ot(v, nr) > 0`
  (`RecursiveMarkovChain.outcomeProb_ne_outcomeTotal_iff`).
* `RecursiveMarkovChain.outcomeLaw_rows_tsum_and_outlet` — the rows of `Q^oc` sum to one, and on
  the outlet part they are the rows conditioned by the tree total
  (`RecursiveMarkovChain.outcomeLaw_rows_of_ne_none`), those of the chain conditioned on its
  outlet (`RecursiveMarkovChain.outcomeLaw_rows_eq_outletConditionedLaw`).
* `RecursiveMarkovChain.noReturnLine` — the no-return line: the tree from `(v, nr)` is infinite
  almost surely (`RecursiveMarkovChain.productionArrayLaw_extinct_noReturn`); one no-return child
  per production of positive probability (`RecursiveMarkovChain.existsUnique_noReturn_child`)
  and almost surely at every node of outcome `nr`
  (`RecursiveMarkovChain.ae_forall_isNode_noReturn`); finite trees below the other nodes almost
  surely (`RecursiveMarkovChain.ae_forall_isNode_extinct_of_ne_none`); the vertices of the line a
  Markov chain with kernel `nk` (`RecursiveMarkovChain.productionArrayLaw_noReturnLineVertex`);
  the returned calls independent given the productions along the line
  (`RecursiveMarkovChain.productionArrayLaw_noReturnLineCylinder`), at pairs of the outlet part
  (`RecursiveMarkovChain.offLineRefs_snd_ne_none`).
* `RecursiveMarkovChain.noReturnLine_rates` — the local rate of `Q^oc` at `(v, nr)` is the
  convergence norm of `nk` at `v` (`RecursiveMarkovChain.localRate_outcomeLaw_noReturn`), at most
  one; `nk` is stochastic at `v` (`RecursiveMarkovChain.tsum_noReturnKernel`) with global rate one
  (`RecursiveMarkovChain.rowGrowthRate_noReturnLineKernel`); every hypothesis `ot(v, nr) > 0`.
* `RecursiveMarkovChain.meanMatrix_outcomeLaw_noReturn`,
  `RecursiveMarkovChain.meanMatrix_outcomeLaw_pow_noReturn` — the mean matrix of `Q^oc` and its
  powers between no-return pairs are `nk` and its powers.

## Modeling decisions

* **The outcome law lives on the pairs with `ot > 0`.** Its rules are the subtype of the pairs
  with `ot > 0`, written `{R | 0 < 𝔠.outcomeProb R}`; a no-return pair is one whose outcome is
  `none`. Its tree is read from the production array of
  `CountableSkeleton.ProperLaw.productionArrayLaw`, whose labelled tree is the tree law.
* **The line is read off the sample.** `RecursiveMarkovChain.noReturnRef` names the no-return
  child of a production (junk at productions of probability zero, which almost surely are never
  read), and the line follows it from the root; the Markov property is stated for the vertex
  sequence read this way.
* **Given the productions along the line** is stated as a product formula for the joint
  probability of the productions along the line and of events of the returned calls
  (`RecursiveMarkovChain.productionArrayLaw_noReturnLineCylinder`), the elementary form of
  conditional independence given a discrete variable.
* **Read, never installed.** `ot`, the outcome law and `nk` are read from the chain's rows; no row
  is formed or changed.
* `nk` is a `NonnegKernel` (`RecursiveMarkovChain.noReturnKernel`), so that the kernel product,
  powers and rates apply.

## Scope

* "One no-return child" holds for productions of positive probability (almost surely for the
  productions read), not for every production: a production at `(v, nr)` whose no-return child has
  `ot = 0` loses that reference in the sub-skeleton where `ot > 0` and has probability zero.
* The classes, recurrence and invariant measures of `nk` are those of the line's vertex sequence
  only through the Markov property proved here; no long-run average of a run that never returns
  is stated.
* The global rate one of `nk` is at the vertices with `ot(v, nr) > 0`; elsewhere the row of `nk`
  is zero.

## References

* K. Etessami, M. Yannakakis, Model checking of recursive probabilistic systems, ACM Trans.
  Comput. Log. 13(2), Article 12, 2012.

## Tags

recursive Markov chain, outcome law, no-return line, conditioned summary chain, local rate,
Markov chain, branching property
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory MarkedGaltonWatson

namespace PricedGrammars

open scoped CountableSkeleton.ProductionSpace

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-! ### A fixed point that is not the least -/

/-- **The outcome probabilities differ from the least solution exactly at the no-return pairs of
positive probability**: `ot(R) ≠ Z_{ω^oc}(R)` iff `R = (v, nr)` with `ot(v, nr) > 0`. -/
theorem outcomeProb_ne_outcomeTotal_iff (R : 𝔠.OutcomePair) :
    𝔠.outcomeProb R ≠ 𝔠.outcomeTotal R ↔ R.1.2 = none ∧ 0 < 𝔠.outcomeProb R := by
  cases hR : R.1.2 with
  | none =>
    rw [outcomeTotal_noReturn hR, pos_iff_ne_zero]
    simp
  | some x =>
    rw [outcomeProb_some hR]
    simp

/-- **A fixed point that is not the least.** The outcome probabilities are a fixed point of the
tree system of the outcome table in `[0, 1]`; at no return they solve
`ot(v, nr) = Σ_{v′} tr(v, v′)·ot(v′, nr)` at an ordinary vertex,
`ot(c, nr) = ot(il(c), nr) + Σ_{x′} ot(il(c), x′)·ot(rv(c, x′), nr)` at a call vertex and
`ot(x, nr) = 0` at an outlet; and they differ from the least solution (the tree total)
exactly at the pairs `(v, nr)` with `ot(v, nr) > 0`. -/
theorem outcomeProb_fixedPoint_not_least :
    𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeProb = 𝔠.outcomeProb ∧
    (∀ R, 𝔠.outcomeProb R ≤ 1) ∧
    (∀ v, 𝔠.kind v = .ordinary → 𝔠.outcomeProb (𝔠.pair v none) =
      ∑' w, 𝔠.transition v w * 𝔠.outcomeProb (𝔠.pair w none)) ∧
    (∀ c, 𝔠.kind c = .call → 𝔠.outcomeProb (𝔠.pair c none) =
      𝔠.outcomeProb (𝔠.pair (𝔠.inlet c) none) +
        ∑' x' : 𝔠.outlets (𝔠.routine (𝔠.inlet c)),
          𝔠.outcomeProb (𝔠.pair (𝔠.inlet c) (some x'.1)) *
            𝔠.outcomeProb (𝔠.pair (𝔠.returnVertex c x'.1) none)) ∧
    (∀ x, 𝔠.kind x = .outlet → 𝔠.outcomeProb (𝔠.pair x none) = 0) ∧
    (∀ R, 𝔠.outcomeProb R ≠ 𝔠.outcomeTotal R ↔ R.1.2 = none ∧ 0 < 𝔠.outcomeProb R) :=
  ⟨generatingMap_outcomeProb, outcomeProb_le_one, fun _ hk => outcomeProb_noReturn_ordinary hk,
    fun _ hk => outcomeProb_noReturn_call hk, fun _ hk => outcomeProb_noReturn_outlet hk,
    outcomeProb_ne_outcomeTotal_iff⟩

/-! ### The outcome law on the outlet part -/

/-- **The outlet part is closed**: a production of a pair of the outlet part references only pairs
of the outlet part. -/
theorem snd_ne_none_of_mult_ne_zero {R : 𝔠.OutcomePair} (hR : R.1.2 ≠ none)
    (p : 𝔠.outcomeSkeleton.Production R) {S : 𝔠.OutcomePair}
    (hS : 𝔠.outcomeSkeleton.mult R p S ≠ 0) : S.1.2 ≠ none := by
  classical
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hR
  have hxo : x ∈ 𝔠.outlets (𝔠.routine R.1.1) := by
    have := R.2
    rw [hx] at this
    exact this
  rcases hk : 𝔠.kind R.1.1
  · rw [(outcomeTable_outlet hk p).2.1] at hS
    exact absurd rfl hS
  · obtain ⟨w, -, hw, -, hb⟩ := outcomeTable_ordinary hk p
    rw [hb, Finsupp.single_apply] at hS
    have hSeq : 𝔠.pair w R.1.2 = S := by by_contra h; exact hS (if_neg h)
    rw [← hSeq, hx, pair_snd_some]
    · simp
    · rw [𝔠.transition_routine _ hk w hw]; exact hxo
  · cases hp : p.1 with
    | none =>
      rcases outcomeTable_call_none hk p hp with h | h
      · exact absurd h.1 hR
      · rw [h.2.2.2] at hS; exact absurd rfl hS
    | some x' =>
      obtain ⟨hx', -, hb⟩ := outcomeTable_call_some hk p hp
      rw [hb, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hS
      by_cases h1 : 𝔠.pair (𝔠.inlet R.1.1) (some x') = S
      · rw [← h1, pair_snd_some hx']; simp
      · rw [if_neg h1, zero_add] at hS
        have h2 : 𝔠.pair (𝔠.returnVertex R.1.1 x') R.1.2 = S := by
          by_contra h; exact hS (if_neg h)
        rw [← h2, hx, pair_snd_some]
        · simp
        · rw [routine_returnVertex hk hx']; exact hxo

/-- **The outcome law on the outlet part is the chain conditioned on its outlet**: at a pair
`(v, x)` of the outlet part with `ot(v, x) > 0`, the rows of the outcome law are the rows of the
outcome table conditioned by its tree total, `ω^oc(p)·Π_S Z(S)^{c_p(S)}/Z(v, x)`. -/
theorem outcomeLaw_rows_of_ne_none (R : {R | 0 < 𝔠.outcomeProb R}) (hR : R.1.1.2 ≠ none)
    (p : 𝔠.outcomeSkeleton.Production R.1) :
    𝔠.outcomeLaw.rows R p =
      𝔠.outcomeSkeleton.fixedPointDualRows 𝔠.outcomeTable 𝔠.outcomeTotal R.1 p := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hR
  rw [outcomeLaw_rows, fixedPointDualRows_apply, fixedPointDualRows_apply, outcomeProb_some hx]
  congr 2
  refine Finsupp.prod_congr fun S hS => ?_
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
    (snd_ne_none_of_mult_ne_zero hR p (Finsupp.mem_support_iff.1 hS))
  rw [outcomeProb_some hy]

/-- **On the outlet part the outcome law is the chain conditioned on its outlet**: at a pair
`(v, x)` with `ot(v, x) > 0` its rows are those of
`RecursiveMarkovChain.outletConditionedLaw`. -/
theorem outcomeLaw_rows_eq_outletConditionedLaw (R : {R | 0 < 𝔠.outcomeProb R})
    (hR : R.1.1.2 ≠ none) (p : 𝔠.outcomeSkeleton.Production R.1) :
    𝔠.outcomeLaw.rows R p = 𝔠.outletConditionedLaw.rows ⟨R.1, by
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hR
      have h := R.2
      change 0 < 𝔠.outcomeProb R.1 at h
      rwa [outcomeProb_some hx] at h⟩ p := by
  rw [outletConditionedLaw_rows, outcomeLaw_rows_of_ne_none R hR]

/-- **The outcome law.** Its rows sum to one at every pair with `ot > 0`, and on the outlet part
they are the rows of the chain conditioned on its outlet, the outcome table conditioned by its
tree total (`RecursiveMarkovChain.outletConditionedLaw`). -/
theorem outcomeLaw_rows_tsum_and_outlet :
    (∀ R, ∑' p, 𝔠.outcomeLaw.rows R p = 1) ∧
    (∀ (R : {R | 0 < 𝔠.outcomeProb R}), R.1.1.2 ≠ none → ∀ p,
      𝔠.outcomeLaw.rows R p =
        𝔠.outcomeSkeleton.fixedPointDualRows 𝔠.outcomeTable 𝔠.outcomeTotal R.1 p) :=
  ⟨𝔠.outcomeLaw.tsum_rows, outcomeLaw_rows_of_ne_none⟩

/-! ### The kernel of the no-return line -/

/-- A sum over the productions of a pair is the sum over every `Option V` of a function that
vanishes off the productions. -/
theorem tsum_outcomeProduction {R : 𝔠.OutcomePair} (F : Option V → ℝ≥0∞)
    (hF : ∀ s, ¬𝔠.IsOutcomeStep R.1.1 R.1.2 s → F s = 0) :
    ∑' p : 𝔠.outcomeSkeleton.Production R, F p.1 = F none + ∑' w, F (some w) := by
  classical
  have h1 : ∑' p : 𝔠.outcomeSkeleton.Production R, F p.1 = ∑' t, F t := by
    refine tsum_subtype_eq_of_support_subset (f := F) (s := {t | 𝔠.IsOutcomeStep R.1.1 R.1.2 t}) ?_
    intro t ht
    by_contra h
    exact ht (hF t h)
  rw [h1, ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  have key := (Option.some_injective V).tsum_eq (f := fun t => if t = none then 0 else F t)
    (by
      intro t ht
      cases t with
      | none => simp at ht
      | some w => exact ⟨w, rfl⟩)
  simp only [reduceCtorEq, if_false] at key
  convert key.symm

/-- **The mean matrix of the outcome law between no-return pairs is the kernel of the no-return
line**: `M_{Q^oc}((v, nr), (v′, nr)) = nk(v, v′)` at pairs with `ot > 0`. -/
theorem meanMatrix_outcomeLaw_noReturn (R S : {R | 0 < 𝔠.outcomeProb R}) (hR : R.1.1.2 = none)
    (hS : S.1.1.2 = none) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).meanMatrix
      𝔠.outcomeLaw.rows R S = 𝔠.noReturnKernel R.1.1.1 S.1.1.1 := by
  classical
  obtain ⟨⟨⟨v, o⟩, ho⟩, hv⟩ := R
  obtain ⟨⟨⟨w, o'⟩, ho'⟩, hw⟩ := S
  simp only at hR hS ⊢
  subst hR hS
  set F : Option V → ℝ≥0∞ := fun s => 𝔠.outcomeWeight v none s *
    ((𝔠.outcomeMult v none s).prod fun T k => 𝔠.outcomeProb T ^ k) /
      𝔠.outcomeProb ⟨(v, none), ho⟩ * (𝔠.outcomeMult v none s ⟨(w, none), ho'⟩ : ℝ≥0∞) with hF
  have hsum : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).meanMatrix
      𝔠.outcomeLaw.rows ⟨⟨(v, none), ho⟩, hv⟩ ⟨⟨(w, none), ho'⟩, hw⟩ = F none + ∑' w, F (some w) :=
    tsum_outcomeProduction (R := ⟨(v, none), ho⟩) F fun s hs => by
      simp [hF, outcomeWeight_eq_zero_of_not_isOutcomeStep hs]
  rw [hsum]
  have hpw : ∀ u, 𝔠.pair u none = ⟨(u, none), trivial⟩ := pair_none
  rcases hk : 𝔠.kind v
  · simp [hF, outcomeWeight, noReturnKernel, hk]
  · simp only [hF, outcomeWeight, hk, outcomeMult, hpw, Finsupp.prod_zero_index, mul_one,
      ENNReal.zero_div, Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, mul_zero, pow_zero,
      Finsupp.prod_single_index, pow_one, Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, mul_ite,
      zero_add, noReturnKernel]
    rw [tsum_eq_single w]
    · simp
    · intro u hu
      rw [if_neg]
      intro h
      exact hu (congrArg (fun R : 𝔠.OutcomePair => R.1.1) h)
  · simp only [hF, outcomeWeight, hk, ↓reduceIte, mem_outlets, outcomeMult, hpw, pow_zero,
      Finsupp.prod_single_index, pow_one, one_mul, Finsupp.single_apply, Nat.cast_ite, Nat.cast_one,
      CharP.cast_eq_zero, mul_ite, mul_one, mul_zero, prod_single_add_single, ite_mul, zero_mul,
      Finsupp.coe_add, Pi.add_apply, Nat.cast_add, noReturnKernel]
    have e1 : ∀ u, ((⟨(u, none), trivial⟩ : 𝔠.OutcomePair) = ⟨(w, none), ho'⟩) ↔ u = w :=
      fun u => ⟨fun h => congrArg (fun R : 𝔠.OutcomePair => R.1.1) h, fun h => by subst h; rfl⟩
    rw [ENNReal.add_div]
    congr 1
    · by_cases h : 𝔠.inlet v = w
      · rw [if_pos ((e1 _).2 h), if_pos h.symm]
      · rw [if_neg (fun h' => h ((e1 _).1 h')), if_neg (Ne.symm h), ENNReal.zero_div]
    · rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right,
        tsum_subtype (𝔠.outlets (𝔠.routine (𝔠.inlet v))) (fun x => (if 𝔠.returnVertex v x = w then
          𝔠.outcomeProb (𝔠.pair (𝔠.inlet v) (some x)) *
            𝔠.outcomeProb ⟨(𝔠.returnVertex v x, none), trivial⟩ else 0) *
              (𝔠.outcomeProb ⟨(v, none), ho⟩)⁻¹)]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet v))
      · have hx' : 𝔠.kind x = .outlet ∧ 𝔠.routine x = 𝔠.routine (𝔠.inlet v) := hx
        have hne : 𝔠.pair (𝔠.inlet v) (some x) ≠ ⟨(w, none), ho'⟩ := by
          intro h
          have := congrArg (fun R : 𝔠.OutcomePair => R.1.2) h
          simp only [pair_snd_some hx] at this
          exact absurd this (by simp)
        rw [if_pos hx', if_neg hne, zero_add, Set.indicator_of_mem hx]
        by_cases hr : 𝔠.returnVertex v x = w
        · rw [if_pos ((e1 _).2 hr), if_pos hr, mul_one, div_eq_mul_inv]
        · rw [if_neg (fun h => hr ((e1 _).1 h)), if_neg hr, mul_zero, zero_mul]
      · have hx' : ¬(𝔠.kind x = .outlet ∧ 𝔠.routine x = 𝔠.routine (𝔠.inlet v)) := hx
        rw [if_neg hx', ENNReal.zero_div, zero_mul, Set.indicator_of_notMem hx]

/-- **The kernel vanishes from a vertex from which the chain returns with probability one**:
`nk(v, ·) = 0` when `ot(v, nr) = 0`. -/
theorem noReturnKernel_eq_zero_of_left {v : V} (h : 𝔠.outcomeProb (𝔠.pair v none) = 0)
    (w : V) : 𝔠.noReturnKernel v w = 0 := by
  classical
  rcases hk : 𝔠.kind v
  · simp [noReturnKernel, hk]
  · have h0 := outcomeProb_noReturn_ordinary hk
    rw [h, eq_comm, ENNReal.tsum_eq_zero] at h0
    simp only [noReturnKernel, hk]
    rw [h0 w, ENNReal.zero_div]
  · have h0 := outcomeProb_noReturn_call hk
    rw [h, eq_comm, add_eq_zero, ENNReal.tsum_eq_zero] at h0
    have hnum : ((if w = 𝔠.inlet v then 𝔠.outcomeProb (𝔠.pair (𝔠.inlet v) none) else 0) +
        ∑' x : 𝔠.outlets (𝔠.routine (𝔠.inlet v)),
          if 𝔠.returnVertex v x.1 = w then
            𝔠.outcomeProb (𝔠.pair (𝔠.inlet v) (some x.1)) *
              𝔠.outcomeProb (𝔠.pair (𝔠.returnVertex v x.1) none)
          else 0) = 0 := by
      rw [add_eq_zero, ENNReal.tsum_eq_zero]
      refine ⟨?_, fun x => ?_⟩
      · split_ifs
        · exact h0.1
        · rfl
      · split_ifs
        · exact h0.2 x
        · rfl
    simp only [noReturnKernel, hk]
    rw [hnum, ENNReal.zero_div]

/-- **The kernel vanishes into a vertex from which the chain returns with probability one**:
`nk(·, v′) = 0` when `ot(v′, nr) = 0`. -/
theorem noReturnKernel_eq_zero_of_right (v : V) {w : V}
    (h : 𝔠.outcomeProb (𝔠.pair w none) = 0) : 𝔠.noReturnKernel v w = 0 := by
  classical
  rcases hk : 𝔠.kind v
  · simp [noReturnKernel, hk]
  · simp only [noReturnKernel, hk]
    rw [h, mul_zero, ENNReal.zero_div]
  · have hnum : ((if w = 𝔠.inlet v then 𝔠.outcomeProb (𝔠.pair (𝔠.inlet v) none) else 0) +
        ∑' x : 𝔠.outlets (𝔠.routine (𝔠.inlet v)),
          if 𝔠.returnVertex v x.1 = w then
            𝔠.outcomeProb (𝔠.pair (𝔠.inlet v) (some x.1)) *
              𝔠.outcomeProb (𝔠.pair (𝔠.returnVertex v x.1) none)
          else 0) = 0 := by
      rw [add_eq_zero, ENNReal.tsum_eq_zero]
      refine ⟨?_, fun x => ?_⟩
      · split_ifs with hw
        · rw [← hw, h]
        · rfl
      · split_ifs with hw
        · rw [hw, h, mul_zero]
        · rfl
    simp only [noReturnKernel, hk]
    rw [hnum, ENNReal.zero_div]

/-- **The kernel of the no-return line is stochastic** at every vertex with `ot(v, nr) > 0`. -/
theorem tsum_noReturnKernel {v : V} (h : 0 < 𝔠.outcomeProb (𝔠.pair v none)) :
    ∑' w, 𝔠.noReturnKernel v w = 1 := by
  classical
  have hd0 : 𝔠.outcomeProb (𝔠.pair v none) ≠ 0 := h.ne'
  have hdt : 𝔠.outcomeProb (𝔠.pair v none) ≠ ⊤ := outcomeProb_ne_top _
  rcases hk : 𝔠.kind v
  · rw [outcomeProb_noReturn_outlet hk] at h
    exact absurd h (lt_irrefl 0)
  · simp only [noReturnKernel, hk, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← outcomeProb_noReturn_ordinary hk, ENNReal.mul_inv_cancel hd0 hdt]
  · simp only [noReturnKernel, hk, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, tsum_ite_eq, ENNReal.tsum_comm]
    simp only [tsum_ite_eq']
    rw [← outcomeProb_noReturn_call hk, ENNReal.mul_inv_cancel hd0 hdt]

/-- The row sums of the kernel of the no-return line are at most one: it is excessive for the
constant one. -/
theorem isExcessive_noReturnKernel_one :
    NonnegKernel.IsExcessive 𝔠.noReturnKernel fun _ => 1 := by
  intro v
  change ∑' w, 𝔠.noReturnKernel v w * 1 ≤ 1
  simp only [mul_one]
  by_cases h : 0 < 𝔠.outcomeProb (𝔠.pair v none)
  · exact (tsum_noReturnKernel h).le
  · rw [not_lt, nonpos_iff_eq_zero] at h
    simp [noReturnKernel_eq_zero_of_left h]

/-- From a pair of the outlet part the outcome law references no no-return pair. -/
theorem meanMatrix_outcomeLaw_eq_zero (T S : {R | 0 < 𝔠.outcomeProb R}) (hT : T.1.1.2 ≠ none)
    (hS : S.1.1.2 = none) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).meanMatrix
      𝔠.outcomeLaw.rows T S = 0 := by
  rw [meanMatrix_apply, ENNReal.tsum_eq_zero]
  intro p
  have h0 : 𝔠.outcomeSkeleton.mult T.1 p S.1 = 0 := by
    by_contra h
    exact snd_ne_none_of_mult_ne_zero hT p h hS
  change _ * ((𝔠.outcomeSkeleton.mult T.1 p S.1 : ℕ) : ℝ≥0∞) = 0
  rw [h0, Nat.cast_zero, mul_zero]

/-- **The paths of the outcome law between no-return pairs are the paths of the kernel of the
no-return line**: `M_{Q^oc}^n((v, nr), (v′, nr)) = nk^n(v, v′)` at pairs with `ot > 0`. -/
theorem meanMatrix_outcomeLaw_pow_noReturn (n : ℕ) (R S : {R | 0 < 𝔠.outcomeProb R})
    (hR : R.1.1.2 = none) (hS : S.1.1.2 = none) :
    ((𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).meanMatrix
      𝔠.outcomeLaw.rows ^ n) R S = (𝔠.noReturnKernel ^ n) R.1.1.1 S.1.1.1 := by
  classical
  induction n generalizing S with
  | zero =>
    simp only [pow_zero]
    rw [NonnegKernel.one_apply, NonnegKernel.one_apply]
    congr 1
    refine propext ⟨fun h => by rw [h], fun h => ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext h (hR.trans hS.symm)))
  | succ n ih =>
    rw [pow_succ, pow_succ, NonnegKernel.mul_apply, NonnegKernel.mul_apply]
    have hpos : ∀ u : V, 𝔠.noReturnKernel u S.1.1.1 ≠ 0 →
        0 < 𝔠.outcomeProb ⟨(u, none), trivial⟩ := fun u hu => by
      rw [← pair_none, pos_iff_ne_zero]
      exact fun h => hu (noReturnKernel_eq_zero_of_left h _)
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun u => ⟨⟨(u.1, none), trivial⟩, hpos u.1 (right_ne_zero_of_mul u.2)⟩) ?_ ?_ ?_
    · intro u u' h
      exact Subtype.ext (congrArg (fun T : {R | 0 < 𝔠.outcomeProb R} => T.1.1.1) h)
    · intro T hT
      have hT2 : T.1.1.2 = none := by
        by_contra h
        have h0 := meanMatrix_outcomeLaw_eq_zero T S h hS
        exact hT (show _ * _ = 0 by rw [h0, mul_zero])
      have hval : ((𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).meanMatrix
          𝔠.outcomeLaw.rows ^ n) R T *
          (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).meanMatrix
            𝔠.outcomeLaw.rows T S =
          (𝔠.noReturnKernel ^ n) R.1.1.1 T.1.1.1 *
            𝔠.noReturnKernel T.1.1.1 S.1.1.1 := by
        rw [ih T hT2, meanMatrix_outcomeLaw_noReturn T S hT2 hS]
      refine ⟨⟨T.1.1.1, ?_⟩, ?_⟩
      · rw [Function.mem_support, ← hval]
        exact hT
      · obtain ⟨⟨⟨u, o⟩, ho⟩, hu⟩ := T
        simp only at hT2
        subst hT2
        rfl
    · intro u
      have h2 : ((⟨⟨(u.1, none), trivial⟩, hpos u.1 (right_ne_zero_of_mul u.2)⟩ :
          {R | 0 < 𝔠.outcomeProb R}).1.1.2) = none := rfl
      rw [ih _ h2, meanMatrix_outcomeLaw_noReturn _ S h2 hS]

/-- **The local rate of the outcome law at a no-return pair is the local rate of the kernel of the
no-return line**: a path of the outcome law back to `(v, nr)` passes only through no-return
pairs. -/
theorem localRate_outcomeLaw_noReturn (R : {R | 0 < 𝔠.outcomeProb R}) (hR : R.1.1.2 = none) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).localRate
      𝔠.outcomeLaw.rows R = 𝔠.noReturnKernel.convergenceNorm R.1.1.1 := by
  rw [localRate]
  unfold NonnegKernel.convergenceNorm
  simp_rw [meanMatrix_outcomeLaw_pow_noReturn _ R R hR hR]

/-- **The local rate of the outcome law at a no-return pair is at most one.** -/
theorem localRate_outcomeLaw_noReturn_le_one (R : {R | 0 < 𝔠.outcomeProb R})
    (hR : R.1.1.2 = none) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).localRate
      𝔠.outcomeLaw.rows R ≤ 1 := by
  rw [localRate_outcomeLaw_noReturn R hR]
  exact NonnegKernel.convergenceNorm_le_one_of_isExcessive isExcessive_noReturnKernel_one
    one_ne_zero ENNReal.one_ne_top

/-- **The kernel of the no-return line has global rate one** at every vertex with
`ot(v, nr) > 0`: from there every power of the kernel keeps total mass one. -/
theorem rowGrowthRate_noReturnLineKernel {v : V} (h : 0 < 𝔠.outcomeProb (𝔠.pair v none)) :
    𝔠.noReturnKernel.rowGrowthRate v = 1 := by
  classical
  set χ : V → ℝ≥0∞ := fun u => if 0 < 𝔠.outcomeProb (𝔠.pair u none) then 1 else 0 with hχ
  have hstep : 𝔠.noReturnKernel • χ = χ := by
    funext u
    rw [NonnegKernel.smul_apply]
    have hrow : ∑' w, 𝔠.noReturnKernel u w * χ w = ∑' w, 𝔠.noReturnKernel u w := by
      refine tsum_congr fun w => ?_
      by_cases hw : 0 < 𝔠.outcomeProb (𝔠.pair w none)
      · simp only [hχ, if_pos hw, mul_one]
      · rw [not_lt, nonpos_iff_eq_zero] at hw
        rw [noReturnKernel_eq_zero_of_right u hw, zero_mul]
    rw [hrow]
    by_cases hu : 0 < 𝔠.outcomeProb (𝔠.pair u none)
    · simp only [tsum_noReturnKernel hu, hχ, if_pos hu]
    · simp only [hχ, if_neg hu]
      rw [not_lt, nonpos_iff_eq_zero] at hu
      simp [noReturnKernel_eq_zero_of_left hu]
  have hpow : ∀ n : ℕ, 𝔠.noReturnKernel ^ n • χ = χ := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul, ih, hstep]
  have hone : ∀ n : ℕ, (𝔠.noReturnKernel ^ n • fun _ => (1 : ℝ≥0∞)) v = 1 := by
    intro n
    refine le_antisymm ?_ ?_
    · have := (isExcessive_noReturnKernel_one (𝔠 := 𝔠)).antitone_pow_smul (Nat.zero_le n) v
      simpa using this
    · calc (1 : ℝ≥0∞) = (𝔠.noReturnKernel ^ n • χ) v := by rw [hpow]; simp only [hχ, if_pos h]
        _ ≤ _ := by
          rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
          refine ENNReal.tsum_le_tsum fun w => ?_
          gcongr
          simp only [hχ]
          split_ifs <;> simp
  rw [NonnegKernel.rowGrowthRate]
  simp [hone]

/-- **The rates of the no-return line.** At a no-return pair `(v, nr)` with `ot(v, nr) > 0` the
local rate of the outcome law is the local rate of the kernel of the no-return line at `v`, at
most one, and that kernel, stochastic there, has global rate one at `v`. -/
theorem noReturnLine_rates (R : {R | 0 < 𝔠.outcomeProb R}) (hR : R.1.1.2 = none) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).localRate
        𝔠.outcomeLaw.rows R = 𝔠.noReturnKernel.convergenceNorm R.1.1.1 ∧
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).localRate
        𝔠.outcomeLaw.rows R ≤ 1 ∧
    ∑' w, 𝔠.noReturnKernel R.1.1.1 w = 1 ∧
    𝔠.noReturnKernel.rowGrowthRate R.1.1.1 = 1 := by
  have hpos : 0 < 𝔠.outcomeProb (𝔠.pair R.1.1.1 none) := by
    have := R.2
    rwa [← hR, pair_val] 
  exact ⟨localRate_outcomeLaw_noReturn R hR, localRate_outcomeLaw_noReturn_le_one R hR,
    tsum_noReturnKernel hpos, rowGrowthRate_noReturnLineKernel hpos⟩

/-! ### The no-return line -/

/-- **One no-return reference at a no-return pair**: a production of positive weight at a pair
`(v, nr)` references exactly one no-return pair, once. -/
theorem existsUnique_noReturn_mult {R : 𝔠.OutcomePair} (hR : R.1.2 = none)
    (p : 𝔠.outcomeSkeleton.Production R) (hp : 𝔠.outcomeTable R p ≠ 0) :
    ∃ S : 𝔠.OutcomePair, S.1.2 = none ∧ 𝔠.outcomeSkeleton.mult R p S = 1 ∧
      ∀ T : 𝔠.OutcomePair, T.1.2 = none → T ≠ S → 𝔠.outcomeSkeleton.mult R p T = 0 := by
  rcases hk : 𝔠.kind R.1.1
  · rw [(outcomeTable_outlet hk p).2.2, hR] at hp
    simp at hp
  · obtain ⟨w, -, -, -, hb⟩ := outcomeTable_ordinary hk p
    rw [hR] at hb
    exact ⟨𝔠.pair w none, by simp, by rw [hb, Finsupp.single_eq_same],
      fun T _ hT => by rw [hb, Finsupp.single_eq_of_ne hT]⟩
  · cases hpc : p.1 with
    | none =>
      rcases outcomeTable_call_none hk p hpc with h | h
      · exact ⟨𝔠.pair (𝔠.inlet R.1.1) none, by simp, by rw [h.2.2, Finsupp.single_eq_same],
          fun T _ hT => by rw [h.2.2, Finsupp.single_eq_of_ne hT]⟩
      · exact absurd h.2.2.1 hp
    | some x =>
      obtain ⟨hx, -, hb⟩ := outcomeTable_call_some hk p hpc
      rw [hR] at hb
      have hne : ∀ T : 𝔠.OutcomePair, T.1.2 = none → T ≠ 𝔠.pair (𝔠.inlet R.1.1) (some x) :=
        fun T hT h => by
          have := congrArg (fun S : 𝔠.OutcomePair => S.1.2) h
          simp only [pair_snd_some hx, hT] at this
          exact absurd this (by simp)
      refine ⟨𝔠.pair (𝔠.returnVertex R.1.1 x) none, by simp, ?_, fun T hT hTS => ?_⟩
      · rw [hb, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (hne _ (by simp)), zero_add]
      · rw [hb, Finsupp.add_apply, Finsupp.single_eq_of_ne hTS,
          Finsupp.single_eq_of_ne (hne T hT), add_zero]

/-- A production of positive probability under the outcome law has positive weight. -/
theorem outcomeTable_ne_zero_of_outcomeLaw_rows_ne_zero {R : {R | 0 < 𝔠.outcomeProb R}}
    {p : 𝔠.outcomeSkeleton.Production R.1} (hp : 𝔠.outcomeLaw.rows R p ≠ 0) :
    𝔠.outcomeTable R.1 p ≠ 0 := by
  intro h
  apply hp
  rw [outcomeLaw_rows, fixedPointDualRows_apply, h, zero_mul, ENNReal.zero_div]

/-- A production of positive probability under the outcome law references only pairs with
`ot > 0`. -/
theorem outcomeProb_pos_of_outcomeLaw_rows_ne_zero {R : {R | 0 < 𝔠.outcomeProb R}}
    {p : 𝔠.outcomeSkeleton.Production R.1} (hp : 𝔠.outcomeLaw.rows R p ≠ 0)
    {S : 𝔠.OutcomePair} (hS : 𝔠.outcomeSkeleton.mult R.1 p S ≠ 0) : 0 < 𝔠.outcomeProb S := by
  rw [pos_iff_ne_zero]
  intro h0
  exact hp (tableConditionedLawOn_rows_eq_zero generatingMap_outcomeProb outcomeProb_ne_top R p hS
    h0)

/-- **The no-return line, one step**: on the pairs `(v, nr)` with `ot(v, nr) > 0`, every production
of positive probability under the outcome law has a nonempty reference multiset that contains
exactly one such pair, once. -/
theorem existsUnique_noReturn_child (R : {R | 0 < 𝔠.outcomeProb R}) (hR : R.1.1.2 = none)
    (p : 𝔠.outcomeSkeleton.Production R.1) (hp : 𝔠.outcomeLaw.rows R p ≠ 0) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p ≠ 0 ∧
    ∃ S : {R | 0 < 𝔠.outcomeProb R}, S.1.1.2 = none ∧
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p S = 1 ∧
      ∀ T : {R | 0 < 𝔠.outcomeProb R}, T.1.1.2 = none → T ≠ S →
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p T = 0 := by
  obtain ⟨S, hS, h1, h0⟩ :=
    existsUnique_noReturn_mult hR p (outcomeTable_ne_zero_of_outcomeLaw_rows_ne_zero hp)
  have hpos : 0 < 𝔠.outcomeProb S :=
    outcomeProb_pos_of_outcomeLaw_rows_ne_zero hp (by rw [h1]; exact one_ne_zero)
  have hb1 : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p
      ⟨S, hpos⟩ = 1 := h1
  refine ⟨fun h => by rw [h] at hb1; exact zero_ne_one hb1, ⟨S, hpos⟩, hS, hb1,
    fun T hT hTS => ?_⟩
  exact h0 T.1 hT fun h => hTS (Subtype.ext h)

/-- Every finished derivation of the outcome law from a no-return pair has mass zero. -/
theorem derivMass_outcomeLaw_noReturn {R : {R | 0 < 𝔠.outcomeProb R}}
    (τ : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Derivation R)
    (hR : R.1.1.2 = none) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).derivMass
      𝔠.outcomeLaw.rows τ = 0 := by
  induction τ with
  | @node R p ch ih =>
    rw [derivMass_node]
    by_cases hp : 𝔠.outcomeLaw.rows R p = 0
    · rw [hp, zero_mul]
    · obtain ⟨-, S, hS, hb, -⟩ := existsUnique_noReturn_child R hR p hp
      have hb' : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p S ≠ 0 :=
        by rw [hb]; exact one_ne_zero
      rw [Finset.prod_eq_zero (i := S) (Finsupp.mem_support_iff.2 hb')
        (Finset.prod_eq_zero (i := ⟨0, Nat.pos_of_ne_zero hb'⟩) (Finset.mem_univ _)
          (ih S _ hS)), mul_zero]

/-- **From a no-return pair the tree of the outcome law is infinite**: its finishing probabilities
are zero there. -/
theorem extinctionVector_outcomeLaw_noReturn (R : {R | 0 < 𝔠.outcomeProb R})
    (hR : R.1.1.2 = none) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).extinctionVector
      𝔠.outcomeLaw.rows R = 0 := by
  rw [← tsum_derivMass]
  simp [derivMass_outcomeLaw_noReturn _ hR]

/-- **From a no-return pair the tree of the outcome law is infinite almost surely.** -/
theorem productionArrayLaw_extinct_noReturn (R : {R | 0 < 𝔠.outcomeProb R})
    (hR : R.1.1.2 = none) :
    𝔠.outcomeLaw.productionArrayLaw
      (Extinct (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R) = 0 := by
  rw [productionArrayLaw_extinct, extinctionVector_outcomeLaw_noReturn R hR]

/-- **On the outlet part the outcome law finishes**: from a pair `(v, x)` with `ot(v, x) > 0`
its tree is finite almost surely. -/
theorem extinctionVector_outcomeLaw_of_ne_none (S : {R | 0 < 𝔠.outcomeProb R})
    (hS : S.1.1.2 ≠ none) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).extinctionVector
      𝔠.outcomeLaw.rows S = 1 := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hS
  rw [← tsum_derivMass]
  have h := tsum_derivMass_tableConditionedLawOn (G := 𝔠.outcomeSkeleton) (ω := 𝔠.outcomeTable)
    generatingMap_outcomeProb outcomeProb_ne_top S
  have h1 := extinctionVector_cutTable_le (G := 𝔠.outcomeSkeleton) (ω := 𝔠.outcomeTable)
    generatingMap_outcomeProb S
  have h2 := extinctionVector_le_extinctionVector_cutTable (G := 𝔠.outcomeSkeleton)
    (ω := 𝔠.outcomeTable) generatingMap_outcomeProb S
  change 𝔠.outcomeTotal S.1 ≤ _ at h2
  rw [← outcomeProb_some hx] at h2
  change ∑' τ, _ = _ at h
  rw [outcomeLaw, h, le_antisymm h1 h2, ENNReal.div_self (ne_of_gt S.2) (outcomeProb_ne_top _)]

/-- **At every node of outcome no return there is exactly one child of outcome no return**: almost
surely, every node of the tree of the outcome law whose pair is `(v, nr)` carries a production with
a nonempty reference multiset that contains exactly one no-return pair, once. -/
theorem ae_forall_isNode_noReturn (R : {R | 0 < 𝔠.outcomeProb R}) :
    ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, ∀ u,
      IsNode (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R ω u →
      (typeAt R u).1.1.2 = none →
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult (typeAt R u)
          (markAt R ω u) ≠ 0 ∧
      ∃ S : {R | 0 < 𝔠.outcomeProb R}, S.1.1.2 = none ∧
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult (typeAt R u)
          (markAt R ω u) S = 1 ∧
        ∀ T : {R | 0 < 𝔠.outcomeProb R}, T.1.1.2 = none → T ≠ S →
          (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult (typeAt R u)
            (markAt R ω u) T = 0 := by
  filter_upwards [𝔠.outcomeLaw.ae_rows_ne_zero] with ω h u _ hu
  exact existsUnique_noReturn_child _ hu _ (h u _)

/-- **Every other node heads a finite tree**: almost surely, every node of the tree of the
outcome law whose pair is of the outlet part heads a finite subtree. -/
theorem ae_forall_isNode_extinct_of_ne_none (R : {R | 0 < 𝔠.outcomeProb R}) :
    ∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, ∀ u,
      IsNode (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R ω u →
      (typeAt R u).1.1.2 ≠ none →
      shift u ω ∈
        Extinct (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult
          (typeAt R u) := by
  rw [ae_all_iff]
  intro u
  by_cases hu : (typeAt R u).1.1.2 = none
  · exact Filter.Eventually.of_forall fun ω _ h => absurd hu h
  · have hE := measurableSet_extinct (P := (𝔠.outcomeSkeleton.componentSkeleton
      {R | 0 < 𝔠.outcomeProb R}).Production) measurableChildren_mult (typeAt R u)
    have h := markArrayLaw_isNode_shift_mem _ 𝔠.outcomeLaw.productionMeasure
      measurableChildren_mult R u hE.compl
    have h1 : 𝔠.outcomeLaw.productionArrayLaw (Extinct
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult (typeAt R u))ᶜ =
        0 := by
      rw [prob_compl_eq_zero_iff hE, productionArrayLaw_extinct,
        extinctionVector_outcomeLaw_of_ne_none _ hu]
    rw [ae_iff]
    refine measure_mono_null ?_ (h.trans (by rw [h1, mul_zero]))
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨hn, -, hx⟩ := hω
    exact ⟨hn, hx⟩

/-! ### The vertices of the no-return line -/

variable (𝔠) in
open scoped Classical in
/-- The **no-return reference** of a production `p` at a pair `R` with `ot > 0`: `(S, 0)`, where
`S` is the no-return pair that `p` references in the sub-skeleton where `ot > 0`, when there is one.
JUNK VALUE `(R, 0)` otherwise (met only at productions of probability zero and on the outlet
part). -/
def noReturnRef (R : {R | 0 < 𝔠.outcomeProb R}) (p : 𝔠.outcomeSkeleton.Production R.1) :
    {R | 0 < 𝔠.outcomeProb R} × ℕ :=
  if h : ∃ S : {R | 0 < 𝔠.outcomeProb R}, S.1.1.2 = none ∧
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p S ≠ 0 then
    (h.choose, 0)
  else (R, 0)

variable (𝔠) in
/-- **The vertices of the no-return line** read from a sample of the production array of the outcome
law, from the pair `R`: the vertex of `R`, then the vertices of the line from the no-return child of
the production at the root. Where that production has no no-return child, the line goes on from `R`
itself, the junk value of `RecursiveMarkovChain.noReturnRef`. -/
def noReturnLineVertex :
    {R | 0 < 𝔠.outcomeProb R} →
      Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production → ℕ → V
  | R, _, 0 => R.1.1.1
  | R, ω, n + 1 => noReturnLineVertex (𝔠.noReturnRef R (ω [] R)).1
      (shift [𝔠.noReturnRef R (ω [] R)] ω) n

/-- At a production of positive probability at a no-return pair, the no-return reference is the one
to its no-return child. -/
theorem noReturnRef_fst_eq {R : {R | 0 < 𝔠.outcomeProb R}} (hR : R.1.1.2 = none)
    {p : 𝔠.outcomeSkeleton.Production R.1} (hp : 𝔠.outcomeLaw.rows R p ≠ 0) :
    (𝔠.noReturnRef R p).1.1.1.2 = none ∧
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p
        (𝔠.noReturnRef R p).1 = 1 ∧
      ∀ T : {R | 0 < 𝔠.outcomeProb R}, T.1.1.2 = none → T ≠ (𝔠.noReturnRef R p).1 →
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p T = 0 := by
  classical
  obtain ⟨-, S, hS, h1, h0⟩ := existsUnique_noReturn_child R hR p hp
  have hex : ∃ S : {R | 0 < 𝔠.outcomeProb R}, S.1.1.2 = none ∧
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p S ≠ 0 :=
    ⟨S, hS, by rw [h1]; exact one_ne_zero⟩
  have heq : (𝔠.noReturnRef R p).1 = S := by
    rw [noReturnRef, dif_pos hex]
    by_contra hne
    exact hex.choose_spec.2 (h0 _ hex.choose_spec.1 hne)
  rw [heq]
  exact ⟨hS, h1, h0⟩

open scoped Classical in
/-- **The kernel of the no-return line is the probability of the next vertex of the line**:
`Σ_p Q^oc(p | (v, nr))·[the no-return child of p is at v′] = nk(v, v′)`. -/
theorem tsum_outcomeLaw_rows_noReturnRef (R : {R | 0 < 𝔠.outcomeProb R}) (hR : R.1.1.2 = none)
    (w : V) :
    ∑' p, (if (𝔠.noReturnRef R p).1.1.1.1 = w then 𝔠.outcomeLaw.rows R p else 0) =
      𝔠.noReturnKernel R.1.1.1 w := by
  classical
  by_cases hw : 0 < 𝔠.outcomeProb ⟨(w, none), trivial⟩
  · rw [← meanMatrix_outcomeLaw_noReturn R ⟨⟨(w, none), trivial⟩, hw⟩ hR rfl, meanMatrix_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : 𝔠.outcomeLaw.rows R p = 0
    · rw [hp, zero_mul, ite_self]
    · obtain ⟨hS, h1, h0⟩ := noReturnRef_fst_eq hR hp
      by_cases hv : (𝔠.noReturnRef R p).1.1.1.1 = w
      · have hT : (⟨⟨(w, none), trivial⟩, hw⟩ : {R | 0 < 𝔠.outcomeProb R}) =
            (𝔠.noReturnRef R p).1 := by
          refine Subtype.ext (Subtype.ext (Prod.ext hv.symm hS.symm))
        rw [if_pos hv, hT, h1, Nat.cast_one, mul_one]
      · have hT : (⟨⟨(w, none), trivial⟩, hw⟩ : {R | 0 < 𝔠.outcomeProb R}) ≠
            (𝔠.noReturnRef R p).1 := fun h => hv (by rw [← h])
        rw [if_neg hv, h0 _ rfl hT, Nat.cast_zero, mul_zero]
  · rw [not_lt, nonpos_iff_eq_zero, ← pair_none] at hw
    rw [noReturnKernel_eq_zero_of_right _ hw, ENNReal.tsum_eq_zero]
    intro p
    split_ifs with hv
    · by_contra hp
      obtain ⟨hS, -⟩ := noReturnRef_fst_eq hR hp
      have h2 : 0 < 𝔠.outcomeProb (𝔠.noReturnRef R p).1.1 := (𝔠.noReturnRef R p).1.2
      have heq : (𝔠.noReturnRef R p).1.1 = 𝔠.pair w none := by
        rw [pair_none]
        exact Subtype.ext (Prod.ext hv hS)
      rw [heq, hw] at h2
      exact lt_irrefl 0 h2
    · rfl

/-- **The first step of the line**: the event that the no-return line from `R` continues through `w`
and then the vertices of `l` is the union, over the productions `p` at `R`, of the events that the
production at the root is `p`, that the no-return reference of `p` is at the vertex `w`, and that
the line from that pair, read in the subtree there, continues through `l`. -/
theorem setOf_noReturnLineVertex_cons (R : {R | 0 < 𝔠.outcomeProb R}) (w : V) (l : List V) :
    {ω | ∀ k (hk : k < (w :: l).length), 𝔠.noReturnLineVertex R ω (k + 1) = (w :: l)[k]} =
      ⋃ p, {ω | ω [] R = p ∧ (𝔠.noReturnRef R p).1.1.1.1 = w ∧
        shift [𝔠.noReturnRef R p] ω ∈ {η | ∀ k (hk : k < l.length),
          𝔠.noReturnLineVertex (𝔠.noReturnRef R p).1 η (k + 1) = l[k]}} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨ω [] R, rfl, h 0 (by simp), fun k hk => h (k + 1) (by simp; omega)⟩
  · rintro ⟨p, rfl, hw, hE⟩ k hk
    cases k with
    | zero => exact hw
    | succ k => exact hE k (by simpa using hk)

theorem measurableSet_noReturnLineVertex (l : List V) (R : {R | 0 < 𝔠.outcomeProb R}) :
    MeasurableSet {ω : Sample (𝔠.outcomeSkeleton.componentSkeleton
      {R | 0 < 𝔠.outcomeProb R}).Production |
        ∀ k (hk : k < l.length), 𝔠.noReturnLineVertex R ω (k + 1) = l[k]} := by
  induction l generalizing R with
  | nil => simp
  | cons w l ih =>
    rw [setOf_noReturnLineVertex_cons]
    refine MeasurableSet.iUnion fun p => ?_
    have h1 : MeasurableSet {ω : Sample (𝔠.outcomeSkeleton.componentSkeleton
        {R | 0 < 𝔠.outcomeProb R}).Production | ω [] R = p} :=
      (show Measurable fun ω : Sample (𝔠.outcomeSkeleton.componentSkeleton
          {R | 0 < 𝔠.outcomeProb R}).Production => ω [] R from
          (measurable_pi_apply R).comp (measurable_pi_apply [])) (MeasurableSet.singleton p)
    by_cases hw : (𝔠.noReturnRef R p).1.1.1.1 = w
    · simp only [hw, true_and]
      exact MeasurableSet.inter h1
        (measurable_shift [𝔠.noReturnRef R p] (ih (𝔠.noReturnRef R p).1))
    · simp [hw]

/-- **The vertices of the no-return line are a Markov chain with kernel `nk`**: from a pair
`(v, nr)` with `ot(v, nr) > 0`, the probability under the outcome law that the line's next
vertices are `v₁, …, vₙ` is `nk(v, v₁)·nk(v₁, v₂)⋯nk(vₙ₋₁, vₙ)`. -/
theorem productionArrayLaw_noReturnLineVertex (l : List V) (R : {R | 0 < 𝔠.outcomeProb R})
    (hR : R.1.1.2 = none) :
    𝔠.outcomeLaw.productionArrayLaw
        {ω | ∀ k (hk : k < l.length), 𝔠.noReturnLineVertex R ω (k + 1) = l[k]} =
      (List.zipWith 𝔠.noReturnKernel (R.1.1.1 :: l) l).prod := by
  classical
  change _ = (List.zipWith (fun v w => 𝔠.noReturnKernel v w) (R.1.1.1 :: l) l).prod
  induction l generalizing R with
  | nil => simp
  | cons w l ih =>
    rw [setOf_noReturnLineVertex_cons, measure_iUnion]
    · rw [List.zipWith_cons_cons, List.prod_cons]
      rw [← tsum_outcomeLaw_rows_noReturnRef R hR w, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun p => ?_
      by_cases hw : (𝔠.noReturnRef R p).1.1.1.1 = w
      · simp only [hw, true_and, if_true]
        refine (markArrayLaw_root_mem_shift_mem 𝔠.outcomeLaw.productionMeasure R
          (MeasurableSet.singleton p)
          (𝔠.noReturnRef R p) (measurableSet_noReturnLineVertex l (𝔠.noReturnRef R p).1)).trans ?_
        by_cases hp : 𝔠.outcomeLaw.rows R p = 0
        · rw [ProperLaw.productionMeasure_singleton, hp, zero_mul, zero_mul]
        · rw [ProperLaw.productionMeasure_singleton, ih _ (noReturnRef_fst_eq hR hp).1, ← hw]
      · simp [hw]
    · intro p p' hpp'
      refine Set.disjoint_left.2 fun ω h h' => hpp' ?_
      exact h.1.symm.trans h'.1
    · intro p
      have h1 : MeasurableSet {ω : Sample (𝔠.outcomeSkeleton.componentSkeleton
          {R | 0 < 𝔠.outcomeProb R}).Production | ω [] R = p} :=
        (show Measurable fun ω : Sample (𝔠.outcomeSkeleton.componentSkeleton
          {R | 0 < 𝔠.outcomeProb R}).Production => ω [] R from
          (measurable_pi_apply R).comp (measurable_pi_apply [])) (MeasurableSet.singleton p)
      by_cases hw : (𝔠.noReturnRef R p).1.1.1.1 = w
      · simp only [hw, true_and]
        exact MeasurableSet.inter h1 (measurable_shift [𝔠.noReturnRef R p]
          (measurableSet_noReturnLineVertex l (𝔠.noReturnRef R p).1))
      · simp [hw]

/-! ### The returned calls between two vertices of the line -/

section ReturnedCalls

open Classical in
variable (𝔠) in
/-- The **off-line references** of a production at a pair with `ot > 0`: its references other than
the no-return reference. At a no-return pair they hold the returned calls. -/
def offLineRefs (R : {R | 0 < 𝔠.outcomeProb R}) (p : 𝔠.outcomeSkeleton.Production R.1) :
    Finset ({R | 0 < 𝔠.outcomeProb R} × ℕ) :=
  (slots ((𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R p)).erase
    (𝔠.noReturnRef R p)

open Classical in
/-- **The returned calls are of the outlet part**: at a production of positive probability at a
no-return pair, every off-line reference is to a pair of the outlet part. -/
theorem offLineRefs_snd_ne_none {R : {R | 0 < 𝔠.outcomeProb R}} (hR : R.1.1.2 = none)
    {p : 𝔠.outcomeSkeleton.Production R.1} (hp : 𝔠.outcomeLaw.rows R p ≠ 0)
    {s : {R | 0 < 𝔠.outcomeProb R} × ℕ} (hs : s ∈ 𝔠.offLineRefs R p) : s.1.1.1.2 ≠ none := by
  intro hs2
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hs
  obtain ⟨-, h1, h0⟩ := noReturnRef_fst_eq hR hp
  have hlt := mem_slots.1 hmem
  by_cases hS : s.1 = (𝔠.noReturnRef R p).1
  · rw [hS, h1] at hlt
    have h2 : (𝔠.noReturnRef R p).2 = 0 := by
      unfold noReturnRef; split_ifs <;> rfl
    exact hne (Prod.ext hS (by omega))
  · rw [h0 _ hs2 hS] at hlt
    exact Nat.not_lt_zero _ hlt

open Classical in
variable (𝔠) in
/-- **The cylinder of the no-return line** from the pair `R`: the productions applied at the first
nodes of the line are those of the list `ps` (each with the pair it is applied at), and the
subtree sample at the `k`-th node's off-line reference `s` lies in `B k s`. -/
def noReturnLineCylinder :
    {R | 0 < 𝔠.outcomeProb R} → List (Σ T : {R | 0 < 𝔠.outcomeProb R},
      𝔠.outcomeSkeleton.Production T.1) →
    (ℕ → {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (Sample
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)) →
    Set (Sample (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)
  | _, [], _ => Set.univ
  | R, ⟨T, p⟩ :: ps, B => {ω | ∃ h : T = R, ω [] R = h ▸ p ∧
      (∀ s ∈ 𝔠.offLineRefs T p, shift [s] ω ∈ B 0 s) ∧
      shift [𝔠.noReturnRef T p] ω ∈
        noReturnLineCylinder (𝔠.noReturnRef T p).1 ps fun k => B (k + 1)}

open Classical in
variable (𝔠) in
/-- The product, over the steps of the line given by `ps` and the off-line references `s` of each
step `k`, of the probabilities of the events `B k s` under the outcome law. -/
def offLineProd :
    (ℕ → {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (Sample
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)) →
    List (Σ T : {R | 0 < 𝔠.outcomeProb R}, 𝔠.outcomeSkeleton.Production T.1) → ℝ≥0∞
  | _, [] => 1
  | B, ⟨T, p⟩ :: ps => (∏ s ∈ 𝔠.offLineRefs T p, 𝔠.outcomeLaw.productionArrayLaw (B 0 s)) *
      offLineProd (fun k => B (k + 1)) ps

open Classical in
/-- The cylinder of the line at a first step applied at the root, as a root event and finitely
many subtree events. -/
theorem noReturnLineCylinder_cons_self (T : {R | 0 < 𝔠.outcomeProb R})
    (p : 𝔠.outcomeSkeleton.Production T.1) (ps : List (Σ T : {R | 0 < 𝔠.outcomeProb R},
      𝔠.outcomeSkeleton.Production T.1))
    (B : ℕ → {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (Sample
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)) :
    𝔠.noReturnLineCylinder T (⟨T, p⟩ :: ps) B =
      {ω | ω [] ∈ {x | x T = p} ∧ ∀ s ∈ insert (𝔠.noReturnRef T p) (𝔠.offLineRefs T p),
        shift [s] ω ∈ (fun s => if s = 𝔠.noReturnRef T p then
          𝔠.noReturnLineCylinder (𝔠.noReturnRef T p).1 ps (fun k => B (k + 1)) else B 0 s) s} := by
  classical
  ext ω
  simp only [noReturnLineCylinder, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
    ↓reduceIte, exists_const]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h3, fun s hs => ?_⟩
    rw [if_neg (Finset.ne_of_mem_erase hs)]
    exact h2 s hs
  · rintro ⟨h1, h3, h2⟩
    refine ⟨h1, fun s hs => ?_, h3⟩
    have := h2 s hs
    rwa [if_neg (Finset.ne_of_mem_erase hs)] at this

open Classical in
theorem measurableSet_noReturnLineCylinder (ps : List (Σ T : {R | 0 < 𝔠.outcomeProb R},
      𝔠.outcomeSkeleton.Production T.1)) :
    ∀ (R : {R | 0 < 𝔠.outcomeProb R}) (B : ℕ → {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (Sample
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)),
      (∀ k s, MeasurableSet (B k s)) → MeasurableSet (𝔠.noReturnLineCylinder R ps B) := by
  classical
  induction ps with
  | nil => intro R B _; exact MeasurableSet.univ
  | cons a ps ih =>
    obtain ⟨T, p⟩ := a
    intro R B hB
    by_cases h : T = R
    · subst h
      rw [noReturnLineCylinder_cons_self]
      have hT : MeasurableSet {x : ∀ R, (𝔠.outcomeSkeleton.componentSkeleton
          {R | 0 < 𝔠.outcomeProb R}).Production R | x T = p} :=
        (show Measurable fun x : ∀ R, (𝔠.outcomeSkeleton.componentSkeleton
          {R | 0 < 𝔠.outcomeProb R}).Production R => x T from measurable_pi_apply T)
          (MeasurableSet.singleton p)
      refine measurableSet_root_mem_forall_shift_mem hT _ fun s => ?_
      split_ifs
      · exact ih _ _ fun k => hB (k + 1)
      · exact hB 0 s
    · convert MeasurableSet.empty
      ext ω
      simp only [noReturnLineCylinder, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h', -⟩
      exact h h'

open Classical in
/-- **The returned calls are independent given the productions along the line**: under the outcome
law from any pair `R`, the probability that the productions applied at the first nodes of the
no-return line are those of `ps` and that the subtree at the `k`-th node's off-line reference `s`
lies in `B k s`, for every `k` and `s`, is the probability of the productions times the product of
the probabilities of the events `B k s` (each under the law of the tree from the pair that `s`
references).
-/
theorem productionArrayLaw_noReturnLineCylinder (ps : List (Σ T : {R | 0 < 𝔠.outcomeProb R},
      𝔠.outcomeSkeleton.Production T.1)) :
    ∀ (R : {R | 0 < 𝔠.outcomeProb R}) (B : ℕ → {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (Sample
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production)),
      (∀ k s, MeasurableSet (B k s)) →
      𝔠.outcomeLaw.productionArrayLaw (𝔠.noReturnLineCylinder R ps B) =
        𝔠.outcomeLaw.productionArrayLaw (𝔠.noReturnLineCylinder R ps fun _ _ => Set.univ) *
          𝔠.offLineProd B ps := by
  classical
  induction ps with
  | nil => intro R B _; simp [noReturnLineCylinder, offLineProd]
  | cons a ps ih =>
    obtain ⟨T, p⟩ := a
    intro R B hB
    by_cases h : T = R
    · subst h
      have hT : MeasurableSet {x : ∀ R, (𝔠.outcomeSkeleton.componentSkeleton
          {R | 0 < 𝔠.outcomeProb R}).Production R | x T = p} :=
        (show Measurable fun x : ∀ R, (𝔠.outcomeSkeleton.componentSkeleton
          {R | 0 < 𝔠.outcomeProb R}).Production R => x T from measurable_pi_apply T)
          (MeasurableSet.singleton p)
      have hns : 𝔠.noReturnRef T p ∉ 𝔠.offLineRefs T p := Finset.notMem_erase _ _
      have key : ∀ B' : ℕ → {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (Sample
          (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production),
          (∀ k s, MeasurableSet (B' k s)) →
          𝔠.outcomeLaw.productionArrayLaw (𝔠.noReturnLineCylinder T (⟨T, p⟩ :: ps) B') =
            Measure.infinitePi 𝔠.outcomeLaw.productionMeasure {x | x T = p} *
              (𝔠.outcomeLaw.productionArrayLaw
                (𝔠.noReturnLineCylinder (𝔠.noReturnRef T p).1 ps fun k => B' (k + 1)) *
              ∏ s ∈ 𝔠.offLineRefs T p, 𝔠.outcomeLaw.productionArrayLaw (B' 0 s)) := by
        intro B' hB'
        rw [noReturnLineCylinder_cons_self, markArrayLaw_root_mem_forall_shift_mem _ hT]
        · rw [Finset.prod_insert hns, if_pos rfl]
          congr 2
          refine Finset.prod_congr rfl fun s hs => ?_
          rw [if_neg (Finset.ne_of_mem_erase hs)]
        · intro s
          split_ifs
          · exact measurableSet_noReturnLineCylinder ps _ _ fun k => hB' (k + 1)
          · exact hB' 0 s
      rw [key B hB, key _ fun _ _ => MeasurableSet.univ, ih _ _ fun k => hB (k + 1), offLineProd]
      simp only [measure_univ, Finset.prod_const_one, mul_one]
      ring
    · have hempty : ∀ B' : ℕ → {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (Sample
          (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production),
          𝔠.noReturnLineCylinder R (⟨T, p⟩ :: ps) B' = ∅ := by
        intro B'
        ext ω
        simp only [noReturnLineCylinder, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h', -⟩
        exact h h'
      rw [hempty, hempty, measure_empty, zero_mul]

end ReturnedCalls

/-- **The no-return line.** From a pair `(v, nr)` with `ot(v, nr) > 0` the tree of the outcome law
is infinite almost surely; every production of positive probability at such a pair has a nonempty
reference multiset containing exactly one such pair, once, so almost surely every node of outcome
`nr` has exactly one child of outcome `nr`, and almost surely every node of the outlet part heads a
finite tree; the vertices of the line are a Markov chain with kernel `nk`; and given the productions
along the line, the subtrees at the off-line references (the returned calls, pairs of the outlet
part, where the outcome law's rows are those conditioned by the tree total,
`RecursiveMarkovChain.outcomeLaw_rows_of_ne_none`) are independent, each with the law of the tree
from its pair. -/
theorem noReturnLine (R : {R | 0 < 𝔠.outcomeProb R}) (hR : R.1.1.2 = none) :
    𝔠.outcomeLaw.productionArrayLaw
      (Extinct (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R) = 0 ∧
    (∀ (T : {R | 0 < 𝔠.outcomeProb R}), T.1.1.2 = none → ∀ p, 𝔠.outcomeLaw.rows T p ≠ 0 →
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult T p ≠ 0 ∧
      ∃ S : {R | 0 < 𝔠.outcomeProb R}, S.1.1.2 = none ∧
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult T p S = 1 ∧
        ∀ U : {R | 0 < 𝔠.outcomeProb R}, U.1.1.2 = none → U ≠ S →
          (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult T p U = 0) ∧
    (∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, ∀ u,
      IsNode (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R ω u →
      (typeAt R u).1.1.2 = none →
      ∃ S : {R | 0 < 𝔠.outcomeProb R}, S.1.1.2 = none ∧
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult (typeAt R u)
          (markAt R ω u) S = 1 ∧
        ∀ T : {R | 0 < 𝔠.outcomeProb R}, T.1.1.2 = none → T ≠ S →
          (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult (typeAt R u)
            (markAt R ω u) T = 0) ∧
    (∀ᵐ ω ∂𝔠.outcomeLaw.productionArrayLaw, ∀ u,
      IsNode (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult R ω u →
      (typeAt R u).1.1.2 ≠ none →
      shift u ω ∈
        Extinct (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).mult
          (typeAt R u)) ∧
    (∀ l : List V, 𝔠.outcomeLaw.productionArrayLaw
        {ω | ∀ k (hk : k < l.length), 𝔠.noReturnLineVertex R ω (k + 1) = l[k]} =
      (List.zipWith 𝔠.noReturnKernel (R.1.1.1 :: l) l).prod) ∧
    (∀ (T : {R | 0 < 𝔠.outcomeProb R}) p, T.1.1.2 = none → 𝔠.outcomeLaw.rows T p ≠ 0 →
      ∀ s ∈ 𝔠.offLineRefs T p, s.1.1.1.2 ≠ none) ∧
    (∀ ps B, (∀ k s, MeasurableSet (B k s)) →
      𝔠.outcomeLaw.productionArrayLaw (𝔠.noReturnLineCylinder R ps B) =
        𝔠.outcomeLaw.productionArrayLaw (𝔠.noReturnLineCylinder R ps fun _ _ => Set.univ) *
          𝔠.offLineProd B ps) :=
  ⟨productionArrayLaw_extinct_noReturn R hR, existsUnique_noReturn_child,
    (ae_forall_isNode_noReturn R).mono fun _ h u hu hn => (h u hu hn).2,
    ae_forall_isNode_extinct_of_ne_none R, fun l => productionArrayLaw_noReturnLineVertex l R hR,
    fun _ _ hT hp _ hs => offLineRefs_snd_ne_none hT hp hs,
    fun ps B hB => productionArrayLaw_noReturnLineCylinder ps R B hB⟩

end RecursiveMarkovChain

end PricedGrammars

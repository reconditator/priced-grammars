/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.StructureChange.SpanFormConditional
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.Classical.MeasureTheory.CountMeanMass
import PricedGrammars.Classical.Probability.ImportanceIdentity
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.UniqueRunConditional

/-!
# Where a constituent sits

In a span grammar, a node of the synchronised derivation at the copy `(R, (i, j))` is a node of
rule `R` of the parse whose span, its yield read as the words of the sentence, is `(i, j)`. So the
expected number of constituents of `R` at the words `i + 1, …, j` under the posterior over the
parses respecting the marks is the expected visits of the copy `(R, (i, j))` under the named law
of the carried pricing, and the expected visits are a pricing output of the span grammar.

The bridge is a charge of runs: a function of the copy, the production and the label summed over
the nodes of a derivation with a run (`Synchronizer.runCharge`), which a derivation of the
synchronised grammar accumulates as its ordinary accumulated charge.

## Main definitions

* `Skeleton.Synchronizer.runCharge` — the accumulated charge of a run.
* `TokenChecker.FollowsSpanRecursion` — a count obeying the node recursion of the span count.
* `TokenChecker.nodeSpanCountFrom` — the span count: nodes of a rule at a span, read from a
  position.

## Main results

* `Skeleton.visitCount_eq_derivCharge` — on a grammar, visits of a rule are the
  accumulated charge of its indicator.
* `Skeleton.Synchronizer.derivCharge_eq_runCharge` — on `G` at an unrefused
  start, a derivation of the synchronised grammar accumulates the charge of the run it corresponds
  to.
* `Skeleton.Synchronizer.mem_reachSet_of_runCharge_pos` — a copy a run from the start copy
  passes through is a rule of the synchronised grammar (unrefused start).
* `TokenChecker.runCharge_markedSpanForm` — on `G`, the nodes of a run of the marked
  span form at the copy `(R₀, (i, j))` are counted by any count following the span recursion.
* `TokenChecker.markedSpanForm_isMaskProductive`
  — on `G`, a parse of `w` respecting the marks makes the start copy `(s, (0, |w|))` of
  the marked span form derive, so the marked span grammar is formed there.
* `TokenChecker.markedSpanForm_position_theory` — `G` admissible at `γ`, `m` a share vector, some
  parse of `w` respecting the marks, `N` following the span recursion: every subtree at a copy
  `(R, i, j)` spells the words `i + 1, …, j`; the posterior mass
  `P(τ)/P(parses respecting the marks)`; the expected count `N R i j τ 0` under the posterior is
  the expected visits of the copy `(R, i, j)` (and `0` without such a copy); the expected visits
  are, at every positive charge, the drawn tree-law visitation at the chart's read-off of the named
  law.
* `TokenChecker.lintegral_nodeSpanCountFrom_eq_iff` — in the same setting, the expected number of
  constituents of a rule at a span is the probability that one sits there if and only if no parse
  respecting the marks has two.
* `TokenChecker.respectsFrom_empty`, `TokenChecker.exists_child_span_of_run` — every derivation
  respects the empty set of marks; a run of the marked span form places every child at the
  position after the word read before it.

## Modeling decisions

* The count is any function `N R₀ i j τ k` obeying the node recursion of the span count
  (`FollowsSpanRecursion`); `nodeSpanCountFrom` is one. Positions are natural numbers read as
  `prefixFill` reads them.
* The expected number of constituents is an expected count, not in general the probability that some
  constituent sits at the span (a parse may have two nodes of one rule on one span).
* The expected visits are `∫⁻ visitCount` under the derivation measure of the named law, and
  `drawnTreeLawVisitation false` at the chart's read-off of it at every positive charge of the span
  grammar.

## Scope

* The constituent statements need an admissible `G`, a share vector and some parse respecting the
  marks; the copies are read at positions `(some i, some j)` of the sentence `w`.
* A count is related to visits only through the node recursion; no closed form of the expected
  visits is given.

## Tags

span form, constituent, marked constituents, expected visits, synchroniser, run charge
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

/-- **Visits are the accumulated charge of the rule's indicator**: on a grammar, the
number of nodes of a derivation at the rule `R₀` is the accumulated charge of the production
function that is `1` at every production of `R₀` and `0` elsewhere. -/
theorem visitCount_eq_derivCharge {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (R₀ : V) :
    ∀ {R : V} (τ : G.Derivation R),
      (τ.visitCount R₀ : ℝ) =
        BlockLift.derivCharge (fun R (_ : G.Production R) => if R = R₀ then (1 : ℝ) else 0) τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    rw [VisitationNeumann.visitCount_node G R₀ p ch, BlockLift.derivCharge]
    push_cast
    rw [Fintype.sum_sigma]
    congr 1
    · simp only [eq_comm]
    · exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i

namespace Synchronizer

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))

/-- **The accumulated charge of a run**: a function `g` of the copy, the production and the label,
summed over the nodes of a derivation with a run, each node read at its copy and its label. -/
noncomputable def runCharge (g : ∀ x : (Σ _ : V, Q), ∀ p : G.Production x.1, 𝒮.Label x p → ℝ) :
    ∀ {R : V} (τ : G.Derivation R) (q : Q), 𝒮.Run κ R τ q → ℝ
  | R, .node p ch, q, r =>
      g ⟨R, q⟩ p r.1 + ∑ o : (Σ S : V, Fin (G.mult R p S)),
        runCharge g (ch o.1 o.2) (𝒮.next ⟨R, q⟩ p r.1 o) (r.2.2 o.1 o.2)

omit [DecidableEq V] in
/-- The charge of a run does not change when the run is read through an equality of states. -/
theorem runCharge_congr (g : ∀ x : (Σ _ : V, Q), ∀ p : G.Production x.1, 𝒮.Label x p → ℝ)
    {R : V} (τ : G.Derivation R) {q q' : Q} (h : q = q') (r : 𝒮.Run κ R τ q) :
    𝒮.runCharge κ g τ q r = 𝒮.runCharge κ g τ q' (h ▸ r) := by
  subst h
  rfl

/-- **A derivation of the synchronised grammar accumulates its run's charge**: at an unrefused
start, its accumulated charge under a function of the copy, the production and the label is the
charge of its run. -/
theorem derivCharge_toRun_eq_runCharge {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀)
    (g : ∀ x : (Σ _ : V, Q), ∀ p : G.Production x.1, 𝒮.Label x p → ℝ) :
    ∀ {y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}}
      (t : (𝒮.atStart κ x₀ hs).Derivation y),
      BlockLift.derivCharge (fun y (e : (𝒮.atStart κ x₀ hs).Production y) => g y.1 e.1.1 e.1.2)
          t =
        𝒮.runCharge κ g (𝒮.toRun κ hs t).1 y.1.2 (𝒮.toRun κ hs t).2 := by
  intro y t
  induction t with
  | @node y e ch ih =>
    change _ + _ = g y.1 e.1.1 e.1.2 + _
    congr 1
    have e' := Fintype.sum_equiv (𝒮.keptRef κ hs y e)
      (fun j => 𝒮.runCharge κ g
        (𝒮.toRun κ hs (ch (𝒮.keptRef κ hs y e j).1 (𝒮.keptRef κ hs y e j).2)).1 _
        (𝒮.toRun κ hs (ch (𝒮.keptRef κ hs y e j).1 (𝒮.keptRef κ hs y e j).2)).2)
      (fun z => BlockLift.derivCharge
        (fun y (e : (𝒮.atStart κ x₀ hs).Production y) => g y.1 e.1.1 e.1.2) (ch z.1 z.2))
      fun j => (ih _ _).symm
    exact (Fintype.sum_sigma (fun z : (Σ S : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
        hs},
        Fin ((𝒮.atStart κ x₀ hs).mult y e S)) => BlockLift.derivCharge
      (fun y (e : (𝒮.atStart κ x₀ hs).Production y) => g y.1 e.1.1 e.1.2)
        (ch z.1 z.2))).symm.trans e'.symm

/-- **The correspondence keeps the charge of a run**: at an unrefused start, a derivation of the
synchronised grammar accumulates, under a function of the copy, the production and the label, the
charge of the run it corresponds to. -/
theorem derivCharge_eq_runCharge {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) {x : Σ _ : V, Q}
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀ hs)
    (t : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩)
    (g : ∀ x : (Σ _ : V, Q), ∀ p : G.Production x.1, 𝒮.Label x p → ℝ) :
    BlockLift.derivCharge
        (fun y (e : (𝒮.atStart κ x₀ hs).Production y) => g y.1 e.1.1 e.1.2) t =
      𝒮.runCharge κ g (𝒮.runEquiv κ hs h t).1 x.2 (𝒮.runEquiv κ hs h t).2 :=
  𝒮.derivCharge_toRun_eq_runCharge κ hs g t

/-- **A copy a run visits is a copy of the synchronised grammar**: on `G`, at an
unrefused start `x₀`, if a run from the state of `x₀` on a derivation of `G` from its rule passes
through the copy `x` (its count of nodes at `x` is positive), then `x` is a rule of the synchronised
grammar. -/
theorem mem_reachSet_of_runCharge_pos {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) (τ : G.Derivation x₀.1)
    (r : 𝒮.Run κ x₀.1 τ x₀.2) (x : Σ _ : V, Q)
    (hpos : 0 < 𝒮.runCharge κ (fun x' _ _ => if x' = x then (1 : ℝ) else 0) τ x₀.2 r) :
    x ∈ 𝒮.graph.keptReachSet κ x₀ hs := by
  by_contra hx
  have h₀ : x₀ ∈ 𝒮.graph.keptReachSet κ x₀
      hs :=
    (𝒮.graph.keptStart κ x₀ hs).2
  set t := (𝒮.runEquiv κ hs h₀).symm ⟨τ, r⟩ with ht
  have hc := 𝒮.derivCharge_eq_runCharge κ hs h₀ t
    (fun x' _ _ => if x' = x then (1 : ℝ) else 0)
  have he : 𝒮.runEquiv κ hs h₀ t = ⟨τ, r⟩ := Equiv.apply_symm_apply _ _
  rw [he] at hc
  have hne : ∀ y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs},
      (y : Σ _ : V, Q) ≠ x := fun y hy => hx (hy ▸ y.2)
  rw [BlockLift.derivCharge_eq_sum_prodCount] at hc
  simp only [hne, if_false, mul_zero, Finset.sum_const_zero] at hc
  rw [← hc] at hpos
  exact lt_irrefl _ hpos

end Synchronizer

end Skeleton

namespace TokenChecker

open Skeleton

variable {T : Type*} {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Following the node recursion of the span count**: a function `N R₀ i j τ k` (read: the
number of nodes of rule `R₀` of `τ` whose span, the yield read as words of a sentence from the
position `k`, is `(i, j)`) obeys at every node the recursion of the span count: the node counts
when its rule is `R₀` and its span `(k, k + |yield|)` is `(i, j)`, and the child at the reference
`x` is read from `k` plus the length of the word read before `x` in the body (`prefixFill`). -/
def FollowsSpanRecursion (β : G.BodyAssignment T)
    (N : V → ℕ → ℕ → ∀ {R : V}, G.Derivation R → ℕ → ℕ) : Prop :=
  ∀ (R₀ : V) (i j : ℕ) (R : V) (k : ℕ) (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S),
    N R₀ i j (.node p ch) k =
      (if R = R₀ ∧ k = i ∧ k + (β.yield (.node p ch)).length = j then 1 else 0) +
        ∑ x : (Σ S : V, Fin (G.mult R p S)), N R₀ i j (ch x.1 x.2)
          (k + (prefixFill (fun y => β.yield (ch y.1 y.2)) x (β.body p).items).length)

/-- **The span count from a position**: the number of nodes of rule `R₀` of a derivation whose
span, the yield read as the words of a sentence from the position `k` (a child starting at `k` plus
the length of the word read before it in its parent's body, `prefixFill`), is `(i, j)`. -/
def nodeSpanCountFrom (β : G.BodyAssignment T) (R₀ : V) (i j : ℕ) :
    ∀ {R : V}, G.Derivation R → ℕ → ℕ
  | R, .node p ch, k =>
      (if R = R₀ ∧ k = i ∧ k + (β.yield (.node p ch)).length = j then 1 else 0) +
        ∑ x : (Σ S : V, Fin (G.mult R p S)), nodeSpanCountFrom β R₀ i j (ch x.1 x.2)
          (k + (prefixFill (fun y => β.yield (ch y.1 y.2)) x (β.body p).items).length)

/-- The span count follows its node recursion. -/
theorem followsSpanRecursion_nodeSpanCountFrom (β : G.BodyAssignment T) :
    FollowsSpanRecursion β (nodeSpanCountFrom β) :=
  fun _ _ _ _ _ _ _ => rfl

/-- With no marks every derivation respects the marks, read from every position. -/
theorem respectsFrom_empty (β : G.BodyAssignment T) :
    ∀ {R : V} (τ : G.Derivation R) (k : ℕ), RespectsFrom β ∅ τ k := by
  intro R τ
  induction τ with
  | node p ch ih =>
    intro k
    rw [RespectsFrom]
    exact ⟨by simp, fun S i => ih S i _⟩

variable [DecidableEq T] (β : G.BodyAssignment T) (w : List T)

/-- **A run of the marked span form places every child.** In a run of the marked span form from
the positions `(k, k')` at a node, every reference carries positions `(a, b)` with `a` the
position `k` plus the length of the word read before the reference. -/
theorem exists_child_span_of_run (marks : Finset (ℕ × ℕ)) {R : V}
    {p : G.Production R} {ch : ∀ S, Fin (G.mult R p S) → G.Derivation S}
    {k k' : Fin (w.length + 1)}
    {c : ReplicatingDuplication.ValueTuple G (fun _ => SpanState w) p}
    (hc : (⟨p, c⟩ : (G.stateSynchronizer _).graph.Production ⟨R, (some k, some k')⟩) ∈
      (markedSpanForm β w marks) ⟨R, (some k, some k')⟩)
    (rs : ∀ (S : V) (i : Fin (G.mult R p S)),
      (G.stateSynchronizer _).Run (markedSpanForm β w marks) S (ch S i) (c ⟨S, i⟩))
    (x : Σ S : V, Fin (G.mult R p S)) :
    ∃ a b : Fin (w.length + 1), c x = (some a, some b) ∧
      (a : ℕ) = k + (prefixFill (fun y => β.yield (ch y.1 y.2)) x (β.body p).items).length := by
  have hcons : ∀ y, (c y).2 = (sentenceChecker w).effect (β.yield (ch y.1 y.2)) (c y).1 :=
    fun y => ((sentenceChecker w).effect_yield_of_run β
      (markedSpanForm_subset β w marks) _ (c y) (rs y.1 y.2)).symm
  have hch := (mem_pairLabelMask _ β _ _).1 ((markedSpanForm_subset β w marks _) hc)
  have hdead : ∀ y, (c y).1 = none → (c y).2 = none := fun y hy => by
    rw [hcons y, hy, effect_sentenceChecker_none]
  have hmem := (β.body p).mem_refs x
  have hb := chainsAlong_sentenceChecker_ne_none w hdead hch (by simp) x hmem
  have ha : (c x).1 ≠ none := fun h => hb (hdead x h)
  obtain ⟨a, ha'⟩ := Option.ne_none_iff_exists'.1 ha
  obtain ⟨b, hb'⟩ := Option.ne_none_iff_exists'.1 hb
  have hpos := ChainsAlong.fst_eq_effect_prefixFill (sentenceChecker w) hcons hch x hmem
  rw [ha'] at hpos
  exact ⟨a, b, Prod.ext ha' hb',
    ((effect_sentenceChecker_some_eq_some_iff w _ k a).1 hpos.symm).2⟩

/-- **The charge of a run of the marked span form at the indicator of a copy is a span count**:
for a run from the positions `(k, k')`, the number of its nodes at the copy `(R₀, (i, j))` is the
value at `τ` read from `k` of any function following the node recursion of the span count. -/
theorem runCharge_markedSpanForm (marks : Finset (ℕ × ℕ))
    {N : V → ℕ → ℕ → ∀ {R : V}, G.Derivation R → ℕ → ℕ} (hN : FollowsSpanRecursion β N)
    (R₀ : V) (i j : Fin (w.length + 1)) :
    ∀ {R : V} (τ : G.Derivation R) (k k' : Fin (w.length + 1))
      (r : (G.stateSynchronizer _).Run (markedSpanForm β w marks) R τ (some k, some k')),
      (G.stateSynchronizer _).runCharge (markedSpanForm β w marks)
          (fun x _ _ => if x = ⟨R₀, (some i, some j)⟩ then (1 : ℝ) else 0) τ (some k, some k') r =
        (N R₀ i j τ k : ℝ) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro k k' r
    have hspelt := (effect_sentenceChecker_some_eq_some_iff w _ k k').1
      ((sentenceChecker w).effect_yield_of_run β (markedSpanForm_subset β w marks)
        (.node p ch) (some k, some k') r)
    rw [Synchronizer.runCharge.eq_1, hN]
    push_cast
    congr 1
    · congr 1
      apply propext
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, hspelt.2.symm⟩
      · rintro ⟨rfl, hk, hj⟩
        refine ⟨rfl, Fin.ext hk, Fin.ext ?_⟩
        rw [hspelt.2]
        exact hj
    · refine Finset.sum_congr rfl fun x _ => ?_
      obtain ⟨a, b, hab, ha⟩ := exists_child_span_of_run β w marks r.2.1 r.2.2 x
      refine ((G.stateSynchronizer _).runCharge_congr (markedSpanForm β w marks) _ (ch x.1 x.2)
        hab (r.2.2 x.1 x.2)).trans ((ih x.1 x.2 a b _).trans ?_)
      rw [ha]

variable {β w} in
/-- **The start copy of the marked span form derives** when some parse of `w` from `s` respects
the marks (on `G`). -/
theorem markedSpanForm_isMaskProductive {s : V} {marks : Finset (ℕ × ℕ)}
    (hw : ∃ τ : G.Derivation s, β.yield τ = w ∧ RespectsMarks β marks τ) :
    (G.stateSynchronizer _).graph.IsMaskProductive (markedSpanForm β w marks)
      ⟨s, (some 0, some (Fin.last _))⟩ :=
  ((G.stateSynchronizer _).isMaskProductive_iff_exists
    (markedSpanForm β w marks) ⟨s, (some 0, some (Fin.last w.length))⟩).2
      (let ⟨τ₀, hτ₀⟩ := hw
       ⟨τ₀, (run_markedSpanForm_nonempty_iff β w marks τ₀).2 hτ₀⟩)

/-- **Where a constituent sits.** Let `G` be admissible with start `s` at the charge `γ`, with
bodies, `m` a share vector, `P` the pricing at `(γ, m)`, `w` a sentence of `n` tokens with marks,
some parse of which respects the marks, and `N` any count following the node recursion of the span
count. In the marked span grammar: every subtree at a copy `(R, i, j)` forgets to a derivation of
`R` spelling the words `i + 1, …, j`; the named law of the carried pricing gives a derivation
forgetting to `τ` the mass `P(τ)/P(parses respecting the marks)`; and, that named law being
proper, the expected count `N R i j τ 0` under the posterior over the parses respecting the marks
is the expected visits of the copy `(R, i, j)` under it (and `0` when there is no such copy),
which at every positive charge are the expected visits at the chart's read-off of that named law. -/
theorem markedSpanForm_position_theory (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (marks : Finset (ℕ × ℕ))
    {N : V → ℕ → ℕ → ∀ {R : V}, G.Derivation R → ℕ → ℕ} (hN : FollowsSpanRecursion β N)
    (hw : ∃ τ : G.Derivation s, β.yield τ = w ∧ RespectsMarks β marks τ) :
    (∀ (R : V) (i j : Fin (w.length + 1))
        (h : (⟨R, (some i, some j)⟩ : Σ _ : V, Option (Fin (w.length + 1)) ×
          Option (Fin (w.length + 1))) ∈ (G.stateSynchronizer _).graph.keptReachSet
              (markedSpanForm β w marks)
              ⟨s, (some 0, some (Fin.last _))⟩
                (markedSpanForm_isMaskProductive hw))
        (t : ((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
          ⟨s, (some 0, some (Fin.last _))⟩
            (markedSpanForm_isMaskProductive hw)).Derivation ⟨_, h⟩)
        (τ : G.Derivation R),
        (G.stateSynchronizer _).forget (markedSpanForm β w marks)
          (markedSpanForm_isMaskProductive hw) h t = some τ →
          β.yield τ = (w.drop i).take (j - i)) ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ (t : ((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
            ⟨s, (some 0, some (Fin.last _))⟩
              (markedSpanForm_isMaskProductive hw)).Derivation
          ((G.stateSynchronizer _).graph.keptStart (markedSpanForm β w marks)
              ⟨s, (some 0, some (Fin.last _))⟩
                (markedSpanForm_isMaskProductive hw))) (τ : G.Derivation s),
        (G.stateSynchronizer _).forget (markedSpanForm β w marks)
            (markedSpanForm_isMaskProductive hw)
            ((G.stateSynchronizer _).graph.keptStart (markedSpanForm β w marks)
              ⟨s, (some 0, some (Fin.last _))⟩ (markedSpanForm_isMaskProductive hw)).2 t =
              some τ →
          t.prob (((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
              ⟨s, (some 0, some (Fin.last _))⟩
                (markedSpanForm_isMaskProductive hw)).namedRows
                ((G.stateSynchronizer _).carry (markedSpanForm β w marks)
                  ⟨s, (some 0, some (Fin.last _))⟩
                    (markedSpanForm_isMaskProductive hw) (G.chart γ m))) =
            τ.prob (G.chart γ m) / (G.derivationMeasure (G.chart γ m) hP s
              {σ | β.yield σ = w ∧ RespectsMarks β marks σ}).toReal) ∧
      ∃ hQ : ((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
          ⟨s, (some 0, some (Fin.last _))⟩
            (markedSpanForm_isMaskProductive hw)).IsProperLaw
          (((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
              ⟨s, (some 0, some (Fin.last _))⟩
                (markedSpanForm_isMaskProductive hw)).namedRows
                ((G.stateSynchronizer _).carry (markedSpanForm β w marks)
                  ⟨s, (some 0, some (Fin.last _))⟩
                    (markedSpanForm_isMaskProductive hw) (G.chart γ m))),
        (∀ (R : V) (i j : Fin (w.length + 1))
            (h : (⟨R, (some i, some j)⟩ : Σ _ : V, Option (Fin (w.length + 1)) ×
              Option (Fin (w.length + 1))) ∈ (G.stateSynchronizer _).graph.keptReachSet
              (markedSpanForm β w marks)
                  ⟨s, (some 0, some (Fin.last _))⟩
                    (markedSpanForm_isMaskProductive hw)),
          ∫⁻ τ, (N R (i : ℕ) (j : ℕ) τ 0 : ℝ≥0∞)
              ∂ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
                {σ | β.yield σ = w ∧ RespectsMarks β marks σ} =
            ∫⁻ t, (t.visitCount ⟨_, h⟩ : ℝ≥0∞)
              ∂((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
                ⟨s, (some 0, some (Fin.last _))⟩
                  (markedSpanForm_isMaskProductive hw)).derivationMeasure
                (((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
                  ⟨s, (some 0, some (Fin.last _))⟩
                    (markedSpanForm_isMaskProductive hw)).namedRows
                    ((G.stateSynchronizer _).carry (markedSpanForm β w marks)
                      ⟨s, (some 0, some (Fin.last _))⟩
                        (markedSpanForm_isMaskProductive hw) (G.chart γ m))) hQ
                ((G.stateSynchronizer _).graph.keptStart (markedSpanForm β w marks)
                    ⟨s, (some 0, some (Fin.last _))⟩
                      (markedSpanForm_isMaskProductive hw))) ∧
        (∀ (R : V) (i j : Fin (w.length + 1)),
          (⟨R, (some i, some j)⟩ : Σ _ : V, Option (Fin (w.length + 1)) ×
              Option (Fin (w.length + 1))) ∉ (G.stateSynchronizer _).graph.keptReachSet
              (markedSpanForm β w marks)
                ⟨s, (some 0, some (Fin.last _))⟩
                  (markedSpanForm_isMaskProductive hw) →
          ∫⁻ τ, (N R (i : ℕ) (j : ℕ) τ 0 : ℝ≥0∞)
              ∂ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
                {σ | β.yield σ = w ∧ RespectsMarks β marks σ} = 0) ∧
        ∀ γ' : ((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
            ⟨s, (some 0, some (Fin.last _))⟩
              (markedSpanForm_isMaskProductive hw)).ProdFun,
          ((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
            ⟨s, (some 0, some (Fin.last _))⟩
              (markedSpanForm_isMaskProductive hw)).IsPositiveCharge γ' →
          ∀ y, ∫⁻ t, (t.visitCount y : ℝ≥0∞)
              ∂((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
                ⟨s, (some 0, some (Fin.last _))⟩
                  (markedSpanForm_isMaskProductive hw)).derivationMeasure
                (((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
                  ⟨s, (some 0, some (Fin.last _))⟩
                    (markedSpanForm_isMaskProductive hw)).namedRows
                    ((G.stateSynchronizer _).carry (markedSpanForm β w marks)
                      ⟨s, (some 0, some (Fin.last _))⟩
                        (markedSpanForm_isMaskProductive hw) (G.chart γ m))) hQ
                ((G.stateSynchronizer _).graph.keptStart (markedSpanForm β w marks)
                    ⟨s, (some 0, some (Fin.last _))⟩
                      (markedSpanForm_isMaskProductive hw)) =
            ENNReal.ofReal (((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
              ⟨s, (some 0, some (Fin.last _))⟩
                (markedSpanForm_isMaskProductive hw)).drawnTreeLawVisitation
                  false γ'
              (((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
                ⟨s, (some 0, some (Fin.last _))⟩
                  (markedSpanForm_isMaskProductive hw)).chartInv γ'
                (((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
                  ⟨s, (some 0, some (Fin.last _))⟩
                    (markedSpanForm_isMaskProductive hw)).namedRows
                    ((G.stateSynchronizer _).carry (markedSpanForm β w marks)
                      ⟨s, (some 0, some (Fin.last _))⟩
                        (markedSpanForm_isMaskProductive hw) (G.chart γ m))))
              ((G.stateSynchronizer _).graph.keptStart (markedSpanForm β w marks)
                  ⟨s, (some 0, some (Fin.last _))⟩
                    (markedSpanForm_isMaskProductive hw)) y) := by
  classical
  have hEeq : {τ : G.Derivation s | Nonempty ((G.stateSynchronizer _).Run
      (markedSpanForm β w marks) s τ (some 0, some (Fin.last _)))} =
      {σ | β.yield σ = w ∧ RespectsMarks β marks σ} :=
    Set.ext fun τ => run_markedSpanForm_nonempty_iff β w marks τ
  have hr := markedSpanForm_isMaskProductive hw
  have huniq := fun τ : G.Derivation s => run_markedSpanForm_subsingleton β w marks s τ
    (some 0, some (Fin.last _))
  obtain ⟨hP, -, hmass, hQ, hQpos, hQsub, -, -⟩ :=
    (G.stateSynchronizer _).uniqueRun_conditional_theory (markedSpanForm β w marks)
      (d := Classical.decEq _) s γ m hadm hm _ hr huniq
  rw [hEeq] at hmass
  have h₀ : (⟨s, (some 0, some (Fin.last _))⟩ : Σ _ : V, SpanState w) ∈
      (G.stateSynchronizer _).graph.keptReachSet (markedSpanForm β w marks)
        ⟨s, (some 0, some (Fin.last _))⟩ (markedSpanForm_isMaskProductive hw) :=
    ((G.stateSynchronizer _).graph.keptStart (markedSpanForm β w marks)
      ⟨s, (some 0, some (Fin.last _))⟩ (markedSpanForm_isMaskProductive hw)).2
  obtain ⟨-, -⟩ :=
    ((G.stateSynchronizer _).atStart_refusal (markedSpanForm β w marks) _).2 hr
  set E := {σ : G.Derivation s | β.yield σ = w ∧ RespectsMarks β marks σ} with hEdef
  set μ := G.derivationMeasure (G.chart γ m) hP s with hμdef
  set e := (G.stateSynchronizer _).runEquiv (markedSpanForm β w marks) hr h₀ with hedef
  have hcount : ∀ (R : V) (i j : Fin (w.length + 1)) t,
      (N R (i : ℕ) (j : ℕ) (e t).1 0 : ℝ) =
        BlockLift.derivCharge (fun y (f : ((G.stateSynchronizer _).atStart
          (markedSpanForm β w marks) ⟨s, (some 0, some (Fin.last _))⟩ hr).Production y) =>
          if y.1 = (⟨R, (some i, some j)⟩ : Σ _ : V, Option (Fin (w.length + 1)) ×
            Option (Fin (w.length + 1))) then (1 : ℝ) else 0) t := by
    intro R i j t
    rw [(G.stateSynchronizer _).derivCharge_eq_runCharge (markedSpanForm β w marks) hr h₀ t
      (fun x _ _ => if x = ⟨R, (some i, some j)⟩ then (1 : ℝ) else 0),
      runCharge_markedSpanForm β w marks hN R i j (e t).1 0 (Fin.last _)]
    rfl
  have hint : ∀ f : G.Derivation s → ℝ≥0∞, ∫⁻ τ, f τ ∂ProbabilityTheory.cond μ E =
      ∑' t, f (e t).1 * ((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
        ⟨s, (some 0, some (Fin.last _))⟩ hr).derivationMeasure _ hQ _ {t} := by
    intro f
    rw [hμdef, ← hEeq]
    exact (G.stateSynchronizer _).lintegral_cond_eq_tsum_forget_of_subsingleton_run
      (markedSpanForm β w marks) s γ m hadm hm _ hr huniq hP hQ f
  refine ⟨fun R i j h t τ ht => ?_, hP, hmass, hQ, fun R i j h => ?_, fun R i j hnot => ?_,
    fun γ' hγ' y => ?_⟩
  · obtain ⟨r⟩ := (G.stateSynchronizer _).nonempty_run_of_forget_eq_some
      (markedSpanForm β w marks) hr h t ht
    obtain ⟨⟨hpre, hlen⟩, -⟩ := (run_markedSpanForm_some_nonempty_iff β w marks τ i j).1 ⟨r⟩
    rw [List.prefix_iff_eq_take.1 hpre]
    congr 1
    omega
  · rw [hint, lintegral_countable']
    refine tsum_congr fun t => ?_
    congr 1
    have hv := visitCount_eq_derivCharge ⟨_, h⟩ t
    have hc := hcount R i j t
    have heq : (fun y (_ : ((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
          ⟨s, (some 0, some (Fin.last _))⟩ hr).Production y) =>
        if y.1 = (⟨R, (some i, some j)⟩ : Σ _ : V, Option (Fin (w.length + 1)) ×
          Option (Fin (w.length + 1))) then (1 : ℝ) else 0) =
        fun y _ => if y = ⟨_, h⟩ then (1 : ℝ) else 0 := by
      funext y f
      simp only [Subtype.ext_iff]
    rw [heq, ← hv] at hc
    exact_mod_cast hc
  · rw [hint]
    refine ENNReal.tsum_eq_zero.2 fun t => ?_
    have hc := hcount R i j t
    have hzero : (fun y (_ : ((G.stateSynchronizer _).atStart (markedSpanForm β w marks)
          ⟨s, (some 0, some (Fin.last _))⟩ hr).Production y) =>
        if y.1 = (⟨R, (some i, some j)⟩ : Σ _ : V, Option (Fin (w.length + 1)) ×
          Option (Fin (w.length + 1))) then (1 : ℝ) else 0) = fun _ _ => 0 := by
      funext y f
      rw [if_neg]
      intro hy
      exact hnot (hy ▸ y.2)
    rw [hzero, BlockLift.derivCharge_eq_sum_prodCount] at hc
    simp only [mul_zero, Finset.sum_const_zero, Nat.cast_eq_zero] at hc
    rw [hc]
    simp
  · rw [VisitationNeumann.lintegral_visitCount_eq_ofReal _ hQ hQsub, drawnTreeLawVisitation_eq,
      drawnChart_false, ChargedChartBijection.chart_chartInv hγ' hQ hQpos hQsub]

omit [DecidableEq T] in
/-- **When the expected number of constituents is a probability.** For a sentence with marks, some
parse of which respects them, under the pricing given those parses, the expected number of
constituents of a rule at a span is the probability that one sits there if and only if no parse
respecting the marks has two. Here `G` is admissible from `s` at the charge `γ` and `m` is a share
vector. -/
theorem lintegral_nodeSpanCountFrom_eq_iff (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (marks : Finset (ℕ × ℕ))
    (hw : ∃ τ : G.Derivation s, β.yield τ = w ∧ RespectsMarks β marks τ) :
    ∃ hP : G.IsProperLaw (G.chart γ m), ∀ (R : V) (i j : Fin (w.length + 1)),
      ∫⁻ τ, (nodeSpanCountFrom β R (i : ℕ) (j : ℕ) τ 0 : ℝ≥0∞)
          ∂ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {σ | β.yield σ = w ∧ RespectsMarks β marks σ} =
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
          {σ | β.yield σ = w ∧ RespectsMarks β marks σ}
          {τ | 0 < nodeSpanCountFrom β R (i : ℕ) (j : ℕ) τ 0} ↔
      ∀ τ : G.Derivation s, β.yield τ = w → RespectsMarks β marks τ →
        nodeSpanCountFrom β R (i : ℕ) (j : ℕ) τ 0 ≤ 1 := by
  classical
  obtain ⟨-, hP, -, hQ, h1, h2, h3⟩ := markedSpanForm_position_theory β w s γ m hadm hm marks
    (followsSpanRecursion_nodeSpanCountFrom β) hw
  refine ⟨hP, fun R i j => ?_⟩
  have hfin : ∫⁻ τ, (nodeSpanCountFrom β R (i : ℕ) (j : ℕ) τ 0 : ℝ≥0∞)
      ∂ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
        {σ | β.yield σ = w ∧ RespectsMarks β marks σ} ≠ ⊤ := by
    by_cases h : (⟨R, (some i, some j)⟩ : Σ _ : V, Option (Fin (w.length + 1)) ×
        Option (Fin (w.length + 1))) ∈ (G.stateSynchronizer _).graph.keptReachSet
          (markedSpanForm β w marks) ⟨s, (some 0, some (Fin.last _))⟩
            (markedSpanForm_isMaskProductive hw)
    · rw [h1 R i j h, h3 (unitCharge _) (fun _ _ => one_pos)]
      exact ENNReal.ofReal_ne_top
    · rw [h2 R i j h]
      exact ENNReal.zero_ne_top
  rw [lintegral_natCast_eq_measure_pos_iff _ _ hfin]
  obtain ⟨-, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hprob := G.isProbabilityMeasure_derivationMeasure hP hsub s
  have hmem : ∀ τ : G.Derivation s, ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
      {σ | β.yield σ = w ∧ RespectsMarks β marks σ} {τ} ≠ 0 ↔
        β.yield τ = w ∧ RespectsMarks β marks τ := by
    intro τ
    by_cases hτ : τ ∈ {σ : G.Derivation s | β.yield σ = w ∧ RespectsMarks β marks σ}
    · rw [ProbabilityTheory.cond_singleton_of_mem _ hτ]
      refine ⟨fun _ => hτ, fun _ => mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) ?_⟩
      rw [RootConditioning.derivationMeasure_singleton G hP hsub]
      exact (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hpos τ)).ne'
    · rw [ProbabilityTheory.cond_singleton_of_not_mem _ hτ]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hτ⟩
  exact ⟨fun h τ h₁ h₂ => h τ ((hmem τ).2 ⟨h₁, h₂⟩), fun h τ hτ =>
    h τ ((hmem τ).1 hτ).1 ((hmem τ).1 hτ).2⟩

end TokenChecker

end PricedGrammars

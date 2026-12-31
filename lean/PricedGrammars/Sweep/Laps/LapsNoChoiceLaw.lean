/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStaySegments
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# The exit-rule passes of a no-choice component under the forced law

Fix a grammar `G`, a proper subcritical law `P` and a no-choice cyclic component `C`
(`Laps.IsNoChoice`: every rule of `C` has exactly one stay, with one in-component child). From
a rule of `C` the part of a derivation inside `C` is one path. Under the forced law
(`Laps.DecoratedSkeleton.forcedLaw`) at a count `k` this path is forced for `k` exit-rule passes (a
pass: the stay applied at an exit rule, a rule of `C` that offers an exit): at an exit rule with a
positive count the only kept production is the stay, of stay row one, and an exit-free rule has a
single production; after the `k`-th forced stay the count is spent, and the remaining passes follow
the spent law from the next exit rule reached. So the law of the exit-rule pass count
(`Laps.exitRulePassCount`) from an entry at count `k` is the spent law of some exit rule, shifted by
`k`.

Two consequences:

* at every setting, the exit-rule pass count from an entry `R ∈ C` has no atom above
  `exitRuleCount G C / W_C` (`W_C` the width of `C`), and its collision probability
  `Σ_k Pr(count = k) ^ 2` is at most the same number: the entry draws its count uniformly from `W_C`
  values, and the counts that reach the same exit rule give the spent law of that exit rule at
  distinct shifts;
* with one exit rule, at minimum `L` on `C`, width one on every cyclic component and minimum `0`
  elsewhere, the forced mass of "`L` exit-rule passes, then the exit `e`"
  (`Laps.exitRulePassCountExitEvent`) is the mass `P`'s derivation law gives "no exit-rule pass,
  then the exit `e`": both are the spent law of the one exit rule at no further pass.

## Main definitions

* `Laps.DecoratedSkeleton.passMass` — the total decoration sum of the derivations with `n`
  exit-rule passes of `C` meeting a further condition.
* `Laps.DecoratedSkeleton.PassesStays` — a condition that passes through a stay to its in-component
  child (no condition; leaving `C` by a given exit).

## Main results

* `Laps.forcedLaw_exitRulePassCount_le` — for a proper subcritical `P`, a no-choice cyclic
  component `C`, any setting and `R ∈ C`: every atom of the exit-rule pass count under the forced
  law from `R` is at most `exitRuleCount G C / W_C`, and so is the collision probability.
* `Laps.forcedLaw_exitRulePassCountExitEvent_eq` — for a proper subcritical `P`, a no-choice cyclic
  component with one exit rule, minimum `L` on `C`, width one on every cyclic component, minimum `0`
  elsewhere, `R ∈ C`: the forced mass of the event at `L` passes equals `P`'s mass of the event at
  no pass.
* `Laps.DecoratedSkeleton.exists_isCyclicExitRule_passMass_eq` — the shift: for a proper subcritical
  `P` and a no-choice cyclic component `C`, from `S ∈ C` at count `k` with the bit off, the pass
  mass at `n` is `0` below `k` and the spent pass mass of some exit rule of `C` at `n − k`, for any
  condition that passes stays.
* `Laps.DecoratedSkeleton.passMass_of_isExitFree`,
  `Laps.DecoratedSkeleton.passMass_of_isCyclicExitRule` — one step of the shift.
* `Laps.DecoratedSkeleton.tsum_node_decorationMass_of_inComponentChildren_le_one` — for a proper
  subcritical `P`, at a rule of a cyclic component: decoration sums summed over the nodes applying a
  production with at most one in-component child occurrence, under a condition read at that
  occurrence.
* `Laps.DecoratedSkeleton.tsum_passMass_true` — for a proper subcritical `P`: the pass masses with
  no further condition total one over `n`.

The node-by-node facts on exit-rule passes and exits and the no-choice row facts these proofs read
are in `PricedGrammars.Sweep.Laps.ForcedStaySegments` and
`PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass`;
the continuation label `Laps.DecoratedSkeleton.targetLabel` is in
`PricedGrammars.Sweep.Laps.DecoratedSkeleton`, and the forced mass through the
decoration sums in
`PricedGrammars.Sweep.Laps.LapsDecorationSum`.

## Modeling decisions

* **Masses in `ℝ≥0∞`.** Pass masses are sums, over countably many derivations, of decoration sums
  (`Laps.DecoratedSkeleton.decorationMass`), so they live in `ℝ≥0∞`, as the forced law does.
* **One recursion for two counts.** The condition `X` of `passMass` lets the same shift serve the
  plain exit-rule pass count (`X` true) and the count together with a given exit (`X` = leaving `C`
  by `e` at `T`); `PassesStays` is the one property the recursion needs.
* **What subcriticality supplies.** For a proper subcritical `P` every rule has a derivation (so a
  exit-rule walk leaves every rule of `C`), and the subtrees hanging outside `C` have decoration
  sums of total one at every label; they never re-enter `C`, so they carry no exit-rule pass and no
  exit of `C`.
* **The exit rule reached.** The shift names some exit rule of `C`; on a component with one exit
  rule it is that exit rule.
* The setting's rows name the law of the labelled derivations; a generator draws from their draw
  law, and their door share vector is `Laps.DecoratedSkeleton.installedShares`. Nothing here edits a
  row.

## Scope

Every law-level result is for no-choice cyclic components and a proper subcritical `P`; components
with choice and branching components are not treated. Strict positivity of `P` and admissibility of
the grammar are not used. The atom bound is a bound, not an equality, and the collision bound is the
atom bound times the total mass. The one-exit-rule identity needs width one on every cyclic
component, minimum `0` on every other cyclic component, and `exitRuleCount G C = 1`; the switch
plays no role, the entry being a rule of `C`. Nothing here says that the event of
`exitRulePassCountExitEvent` holds one derivation per count and exit.

## Tags

forced law, exit-rule pass, no-choice component, forced stay, collision probability, decoration sum
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation DerivationNodes

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

namespace DecoratedSkeleton

variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **Decorated mass through a production with one in-component child**: for a proper subcritical
law `P`, at a rule of a cyclic component, a production `p` with at most one in-component occurrence
`o₀`, and a condition on the children that reads only the child at `o₀`, the decoration sums of the
nodes applying `p` whose children meet the condition total the restricted row of `p` times the
decoration sums, at the continuation's label, of the derivations from `o₀`'s rule meeting it. -/
theorem tsum_node_decorationMass_of_inComponentChildren_le_one (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {C : Finset V} (hC : C ∈ cycComponents G) {S : V} (hS : S ∈ C)
    (v : σ.Label) (p : G.Production S) (hp : inComponentChildren G C S p ≤ 1)
    {o₀ : Σ U, Fin (G.mult S p U)} (ho₀ : o₀.1 ∈ C)
    (Q : (∀ o : Σ U, Fin (G.mult S p U), G.Derivation o.1) → Prop) [DecidablePred Q]
    (Q' : ∀ {U : V}, G.Derivation U → Prop) [∀ U, DecidablePred (Q' (U := U))]
    (hQ : ∀ c, Q c ↔ Q' (c o₀)) :
    ∑' c : (∀ o : Σ U, Fin (G.mult S p U), G.Derivation o.1),
      (if Q c then ENNReal.ofReal (σ.decorationMass P
        (Derivation.node p fun U i => c ⟨U, i⟩) v) else 0) =
    ENNReal.ofReal (keepRow (P S) (σ.keptSet S v) p) *
      ∑' x : G.Derivation o₀.1,
        (if Q' x then ENNReal.ofReal (σ.decorationMass P x (σ.targetLabel S v)) else 0) := by
  classical
  set φ : (Σ U, Fin (G.mult S p U)) → σ.Label → ℝ := fun o w =>
    if o.1 ∈ C then labelWindow false (σ.target S v) 1 w else σ.entryFactor o.1 w with hφ
  have hφ0 : ∀ o w, 0 ≤ φ o w := fun o w => by
    simp only [hφ]
    split_ifs
    · exact labelWindow_nonneg _ _ _ _
    · exact labelWindow_nonneg _ _ _ _
  set A : ∀ o : Σ U, Fin (G.mult S p U), G.Derivation o.1 → ℝ := fun o x =>
    ∑ w : σ.Label, φ o w * σ.decorationMass P x w with hA
  have hA0 : ∀ o x, 0 ≤ A o x := fun o x =>
    Finset.sum_nonneg fun w _ => mul_nonneg (hφ0 o w) (decorationMass_nonneg hPp.1 _ _)
  set keep := keepRow (P S) (σ.keptSet S v) p with hkeep
  have hkeep0 : 0 ≤ keep := keepRow_nonneg (hPp.1 S) _ _
  have hdm : ∀ c : (∀ o : Σ U, Fin (G.mult S p U), G.Derivation o.1),
      σ.decorationMass P (Derivation.node p fun U i => c ⟨U, i⟩) v = keep * ∏ o, A o (c o) :=
    fun c => decorationMass_node_of_labelFactor_eq v p _ φ
      (labelFactor_eq_prod_of_inComponentChildren_le_one hC hS v p hp)
  set g : ∀ o : Σ U, Fin (G.mult S p U), G.Derivation o.1 → ℝ≥0∞ := fun o x =>
    if (o.1 ∈ C → Q' x) then ENNReal.ofReal (A o x) else 0 with hg
  have huniq : ∀ o : Σ U, Fin (G.mult S p U), o.1 ∈ C → o = o₀ := fun o ho =>
    eq_of_mem_of_inComponentChildren_le_one hp ho ho₀
  have hsummand : ∀ c : (∀ o : Σ U, Fin (G.mult S p U), G.Derivation o.1),
      (if Q c then ENNReal.ofReal (σ.decorationMass P
        (Derivation.node p fun U i => c ⟨U, i⟩) v) else 0) =
      ENNReal.ofReal keep * ∏ o, g o (c o) := by
    intro c
    rw [hdm, ENNReal.ofReal_mul hkeep0, ENNReal.ofReal_prod_of_nonneg fun o _ => hA0 o _]
    by_cases h : Q c
    · rw [if_pos h]
      congr 1
      refine Finset.prod_congr rfl fun o _ => ?_
      simp only [hg]
      rw [if_pos fun ho => (huniq o ho) ▸ (hQ c).mp h]
    · rw [if_neg h]
      have ho₀' : g o₀ (c o₀) = 0 := by
        simp only [hg]
        rw [if_neg fun h' => h ((hQ c).mpr (h' ho₀))]
      rw [Finset.prod_eq_zero (Finset.mem_univ o₀) ho₀', mul_zero]
  rw [tsum_congr hsummand, ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod,
    Finset.prod_eq_single o₀]
  · congr 1
    refine tsum_congr fun x => ?_
    simp only [hg, hA, hφ]
    by_cases hx : Q' x
    · rw [if_pos fun _ => hx, if_pos hx]
      simp_rw [if_pos ho₀]
      rw [sum_labelWindow_one_mul]
      rfl
    · rw [if_neg fun h => hx (h ho₀), if_neg hx]
  · intro o _ ho
    have hoC : o.1 ∉ C := fun h => ho (huniq o h)
    simp only [hg, hA, hφ]
    simp_rw [if_neg hoC]
    simp only [IsEmpty.forall_iff, ite_true, hoC]
    exact tsum_ofReal_sum_entryFactor_mul hPp hPsub o.1
  · intro h
    exact absurd (Finset.mem_univ o₀) h

variable (σ P) in
open Classical in
/-- **The pass mass** of a set `C` of rules: the total decoration sum, at the root label `v`, of
the derivations from `S` with `n` exit-rule passes of `C` (`Laps.exitRulePassCount`) that meet a
further condition `X` (in use: no condition, or leaving `C` by a given exit). -/
def passMass (C : Finset V) (X : ∀ {U : V}, G.Derivation U → Prop) (S : V) (v : σ.Label)
    (n : ℕ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation S,
    if exitRulePassCount G C τ = n ∧ X τ then ENNReal.ofReal (σ.decorationMass P τ v) else 0

/-- A condition on derivations that, from a rule of `C`, passes through a stay to its in-component
child. -/
def PassesStays (C : Finset V) (X : ∀ {U : V}, G.Derivation U → Prop) : Prop :=
  ∀ {S : V}, S ∈ C → ∀ {q : G.Production S}, IsStay G S q → ∀ {o₀ : Σ U, Fin (G.mult S q U)},
    o₀.1 ∈ C → ∀ ch : ∀ U, Fin (G.mult S q U) → G.Derivation U,
      (X (Derivation.node q ch) ↔ X (ch o₀.1 o₀.2))

/-- **The pass mass through an exit-free rule** of a no-choice component: for a proper subcritical
law `P` and a label with the bit off, the pass mass at an exit-free rule is the pass mass at its
in-component child, at the same label. Here the further condition `X` of the pass mass passes
through a stay to its in-component child. -/
theorem passMass_of_isExitFree (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    {C : Finset V} (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    {X : ∀ {U : V}, G.Derivation U → Prop} (hX : PassesStays C X) {S : V} (hS : S ∈ C)
    (hf : IsExitFree G S) {q : G.Production S} {T : V} (hT : G.mult S q T ≠ 0) (hTC : T ∈ C)
    (v : σ.Label) (hv : v.2 = false) (n : ℕ) :
    σ.passMass P C X S v n = σ.passMass P C X T v n := by
  classical
  have hq : IsStay G S q := isStay_of_mult_ne_zero hC hS hT hTC
  have hall : ∀ p : G.Production S, p = q := fun p =>
    (hnc S hS).1.unique (by by_contra h; exact hf.2 ⟨p, h⟩) hq
  have hp1 := inComponentChildren_le_one_of_isNoChoice hC hnc hS q
  set o₀ : Σ U, Fin (G.mult S q U) := ⟨T, ⟨0, Nat.pos_of_ne_zero hT⟩⟩
  unfold passMass
  rw [DerivationLaw.tsum_derivation_offspring _ (fun p c =>
    if exitRulePassCount G C (Derivation.node p fun U i => c ⟨U, i⟩) = n ∧
      X (Derivation.node p fun U i => c ⟨U, i⟩) then
      ENNReal.ofReal (σ.decorationMass P (Derivation.node p fun U i => c ⟨U, i⟩) v) else 0)
    (fun p ch => rfl), Fintype.sum_eq_single q fun p hp => absurd (hall p) hp]
  rw [tsum_node_decorationMass_of_inComponentChildren_le_one hPp hPsub hC hS v q hp1 (o₀ := o₀) hTC
      _
    (fun x => exitRulePassCount G C x = n ∧ X x) fun c => ?_]
  · have hkeep : keepRow (P S) (σ.keptSet S v) q = 1 := by
      rw [keepRow_keptSet_of_isExitFree hPp hf]
      have h1 := hPp.2 S
      rwa [Fintype.sum_eq_single q fun p hp => absurd (hall p) hp] at h1
    have htl : σ.targetLabel S v = v := by
      refine Prod.ext (Fin.ext ?_) hv.symm
      change σ.target S v = v.1
      unfold target
      rw [if_neg hf.2]
    rw [hkeep, ENNReal.ofReal_one, one_mul, htl]
  · have hsum := sum_exitRulePassCount_eq_of_inComponentChildren_le_one hC hS hp1 (o₀ := o₀) hTC
      (fun U i => c ⟨U, i⟩)
    have hX' := hX hS hq (o₀ := o₀) hTC (fun U i => c ⟨U, i⟩)
    simp only at hsum hX'
    rw [exitRulePassCount_node, if_neg fun h => hf.2 h.2.1.2, zero_add, hsum]
    exact and_congr_right fun _ => hX'

/-- **The pass mass through a forced stay** at an exit rule of a no-choice component: for a proper
subcritical law `P` and a positive count, the pass mass at the exit rule is, for `n ≥ 1`, the pass
mass at the stay's in-component child with one pass fewer and the count lowered by one, and `0` at
`n = 0`. Here the further condition `X` of the pass mass passes through a stay to its in-component
child. -/
theorem passMass_of_isCyclicExitRule (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    {C : Finset V} (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    {X : ∀ {U : V}, G.Derivation U → Prop} (hX : PassesStays C X) {S : V} (hS : S ∈ C)
    (hg : IsCyclicExitRule G S) {q : G.Production S} {T : V} (hT : G.mult S q T ≠ 0) (hTC : T ∈ C)
    (v : σ.Label) (hv0 : (v.1 : ℕ) ≠ 0) (n : ℕ) :
    σ.passMass P C X S v n =
      if 1 ≤ n then σ.passMass P C X T (σ.targetLabel S v) (n - 1) else 0 := by
  classical
  have hq : IsStay G S q := isStay_of_mult_ne_zero hC hS hT hTC
  have hp1 := inComponentChildren_le_one_of_isNoChoice hC hnc hS q
  set o₀ : Σ U, Fin (G.mult S q U) := ⟨T, ⟨0, Nat.pos_of_ne_zero hT⟩⟩
  unfold passMass
  rw [DerivationLaw.tsum_derivation_offspring _ (fun p c =>
    if exitRulePassCount G C (Derivation.node p fun U i => c ⟨U, i⟩) = n ∧
      X (Derivation.node p fun U i => c ⟨U, i⟩) then
      ENNReal.ofReal (σ.decorationMass P (Derivation.node p fun U i => c ⟨U, i⟩) v) else 0)
    (fun p ch => rfl)]
  rw [Fintype.sum_eq_single q fun p hp => ?_]
  · rw [tsum_node_decorationMass_of_inComponentChildren_le_one hPp hPsub hC hS v q hp1 (o₀ := o₀)
      hTC _ (fun x => 1 ≤ n ∧ exitRulePassCount G C x = n - 1 ∧ X x) fun c => ?_]
    · rw [keepRow_keptSet_of_isCyclicExitRule hg hv0, stayRow_eq_one_of_isNoChoice hnc hS hq,
        ENNReal.ofReal_one, one_mul]
      by_cases hn : 1 ≤ n
      · rw [if_pos hn]
        exact tsum_congr fun x => by simp only [hn, true_and]
      · rw [if_neg hn]
        exact ENNReal.tsum_eq_zero.mpr fun x => if_neg fun h => hn h.1
    · have hsum := sum_exitRulePassCount_eq_of_inComponentChildren_le_one hC hS hp1 (o₀ := o₀) hTC
        (fun U i => c ⟨U, i⟩)
      have hX' := hX hS hq (o₀ := o₀) hTC (fun U i => c ⟨U, i⟩)
      simp only at hsum hX'
      rw [exitRulePassCount_node, if_pos ⟨hS, hg, hq⟩, hsum, hX']
      have he : exitRulePassCount G C (c ⟨o₀.1, o₀.2⟩) = exitRulePassCount G C (c o₀) := rfl
      rw [he]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, by omega, h2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h3⟩
  · have hps : ¬ IsStay G S p := fun h => hp ((hnc S hS).1.unique h hq)
    refine ENNReal.tsum_eq_zero.mpr fun c => ?_
    have h0 : σ.decorationMass P (Derivation.node p fun U i => c ⟨U, i⟩) v = 0 := by
      rw [decorationMass.eq_1]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [rows_apply_of_isCyclicExitRule σ P hg hv0, stayRow_eq_zero_of_not_isStay hps, zero_mul,
          zero_mul]
    rw [h0, ENNReal.ofReal_zero, ite_self]

/-- **The pass law of a no-choice component shifts by the count**: for a proper subcritical law `P`,
from a rule `S` of a no-choice cyclic component at a label with the bit off and count `k`, the pass
mass at `n` is `0` below `k` and is the pass mass at `n − k` from some exit rule of the component at
the spent unlabelled label. The `k` stays are forced; the count is spent at the exit rule reached
after them, and the walk round the cycle in between is forced. Here the further condition `X` of the
pass mass passes through a stay to its in-component child. -/
theorem exists_isCyclicExitRule_passMass_eq (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    {C : Finset V} (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    {X : ∀ {U : V}, G.Derivation U → Prop} (hX : PassesStays C X) (k : ℕ) :
    ∀ {S : V}, S ∈ C → ∀ v : σ.Label, v.2 = false → (v.1 : ℕ) = k →
      ∃ γ ∈ C, IsCyclicExitRule G γ ∧ ∀ n, σ.passMass P C X S v n =
        if k ≤ n then σ.passMass P C X γ ((0 : Fin (σ.bound + 1)), false) (n - k) else 0 := by
  induction k with
  | zero =>
    intro S hS
    obtain ⟨τ⟩ := nonempty_derivation_of_isSubcriticalLaw hPp hPsub S
    obtain ⟨w⟩ := ExitRuleWalk.nonempty_of_isProductive hC (G.isProductive_of_derivation τ) hS
    clear τ
    induction w with
    | @arrive S hS hg =>
      intro v hv hk
      have hv' : v = ((0 : Fin (σ.bound + 1)), false) := Prod.ext (Fin.ext hk) hv
      refine ⟨S, hS, hg, fun n => ?_⟩
      rw [if_pos (Nat.zero_le n), Nat.sub_zero, hv']
    | @step S hS hf q T hT w ih =>
      intro v hv hk
      obtain ⟨γ, hγ, hγg, h⟩ := ih w.mem v hv hk
      exact ⟨γ, hγ, hγg, fun n => by
        rw [passMass_of_isExitFree hPp hPsub hC hnc hX hS hf hT w.mem v hv n, h n]⟩
  | succ k ihk =>
    intro S hS
    obtain ⟨τ⟩ := nonempty_derivation_of_isSubcriticalLaw hPp hPsub S
    obtain ⟨w⟩ := ExitRuleWalk.nonempty_of_isProductive hC (G.isProductive_of_derivation τ) hS
    clear τ
    induction w with
    | @arrive S hS hg =>
      intro v hv hk
      obtain ⟨q, T, hTC, hT⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hS
      have hv0 : (v.1 : ℕ) ≠ 0 := by omega
      have htl2 : (σ.targetLabel S v).2 = false := rfl
      have htl1 : ((σ.targetLabel S v).1 : ℕ) = k := by
        change σ.target S v = k
        unfold target
        rw [if_pos hg.2]
        omega
      obtain ⟨γ, hγ, hγg, h⟩ := ihk hTC (σ.targetLabel S v) htl2 htl1
      refine ⟨γ, hγ, hγg, fun n => ?_⟩
      rw [passMass_of_isCyclicExitRule hPp hPsub hC hnc hX hS hg hT hTC v hv0 n]
      by_cases hn : 1 ≤ n
      · rw [if_pos hn, h (n - 1)]
        by_cases hkn : k ≤ n - 1
        · rw [if_pos hkn, if_pos (by omega)]
          congr 1
          omega
        · rw [if_neg hkn, if_neg (by omega)]
      · rw [if_neg hn, if_neg (by omega)]
    | @step S hS hf q T hT w ih =>
      intro v hv hk
      obtain ⟨γ, hγ, hγg, h⟩ := ih w.mem v hv hk
      exact ⟨γ, hγ, hγg, fun n => by
        rw [passMass_of_isExitFree hPp hPsub hC hnc hX hS hf hT w.mem v hv n, h n]⟩

open Classical in
/-- The total over the pass counts of the pass mass with no further condition is one, for a
proper subcritical law `P`. -/
theorem tsum_passMass_true (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (C : Finset V) (S : V) (v : σ.Label) :
    ∑' n : ℕ, σ.passMass P C (fun _ => True) S v n = 1 := by
  unfold passMass
  rw [ENNReal.tsum_comm]
  simp_rw [and_true]
  have h : ∀ τ : G.Derivation S, (∑' n : ℕ, if exitRulePassCount G C τ = n then
      ENNReal.ofReal (σ.decorationMass P τ v) else 0) = ENNReal.ofReal (σ.decorationMass P τ v) :=
    fun τ => (tsum_eq_single (exitRulePassCount G C τ) fun n hn => if_neg (Ne.symm hn)).trans
      (if_pos rfl)
  rw [tsum_congr h, tsum_decorationMass hPp hPsub]

end DecoratedSkeleton

open Classical in
/-- **The pass count of a no-choice component has no atom above the number of exit rules over the
width**: for a proper subcritical law `P`, a no-choice cyclic component `C`, any setting and any
entry `R ∈ C`, the forced law from `R` gives every value of the exit-rule pass count
(`Laps.exitRulePassCount`) mass at most `exitRuleCount G C / W_C`, `W_C` the width of `C`, and the
collision probability of the count is at most the same number. -/
theorem forcedLaw_exitRulePassCount_le {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {C : Finset V} (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C) (σ : DecoratedSkeleton G) {R : V} (hR : R ∈ C) :
    (∀ k : ℕ, σ.forcedLaw P hPp R ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) ≤
      (exitRuleCount G C : ℝ≥0∞) / (σ.width ⟨C, hC⟩ : ℝ≥0∞)) ∧
    ∑' k : ℕ, σ.forcedLaw P hPp R ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) ^ 2
      ≤ (exitRuleCount G C : ℝ≥0∞) / (σ.width ⟨C, hC⟩ : ℝ≥0∞) := by
  set W := σ.width ⟨C, hC⟩ with hW
  have hWpos : 0 < W := σ.width_pos _
  have hX : DecoratedSkeleton.PassesStays (G := G) C (fun _ => True) := by
    intro S hS q hq o₀ ho₀ ch
    exact Iff.rfl
  have hsw : ∀ v, σ.startLaw R v = labelWindow false (σ.minimum ⟨C, hC⟩) W v := by
    intro v
    obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hR
    have h : cycComponentOf G hnac = ⟨C, hC⟩ := Subtype.ext hcomp
    unfold DecoratedSkeleton.startLaw DecoratedSkeleton.entryFactor DecoratedSkeleton.entryMin
        DecoratedSkeleton.entryWidth
    rw [if_neg hnac, dif_neg hnac, dif_neg hnac, h]
  have hpm : ∀ (k : ℕ) (v : σ.Label), (∑' τ : G.Derivation R,
      if τ ∈ ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) then
        ENNReal.ofReal (σ.decorationMass P τ v) else 0) =
      σ.passMass P C (fun _ => True) R v k := by
    intro k v
    unfold DecoratedSkeleton.passMass
    refine tsum_congr fun τ => ?_
    by_cases h : exitRulePassCount G C τ = k <;> simp [h]
  have hcl : ∀ v : σ.Label, ∃ γ : V, v.2 = false → (γ ∈ C ∧ IsCyclicExitRule G γ ∧ ∀ n,
      σ.passMass P C (fun _ => True) R v n = if (v.1 : ℕ) ≤ n then
        σ.passMass P C (fun _ => True) γ ((0 : Fin (σ.bound + 1)), false) (n - v.1) else 0) := by
    intro v
    by_cases hv : v.2 = false
    · obtain ⟨γ, h1, h2, h3⟩ :=
        DecoratedSkeleton.exists_isCyclicExitRule_passMass_eq (X := fun _ => True) hPp hPsub hC hnc
            hX v.1 hR
            v hv rfl
      exact ⟨γ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨R, fun h => absurd h hv⟩
  choose Γ hΓ using hcl
  have hatom : ∀ k : ℕ, σ.forcedLaw P hPp R
      ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) ≤
      (exitRuleCount G C : ℝ≥0∞) / (W : ℝ≥0∞) := by
    intro k
    rw [DecoratedSkeleton.forcedLaw_apply_eq_sum_decorationMass hPp hPsub]
    simp_rw [hpm k]
    set F := Finset.univ.filter fun v : σ.Label => σ.startLaw R v ≠ 0 with hF
    have hFv : ∀ v ∈ F, v.2 = false := by
      intro v hv
      have := (Finset.mem_filter.mp hv).2
      rw [hsw] at this
      exact ((labelWindow_ne_zero_iff _ _ _ _).mp this).1
    have hstep1 : ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw R v) *
        σ.passMass P C (fun _ => True) R v k =
        ENNReal.ofReal ((W : ℝ)⁻¹) * ∑ v ∈ F, σ.passMass P C (fun _ => True) R v k := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with h
      · congr 2
        rw [hsw] at h ⊢
        unfold labelWindow at h ⊢
        rw [if_pos (by by_contra h'; exact h (if_neg h'))]
      · rw [not_not.mp h, ENNReal.ofReal_zero, zero_mul]
    set Gs := C.filter fun γ => IsCyclicExitRule G γ with hGs
    have hmaps : ∀ v ∈ F, Γ v ∈ Gs := fun v hv =>
      Finset.mem_filter.mpr ⟨((hΓ v) (hFv v hv)).1, ((hΓ v) (hFv v hv)).2.1⟩
    have hstep2 : ∑ v ∈ F, σ.passMass P C (fun _ => True) R v k ≤ (Gs.card : ℝ≥0∞) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      calc ∑ γ ∈ Gs, ∑ v ∈ F with Γ v = γ, σ.passMass P C (fun _ => True) R v k
          ≤ ∑ γ ∈ Gs, (1 : ℝ≥0∞) := Finset.sum_le_sum fun γ _ => ?_
        _ = (Gs.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc ∑ v ∈ F with Γ v = γ, σ.passMass P C (fun _ => True) R v k
          = ∑ v ∈ F with Γ v = γ, (if (v.1 : ℕ) ≤ k then σ.passMass P C (fun _ => True) γ
              ((0 : Fin (σ.bound + 1)), false) (k - v.1) else 0) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            obtain ⟨hvF, hvγ⟩ := Finset.mem_filter.mp hv
            rw [((hΓ v) (hFv v hvF)).2.2 k, hvγ]
        _ = ∑ v ∈ (F.filter fun v => Γ v = γ).filter fun v => (v.1 : ℕ) ≤ k,
              σ.passMass P C (fun _ => True) γ ((0 : Fin (σ.bound + 1)), false) (k - v.1) :=
            (Finset.sum_filter _ _).symm
        _ = ∑ n ∈ ((F.filter fun v => Γ v = γ).filter fun v => (v.1 : ℕ) ≤ k).image
              (fun v : σ.Label => k - (v.1 : ℕ)),
              σ.passMass P C (fun _ => True) γ ((0 : Fin (σ.bound + 1)), false) n := by
            rw [Finset.sum_image]
            intro v hv v' hv' h
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hv hv'
            have h1 : (v.1 : ℕ) = v'.1 := by
              have := hv.2
              have := hv'.2
              simp only at h
              omega
            exact Prod.ext (Fin.ext h1) ((hFv v hv.1.1).trans (hFv v' hv'.1.1).symm)
        _ ≤ ∑' n : ℕ, σ.passMass P C (fun _ => True) γ ((0 : Fin (σ.bound + 1)), false) n :=
            ENNReal.sum_le_tsum _
        _ = 1 := DecoratedSkeleton.tsum_passMass_true hPp hPsub C γ _
    have hcard : Gs.card = exitRuleCount G C := rfl
    rw [hstep1]
    calc ENNReal.ofReal ((W : ℝ)⁻¹) * ∑ v ∈ F, σ.passMass P C (fun _ => True) R v k
        ≤ ENNReal.ofReal ((W : ℝ)⁻¹) * (Gs.card : ℝ≥0∞) := by gcongr
      _ = (exitRuleCount G C : ℝ≥0∞) / (W : ℝ≥0∞) := by
        rw [hcard, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hWpos), ENNReal.ofReal_natCast,
          div_eq_mul_inv, mul_comm]
  refine ⟨hatom, ?_⟩
  have htot : ∑' k : ℕ, σ.forcedLaw P hPp R
      ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) = 1 := by
    simp_rw [DecoratedSkeleton.forcedLaw_apply_eq_sum_decorationMass hPp hPsub, hpm]
    rw [Summable.tsum_finsetSum fun v _ => ENNReal.summable]
    simp_rw [ENNReal.tsum_mul_left, DecoratedSkeleton.tsum_passMass_true hPp hPsub, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => σ.startLaw_nonneg R v, σ.sum_startLaw,
      ENNReal.ofReal_one]
  calc ∑' k : ℕ, σ.forcedLaw P hPp R
        ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) ^ 2
      ≤ ∑' k : ℕ, (exitRuleCount G C : ℝ≥0∞) / (W : ℝ≥0∞) * σ.forcedLaw P hPp R
        ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) :=
        ENNReal.tsum_le_tsum fun k => by
          rw [pow_two]
          gcongr
          exact hatom k
    _ = (exitRuleCount G C : ℝ≥0∞) / (W : ℝ≥0∞) := by rw [ENNReal.tsum_mul_left, htot, mul_one]

open Classical in
/-- **On a no-choice component with one exit rule the minimum moves no mass**: for a proper
subcritical law `P`, at a setting with minimum `L` on `C`, width one on every cyclic component and
minimum `0` on every other cyclic component, the forced law from a rule `R ∈ C` gives the event "`L`
exit-rule passes, then the exit `e` at `T`" (`Laps.exitRulePassCountExitEvent`) exactly the mass the
derivation law of `P` from `R` gives the event "no exit-rule pass, then the exit `e` at `T`". -/
theorem forcedLaw_exitRulePassCountExitEvent_eq {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {C : Finset V} (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C) (hg : exitRuleCount G C = 1) (σ : DecoratedSkeleton G) {L : ℕ}
    (hmin : σ.minimum ⟨C, hC⟩ = L) (hwid : ∀ D, σ.width D = 1)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) {R : V} (hR : R ∈ C) (T : V)
    (e : G.Production T) :
    σ.forcedLaw P hPp R (exitRulePassCountExitEvent G C R L T e) =
      G.derivationMeasure P hPp R (exitRulePassCountExitEvent G C R 0 T e) := by
  have hX : DecoratedSkeleton.PassesStays (G := G) C (fun τ => ExitsVia G C τ T e) := by
    intro S hS q hq o₀ ho₀ ch
    exact exitsVia_node_iff_of_isStay hC hS hq (inComponentChildren_le_one_of_isNoChoice hC hnc hS
        q)
      ho₀ ch T e
  have hpm : ∀ (n : ℕ) (v : σ.Label), (∑' τ : G.Derivation R,
      if τ ∈ exitRulePassCountExitEvent G C R n T e then
        ENNReal.ofReal (σ.decorationMass P τ v) else 0) =
      σ.passMass P C (fun τ => ExitsVia G C τ T e) R v n := by
    intro n v
    unfold DecoratedSkeleton.passMass
    refine tsum_congr fun τ => ?_
    by_cases h : exitRulePassCount G C τ = n ∧ ExitsVia G C τ T e
    · rw [if_pos (show τ ∈ exitRulePassCountExitEvent G C R n T e from h), if_pos h]
    · rw [if_neg (show τ ∉ exitRulePassCountExitEvent G C R n T e from h), if_neg h]
  have hL : L < σ.bound + 1 := by
    have := σ.minimum_add_width_le ⟨C, hC⟩
    rw [hmin, hwid] at this
    omega
  set v₀ : σ.Label := (⟨L, hL⟩, false) with hv₀
  have hsw : ∀ v, σ.startLaw R v = if v = v₀ then 1 else 0 := by
    intro v
    obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hR
    have h : cycComponentOf G hnac = ⟨C, hC⟩ := Subtype.ext hcomp
    unfold DecoratedSkeleton.startLaw DecoratedSkeleton.entryFactor DecoratedSkeleton.entryMin
        DecoratedSkeleton.entryWidth
    rw [if_neg hnac, dif_neg hnac, dif_neg hnac, h, hmin, hwid]
    unfold labelWindow
    by_cases hv : v = v₀
    · rw [if_pos hv, if_pos (by rw [hv]; exact ⟨rfl, by simp [hv₀], by simp [hv₀]⟩), Nat.cast_one,
        inv_one]
    · rw [if_neg hv, if_neg]
      rintro ⟨h1, h2, h3⟩
      exact hv (Prod.ext (Fin.ext (by simp only [hv₀]; omega)) h1)
  rw [DecoratedSkeleton.forcedLaw_apply_eq_sum_decorationMass hPp hPsub]
  simp_rw [hpm L]
  rw [Fintype.sum_eq_single v₀ fun v hv => by rw [hsw, if_neg hv, ENNReal.ofReal_zero, zero_mul],
    hsw, if_pos rfl, ENNReal.ofReal_one, one_mul]
  rw [SizeEquipartition.derivationMeasure_eq_tsum hPp hPsub]
  have hrhs : (∑' τ : G.Derivation R, (exitRulePassCountExitEvent G C R 0 T e).indicator
      (fun τ => ENNReal.ofReal (τ.prob P)) τ) =
      σ.passMass P C (fun τ => ExitsVia G C τ T e) R ((0 : Fin (σ.bound + 1)), false) 0 := by
    rw [← hpm]
    refine tsum_congr fun τ => ?_
    rw [Set.indicator, DecoratedSkeleton.decorationMass_eq_prob_of_entries_spent hPp τ
      (DecoratedSkeleton.entries_spent_of_mem hC hwid hother hR)]
  rw [hrhs]
  obtain ⟨γ₁, hγ₁, hg₁, h₁⟩ := DecoratedSkeleton.exists_isCyclicExitRule_passMass_eq
    (X := fun τ => ExitsVia G C τ T e) hPp hPsub hC hnc hX L hR v₀ rfl rfl
  obtain ⟨γ₂, hγ₂, hg₂, h₂⟩ := DecoratedSkeleton.exists_isCyclicExitRule_passMass_eq
    (X := fun τ => ExitsVia G C τ T e) hPp hPsub hC hnc hX 0 hR
    ((0 : Fin (σ.bound + 1)), false) rfl rfl
  rw [h₁ L, if_pos le_rfl, Nat.sub_self, h₂ 0, if_pos le_rfl]
  have hγ : γ₁ = γ₂ := by
    unfold exitRuleCount at hg
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hg
    have h1 : γ₁ ∈ C.filter fun γ => IsCyclicExitRule G γ := Finset.mem_filter.mpr ⟨hγ₁, hg₁⟩
    have h2 : γ₂ ∈ C.filter fun γ => IsCyclicExitRule G γ := Finset.mem_filter.mpr ⟨hγ₂, hg₂⟩
    rw [ha, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  rw [hγ]

end Laps

end PricedGrammars

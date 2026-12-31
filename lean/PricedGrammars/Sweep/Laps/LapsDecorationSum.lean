/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.DecoratedLaw
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.ReplicatingLaw
import PricedGrammars.Sweep.Laps.LapsSpentRows
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# Decoration sums of the decorated law

Fix a law `P` of a grammar `G` and a setting of the decorated skeleton (`Laps.DecoratedSkeleton`).
The forced law (`Laps.DecoratedSkeleton.forcedLaw`) gives a derivation `τ` of `G` the likelihood,
under the decorated skeleton's rows (`Laps.DecoratedSkeleton.rows`), of the labelled derivations
that forget to `τ` (its *decorations*), averaged over the start label. This file computes that total
node by node. The *decoration sum* of `τ` at a root label `v` is, at a node applying `p`, the sum
over the child labels `c` of the row of `⟨p, c⟩` times the product of the children's decoration sums
at their labels (an empty product when `p` has no child); it is the total likelihood of the
decorations of `τ` rooted at `v`.

## Main definitions

* `Laps.DecoratedSkeleton.decorationMass` — the decoration sum of a derivation at a root label.

## Main results

* `Laps.DecoratedSkeleton.tsum_decorations` — for a nonnegative `P`: the labelled derivations
  from `⟨R, v⟩` forgetting to `τ` have total likelihood the decoration sum of `τ` at `v`.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_eq_decorationMass` — for a proper subcritical `P`:
  the forced point mass of `τ` is the sum over the start labels of the start weight times the
  decoration sum.
* `Laps.DecoratedSkeleton.decorationMass_nonneg` (nonnegative `P`),
  `Laps.DecoratedSkeleton.decorationMass_le_one` (proper `P`), and
  `Laps.DecoratedSkeleton.tsum_decorationMass` (proper subcritical `P`: the decoration sums of all
  derivations from a rule total one at every root label).
* `Laps.DecoratedSkeleton.decorationMass_node_of_labelFactor_eq` — when the label factor of the
  root production is a product over its child occurrences, the decoration sum factors over them;
  `Laps.DecoratedSkeleton.decorationMass_node_of_spent` — the same at a spent or unlabelled copy,
  for a proper `P`.
* `Laps.DecoratedSkeleton.decorationMass_eq_prob_of_entries_spent` — for a proper `P`: when every
  entry made from a rule reachable from `T` has the window `{0}` of width one, a derivation from
  `T` has decoration sum, at the label `(0, false)`, its likelihood under `P`.
* `Laps.DecoratedSkeleton.forcedLaw_apply_eq_sum_decorationMass` — for a proper subcritical `P`:
  the forced mass of a set `A` of derivations is the sum over the start labels of the start weight
  times the total decoration sum of the derivations in `A`.
* `Laps.DecoratedSkeleton.tsum_ofReal_sum_entryFactor_mul` — for a proper subcritical `P`: the
  entry average of the decoration sums of all derivations from a rule totals one.
* `Laps.DecoratedSkeleton.sum_occFactor_mul_nonneg`,
  `Laps.DecoratedSkeleton.sum_occFactor_mul_le_one` — for a proper `P`, the occurrence-averaged
  decoration sums of a child are nonnegative and at most one.

## Modeling decisions

* **Recursion, then identification.** The decoration sum is defined by recursion down the
  derivation, a real number; `tsum_decorations` identifies it, in `ℝ≥0∞`, with the sum of the
  likelihoods of the labelled derivations forgetting to `τ` (countably many, finitely many with a
  nonzero term). The recursion is the form every later bound or identity uses.
* **The rows name a law.** `Laps.DecoratedSkeleton.rows` names the law of the labelled
  derivations; a generator draws from their draw law, and their door share vector on the skeleton
  is `Laps.DecoratedSkeleton.installedShares` (`Laps.DecoratedSkeleton.chart_installedShares`).
  Nothing here edits a row or a law; the decoration sum is a sum of likelihoods of these rows.
* **Hypotheses where they are read.** The identification holds for every nonnegative `P` and every
  setting. Subcriticality of `P` enters only where the derivation law of the rows is read; the
  subcriticality of the rows is `Laps.DecoratedSkeleton.isSubcriticalLaw_rows`.
* **Spent entries.** `decorationMass_eq_prob_of_entries_spent` takes as hypothesis that the entry
  windows met below `T` are the single count `0`; a setting with minimum `0` and width one off a
  component, read from a rule that cannot re-enter that component, supplies it.

## Scope

The factorisation is at the root of a derivation; deeper nodes are reached by induction on the
derivation, as in `PricedGrammars.Sweep.Laps.LapsSpineBound` and
`PricedGrammars.Sweep.Laps.LapsNoChoiceLaw`. No bound on the forced law is stated here; the mass of
an event appears only as the identity `forcedLaw_apply_eq_sum_decorationMass`, which evaluates no
particular event. The likelihood identification of `decorationMass_eq_prob_of_entries_spent` needs
its hypothesis on the entry windows; at a general setting nothing is claimed about the decoration
sum at `(0, false)`.

## Tags

forced law, decoration, decorated skeleton, label-forgetting, likelihood
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The decoration sum** of a derivation `τ` of `G` from `R` at the root label `v`: the total
likelihood, under the decorated skeleton's rows of `P`, of the labelled derivations from `⟨R, v⟩`
that forget to `τ` (`tsum_decorations`). It is computed down the derivation: at a node applying `p`
it is the sum over the child labels `c` of the row of `⟨p, c⟩` times the product of the children's
decoration sums at their labels (an empty product when `p` has no child). -/
def decorationMass (σ : DecoratedSkeleton G) (P : G.ProdFun) :
    ∀ {R : V}, G.Derivation R → σ.Label → ℝ
  | R, .node p ch, v => ∑ c : ValueTuple G (fun _ => σ.Label) p,
      σ.rows P ⟨R, v⟩ ⟨p, c⟩ * ∏ o : (Σ S, Fin (G.mult R p S)),
        decorationMass σ P (ch o.1 o.2) (c o)

variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **A decoration sum is nonnegative.** Here the entries of `P` are nonnegative. -/
theorem decorationMass_nonneg (hP : ∀ R p, 0 ≤ P R p) {R : V} (τ : G.Derivation R)
    (v : σ.Label) : 0 ≤ σ.decorationMass P τ v := by
  induction τ generalizing v with
  | node p ch ih =>
    exact Finset.sum_nonneg fun c _ => mul_nonneg (rows_nonneg hP _ _)
      (Finset.prod_nonneg fun o _ => ih o.1 o.2 _)

open Classical in
/-- **The decoration sum is the likelihood of the decorations**: for a nonnegative law, the
labelled derivations from `⟨R, v⟩` forgetting to `τ` have total likelihood, under the
decorated skeleton's rows, the decoration sum of `τ` at `v`. -/
theorem tsum_decorations (hP : ∀ R p, 0 ≤ P R p) {R : V} (τ : G.Derivation R)
    (v : σ.Label) :
    ∑' u : σ.replicate.Derivation ⟨R, v⟩,
      (if (eraseValues u : G.Derivation R) = τ then ENNReal.ofReal (u.prob (σ.rows P))
        else 0) = ENNReal.ofReal (σ.decorationMass P τ v) := by
  induction τ generalizing v with
  | @node R p ch ih =>
    rw [DerivationLaw.tsum_derivation_offspring _
      (fun e c' => if (eraseValues (Derivation.node e fun y k => c' ⟨y, k⟩) :
          G.Derivation R) = Derivation.node p ch then
        ENNReal.ofReal ((Derivation.node e fun y k => c' ⟨y, k⟩).prob (σ.rows P)) else 0)
      (fun e ch' => rfl)]
    have hsplit : ∀ f : σ.replicate.Production ⟨R, v⟩ → ℝ≥0∞, ∑ e, f e =
        ∑ p' : G.Production R, ∑ c : ValueTuple G (fun _ => σ.Label) p', f ⟨p', c⟩ :=
      fun f => Fintype.sum_sigma f
    rw [hsplit]
    rw [Finset.sum_eq_single p]
    · rw [decorationMass.eq_1]
      refine Eq.trans ?_ (ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg
        (rows_nonneg hP _ _) (Finset.prod_nonneg fun o _ => decorationMass_nonneg hP _ _)).symm
      refine Finset.sum_congr rfl fun c _ => ?_
      set e := occEquiv (Φ := fun _ => σ.Label) v c with he
      have key : ∀ c' : (∀ x : (Σ y, Fin (σ.replicate.mult ⟨R, v⟩ ⟨p, c⟩ y)),
          σ.replicate.Derivation x.1),
          (if (eraseValues (Derivation.node (⟨p, c⟩ : σ.replicate.Production ⟨R, v⟩)
              fun y k => c' ⟨y, k⟩) : G.Derivation R) = Derivation.node p ch then
            ENNReal.ofReal ((Derivation.node (⟨p, c⟩ : σ.replicate.Production ⟨R, v⟩)
              fun y k => c' ⟨y, k⟩).prob (σ.rows P)) else 0) =
          ENNReal.ofReal (σ.rows P ⟨R, v⟩ ⟨p, c⟩) * ∏ o : Σ S, Fin (G.mult R p S),
            (if eraseValues (Φ := fun _ => σ.Label) (c' (e o)) = ch o.1 o.2 then
              ENNReal.ofReal ((c' (e o)).prob (σ.rows P)) else 0) := by
        intro c'
        by_cases h : ∀ o : Σ S, Fin (G.mult R p S),
            eraseValues (Φ := fun _ => σ.Label) (c' (e o)) = ch o.1 o.2
        · rw [if_pos ((ReplicatingAnnotation.eraseValues_node_eq_node_iff c c' ch).mpr h)]
          refine (congrArg ENNReal.ofReal (ReplicatingAnnotation.prob_node_eq_mul_prod_occEquiv
            (σ.rows P) c c')).trans ?_
          refine (ENNReal.ofReal_mul (rows_nonneg hP _ _)).trans (congrArg _ ?_)
          refine (ENNReal.ofReal_prod_of_nonneg
            fun o _ => Derivation.prob_nonneg (rows_nonneg hP) _).trans ?_
          exact Finset.prod_congr rfl fun o _ => (if_pos (h o)).symm
        · rw [if_neg (mt (ReplicatingAnnotation.eraseValues_node_eq_node_iff c c' ch).mp h)]
          push Not at h
          obtain ⟨o, ho⟩ := h
          rw [Finset.prod_eq_zero (Finset.mem_univ o) (if_neg ho), mul_zero]
      refine (tsum_congr key).trans ?_
      rw [ENNReal.tsum_mul_left,
        ← (Equiv.piCongrLeft (fun x => σ.replicate.Derivation x.1) e).tsum_eq]
      simp_rw [Equiv.piCongrLeft_apply_apply]
      refine (congrArg _ (ENNReal.tsum_pi_prod fun o (u : σ.replicate.Derivation (e o).1) =>
        if eraseValues (Φ := fun _ => σ.Label) u = ch o.1 o.2 then
          ENNReal.ofReal (u.prob (σ.rows P)) else 0)).trans ?_
      refine Eq.trans ?_ (ENNReal.ofReal_mul (rows_nonneg hP _ _)).symm
      refine congrArg _ (Eq.trans ?_ (ENNReal.ofReal_prod_of_nonneg
        fun o _ => decorationMass_nonneg hP _ _).symm)
      exact Finset.prod_congr rfl fun o _ => ih o.1 o.2 (c o)
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun c _ => ?_
      refine ENNReal.tsum_eq_zero.mpr fun c' => ?_
      rw [if_neg (eraseValues_node_ne hp' c _ ch)]
    · intro h
      exact absurd (Finset.mem_univ p) h

open Classical in
/-- **The forced point mass through the decoration sums**: for a proper subcritical law `P`, the
forced law gives a derivation `τ` from `s` the sum over the start labels of the start weight times
the decoration sum of `τ` at that label. -/
theorem forcedLaw_singleton_eq_decorationMass (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (τ : G.Derivation s) :
    σ.forcedLaw P hPp s {τ} = ∑ v : σ.Label,
      ENNReal.ofReal (σ.startLaw s v) * ENNReal.ofReal (σ.decorationMass P τ v) := by
  rw [forcedLaw_singleton hPp (isSubcriticalLaw_rows hPp hPsub)]
  exact Finset.sum_congr rfl fun v _ => congrArg _ (tsum_decorations hPp.1 τ v)

/-- **A decoration sum is at most one** for a proper law `P`. -/
theorem decorationMass_le_one (hPp : G.IsProperLaw P) {R : V} (τ : G.Derivation R)
    (v : σ.Label) : σ.decorationMass P τ v ≤ 1 := by
  induction τ generalizing v with
  | node p ch ih =>
    rw [decorationMass.eq_1]
    refine le_trans (Finset.sum_le_sum fun c _ => ?_) (sum_rows_le_one hPp v p)
    exact mul_le_of_le_one_right (rows_nonneg hPp.1 _ _)
      (Finset.prod_le_one (fun o _ => decorationMass_nonneg hPp.1 _ _) fun o _ => ih o.1 o.2 _)

/-- **The decoration sums of all derivations total one**: for a proper subcritical law `P`, at
every rule and root label. -/
theorem tsum_decorationMass (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (R : V)
    (v : σ.Label) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (σ.decorationMass P τ v) = 1 := by
  classical
  simp_rw [← tsum_decorations hPp.1]
  rw [ENNReal.tsum_comm]
  have h : ∀ u : σ.replicate.Derivation ⟨R, v⟩, (∑' τ : G.Derivation R,
      if (eraseValues u : G.Derivation R) = τ then ENNReal.ofReal (u.prob (σ.rows P))
      else 0) = ENNReal.ofReal (u.prob (σ.rows P)) := by
    intro u
    rw [tsum_eq_single (eraseValues u : G.Derivation R)]
    · exact if_pos rfl
    · intro τ hτ
      exact if_neg fun h => hτ h.symm
  rw [tsum_congr h]
  exact tsum_ofReal_prob_eq_one (isProperLaw_rows hPp.1) (isSubcriticalLaw_rows hPp hPsub) _

/-- **A decoration sum whose root production's label factor is a product** factors over the
child occurrences: when the label factor of `p` at `⟨R, v⟩` is `∏ o, φ o (c o)`, the decoration
sum of a node applying `p` is the restricted row of `p` times the product, over the child
occurrences, of the `φ`-average of the child's decoration sums. -/
theorem decorationMass_node_of_labelFactor_eq {R : V} (v : σ.Label) (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (φ : (Σ S, Fin (G.mult R p S)) → σ.Label → ℝ)
    (hφ : ∀ c, σ.labelFactor R v p c = ∏ o, φ o (c o)) :
    σ.decorationMass P (Derivation.node p ch) v = keepRow (P R) (σ.keptSet R v) p *
      ∏ o : Σ S, Fin (G.mult R p S), ∑ w : σ.Label, φ o w * σ.decorationMass P (ch o.1 o.2) w := by
  rw [decorationMass.eq_1, Fintype.prod_sum, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun c => ?_
  rw [rows_apply, hφ, mul_assoc, ← Finset.prod_mul_distrib]

open Classical in
/-- **The decoration sum at a spent or unlabelled copy** factors over the child occurrences: the row
of `P` at the production times, per child occurrence, the child's decoration sum averaged over its
label law there (the point `(0, false)` for an in-component child of a cyclic rule, the entry window
otherwise). Here `P` is proper, and a copy is spent when it has count `0` at a rule of a cyclic
component, unlabelled when it has the bit off at a rule of an acyclic one. -/
theorem decorationMass_node_of_spent (hPp : G.IsProperLaw P) {T : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G T ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G T ∧ j.2 = false))
    (p : G.Production T) (ch : ∀ S, Fin (G.mult T p S) → G.Derivation S) :
    σ.decorationMass P (Derivation.node p ch) j = P T p * ∏ o : Σ S, Fin (G.mult T p S),
      ∑ w : σ.Label, (if o.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T then
          (if w = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
        else σ.entryFactor o.1 w) * σ.decorationMass P (ch o.1 o.2) w := by
  rw [decorationMass.eq_1]
  simp_rw [rows_apply_of_spent hPp hj p, mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.mul_sum]
  congr 1
  rw [Fintype.prod_sum]

open Classical in
/-- **Below a spent copy whose entries are spent, the decoration sum is the likelihood under `P`**:
if every entry made from a rule reachable from `T` (a reference from `S` to a rule outside the
component of `S`) has the entry window `{0}` of width one, then a derivation from `T` has, at the
spent unlabelled root label `(0, false)`, decoration sum equal to its likelihood under `P`. Here `P`
is proper. -/
theorem decorationMass_eq_prob_of_entries_spent (hPp : G.IsProperLaw P) {T : V}
    (τ : G.Derivation T)
    (hT : ∀ S U, Relation.ReflTransGen (Refs G) T S → Refs G S U → U ∉ component G S →
      σ.entryMin U = 0 ∧ σ.entryWidth U = 1) :
    σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) = τ.prob P := by
  induction τ with
  | @node T p ch ih =>
    set v₀ : σ.Label := ((0 : Fin (σ.bound + 1)), false) with hv₀
    have hj : (¬ IsAcyclicComponent G T ∧ ((v₀.1 : Fin (σ.bound + 1)) : ℕ) = 0) ∨
        (IsAcyclicComponent G T ∧ v₀.2 = false) := by
      by_cases h : IsAcyclicComponent G T
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl ⟨h, rfl⟩
    have hfac : ∀ (o : Σ S, Fin (G.mult T p S)) (w : σ.Label),
        (if o.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T then
          (if w = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
        else σ.entryFactor o.1 w) = if w = v₀ then 1 else 0 := by
      intro o w
      by_cases h1 : o.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T
      · rw [if_pos h1]
      · rw [if_neg h1]
        have href : Refs G T o.1 := ⟨p, fun h0 => by have := o.2.isLt; omega⟩
        have hout : o.1 ∉ component G T := by
          intro hin
          refine h1 ⟨hin, fun hac => ?_⟩
          have hTo : o.1 = T := by
            have := hac.1 ▸ hin
            exact Finset.mem_singleton.mp this
          have href' := href
          rw [hTo] at href'
          exact hac.2 href'
        obtain ⟨h0, h1'⟩ := hT T o.1 Relation.ReflTransGen.refl href hout
        unfold entryFactor
        rw [h0, h1', labelWindow_false_zero_one]
    have hrows : ∀ c : ValueTuple G (fun _ => σ.Label) p, σ.rows P ⟨T, v₀⟩ ⟨p, c⟩ =
        P T p * ∏ o, (if c o = v₀ then (1 : ℝ) else 0) := by
      intro c
      rw [rows_apply_of_spent hPp hj p c]
      exact congrArg _ (Finset.prod_congr rfl fun o _ => hfac o (c o))
    rw [decorationMass.eq_1, Derivation.prob_node]
    simp_rw [hrows, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
    congr 1
    refine (Fintype.prod_sum fun (o : Σ S, Fin (G.mult T p S)) w =>
      (if w = v₀ then (1 : ℝ) else 0) * σ.decorationMass P (ch o.1 o.2) w).symm.trans ?_
    refine Finset.prod_congr rfl fun o _ => ?_
    have hT' : ∀ S U, Relation.ReflTransGen (Refs G) o.1 S → Refs G S U → U ∉ component G S →
        σ.entryMin U = 0 ∧ σ.entryWidth U = 1 := fun S U hS =>
      hT S U (Relation.ReflTransGen.head ⟨p, fun h0 => by have := o.2.isLt; omega⟩ hS)
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ v₀, if_pos (Finset.mem_univ _)]
    exact ih o.1 o.2 hT'

open PricedGrammars.DerivationNodes in
/-- The entry average of the decoration sums of all derivations from a rule totals one, for a
proper subcritical law `P`. -/
theorem tsum_ofReal_sum_entryFactor_mul {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (U : V) : ∑' (x : G.Derivation U), ENNReal.ofReal (∑ w,
    σ.entryFactor U w * σ.decorationMass P x w) = (1 : ENNReal) := by
  have h0 : ∀ w, 0 ≤ σ.entryFactor U w := fun w => labelWindow_nonneg _ _ _ _
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun w _ =>
    mul_nonneg (h0 w) (decorationMass_nonneg hPp.1 _ _), ENNReal.ofReal_mul (h0 _)]
  rw [Summable.tsum_finsetSum fun w _ => ENNReal.summable]
  simp_rw [ENNReal.tsum_mul_left, tsum_decorationMass hPp hPsub, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => h0 w, show ∑ w : σ.Label, σ.entryFactor U w = 1
    from sum_labelWindow _ (σ.entryWidth_pos U) (σ.entryMin_add_entryWidth_le U),
    ENNReal.ofReal_one]

open PricedGrammars.DerivationNodes Classical in
/-- **The forced mass of a set of derivations through the decoration sums**: for a proper
subcritical law `P`, the forced law gives a set `A` the sum over the start labels of the start
weight times the total decoration sum of the derivations in `A`. -/
theorem forcedLaw_apply_eq_sum_decorationMass {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (s : V) (A : Set (G.Derivation s)) : (σ.forcedLaw P hPp s : Set
    (G.Derivation s) → ENNReal) A = ∑ v, ENNReal.ofReal (σ.startLaw s v) * ∑' (τ :
    G.Derivation s), if τ ∈ A then ENNReal.ofReal (σ.decorationMass P τ v) else (0 : ENNReal) :=
    by
  rw [← Measure.tsum_indicator_apply_singleton _ A MeasurableSet.of_discrete]
  simp_rw [Set.indicator, forcedLaw_singleton_eq_decorationMass hPp hPsub,
    ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun v _ => ENNReal.summable]
  refine tsum_congr fun τ => ?_
  split_ifs with h
  · rfl
  · simp

/-- **The decoration sums of a child, averaged against its occurrence factor, are nonnegative.**
Here `P` is proper. -/
theorem sum_occFactor_mul_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    {R : V} (v : σ.Label) {p : G.Production R} (ch : (S : V) → Fin (G.mult R p S) → G.Derivation S)
    (d : Option ((S : V) × Fin (G.mult R p S))) (o : (S : V) × Fin (G.mult R p S)) : (0 : ℝ) ≤ ∑ w,
    σ.occFactor R v d o w * σ.decorationMass P (ch o.fst o.snd) w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (σ.occFactor_nonneg _ _ _ _ _)
    (decorationMass_nonneg hPp.1 _ _)

/-- **The decoration sums of a child, averaged against its occurrence factor, are at most one.**
Here `P` is proper. -/
theorem sum_occFactor_mul_le_one {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    {R : V} (v : σ.Label) {p : G.Production R} (ch : (S : V) → Fin (G.mult R p S) → G.Derivation S)
    (d : Option ((S : V) × Fin (G.mult R p S))) (o : (S : V) × Fin (G.mult R p S)) : ∑ w,
    σ.occFactor R v d o w * σ.decorationMass P (ch o.fst o.snd) w ≤ (1 : ℝ) :=
  sum_mul_le_of_ne_zero _ _ (σ.occFactor_nonneg _ _ _ _) (σ.sum_occFactor _ _ _ _)
    fun _ _ => decorationMass_le_one hPp _ _

end DecoratedSkeleton

end Laps

end PricedGrammars

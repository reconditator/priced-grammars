/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.UniqueRunDrawLaw
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.StructureChange.LabeledCopyTotals
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# A weighting by a finite machine, its run weight, and its product table

A *finite-machine weighting* of a grammar `G` has a finite set of states `Q`, a start weight
`α(q) ≥ 0` and a weight `w(q, p, c) ≥ 0` at every state `q`, production `p` and assignment `c` of a
state to each child occurrence of `p`. A *run* on a derivation `τ` puts a state at every node; the
*run weight* `W(τ)` is the sum over runs of `α` at the root state times the product of the weights
along the run. On the replicating duplication of `G` by the states (the copy `⟨R, q⟩` of every
rule, the production `⟨p, c⟩` for every production and state tuple), the weights form a table, and
`W(τ)` is the start weights against the fibre masses of `τ` under it. At a production function `P`
of `G` the *product table* carries `P(p|R)·w(q, p, c)`; its fibre masses factor as `P(τ)` times
those of `w`, and its tree totals give the total `Z = Σ_q α(q)·Z_q(s) = Σ_τ P(τ)·W(τ)` and the
*start law* `α(q)·Z_q(s)/Z`. For `P ≥ 0`, completed at the root of the rooted labelled copy by the
start weights, the product table is a weight table on the labelled copy, and its named law reads
the start law at the root. A constraint automaton is the
`0/1` case, and a synchroniser with a kept set and a start state the counting case, in which a
derivation with one run has run weight `1`.

## Main definitions

* `Skeleton.FiniteMachineWeighting` — the states, the start weight and the weight.
* `Skeleton.FiniteMachineWeighting.table` — the weights as a table of the replicating
  duplication by the states.
* `Skeleton.FiniteMachineWeighting.runWeight` — the run weight `W(τ)`.
* `Skeleton.FiniteMachineWeighting.productTable` — the product table `P·w`.
* `Skeleton.FiniteMachineWeighting.total`, `Skeleton.FiniteMachineWeighting.startLaw` — the
  total `Z` and the start law `α(q)·Z_q(s)/Z`.
* `Skeleton.FiniteMachineWeighting.rootedProductTable` — the product table on the rooted
  labelled copy, with the start weights as root row.
* `Skeleton.FiniteMachineWeighting.ofAutomaton`,
  `Skeleton.FiniteMachineWeighting.ofSynchronizer` — the weighting of a constraint automaton and
  of a synchroniser with a kept set and a start state.

## Main results

* `Skeleton.FiniteMachineWeighting.fiberMass_productTable` — the fibre mass of `τ` at `q` under
  the product table at `P` is `P(τ)` times its fibre mass under the weight table (any `P`, any
  `G`); `Skeleton.FiniteMachineWeighting.sum_start_mul_fiberMass_productTable` — summed against
  the start weights, this is `P(τ)·W(τ)`.
* `Skeleton.FiniteMachineWeighting.ofReal_runWeight_eq_tsum` — `W(τ)` is the sum over the root
  states of `α` times the total weight of the derivations of the duplication forgetting to `τ`
  (`Q` nonempty).
* `Skeleton.FiniteMachineWeighting.ofReal_runWeight_eq_tsum_rootedCopy` — `W(τ)` is the total
  weight of the derivations of the rooted labelled copy forgetting to `τ`, under the weight table
  completed by the start weights (`Q` nonempty).
* `Skeleton.FiniteMachineWeighting.total_eq_tsum` — for `P ≥ 0`, `Z = Σ_τ P(τ)·W(τ)`.
* `Skeleton.FiniteMachineWeighting.sum_startLaw` — the start law sums to one when
  `0 < Z < ∞`.
* `Skeleton.FiniteMachineWeighting.exists_start_pos_of_total_ne_zero` — a positive total gives a
  state of positive start weight.
* `Skeleton.FiniteMachineWeighting.start_mul_treeTotal_le_total` — each term `α(q)·Z_q(s)` of the
  total is at most `Z` (any `P`).
* `Skeleton.FiniteMachineWeighting.pos_of_startLaw_pos` — a state of positive start-law mass has
  positive start weight and a copy of `s` of positive finite tree total, and then `0 < Z < ∞`.
* `Skeleton.FiniteMachineWeighting.startLaw_eq_start_of_treeTotal_eq_one` — when the product table
  has total `1` at every copy and the start weights sum to one, the start law is the start weight.
* `Skeleton.FiniteMachineWeighting.isWeightTableOn_rootedProductTable`,
  `Skeleton.FiniteMachineWeighting.treeTotal_rootedProductTable_root`,
  `Skeleton.FiniteMachineWeighting.namedRows_rootedProductTable_root` — for `P ≥ 0`: the
  product table on the rooted labelled copy is a weight table on the labelled copy; with some
  state of positive start weight, its tree total at the root is `Z`; and its named law chooses
  the root state `q` with probability `α(q)·Z_q(s)/Z`, at every state `q`.
* `Skeleton.FiniteMachineWeighting.runWeight_ofAutomaton` — on a grammar, the run
  weight of an automaton's weighting is the acceptance indicator;
  `Skeleton.FiniteMachineWeighting.productTable_ofAutomaton` — its product table is the
  automaton's transition-masked table.
* `Skeleton.FiniteMachineWeighting.runWeight_ofSynchronizer_eq_one`,
  `Skeleton.FiniteMachineWeighting.runWeight_ofSynchronizer_eq_zero` — the run weight of a
  synchroniser's weighting is `1` on a derivation with exactly one run from the start state and
  `0` on one with none (any `G`); `Skeleton.FiniteMachineWeighting.productTable_ofSynchronizer` —
  its product table is the kept-label table.
* `LabeledCopy.exists_livePart_iff_treeTotal_ne_zero` — the live part of a table on the rooted
  labelled copy is formed and drops nothing (keeps every copy the root reaches through productions
  of positive weight) if and only if the tree total is nonzero at every such copy.

## Modeling decisions

* **States and weights.** `Q` is a type parameter, finite with decidable equality; `Nonempty Q`
  (the machine has a state) is assumed wherever the product table, its tree totals or the total
  are formed, and omitted where a statement does not read them. The start weight and the
  weight are real-valued with nonnegativity fields, as the weight tables of the replicating
  duplication and the rooted labelled copy are; the weight is indexed by the rule, the state, the
  production and a `ReplicatingDuplication.ValueTuple` of states, the same data as a production
  function of `ReplicatingDuplication.replicateGraph G (fun _ => Q)`.
* **Run weight.** `runWeight` is `Σ_q α(q)·ReplicatingAnnotation.fiberMass w τ q`, the fibre mass
  being the recursion over `τ` (`1` at a leaf); the sum over runs is a theorem
  (`ofReal_runWeight_eq_tsum`, through `ReplicatingAnnotation.tsum_fiber_eq_fiberMass`). It is
  defined from any rule, the start weight read at the root state.
* **Product table.** `productTable` is a weight table read off `P` and `w`; nothing here forms or
  installs a law, and no row of `P` is changed.
* **The root row.** `rootedProductTable` completes the product table at the root of
  `LabeledCopy.rootedCopy` by the start weights `α`, not by the start law. Its named law at the
  root is the start law (`namedRows_rootedProductTable_root`): pairing the start law
  `α(q)·Z_q(s)/Z` with the unnormalised product table below the root would count `Z_q(s)` twice,
  so the start law is read as the root row of the named law.
* **Totals.** `total` and the tree totals `Z_q(s)` are `NamedLaw.treeTotal` values in `[0, ∞]`.
  `startLaw` is read in `ℝ` through `ENNReal.toReal`; JUNK VALUE `0` when `Z` is `0` or `∞`.
* **The live part.** The live part of the product table on the rooted labelled copy is
  `LabeledCopy.livePart` of `rootedProductTable`: formed when the root derives within the
  productions of positive weight, it keeps the copies reached from the root through productions of
  positive weight whose every child can finish. A copy reached from the root through positive weight
  may still be one from which no derivation of positive weight finishes; the live part then drops
  it. The live part is formed and drops nothing exactly when every copy the root reaches through
  positive weight has a nonzero tree total (`exists_livePart_iff_treeTotal_ne_zero`). The reach is
  `CountFlow.UsedReaches` along the support.
* **The two cases.** `ofAutomaton` has weight `[δ(p, c) = q]` and start weight `[q accepting]`.
  `ofSynchronizer` has weight the number of kept labels naming `c` and start weight the point mass
  at the start state (`LabeledCopy.pointStartLaw`).

## Scope

This module defines the weighting, its run weight, the product table, the total, the start law
and the product table on the rooted labelled copy, and proves the identities above. It does not
identify any draw law: it does not show that the draw law of the product table is `P·W/Z`, that
the named law on the live part is proper, strictly positive or subcritical, or that a door share
vector exists, and it assumes no size-weighted bound. It characterises when the live part drops
no reached copy; it does not describe the live part when it drops one. The run weight of a
synchroniser's weighting is computed only for a derivation with no run or exactly one run; for
several runs it is not identified with their number here. No constructor is
given for top-down labellings other than synchronisers (for instance the reach label, whose rows
choose one of several children).

## Tags

finite-machine weighting, run weight, weighted tree automaton, replicating duplication, rooted
labelled copy, fibre mass, start law
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A finite-machine weighting** of `G` with states `Q`: a nonnegative start weight `α(q)` on
the states, and a nonnegative weight `w(q, p, c)` at every rule `R`, state `q`, production `p` of
`R` and assignment `c` of a state to each child occurrence of `p`. -/
structure FiniteMachineWeighting (G : Skeleton V) (Q : Type) where
  /-- The start weight of a state, read at the root. -/
  start : Q → ℝ
  /-- Start weights are nonnegative. -/
  start_nonneg : ∀ q, 0 ≤ start q
  /-- The weight of applying `p` at a node of rule `R` in state `q`, its children in states `c`. -/
  weight : ∀ (R : V), Q → ∀ p : G.Production R, ValueTuple G (fun _ => Q) p → ℝ
  /-- Weights are nonnegative. -/
  weight_nonneg : ∀ R q p c, 0 ≤ weight R q p c

namespace FiniteMachineWeighting

variable {G : Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q]
  [Nonempty Q] (M : G.FiniteMachineWeighting Q)

/-- **The weight table** of a weighting on the replicating duplication of `G` by the states: the
production `⟨p, c⟩` of the copy `⟨R, q⟩` carries the weight `w(q, p, c)` of the production `p` at
the state `q` and the child states `c`. -/
def table : (replicateGraph G fun _ => Q).ProdFun :=
  fun x e => M.weight x.1 x.2 e.1 e.2

theorem table_nonneg (x : Σ _ : V, Q) (e : (replicateGraph G fun _ => Q).Production x) :
    0 ≤ M.table x e :=
  M.weight_nonneg _ _ _ _

/-- **The run weight** `W(τ)` of a derivation: the start weight of the root state times the fibre
mass of `τ` at that state under the weight table, summed over the root states. A fibre mass is the
sum, over the assignments of a state to every node below the root, of the product of the weights
along them (`ofReal_runWeight_eq_tsum`). -/
noncomputable def runWeight {R : V} (τ : G.Derivation R) : ℝ :=
  ∑ q, M.start q * fiberMass M.table τ q

theorem runWeight_nonneg {R : V} (τ : G.Derivation R) : 0 ≤ M.runWeight τ :=
  Finset.sum_nonneg fun q _ => mul_nonneg (M.start_nonneg q) (fiberMass_nonneg M.table_nonneg τ q)

/-! ### The product table -/

/-- **The product table** of a weighting at a production function `P` of `G`: the production
`⟨p, c⟩` of the copy `⟨R, q⟩` carries `P(p|R)·w(q, p, c)`, with `w(q, p, c)` the weight of `p` at
the state `q` and the child states `c`. -/
def productTable (P : G.ProdFun) : (replicateGraph G fun _ => Q).ProdFun :=
  fun x e => P x.1 e.1 * M.table x e

theorem productTable_nonneg {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (x : Σ _ : V, Q)
    (e : (replicateGraph G fun _ => Q).Production x) : 0 ≤ M.productTable P x e :=
  mul_nonneg (hP _ _) (M.table_nonneg x e)

/-- **The product table factors on fibres**: the fibre mass of a derivation `τ` at a state `q` under
the product table at a production function `P` is `P(τ)` times the fibre mass of `τ` at `q` under
the weight table. -/
theorem fiberMass_productTable (P : G.ProdFun) {R : V} (τ : G.Derivation R) (q : Q) :
    fiberMass (M.productTable P) τ q = τ.prob P * fiberMass M.table τ q := by
  induction τ generalizing q with
  | @node R p ch ih =>
    rw [fiberMass.eq_1, fiberMass.eq_1, Derivation.prob_node, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [ih]
    rw [Finset.prod_mul_distrib]
    simp only [productTable]
    ring

/-- **The run weight under the product table**: summed against the start weights, the fibre masses
of a derivation `τ` under the product table at a production function `P` give `P(τ)·W(τ)`, with
`W(τ)` the run weight. -/
theorem sum_start_mul_fiberMass_productTable (P : G.ProdFun) {R : V} (τ : G.Derivation R) :
    ∑ q, M.start q * fiberMass (M.productTable P) τ q = τ.prob P * M.runWeight τ := by
  simp_rw [M.fiberMass_productTable P, runWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring


open Classical in
/-- **The run weight is a sum over runs**: the run weight `W(τ)` of a derivation `τ` from a rule `R`
is the sum over the root states `q` of the start weight of `q` times the total weight of the
derivations of the replicating duplication from `⟨R, q⟩` that forget to `τ` (one per assignment of a
state to every node below the root). -/
theorem ofReal_runWeight_eq_tsum {R : V} (τ : G.Derivation R) :
    ENNReal.ofReal (M.runWeight τ) = ∑ q, ENNReal.ofReal (M.start q) *
      ∑' u : (replicateGraph G fun _ => Q).Derivation ⟨R, q⟩,
        if (eraseValues u : G.Derivation R) = τ then ENNReal.ofReal (u.prob M.table) else 0 := by
  rw [runWeight, ENNReal.ofReal_sum_of_nonneg fun q _ =>
    mul_nonneg (M.start_nonneg q) (fiberMass_nonneg M.table_nonneg τ q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ENNReal.ofReal_mul (M.start_nonneg q), tsum_fiber_eq_fiberMass M.table_nonneg τ q]

open Classical in
/-- **The run weight is the fibre mass on the rooted labelled copy**: the run weight `W(τ)` of a
derivation `τ` is the total weight, under the weight table completed at the root by the start
weights, of the derivations of the rooted labelled copy (labels the states) that forget to `τ`. -/
theorem ofReal_runWeight_eq_tsum_rootedCopy (s : V) (τ : G.Derivation s) :
    ENNReal.ofReal (M.runWeight τ) =
      ∑' T : (LabeledCopy.rootedCopy G (fun _ => Q) s).Derivation none,
        if LabeledCopy.forget G (fun _ => Q) s T = τ then
          ENNReal.ofReal (T.prob (LabeledCopy.rootTable G (fun _ => Q) s M.start M.table))
        else 0 := by
  rw [LabeledCopy.tsum_rootedCopy G _ s, M.ofReal_runWeight_eq_tsum]
  simp_rw [LabeledCopy.forget_rootNode, LabeledCopy.prob_rootTable_rootNode]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [ENNReal.ofReal_mul (M.start_nonneg _)]
  split_ifs <;> first | rfl | contradiction | simp

/-! ### The total, the start law and the product table on the rooted labelled copy -/

/-- **The total** `Z` of a weighting at a production function `P` from a start `s`: the start
weights times the tree totals `Z_q(s)` of the product table at the copies `⟨s, q⟩`, summed over the
states, in `[0, ∞]`. -/
noncomputable def total (P : G.ProdFun) (s : V) : ℝ≥0∞ :=
  ∑ q, ENNReal.ofReal (M.start q) *
    NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, q⟩

/-- **The total is the `P`-mass of the run weight**: for a nonnegative production function `P`, the
total is `Z = Σ_τ P(τ)·W(τ)` over the derivations `τ` of `G` from a start `s`, with `W(τ)` the run
weight. -/
theorem total_eq_tsum {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (s : V) :
    M.total P s = ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob P * M.runWeight τ) := by
  simp_rw [total, ← tsum_ofReal_fiberMass (M.productTable_nonneg hP) s, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun τ => ?_
  rw [← M.sum_start_mul_fiberMass_productTable, ENNReal.ofReal_sum_of_nonneg fun q _ =>
    mul_nonneg (M.start_nonneg q) (fiberMass_nonneg (M.productTable_nonneg hP) τ q)]
  exact Finset.sum_congr rfl fun q _ => (ENNReal.ofReal_mul (M.start_nonneg q)).symm

/-- **The start law** of a weighting at a production function `P` from a start `s`: `α(q)·Z_q(s)/Z`
at the state `q`, read in `ℝ`, with `α(q)` the start weight, `Z_q(s)` the tree total of the product
table at the copy `⟨s, q⟩` and `Z` the total. JUNK VALUE: `0` at every state when `Z` is `0` or
infinite. -/
noncomputable def startLaw (P : G.ProdFun) (s : V) (q : Q) : ℝ :=
  (ENNReal.ofReal (M.start q) *
    NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, q⟩ /
      M.total P s).toReal

theorem startLaw_nonneg (P : G.ProdFun) (s : V) (q : Q) : 0 ≤ M.startLaw P s q :=
  ENNReal.toReal_nonneg

/-- **The start law sums to one** when the total is positive and finite. -/
theorem sum_startLaw (P : G.ProdFun) (s : V) (h0 : M.total P s ≠ 0) (htop : M.total P s ≠ ⊤) :
    ∑ q, M.startLaw P s q = 1 := by
  have hle : ∀ q, ENNReal.ofReal (M.start q) *
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, q⟩ ≤
        M.total P s := fun q =>
    Finset.single_le_sum (f := fun q => ENNReal.ofReal (M.start q) *
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, q⟩)
      (fun _ _ => zero_le) (Finset.mem_univ q)
  unfold startLaw
  rw [← ENNReal.toReal_sum fun q _ =>
    ENNReal.div_ne_top (ne_top_of_le_ne_top htop (hle q)) h0]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← total, ENNReal.mul_inv_cancel h0 htop, ENNReal.toReal_one]

/-- **The product table on the rooted labelled copy**: the rooted labelled copy of `G` with the
states as labels at every rule and the start weights as root row, carrying the product table at a
production function `P` below the root. -/
noncomputable def rootedProductTable (P : G.ProdFun) (s : V) :
    (LabeledCopy.rootedCopy G (fun _ => Q) s).ProdFun :=
  LabeledCopy.rootTable G (fun _ => Q) s M.start (M.productTable P)

/-- For a nonnegative production function `P`, the product table on the rooted labelled copy is a
weight table on the labelled copy. -/
theorem isWeightTableOn_rootedProductTable {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (s : V) :
    LabeledCopy.IsWeightTableOn G (fun _ => Q) s M.start (M.rootedProductTable P s) :=
  LabeledCopy.isWeightTableOn_rootTable G _ s M.start (M.productTable_nonneg hP) M.start_nonneg

omit [Nonempty Q] in
/-- **The tree total at the root is the total**: for a nonnegative production function `P` and some
state of positive start weight, the tree total of the product table on the rooted labelled copy at
the root is the total `Z`. -/
theorem treeTotal_rootedProductTable_root {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (s : V)
    (hα : ∃ q, 0 < M.start q) :
    haveI : Nonempty Q := ⟨hα.choose⟩
    NamedLaw.treeTotal (M.rootedProductTable P s) none = M.total P s := by
  have : Nonempty Q := ⟨hα.choose⟩
  rw [LabeledCopy.treeTotal_root G _ s _ (M.isWeightTableOn_rootedProductTable hP s)]
  simp_rw [rootedProductTable, LabeledCopy.treeTotal_rootTable_some G _ s _
    (M.productTable_nonneg hP)]
  rfl

/-- **The start law is the root row of the named law**: for a nonnegative production function `P`,
the named law of the product table on the rooted labelled copy chooses the root state `q` with the
probability `α(q)·Z_q(s)/Z` of the start law, at every state `q`. -/
theorem namedRows_rootedProductTable_root {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (s : V)
    (a : Q) :
    (LabeledCopy.rootedCopy G (fun _ => Q) s).namedRows
      (M.rootedProductTable P s) none a = M.startLaw P s a := by
  have hnn : ∀ x p, 0 ≤ M.rootedProductTable P s x p :=
    LabeledCopy.rootTable_nonneg G (fun _ => Q) s M.start M.start_nonneg
      (M.productTable_nonneg hP)
  have hZ : NamedLaw.treeTotal (M.rootedProductTable P s) none = M.total P s := by
    rw [LabeledCopy.treeTotal_root G _ s _ (M.isWeightTableOn_rootedProductTable hP s)]
    simp_rw [rootedProductTable, LabeledCopy.treeTotal_rootTable_some G _ s _
      (M.productTable_nonneg hP)]
    rfl
  refine (NamedLaw.namedRows_apply_treeTotal _ hnn none a).trans ?_
  rw [hZ]
  have hprod : ∏ S, NamedLaw.treeTotal (M.rootedProductTable P s) S ^
      (LabeledCopy.rootedCopy G (fun _ => Q) s).mult none a S =
        NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, a⟩ := by
    simp_rw [LabeledCopy.rootedCopy, addStart_mult_none, pow_ite, pow_one, pow_zero]
    rw [Fintype.prod_ite_eq']
    exact LabeledCopy.treeTotal_rootTable_some G _ s _ (M.productTable_nonneg hP) _
  rw [hprod, startLaw, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (M.start_nonneg _)]
  rfl

/-! ### The 0/1 weighting of a constraint automaton -/

omit [Nonempty Q] in
/-- **The weighting of a constraint automaton**: start weight `1` at the accepting states and `0`
elsewhere, weight `1` at `(q, p, c)` when the automaton steps to `q` from `c` at `p`, `0`
otherwise. -/
def ofAutomaton (𝒜 : G.TreeAutomaton Q) : G.FiniteMachineWeighting Q where
  start q := if q ∈ 𝒜.accepting then 1 else 0
  start_nonneg q := by
    split_ifs
    exacts [zero_le_one, le_rfl]
  weight R q p c := if 𝒜.step R p c = q then 1 else 0
  weight_nonneg R q p c := by
    split_ifs
    exacts [zero_le_one, le_rfl]

/-- The weight table of an automaton's weighting is its transition-masked table at `1`. -/
theorem table_ofAutomaton (𝒜 : G.TreeAutomaton Q) :
    (ofAutomaton 𝒜).table = 𝒜.maskedTable fun _ _ => 1 :=
  rfl

/-- The product table of an automaton's weighting at a production function `P` is its
transition-masked table at `P`. -/
theorem productTable_ofAutomaton (𝒜 : G.TreeAutomaton Q) (P : G.ProdFun) :
    (ofAutomaton 𝒜).productTable P = 𝒜.maskedTable P := by
  funext x e
  simp only [productTable, table, ofAutomaton, TreeAutomaton.maskedTable]
  split_ifs <;> simp

open Classical in
/-- **The run weight of an automaton's weighting is the acceptance indicator**: the run weight
`W(τ)` of a derivation `τ` is `1` when the automaton accepts `τ` and `0` otherwise. -/
theorem runWeight_ofAutomaton (𝒜 : G.TreeAutomaton Q) {R : V}
    (τ : G.Derivation R) :
    (ofAutomaton 𝒜).runWeight τ = if 𝒜.IsAcceptedBy τ then 1 else 0 := by
  have h1 : τ.prob (fun _ _ => (1 : ℝ)) = 1 := by simp [Derivation.prob_eq]
  simp only [runWeight, table_ofAutomaton, 𝒜.fiberMass_maskedTable, h1]
  cases hτ : 𝒜.evalState τ with
  | none => simp [TreeAutomaton.IsAcceptedBy, hτ]
  | some q₀ => simp [TreeAutomaton.IsAcceptedBy, hτ, ofAutomaton]

/-! ### The counting weighting of a synchroniser -/

/-- **The weighting of a synchroniser** with a kept set `κ` and a start state `q₀`: start weight
the point mass at `q₀`, and weight at `(q, p, c)` the number of kept labels of `p` at `⟨R, q⟩`
naming the state tuple `c`. Its runs are the synchroniser's runs. -/
noncomputable def ofSynchronizer (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))
    (q₀ : Q) : G.FiniteMachineWeighting Q where
  start := LabeledCopy.pointStartLaw q₀
  start_nonneg q := by
    unfold LabeledCopy.pointStartLaw
    split_ifs
    exacts [zero_le_one, le_rfl]
  weight R q p c := 𝒮.keptLabelTable κ (fun _ _ => 1) ⟨R, q⟩ ⟨p, c⟩
  weight_nonneg R q p c := 𝒮.keptLabelTable_nonneg κ (fun _ _ => zero_le_one) _ _

/-- The weight table of a synchroniser's weighting is its kept-label table at `1`. -/
theorem table_ofSynchronizer (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))
    (q₀ : Q) : (ofSynchronizer 𝒮 κ q₀).table = 𝒮.keptLabelTable κ fun _ _ => 1 :=
  rfl

/-- The product table of a synchroniser's weighting at a production function `P` is its kept-label
table at `P`. -/
theorem productTable_ofSynchronizer (𝒮 : G.Synchronizer Q)
    (κ : ∀ x, Finset (𝒮.graph.Production x)) (q₀ : Q) (P : G.ProdFun) :
    (ofSynchronizer 𝒮 κ q₀).productTable P = 𝒮.keptLabelTable κ P := by
  funext x e
  simp only [productTable, table, ofSynchronizer, Synchronizer.keptLabelTable, one_mul]

/-- The run weight of a synchroniser's weighting is the fibre mass at its start state `q₀` of its
kept-label table at `1`. -/
theorem runWeight_ofSynchronizer (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))
    (q₀ : Q) {R : V} (τ : G.Derivation R) :
    (ofSynchronizer 𝒮 κ q₀).runWeight τ = fiberMass (𝒮.keptLabelTable κ fun _ _ => 1) τ q₀ := by
  rw [runWeight, table_ofSynchronizer]
  simp [ofSynchronizer, LabeledCopy.pointStartLaw]

/-- **One run, weight one**: when a derivation `τ` has exactly one run from the start state `q₀`,
the run weight of the synchroniser's weighting is `1`. -/
theorem runWeight_ofSynchronizer_eq_one (𝒮 : G.Synchronizer Q)
    (κ : ∀ x, Finset (𝒮.graph.Production x)) (q₀ : Q) {R : V} (τ : G.Derivation R)
    (h₁ : Nonempty (𝒮.Run κ R τ q₀)) (h₂ : Subsingleton (𝒮.Run κ R τ q₀)) :
    (ofSynchronizer 𝒮 κ q₀).runWeight τ = 1 := by
  rw [runWeight_ofSynchronizer]
  exact 𝒮.fiberMass_keptLabelTable_one_eq_one κ τ q₀ h₁ h₂

/-- **No run, weight zero**: when a derivation `τ` has no run from the start state `q₀`, the run
weight of the synchroniser's weighting is `0`. -/
theorem runWeight_ofSynchronizer_eq_zero (𝒮 : G.Synchronizer Q)
    (κ : ∀ x, Finset (𝒮.graph.Production x)) (q₀ : Q) {R : V} (τ : G.Derivation R)
    (h : IsEmpty (𝒮.Run κ R τ q₀)) :
    (ofSynchronizer 𝒮 κ q₀).runWeight τ = 0 := by
  rw [runWeight_ofSynchronizer]
  exact 𝒮.fiberMass_keptLabelTable_one_eq_zero κ τ q₀ h

end FiniteMachineWeighting

end Skeleton

namespace LabeledCopy

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] (s : V) [∀ R, Nonempty (Φ R)]

/-- **The live part is formed and drops nothing exactly when every copy the root reaches has a
derivation of positive weight**: the live part of a table `ω` on the rooted labelled copy is formed
and keeps every copy the root reaches through productions of positive weight if and only if the tree
total of `ω` is nonzero at every such copy. So a copy reached through positive weight from which no
derivation of positive weight finishes is dropped from the live part, or the live part is not
formed. -/
theorem exists_livePart_iff_treeTotal_ne_zero (ω : (rootedCopy G Φ s).ProdFun) :
    (∃ hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none,
      ∀ x, x ∈ (rootedCopy G Φ s).keptReachSet ((rootedCopy G Φ s).supportMask ω) none hr ↔
        CountFlow.UsedReaches (rootedCopy G Φ s)
          (fun T q => q ∈ (rootedCopy G Φ s).supportMask ω T) none x) ↔
      ∀ x, CountFlow.UsedReaches (rootedCopy G Φ s)
          (fun T q => q ∈ (rootedCopy G Φ s).supportMask ω T) none x →
        NamedLaw.treeTotal ω x ≠ 0 := by
  refine ⟨fun ⟨hr, h⟩ => (keptReachSet_eq_reach_iff ω hr).1 h, fun h => ?_⟩
  have hr := (rootedCopy G Φ s).isMaskProductive_of_treeTotal_ne_zero ω
    (h none CountFlow.UsedReaches.refl)
  exact ⟨hr, (keptReachSet_eq_reach_iff ω hr).2 h⟩

end LabeledCopy

open PricedGrammars.ReplicatingDuplication PricedGrammars.ReplicatingAnnotation in
/-- If the product table has total `1` at every copy and the start weights sum to one, the start
law is the start weight. -/
theorem Skeleton.FiniteMachineWeighting.startLaw_eq_start_of_treeTotal_eq_one {V : Type} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (M : G.FiniteMachineWeighting Q) {P : G.ProdFun} {s : V}
    (h1 : ∀ (x : (_ : V) × Q),
      PricedGrammars.NamedLaw.treeTotal (M.productTable P) x = (1 : ENNReal))
    (hs : ∑ q, M.start q = (1 : ℝ)) : M.startLaw P s = M.start := by
  have hZ : M.total P s = 1 := by
    simp_rw [total, h1, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => M.start_nonneg q, hs, ENNReal.ofReal_one]
  funext q
  rw [startLaw, hZ, h1, mul_one, div_one, ENNReal.toReal_ofReal (M.start_nonneg q)]

open PricedGrammars.ReplicatingDuplication PricedGrammars.ReplicatingAnnotation in
/-- Each term `α(q)·Z_q(s)` of the total from a start `s`, the start weight of a state `q` times the
tree total of the product table at the copy `⟨s, q⟩`, is at most the total. -/
theorem Skeleton.FiniteMachineWeighting.start_mul_treeTotal_le_total {V : Type} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (M : G.FiniteMachineWeighting Q) (P : G.ProdFun) (s : V) (q : Q) :
    ENNReal.ofReal (M.start q) *
    PricedGrammars.NamedLaw.treeTotal (M.productTable P) (Sigma.mk s q) ≤ M.total P s :=
  Finset.single_le_sum (f := fun q => ENNReal.ofReal (M.start q) *
    NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, q⟩)
    (fun _ _ => zero_le) (Finset.mem_univ q)

open PricedGrammars.ReplicatingDuplication PricedGrammars.ReplicatingAnnotation in
/-- **A state of positive start-law mass**: it has positive start weight, its copy of `s` has a
positive finite tree total, and the total `Z` is positive and finite. -/
theorem Skeleton.FiniteMachineWeighting.pos_of_startLaw_pos {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (M : G.FiniteMachineWeighting Q) {P : G.ProdFun} {s : V} {q : Q}
    (h : (0 : ℝ) < M.startLaw P s q) : (0 : ℝ) < M.start q ∧ PricedGrammars.NamedLaw.treeTotal
    (M.productTable P) (Sigma.mk s q) ≠ (0 : ENNReal) ∧ PricedGrammars.NamedLaw.treeTotal
    (M.productTable P) (Sigma.mk s q) ≠ ⊤ ∧ M.total P s ≠ (0 : ENNReal) ∧ M.total P s ≠ ⊤ := by
  rw [startLaw, ENNReal.toReal_pos_iff] at h
  obtain ⟨h0, htop⟩ := h
  have hN0 := (ENNReal.div_pos_iff.1 h0).1
  have hZt := (ENNReal.div_pos_iff.1 h0).2
  have hZ0 : M.total P s ≠ 0 := fun hZ => by
    rw [hZ, ENNReal.div_zero hN0] at htop
    exact lt_irrefl _ htop
  have hNt : ENNReal.ofReal (M.start q) *
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, q⟩ ≠ ⊤ :=
    ne_top_of_le_ne_top hZt (M.start_mul_treeTotal_le_total P s q)
  have hα : ENNReal.ofReal (M.start q) ≠ 0 := left_ne_zero_of_mul hN0
  refine ⟨ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hα), right_ne_zero_of_mul hN0, fun ht => hNt ?_,
    hZ0, hZt⟩
  rw [ht, ENNReal.mul_top hα]

open PricedGrammars.ReplicatingDuplication PricedGrammars.ReplicatingAnnotation in
/-- A positive total gives a state of positive start weight. -/
theorem Skeleton.FiniteMachineWeighting.exists_start_pos_of_total_ne_zero {V : Type} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (M : G.FiniteMachineWeighting Q) {P : G.ProdFun} {s : V}
    (hZ : M.total P s ≠ (0 : ENNReal)) : ∃ q, (0 : ℝ) < M.start q := by
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ
  exact ⟨q, ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (left_ne_zero_of_mul hq))⟩

end PricedGrammars

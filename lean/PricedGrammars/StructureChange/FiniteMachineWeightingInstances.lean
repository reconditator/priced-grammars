/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.FiniteMachineWeighting
public import PricedGrammars.StructureChange.ReachLabelLaw
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.TreeAutomatonEvaluation
import PricedGrammars.Sweep.Laps.ForcedStayDensity
import PricedGrammars.Sweep.Laps.LapsSubcritical
import PricedGrammars.Sweep.Laps.PairSkeletonCollision

/-!
# Finite-machine weightings of the labelled copies

Every labelled copy that a draw law of a grammar `G` is built on is a finite-machine weighting
(`Skeleton.FiniteMachineWeighting`) read at a law `P`: its product table at `P` is the table the
draw law is built from, and its run weight is the density that table puts on a derivation against
`P`. This module gives the constructors and identifies run weights and totals:

* a constraint automaton at a start factor `g ≥ 0` on its accepting states: run weight `g` of the
  state a derivation evaluates to (`0` off the accepting states), product table the
  transition-masked table, total `Σ_{q accepting} g(q)·P_𝒜(s, q)`, start law the automaton's start
  law at `g`;
* the reach label: a nondeterministic weighting whose product table is the reach table, total `1`;
* a decorated skeleton: product table its rows, total `1`, and `P(τ)·W(τ)` the start law against
  the decoration sums; the decoration labels alone (no kept set) have run weight `1`;
* a replicating annotation, with the sigma type of all values as states: run weight `1`;
* the one-state weighting of weight `x`: run weight `x^{|τ|}` (the size tilt).

## Main definitions

* `Skeleton.FiniteMachineWeighting.keepScale` — `(Σ_{k ∈ A} q k)⁻¹` on a kept set `A`, `0` off it.
* `Skeleton.FiniteMachineWeighting.ofAutomatonAt` — a constraint automaton at a start factor.
* `Skeleton.FiniteMachineWeighting.reachWeight`, `Skeleton.FiniteMachineWeighting.ofReach` — the
  reach label's weight and weighting.
* `Skeleton.FiniteMachineWeighting.ofDecorated`,
  `Skeleton.FiniteMachineWeighting.ofDecorationLabels` — a decorated skeleton's weighting, and the
  weighting of its labels without the kept set.
* `Skeleton.FiniteMachineWeighting.annotationStates`,
  `Skeleton.FiniteMachineWeighting.ofAnnotation` — value tuples as state tuples, and the weighting
  of a replicating annotation.
* `Skeleton.FiniteMachineWeighting.ofSizeTilt` — one state, weight `x`.

## Main results

* `Skeleton.FiniteMachineWeighting.total_eq_zero_iff_forall` — for `P ≥ 0`, `Z = 0` exactly when
  `P(τ)·W(τ) = 0` for every derivation `τ` from `s`.
* `Skeleton.FiniteMachineWeighting.total_ne_top_of_sizeTotal` — on a grammar, for
  `P ≥ 0`, a finite size-weighted total `Σ_τ |τ|·P(τ)·W(τ)` gives `Z < ∞`.
* `Skeleton.FiniteMachineWeighting.runWeight_ofAutomatonAt` — on a grammar, a
  derivation evaluating to `q` has run weight `g(q)` if `q` is accepting, `0` otherwise;
  `Skeleton.FiniteMachineWeighting.productTable_ofAutomatonAt` — the product table is the
  transition-masked table; `Skeleton.FiniteMachineWeighting.ofAutomatonAt_one` — at `g ≡ 1` it is
  the `0/1` weighting.
* `Skeleton.FiniteMachineWeighting.total_ofAutomatonAt`,
  `Skeleton.FiniteMachineWeighting.startLaw_ofAutomatonAt` — on a grammar, for `P`
  proper and subcritical and a nonempty state type: `Z = Σ_{q accepting} g(q)·P_𝒜(s, q)` and the
  start law is `TreeAutomaton.startLaw s P g`.
* `Skeleton.FiniteMachineWeighting.productTable_ofReach`,
  `Skeleton.FiniteMachineWeighting.prob_mul_runWeight_ofReach`,
  `Skeleton.FiniteMachineWeighting.total_ofReach` — for `P ≥ 0` with nonzero mass on every nonempty
  kept set of the reach row: the product table is the reach table, `P(τ)·W(τ)` is the fibre mass of
  `τ` under the reach table at the start label, and (for `P` proper and subcritical) `Z = 1`.
* `Skeleton.FiniteMachineWeighting.productTable_ofDecorated`,
  `Skeleton.FiniteMachineWeighting.prob_mul_runWeight_ofDecorated`,
  `Skeleton.FiniteMachineWeighting.total_ofDecorated` — for `P ≥ 0` with nonzero mass on every kept
  set that keeps a production: the product table is the decorated skeleton's rows,
  `P(τ)·W(τ) = Σ_v π(v)·decorationMass(τ, v)` with `π` its start law, and (for `P` proper and
  subcritical) `Z = 1`.
* `Skeleton.FiniteMachineWeighting.runWeight_ofDecorationLabels` — the decoration labels alone have
  run weight `1` on every derivation.
* `Skeleton.FiniteMachineWeighting.runWeight_ofAnnotation` — for a start law summing to one and
  nonempty value sets, the annotation's run weight is `1` on every derivation from `s`;
  `Skeleton.FiniteMachineWeighting.productTable_ofAnnotation_apply` — at the copy of a value of `R`
  and a production carrying values of the children's own rules, the product table is
  `P(p|R)/n_p`, `n_p` the number of value tuples.
* `Skeleton.FiniteMachineWeighting.runWeight_ofSizeTilt` — the size tilt has run weight
  `x^{|τ|}`, `|τ|` the node count.

## Modeling decisions

* **Weightings read off a law.** The reach label's and the decorated skeleton's weights contain the
  scale `keepScale` of a kept set, read off `P`'s row mass on that set; the product table at the
  same `P` is then the table of the existing construction (`LabeledCopy.reachTable`,
  `Laps.DecoratedSkeleton.rows`). That identification needs `P`'s mass on each kept set that keeps
  a production to be nonzero, a hypothesis met by every strictly positive `P`; without it the
  existing rows use a uniform junk row that no product with `P` reproduces. Nothing here forms or
  installs a law, and no row of `P` is changed.
* **Automaton at a factor.** `ofAutomatonAt` reads the factor on the accepting states only, as
  `TreeAutomaton.startLaw` does; a start weight on all states is the case of an automaton
  accepting every state.
* **Nondeterminism.** The reach label hands its label to one of several eligible children with
  equal weight, and a decorated skeleton draws the labels of entries and of the non-continuation
  children; both can put several runs on one derivation, and the run weight sums them.
* **Annotation states.** The value sets of a replicating annotation depend on the rule, while a
  weighting has one state type: the states are the sigma type `Σ R, Φ R`, and the weight vanishes
  unless the state of a node is a value of its own rule and every child's state a value of the
  child's rule (`annotationStates`). The rooted labelled copy of this weighting therefore has more
  copies than the replicating duplication by `Φ`; the extra copies `⟨R, ⟨S, j⟩⟩` with `S ≠ R` carry
  weight `0` below the root.
* **Size tilt.** `ofSizeTilt` has state type `Unit`; the node count is `DerivationLaw.nodeCount`.

## Scope

No draw law is identified here. The run weight of an automaton at a factor is stated for a
derivation that evaluates to a state, on a grammar; its total and start law need
`P` proper and subcritical. The reach label's and the decorated skeleton's run weights are given
through `P(τ)·W(τ)`, not in closed form, and their totals need `P` proper and subcritical. The
decorated skeleton's run weight is not shown to be `1` (its kept sets restrict the productions);
the decoration labels without the kept set have run weight `1`. One run per derivation is not
claimed for the reach label or for a decorated skeleton. The annotation's run weight is computed
for derivations from `s` with a start law summing to one.

## Tags

finite-machine weighting, run weight, constraint automaton, reach label, decorated skeleton,
replicating annotation, size tilt
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace FiniteMachineWeighting

open ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Restricting a row to a kept set -/

section KeepScale

variable {ι : Type*}

open Classical in
/-- **The scale of a kept set**: `(Σ_{k ∈ A} q k)⁻¹` on `A` and `0` off it, so that `q i` times
it is `q` restricted to `A` and renormalised. JUNK VALUE: `0` everywhere where `Σ_{k ∈ A} q k = 0`.
-/
noncomputable def keepScale (q : ι → ℝ) (A : Finset ι) (i : ι) : ℝ :=
  if i ∈ A then (∑ k ∈ A, q k)⁻¹ else 0

theorem keepScale_nonneg {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (A : Finset ι) (i : ι) :
    0 ≤ keepScale q A i := by
  unfold keepScale
  split_ifs
  · exact inv_nonneg.2 (Finset.sum_nonneg fun k _ => hq k)
  · exact le_rfl

/-- `q i` times the scale of a kept set is the row restricted to the kept set and renormalised,
when the row has nonzero mass on the kept set (or `i` is outside it). -/
theorem mul_keepScale {q : ι → ℝ} {A : Finset ι} {i : ι} (h : i ∈ A → ∑ k ∈ A, q k ≠ 0) :
    q i * keepScale q A i = Laps.keepRow q A i := by
  unfold keepScale Laps.keepRow
  split_ifs with hi h0
  · exact absurd h0 (h hi)
  · rw [div_eq_mul_inv]
  · rw [mul_zero]

end KeepScale

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-! ### A constraint automaton at a start factor -/

omit [Nonempty Q] in
/-- **The weighting of a constraint automaton at a start factor** `g ≥ 0`: start weight `g(q)` at
the accepting states and `0` elsewhere, weight `1` at `(q, p, c)` when the automaton steps to `q`
from `c` at `p`, `0` otherwise. -/
def ofAutomatonAt (𝒜 : G.TreeAutomaton Q) (g : Q → ℝ) (hg : ∀ q, 0 ≤ g q) :
    G.FiniteMachineWeighting Q where
  start q := if q ∈ 𝒜.accepting then g q else 0
  start_nonneg q := by
    split_ifs
    exacts [hg q, le_rfl]
  weight R q p c := if 𝒜.step R p c = q then 1 else 0
  weight_nonneg R q p c := by
    split_ifs
    exacts [zero_le_one, le_rfl]

omit [DecidableEq V] [Fintype Q] [Nonempty Q] in
/-- At the constant factor `1` the weighting of an automaton at a factor is its `0/1`
weighting. -/
theorem ofAutomatonAt_one (𝒜 : G.TreeAutomaton Q) :
    ofAutomatonAt 𝒜 (fun _ => 1) (fun _ => zero_le_one) = ofAutomaton 𝒜 :=
  rfl

/-- The product table of an automaton's weighting at a start factor `g ≥ 0` is its transition-masked
table. -/
theorem productTable_ofAutomatonAt (𝒜 : G.TreeAutomaton Q) (g : Q → ℝ) (hg : ∀ q, 0 ≤ g q)
    (P : G.ProdFun) : (ofAutomatonAt 𝒜 g hg).productTable P = 𝒜.maskedTable P := by
  funext x e
  simp only [productTable, table, ofAutomatonAt, TreeAutomaton.maskedTable]
  split_ifs <;> simp

/-- **The run weight of an automaton at a factor**: for a start factor `g ≥ 0`, a derivation that
evaluates to the state `q` has run weight `g(q)` when `q` is accepting and `0` otherwise. -/
theorem runWeight_ofAutomatonAt (𝒜 : G.TreeAutomaton Q) (g : Q → ℝ)
    (hg : ∀ q, 0 ≤ g q) {R : V} {τ : G.Derivation R} {q : Q} (hq : 𝒜.evalState τ = some q) :
    (ofAutomatonAt 𝒜 g hg).runWeight τ = if q ∈ 𝒜.accepting then g q else 0 := by
  have h1 : τ.prob (fun _ _ => (1 : ℝ)) = 1 := by simp [Derivation.prob_eq]
  have ht : (ofAutomatonAt 𝒜 g hg).table = 𝒜.maskedTable fun _ _ => 1 := rfl
  simp only [runWeight, ht, 𝒜.fiberMass_maskedTable, h1, hq, Option.some.injEq]
  simp [ofAutomatonAt]

/-- **The total of an automaton at a factor**: on a grammar, for a start factor `g ≥ 0`, a proper
subcritical law `P` and `Q` nonempty, `Z = Σ_{q accepting} g(q)·P_𝒜(s, q)`, with `P_𝒜` the
evaluation probabilities. -/
theorem total_ofAutomatonAt (𝒜 : G.TreeAutomaton Q) (g : Q → ℝ)
    (hg : ∀ q, 0 ≤ g q) {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (s : V) :
    (ofAutomatonAt 𝒜 g hg).total P s =
      ENNReal.ofReal (∑ q ∈ 𝒜.accepting, g q * 𝒜.evalProb P s q) := by
  rw [total, productTable_ofAutomatonAt]
  simp_rw [𝒜.treeTotal_maskedTable hP hsub]
  rw [ENNReal.ofReal_sum_of_nonneg fun q _ =>
    mul_nonneg (hg q) (𝒜.zero_le_evalProb _ s q)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ 𝒜.accepting)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ 𝒜.accepting)) fun q hq => by
    simp [ofAutomatonAt, (Finset.mem_filter.1 hq).2], add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [ENNReal.ofReal_mul (hg q)]
  simp [ofAutomatonAt, hq]

/-- **The start law of an automaton at a factor is the automaton's start law at that factor**: on a
grammar, for a start factor `g ≥ 0`, a proper subcritical law `P` and `Q` nonempty, the start law
`α(q)·Z_q(s)/Z` of the weighting is `TreeAutomaton.startLaw s P g`. Here `α` is the start weight,
`Z_q(s)` is the tree total of the product table at the copy `⟨s, q⟩`, and `Z` is the total. -/
theorem startLaw_ofAutomatonAt (𝒜 : G.TreeAutomaton Q) (g : Q → ℝ)
    (hg : ∀ q, 0 ≤ g q) {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (s : V) : (ofAutomatonAt 𝒜 g hg).startLaw P s = 𝒜.startLaw s P g := by
  funext q
  rw [startLaw, total_ofAutomatonAt 𝒜 g hg hP hsub, productTable_ofAutomatonAt,
    𝒜.treeTotal_maskedTable hP hsub, 𝒜.startLaw_apply, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun q _ =>
      mul_nonneg (hg q) (𝒜.zero_le_evalProb _ s q)),
    ENNReal.toReal_ofReal (𝒜.zero_le_evalProb _ s q),
    ENNReal.toReal_ofReal ((ofAutomatonAt 𝒜 g hg).start_nonneg q)]
  simp only [ofAutomatonAt]
  rw [Finset.sum_congr rfl fun x _ => mul_comm (g x) (𝒜.evalProb P s x)]
  split_ifs <;> ring

/-! ### The reach label -/

section Reach

open Classical in
/-- **The weight of the reach label** at a law `P`, a target `R₀` and a budget `K`: at a copy
labelled `pending (i + 1)` where the reach row applies, the scale of the reach row's kept set
times the label factor of the uniform choice of the child that carries the label on; at every
other copy `1` when every child is `done` and `0` otherwise. -/
noncomputable def reachWeight (P : G.ProdFun) (R₀ : V) (K : ℕ) (R : V)
    (j : LabeledCopy.ReachLabel K) (p : G.Production R)
    (c : ValueTuple G (fun _ => LabeledCopy.ReachLabel K) p) : ℝ :=
  match j with
  | some i =>
    if R ≠ R₀ ∧ (LabeledCopy.reachKeptSet G R₀ R).Nonempty then
      keepScale (P R) (LabeledCopy.reachKeptSet G R₀ R) p *
        LabeledCopy.reachLabelFactor G R₀ i p c
    else if c = LabeledCopy.allDone G p then 1 else 0
  | none => if c = LabeledCopy.allDone G p then 1 else 0

theorem reachWeight_nonneg {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (R₀ : V) (K : ℕ) (R : V)
    (j : LabeledCopy.ReachLabel K) (p : G.Production R)
    (c : ValueTuple G (fun _ => LabeledCopy.ReachLabel K) p) : 0 ≤ reachWeight P R₀ K R j p c := by
  unfold reachWeight
  rcases j with _ | i
  · dsimp only
    split_ifs
    exacts [zero_le_one, le_rfl]
  · dsimp only
    split_ifs
    · refine mul_nonneg (keepScale_nonneg (hP R) _ _) ?_
      unfold LabeledCopy.reachLabelFactor
      positivity
    · exact zero_le_one
    · exact le_rfl

/-- **The weighting of the reach label** at a law `P ≥ 0`, a target `R₀`, a budget `K` and a
start `s`: the reach labels as states, start weight the point mass at the start label, weight
`reachWeight`. It is nondeterministic: the label is handed to one of several eligible children. -/
noncomputable def ofReach (P : G.ProdFun) (hP : ∀ R p, 0 ≤ P R p) (R₀ : V) (K : ℕ) (s : V) :
    G.FiniteMachineWeighting (LabeledCopy.ReachLabel K) where
  start := LabeledCopy.reachStartLaw s R₀ K
  start_nonneg := LabeledCopy.reachStartLaw_nonneg s R₀ K
  weight := reachWeight P R₀ K
  weight_nonneg := reachWeight_nonneg hP R₀ K

variable {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) {R₀ : V} {K : ℕ} {s : V}

/-- **The product table of the reach label is the reach table**, for a production function `P ≥ 0`
with nonzero mass on the reach row's kept set at every rule where a kept production exists (for
instance `P > 0`). -/
theorem productTable_ofReach
    (hK : ∀ R p, p ∈ LabeledCopy.reachKeptSet G R₀ R →
      ∑ k ∈ LabeledCopy.reachKeptSet G R₀ R, P R k ≠ 0) :
    (ofReach P hP R₀ K s).productTable P = LabeledCopy.reachTable G P R₀ K := by
  funext x e
  rcases x with ⟨R, j⟩
  rcases e with ⟨p, c⟩
  simp only [productTable, table, ofReach, reachWeight, LabeledCopy.reachTable,
    LabeledCopy.reachRow]
  rcases j with _ | i
  · dsimp only
    split_ifs <;> simp
  · dsimp only
    split_ifs
    · rw [← mul_assoc, mul_keepScale (hK R p)]
    · simp
    · simp

/-- **The run-sum identity of the reach label**: for a production function `P ≥ 0` with nonzero mass
on the reach row's kept set at every rule where a kept production exists, `P(τ)` times the run
weight of a derivation `τ` is the fibre mass of `τ` at the start label under the reach table, the
sum over the labellings of `τ` of the products of the reach rows. -/
theorem prob_mul_runWeight_ofReach
    (hK : ∀ R p, p ∈ LabeledCopy.reachKeptSet G R₀ R →
      ∑ k ∈ LabeledCopy.reachKeptSet G R₀ R, P R k ≠ 0) {R : V} (τ : G.Derivation R) :
    τ.prob P * (ofReach P hP R₀ K s).runWeight τ =
      fiberMass (LabeledCopy.reachTable G P R₀ K) τ (LabeledCopy.reachStartLabel s R₀ K) := by
  rw [← sum_start_mul_fiberMass_productTable, productTable_ofReach hP hK]
  simp [ofReach, LabeledCopy.reachStartLaw]

/-- **The total of the reach label is one**: for a proper subcritical law `P` with nonzero mass on
the reach row's kept set at every rule where a kept production exists. -/
theorem total_ofReach (hPp : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (hK : ∀ R p, p ∈ LabeledCopy.reachKeptSet G R₀ R →
      ∑ k ∈ LabeledCopy.reachKeptSet G R₀ R, P R k ≠ 0) :
    (ofReach P hPp.1 R₀ K s).total P s = 1 := by
  rw [total, productTable_ofReach hPp.1 hK]
  simp_rw [LabeledCopy.treeTotal_reachTable G hPp hsub R₀ K, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (ofReach P hPp.1 R₀ K s).start_nonneg a]
  change ENNReal.ofReal (∑ a, LabeledCopy.reachStartLaw s R₀ K a) = 1
  rw [LabeledCopy.sum_reachStartLaw, ENNReal.ofReal_one]

end Reach

/-! ### The decorated skeleton -/

section Decorated

variable (σ : Laps.DecoratedSkeleton G)

/-- **The weighting of a decorated skeleton** at a law `P ≥ 0` and a start `s`: the labels as
states, start weight the decorated skeleton's start law, and weight the scale of the kept set
times the label factor. -/
noncomputable def ofDecorated (P : G.ProdFun) (hP : ∀ R p, 0 ≤ P R p) (s : V) :
    G.FiniteMachineWeighting σ.Label where
  start := σ.startLaw s
  start_nonneg := σ.startLaw_nonneg s
  weight R j p c := keepScale (P R) (σ.keptSet R j) p * σ.labelFactor R j p c
  weight_nonneg R j p c :=
    mul_nonneg (keepScale_nonneg (hP R) _ _) (σ.labelFactor_nonneg R j p c)

variable {σ} {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) {s : V}

/-- **The product table of a decorated skeleton is its rows**, for a production function `P ≥ 0`
with nonzero mass on every kept set that keeps a production (for instance `P > 0`). -/
theorem productTable_ofDecorated
    (hK : ∀ R j p, p ∈ σ.keptSet R j → ∑ k ∈ σ.keptSet R j, P R k ≠ 0) :
    (ofDecorated σ P hP s).productTable P = σ.rows P := by
  funext x e
  simp only [productTable, table, ofDecorated, Laps.DecoratedSkeleton.rows]
  rw [← mul_assoc, mul_keepScale (hK x.1 x.2 e.1)]

/-- **The run-sum identity of a decorated skeleton**: for a production function `P ≥ 0` with nonzero
mass on every kept set that keeps a production, `P(τ)` times the run weight of a derivation `τ` is
the start law against the decoration sums of `τ`. -/
theorem prob_mul_runWeight_ofDecorated
    (hK : ∀ R j p, p ∈ σ.keptSet R j → ∑ k ∈ σ.keptSet R j, P R k ≠ 0) {R : V}
    (τ : G.Derivation R) :
    τ.prob P * (ofDecorated σ P hP s).runWeight τ =
      ∑ v, σ.startLaw s v * σ.decorationMass P τ v := by
  rw [← sum_start_mul_fiberMass_productTable, productTable_ofDecorated hP hK]
  simp_rw [Laps.DecoratedSkeleton.decorationMass_eq_fiberMass]
  rfl

/-- **The total of a decorated skeleton is one**: for a proper subcritical law `P` with nonzero mass
on every kept set that keeps a production. -/
theorem total_ofDecorated (hPp : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (hK : ∀ R j p, p ∈ σ.keptSet R j → ∑ k ∈ σ.keptSet R j, P R k ≠ 0) :
    (ofDecorated σ P hPp.1 s).total P s = 1 := by
  have hrows := Laps.DecoratedSkeleton.isProperLaw_rows (σ := σ) hPp.1
  have hZ : ∀ x, NamedLaw.treeTotal (G := σ.replicate) (σ.rows P) x = 1 := fun x => by
    rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hrows.1,
      tsum_ofReal_prob_eq_one hrows (Laps.DecoratedSkeleton.isSubcriticalLaw_rows hPp hsub)]
  rw [total, productTable_ofDecorated hPp.1 hK]
  simp_rw [hZ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => (ofDecorated σ P hPp.1 s).start_nonneg v]
  change ENNReal.ofReal (∑ v, σ.startLaw s v) = 1
  rw [σ.sum_startLaw s, ENNReal.ofReal_one]

variable (σ) in
/-- **The weighting of the decoration labels alone**: the labels as states, start weight the
decorated skeleton's start law, weight the label factor (no kept set). -/
noncomputable def ofDecorationLabels (s : V) : G.FiniteMachineWeighting σ.Label where
  start := σ.startLaw s
  start_nonneg := σ.startLaw_nonneg s
  weight R j p c := σ.labelFactor R j p c
  weight_nonneg := σ.labelFactor_nonneg

/-- **The decoration labels alone have run weight one** on every derivation: the label factors
are probability vectors, and so is the start law. -/
theorem runWeight_ofDecorationLabels {R : V} (τ : G.Derivation R) :
    (ofDecorationLabels σ s).runWeight τ = 1 := by
  have h : ∀ v, fiberMass (ofDecorationLabels σ s).table τ v = 1 := fun v => by
    rw [Laps.DecoratedSkeleton.fiberMass_eq_prob (P := fun _ _ => 1)
      (fun R j p c => (one_mul _).symm) τ v]
    simp [Derivation.prob_eq]
  simp only [runWeight, h, mul_one]
  exact σ.sum_startLaw s

end Decorated

/-! ### A replicating annotation -/

section Annotation

variable (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]

/-- **A value tuple read as a state tuple**: the child occurrence `⟨S, i⟩` gets the state
`⟨S, v ⟨S, i⟩⟩` of the sigma type of all values. -/
def annotationStates {R : V} {p : G.Production R} (v : ValueTuple G Φ p) :
    ValueTuple G (fun _ => Σ S, Φ S) p :=
  fun o => ⟨o.1, v o⟩

omit [DecidableEq V] [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] in
theorem annotationStates_injective {R : V} (p : G.Production R) :
    Function.Injective (annotationStates (G := G) Φ (p := p)) := fun _ _ h =>
  funext fun o => eq_of_heq (Sigma.mk.inj (congrFun h o)).2

open Classical in
/-- **The weighting of a replicating annotation** by value sets `Φ`, with start weights `π ≥ 0` on
the values of `s`: the states are the pairs `⟨R, j⟩` of a rule and one of its values; the start
weight is `π(j)` at `⟨s, j⟩` and `0` elsewhere; the weight of `(q, p, c)` at a rule `R` is `1/n_p`
when `q` is a value of `R` and `c` gives every child occurrence a value of its own rule, `n_p` the
number of value tuples of `p`, and `0` otherwise. -/
noncomputable def ofAnnotation (s : V) (π : Φ s → ℝ) (hπ : ∀ j, 0 ≤ π j) :
    G.FiniteMachineWeighting (Σ R, Φ R) where
  start q := ∑ j : Φ s, if q = ⟨s, j⟩ then π j else 0
  start_nonneg q := Finset.sum_nonneg fun j _ => by
    split_ifs
    exacts [hπ j, le_rfl]
  weight R q p c := if q.1 = R ∧ c ∈ Set.range (annotationStates (G := G) Φ (p := p)) then
    ((Fintype.card (ValueTuple G Φ p) : ℝ))⁻¹ else 0
  weight_nonneg R q p c := by
    split_ifs
    · positivity
    · exact le_rfl

variable {Φ} {s : V} {π : Φ s → ℝ} (hπ : ∀ j, 0 ≤ π j)

/-- The product table of an annotation's weighting at a production function `P`, at the copy of a
value of a rule `R` and a production `p` of `R` carrying values of the children's own rules, is
`P(p|R)/n_p`, with `n_p` the number of value tuples of `p`. The start weights `π ≥ 0` of the
weighting do not enter. -/
theorem productTable_ofAnnotation_apply (P : G.ProdFun) {R : V} (j : Φ R) (p : G.Production R)
    (v : ValueTuple G Φ p) :
    haveI : Nonempty (Σ R, Φ R) := ⟨⟨R, j⟩⟩
    (ofAnnotation Φ s π hπ).productTable P ⟨R, ⟨R, j⟩⟩ ⟨p, annotationStates Φ v⟩ =
      P R p / Fintype.card (ValueTuple G Φ p) := by
  simp [productTable, table, ofAnnotation, div_eq_mul_inv]

variable [∀ R, Nonempty (Φ R)]

/-- At a state that is a value of the rule, the fibre mass of every derivation under the
annotation's weight table is one, when every rule has a value. The start weights `π ≥ 0` of the
weighting do not enter. -/
theorem fiberMass_ofAnnotation {R : V} (τ : G.Derivation R) (q : Σ S, Φ S) (hq : q.1 = R) :
    haveI : Nonempty (Σ S, Φ S) := ⟨q⟩
    fiberMass (ofAnnotation Φ s π hπ).table τ q = 1 := by
  have : Nonempty (Σ S, Φ S) := ⟨q⟩
  suffices key : ∀ {R : V} (τ : G.Derivation R) (q : Σ S, Φ S), q.1 = R →
      fiberMass (ofAnnotation Φ s π hπ).table τ q = 1 from key τ q hq
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q hq
    rw [fiberMass.eq_1]
    have hn : (Fintype.card (ValueTuple G Φ p) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine (Fintype.sum_of_injective (annotationStates Φ) (annotationStates_injective Φ p)
      (fun _ => ((Fintype.card (ValueTuple G Φ p) : ℝ))⁻¹) _ ?_ ?_).symm.trans ?_
    · intro c hc
      simp only [table, ofAnnotation]
      rw [if_neg fun h => hc h.2, zero_mul]
    · intro v
      simp only [table, ofAnnotation]
      rw [if_pos ⟨hq, v, rfl⟩, Finset.prod_eq_one fun o _ => ih o.1 o.2 _ rfl, mul_one]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]

/-- **The run weight of an annotation is one**: for nonempty value sets and a start law `π`,
nonnegative and summing to one, every derivation from `s` has run weight `1`. -/
theorem runWeight_ofAnnotation (hπ1 : ∑ j, π j = 1) (τ : G.Derivation s) :
    haveI : Nonempty (Σ R, Φ R) := ⟨⟨s, Classical.arbitrary (Φ s)⟩⟩
    (ofAnnotation Φ s π hπ).runWeight τ = 1 := by
  have : Nonempty (Σ R, Φ R) := ⟨⟨s, Classical.arbitrary (Φ s)⟩⟩
  have hstart : ∀ q, (ofAnnotation (G := G) Φ s π hπ).start q =
      ∑ j : Φ s, if q = ⟨s, j⟩ then π j else 0 := fun _ => rfl
  simp_rw [runWeight, hstart, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [fun j : Φ s => fiberMass_ofAnnotation hπ τ ⟨s, j⟩ rfl, mul_one]
  exact hπ1

end Annotation

/-! ### The size tilt -/

/-- **The size tilt as a weighting**: one state, start weight `1`, and weight `x ≥ 0` at every
production. -/
def ofSizeTilt (x : ℝ) (hx : 0 ≤ x) : G.FiniteMachineWeighting Unit where
  start _ := 1
  start_nonneg _ := zero_le_one
  weight _ _ _ _ := x
  weight_nonneg _ _ _ _ := hx

/-- **The run weight of the size tilt** of weight `x ≥ 0` is `x` to the number of nodes. -/
theorem runWeight_ofSizeTilt (x : ℝ) (hx : 0 ≤ x) {R : V} (τ : G.Derivation R) :
    (ofSizeTilt (G := G) x hx).runWeight τ = x ^ DerivationLaw.nodeCount τ := by
  have h : ∀ {R : V} (τ : G.Derivation R),
      fiberMass (ofSizeTilt (G := G) x hx).table τ () = τ.prob fun _ _ => x := by
    intro R τ
    induction τ with
    | @node R p ch ih =>
      rw [fiberMass.eq_1, Derivation.prob_node, Fintype.sum_unique]
      exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun o _ => ih o.1 o.2)
  rw [runWeight, Fintype.sum_unique, h]
  simp only [ofSizeTilt, one_mul]
  rw [Derivation.prob_eq, Multiset.map_const',
    Multiset.prod_replicate, Derivation.card_uses]

/-- **A finite size-weighted total gives a finite total**: on a grammar every
derivation has at least one node, so `Σ_τ |τ|·P(τ)·W(τ) < ∞` gives `Z < ∞`, for `P ≥ 0`. -/
theorem total_ne_top_of_sizeTotal {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (M : G.FiniteMachineWeighting Q) {P : G.ProdFun}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p) {s : V}
    (hsize : ∑' (τ : G.Derivation s), (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ENNReal) *
      ENNReal.ofReal (PricedGrammars.Skeleton.Derivation.prob P τ * M.runWeight τ) ≠ ⊤) :
    M.total P s ≠ ⊤ := by
  rw [M.total_eq_tsum hP s]
  refine ne_top_of_le_ne_top hsize (ENNReal.tsum_le_tsum fun τ => ?_)
  exact le_mul_of_one_le_left' (by exact_mod_cast one_le_nodeCount τ)

/-- For `P ≥ 0`, `Z = 0` exactly when `P(τ)·W(τ) = 0` for every derivation `τ` from `s`. -/
theorem total_eq_zero_iff_forall {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (M : G.FiniteMachineWeighting Q) {P : G.ProdFun}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p) (s : V) :
    M.total P s = (0 : ENNReal) ↔
      ∀ (τ : G.Derivation s),
        PricedGrammars.Skeleton.Derivation.prob P τ * M.runWeight τ = (0 : ℝ) := by
  rw [M.total_eq_tsum hP s, ENNReal.tsum_eq_zero]
  refine forall_congr' fun τ => ?_
  rw [ENNReal.ofReal_eq_zero]
  exact ⟨fun h => le_antisymm h (mul_nonneg (Derivation.prob_nonneg hP τ) (M.runWeight_nonneg τ)),
    fun h => h.le⟩

end FiniteMachineWeighting

end Skeleton

end PricedGrammars

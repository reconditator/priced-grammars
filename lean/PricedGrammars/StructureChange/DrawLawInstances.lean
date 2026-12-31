/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.CounterAutomata
public import PricedGrammars.StructureChange.LabeledCopy
public import PricedGrammars.Sweep.Laps.DecoratedLaw

/-!
# Three draw laws on rooted labelled copies: the reach label, the production counter, the quota

Let `G` be a grammar with start `s` and `P` a law on `G`. This module builds three objects of the
drawing layer, each read on the rooted labelled copy `LabeledCopy.rootedCopy` (the replicating
duplication of `G` by a family of value sets, with a fresh root whose row is a start law).

* **The reach label** for a target rule `R₀` and a budget `K`: the labels are `pending k` for
  `1 ≤ k ≤ K` and `done`. At a copy labelled `pending k` of a rule `R ≠ R₀` from which `R₀` is
  reachable through a child, the row is the *reach row*: `P`'s row restricted to the productions
  with a child occurrence from which `R₀` is reachable, renormalised; one such occurrence, chosen
  uniformly among them, is labelled `pending (k − 1)` (`done` when `k = 1`) and every other child
  `done`. Everywhere else the row is `P`'s and every child is `done`. The start is labelled
  `pending K` when `K ≥ 1` and `s ≠ R₀`, `done` otherwise; the reach-label law is the draw law of
  these rows with the point mass at the start label as start law.
* **The production counter** for a production `p₀` and a cap `J`: the tree automaton whose state is
  the number of occurrences of `p₀` in the subtree, capped at `J`, with its *window* `[a, b]` as
  accepting set; and the *height window* `[a, b]`, the height automaton of bound `b` accepting the
  heights `a, …, b`.
* **The quota start law** for a frontier `J` and quotas `q` on the size classes: the draw law of the
  node counter's conditional table (`Skeleton.TreeAutomaton.conditionalTable`) with the start
  law `q`; and the class factor `q_k / P_𝒜(s, k)` that names it as a law of a size-class factor.

## Main definitions

* `LabeledCopy.ReachLabel K` — the reach labels, `Option (Fin K)`: `some i` is `pending (i + 1)`,
  `none` is `done`.
* `LabeledCopy.reachNext`, `LabeledCopy.reachStartLabel` — the label handed to the designated
  child, and the start label.
* `LabeledCopy.reachEligible`, `LabeledCopy.reachKeptSet` — the child occurrences from which the
  target is reachable, and the productions having one.
* `LabeledCopy.allDone`, `LabeledCopy.reachMark` — the child labels with every child `done`, and
  the child labels marking one occurrence.
* `LabeledCopy.reachLabelFactor` — the uniform choice of the marked occurrence, as a weight on the
  child labels.
* `LabeledCopy.IsReachActive`, `LabeledCopy.reachRow`, `LabeledCopy.reachTable` — where the
  reach row applies, the rows, and the weight table on the replicating duplication.
* `LabeledCopy.reachStartLaw`, `LabeledCopy.reachRootTable`, `LabeledCopy.reachLaw` — the point
  mass at the start label, the table completed at the root, and the reach-label law.
* `Skeleton.productionCounter`, `Skeleton.productionWindow`,
  `Skeleton.heightWindow` — the production counter, its window, and the height window.
* `LabeledCopy.quotaFactor`, `LabeledCopy.quotaRootTable`, `LabeledCopy.quotaLaw` — the class
  factor of quotas, the node counter's conditional table completed by the quotas, and the quota law.
* `ReachLabelWitness.graph` — the grammar `S → ⟨S⟩⟨S⟩ | ⟨R₀⟩ | a`, `R₀ → a`.

## Main results

None: this module defines objects only. Their theory (that the reach rows, the windows' conditional
tables and the quota table meet the hypotheses of the labelled-copy door, that the reach-label law
at budget `0` is `P`'s law, the occurrence bound, the windows' conditional laws and costs, the size
law and divergence of the quota law, and the witness) is not proved here.

## Modeling decisions

* **Labels.** `ReachLabel K` is `Option (Fin K)`, so it is finite, nonempty and has decidable
  equality by inference: `some i` stands for `pending (i + 1)` and `none` for `done`.
* **Reachability** is `Skeleton.Reach` (reflexive): an occurrence of `R₀` itself is eligible.
  The eligible children are child *occurrences* (`Σ S, Fin (G.mult R p S)`), so two references to
  the same rule are two candidates.
* **The uniform choice.** `reachLabelFactor` gives the child labels `c` the weight
  `#{eligible o : c = reachMark (reachNext i) o} / #eligible`; summed over `c` it is one where some
  occurrence is eligible (`LabeledCopy.sum_reachLabelFactor_mul` at the constant `1`), and it is
  then the law of the labels when one eligible occurrence is drawn uniformly and marked. At `k = 1`
  every mark is `allDone`, which then carries the weight one.
* **Where the reach row applies** (`IsReachActive`): a copy labelled `pending k` of a rule `R ≠ R₀`
  with a nonempty kept set. A pending copy of a rule from which `R₀` is not reachable through a
  child carries `P`'s row with every child `done`; such a copy is reached from the root only at the
  start, when `R₀` is not reachable from `s`. The renormalised row is `Laps.keepRow`, whose value on
  an empty or zero-mass kept set is never used under a strictly positive `P`.
* **Start law.** `reachStartLaw` is the point mass at `reachStartLabel`; of the root's
  productions (one per start label) only the one towards that label then has positive weight.
* **Windows.** Both windows are `Skeleton.TreeAutomaton.keepAccepting` of an automaton: the
  production counter accepts every state, so its window accepts `a ≤ q ≤ b`; the height automaton of
  bound `b` accepts the indices `i < b` (heights `i + 1 ≤ b`), and the window keeps `a ≤ i + 1`. At
  the cap the counter state `J` reads "at least `J` occurrences", so a window with `b ≥ J` accepts
  every count from `a` on.
* **Quotas.** The classes are the states `Fin J` of `Skeleton.nodeCounter` (index `i` the
  class `i + 1`), and `q : Fin J → ℝ` is the start law itself. `quotaFactor` is indexed by the
  class number `k ∈ ℕ`: `q_{k−1} / P_𝒜(s, k − 1)` for `1 ≤ k ≤ J` and `0` elsewhere; on a class of
  zero base mass it is `0` by the field convention `x / 0 = 0` (rather than `1`: the value there
  does not affect a law of a size-class factor, and `0` keeps it nonnegative and makes
  `quotaFactor k · P_𝒜(s, k − 1) = q_{k−1}` hold on every class whenever `q` vanishes off the
  classes of positive base mass, without a case split).
* **Draw laws** take the formation of the live part (the root derives within the productions of
  positive weight) and properness of its named law as arguments, as `LabeledCopy.drawLaw` does.
  Nothing is installed: each draw law is a law the drawing layer draws from, the push-forward
  under forgetting of the named law of its table.

## Scope

Definitions only. The quota law is defined in its draw-law form; its identification with the law
of the size-class factor `quotaFactor` (`ClassInvariantLaw.factorLaw` at the truncated size) is a
theorem not proved here. The windows' conditional laws are those of the constraint automata they
are; nothing about them is proved here. The witness grammar carries cost `0` on every production
and no law; its claims are not proved here.

## Tags

draw law, labelled copy, reach label, production counter, height window, quota, quota draw
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PricedGrammars

namespace LabeledCopy

open Skeleton ReplicatingDuplication

/-! ### The reach label -/

/-- **The reach labels** with budget `K`: `some i` is the label `pending (i + 1)` (so the pending
labels are `pending 1, …, pending K`), `none` is the label `done`. -/
abbrev ReachLabel (K : ℕ) : Type := Option (Fin K)

/-- **The label handed to the designated child** of a node labelled `pending (i + 1)`:
`pending i` when `i ≥ 1`, `done` when `i = 0`. -/
def reachNext {K : ℕ} (i : Fin K) : ReachLabel K :=
  if h : (i : ℕ) = 0 then none else some ⟨(i : ℕ) - 1, by omega⟩

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The start label** for a start `s`, a target `R₀` and a budget `K`: `pending K` when `K ≥ 1`
and `s ≠ R₀`, `done` otherwise. -/
def reachStartLabel (s R₀ : V) (K : ℕ) : ReachLabel K :=
  if h : 0 < K ∧ s ≠ R₀ then some ⟨K - 1, by omega⟩ else none

open Classical in
/-- **The eligible child occurrences** of a production `p`: those whose rule reaches the target
`R₀` (reflexively). -/
noncomputable def reachEligible (R₀ : V) {R : V} (p : G.Production R) :
    Finset (Σ S : V, Fin (G.mult R p S)) :=
  Finset.univ.filter fun o => G.Reach o.1 R₀

open Classical in
/-- **The kept set of the reach row** at a rule `R`: the productions with an eligible child
occurrence, i.e. with a child from which `R₀` is reachable. -/
noncomputable def reachKeptSet (R₀ R : V) : Finset (G.Production R) :=
  Finset.univ.filter fun p => (reachEligible G R₀ p).Nonempty

/-- **The child labels with every child `done`.** -/
def allDone {K : ℕ} {R : V} (p : G.Production R) : ValueTuple G (fun _ => ReachLabel K) p :=
  fun _ => none

/-- **The child labels marking one occurrence** `o` with the label `ℓ`, every other child
`done`. -/
def reachMark {K : ℕ} {R : V} {p : G.Production R} (ℓ : ReachLabel K)
    (o : Σ S : V, Fin (G.mult R p S)) : ValueTuple G (fun _ => ReachLabel K) p :=
  fun o' => if o' = o then ℓ else none

open Classical in
/-- **The label factor of the reach row** at a node labelled `pending (i + 1)`: the weight of the
child labels `c` when one eligible occurrence is drawn uniformly and marked with `reachNext i`,
i.e. the number of eligible occurrences whose mark is `c`, over the number of eligible
occurrences. JUNK VALUE: `0` where no occurrence is eligible. -/
noncomputable def reachLabelFactor (R₀ : V) {K : ℕ} (i : Fin K) {R : V} (p : G.Production R)
    (c : ValueTuple G (fun _ => ReachLabel K) p) : ℝ :=
  (((reachEligible G R₀ p).card : ℝ))⁻¹ *
    ((reachEligible G R₀ p).filter fun o => c = reachMark G (reachNext i) o).card

/-- **The copies where the reach row applies**: a copy `⟨R, j⟩` labelled `pending` whose rule is
not the target and has a production with a child from which the target is reachable. -/
def IsReachActive (R₀ : V) {K : ℕ} (R : V) (j : ReachLabel K) : Prop :=
  j.isSome ∧ R ≠ R₀ ∧ (reachKeptSet G R₀ R).Nonempty

open Classical in
/-- **The reach rows** of a law `P`: at a copy `⟨R, pending (i + 1)⟩` where the reach row applies,
the production `⟨p, c⟩` gets `P`'s row restricted to the kept set and renormalised, times the label
factor of the uniform choice; at every other copy it gets `P(p|R)` when every child is `done` and
`0` otherwise. -/
noncomputable def reachRow (P : G.ProdFun) (R₀ : V) {K : ℕ} (R : V) (j : ReachLabel K)
    (p : G.Production R) (c : ValueTuple G (fun _ => ReachLabel K) p) : ℝ :=
  match j with
  | some i =>
    if R ≠ R₀ ∧ (reachKeptSet G R₀ R).Nonempty then
      Laps.keepRow (P R) (reachKeptSet G R₀ R) p * reachLabelFactor G R₀ i p c
    else if c = allDone G p then P R p else 0
  | none => if c = allDone G p then P R p else 0

/-- **The reach table** of a law `P` with target `R₀` and budget `K`: the reach rows as a weight
table on the replicating duplication of `G` by the reach labels. -/
noncomputable def reachTable (P : G.ProdFun) (R₀ : V) (K : ℕ) :
    (replicateGraph G fun _ => ReachLabel K).ProdFun :=
  fun x e => reachRow G P R₀ x.1 x.2 e.1 e.2

/-- **The start law of the reach label**: the point mass at the start label. -/
noncomputable def reachStartLaw (s R₀ : V) (K : ℕ) (a : ReachLabel K) : ℝ :=
  if a = reachStartLabel s R₀ K then 1 else 0

/-- **The reach table completed at the root**: the weight table on the rooted labelled copy by the
reach labels whose root row is the point mass at the start label. -/
noncomputable abbrev reachRootTable (P : G.ProdFun) (s R₀ : V) (K : ℕ) :
    (rootedCopy G (fun _ => ReachLabel K) s).ProdFun :=
  rootTable G (fun _ => ReachLabel K) s (reachStartLaw s R₀ K) (reachTable G P R₀ K)

/-- **The reach-label law** `P^{R₀,K}` on the derivations of `G` from `s`: the draw law of the
reach table completed by the point mass at the start label. The live part is formed (`hr`: the
root derives within the productions of positive weight) and its named law is assumed proper (both
arguments, as for `drawLaw`). -/
noncomputable def reachLaw (P : G.ProdFun) (s R₀ : V) (K : ℕ)
    (hr : (rootedCopy G (fun _ => ReachLabel K) s).IsMaskProductive
      ((rootedCopy G (fun _ => ReachLabel K) s).supportMask (reachRootTable G P s R₀ K)) none)
    (hQ : (livePart G (fun _ => ReachLabel K) s (reachRootTable G P s R₀ K) hr).IsProperLaw
      (liveRows G (fun _ => ReachLabel K) s (reachRootTable G P s R₀ K) hr)) :
    Measure (G.Derivation s) :=
  drawLaw G (fun _ => ReachLabel K) s (reachRootTable G P s R₀ K) hr hQ

/-! ### The quota start law -/

/-- **The class factor of quotas** `q` at a frontier `J`, indexed by the class number `k`:
`q_{k−1} / P_𝒜(s, k − 1)` for `1 ≤ k ≤ J` (`P_𝒜` the evaluation probabilities of the node counter at
a law `P`, `s` the start, index `k − 1` the class `k`), `0` on a class of zero base mass (by
`x / 0 = 0`) and `0` off the classes. -/
noncomputable def quotaFactor (P : G.ProdFun) (s : V) (J : ℕ) [NeZero J] (q : Fin J → ℝ)
    (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ J then
    q ⟨k - 1, by omega⟩ / (G.nodeCounter J).evalProb P s ⟨k - 1, by omega⟩
  else 0

/-- **The quota table**: the node counter's conditional table of a law `P` (the counter skeleton's
conditional rows), completed at the root by the quotas `q` as start law. -/
noncomputable abbrev quotaRootTable (P : G.ProdFun) (s : V) (J : ℕ) [NeZero J] (q : Fin J → ℝ) :
    (rootedCopy G (fun _ => Fin J) s).ProdFun :=
  rootTable G (fun _ => Fin J) s q ((G.nodeCounter J).conditionalTable P)

/-- **The quota law** with quotas `q` at a frontier `J`: the draw law of the node counter's
conditional table of a law `P` with the start law `q` on the size classes. The live part is assumed
formed and its named law proper (both arguments, as for `drawLaw`). A quota draw of `N`
derivations is `N` independent draws from it. Its identification with the law of the size-class
factor `quotaFactor` is not part of the definition. -/
noncomputable def quotaLaw (P : G.ProdFun) (s : V) (J : ℕ) [NeZero J] (q : Fin J → ℝ)
    (hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
      ((rootedCopy G (fun _ => Fin J) s).supportMask (quotaRootTable G P s J q)) none)
    (hQ : (livePart G (fun _ => Fin J) s (quotaRootTable G P s J q) hr).IsProperLaw
      (liveRows G (fun _ => Fin J) s (quotaRootTable G P s J q) hr)) :
    Measure (G.Derivation s) :=
  drawLaw G (fun _ => Fin J) s (quotaRootTable G P s J q) hr hQ

end LabeledCopy

namespace Skeleton

variable {V : Type} [Fintype V] (G : Skeleton V)

/-! ### The production counter and the windows -/

open Classical in
/-- **The production counter** of a production `p₀` of `R₀` capped at `J`: the states
`0, …, J`; at a production `p` whose references carry the states `c_x` the state is
`min(J, [p = p₀] + Σ_x c_x)`, the number of occurrences of `p₀` in the subtree capped at `J`. Every
state is accepting. -/
noncomputable def productionCounter {R₀ : V} (p₀ : G.Production R₀) (J : ℕ) :
    G.TreeAutomaton (Fin (J + 1)) where
  step R p c := ⟨min J ((if (⟨R, p⟩ : Σ R : V, G.Production R) = ⟨R₀, p₀⟩ then 1 else 0) +
    ∑ x, (c x : ℕ)), by omega⟩
  accepting := Finset.univ

/-- **The window `[a, b]` of the production counter**: the production counter of a production `p₀`
capped at `J`, accepting the counts `a ≤ q ≤ b` (the top state `J` read as "at least `J`"). -/
noncomputable def productionWindow {R₀ : V} (p₀ : G.Production R₀) (J a b : ℕ) :
    G.TreeAutomaton (Fin (J + 1)) :=
  (G.productionCounter p₀ J).keepAccepting
    (Finset.univ.filter fun q => a ≤ (q : ℕ) ∧ (q : ℕ) ≤ b)

/-- **The height window `[a, b]`**: the height automaton of bound `b` accepting the heights
`a, …, b` (the indices `i` with `a ≤ i + 1` and `i < b`). -/
def heightWindow (a b : ℕ) : G.TreeAutomaton (Fin (b + 1)) :=
  (G.heightAutomaton b).keepAccepting (Finset.univ.filter fun i => a ≤ (i : ℕ) + 1)

end Skeleton

namespace ReachLabelWitness

/-- **The witness grammar** `S → ⟨S⟩⟨S⟩ | ⟨R₀⟩ | a`, `R₀ → a`, on the rules `Bool` (`true` is `S`,
`false` is `R₀`): the productions of `S` are `Fin 3` (`0` the binary production, `1` the reference
to `R₀`, `2` the terminal), the one production of `R₀` is terminal; every cost is `0`. With the
start `S` and the target `R₀`, at every pricing output of an admissible charge and a share vector,
the reach-label law at budget two is not a conditional of the base law
(`ReachLabelWitness.reachLaw_two_not_cond`), and at budget one it is one: the base given a root
production other than the terminal (`ReachLabelWitness.reachLaw_one_eq_cond`). -/
def graph : Skeleton Bool where
  Production R := Fin (if R then 3 else 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R then (if (p : ℕ) = 0 then (if S then 2 else 0)
      else if (p : ℕ) = 1 then (if S then 0 else 1) else 0)
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

end ReachLabelWitness

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LabeledCopy
public import PricedGrammars.Countable.NarrowPart
public import PricedGrammars.Countable.StayRow
public import PricedGrammars.Countable.ThinnedSkeleton
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.NarrowPartIso
import PricedGrammars.Countable.ValueRefinement

/-!
# Laps' decorated copy with an unbounded count of laps

Fix, for a countable skeleton `G`, a *setting*: for every component a *minimum* `L_C` and a
positive *width* `W_C`, and a *switch*. A derivation is drawn top-down carrying on every node a
*label* `(ℓ, b)`: a *remaining count* `ℓ ∈ ℕ`, read at a rule on a cycle, and a *reach bit* `b`,
read at a rule on no cycle. The label transitions are those of Laps:

* **entry** — a child outside its parent's component draws its count uniformly from
  `{L_C, …, L_C + W_C − 1}` when it lies on a cycle (count `0` otherwise);
* **forced stay** — at a node with `ℓ > 0` of an exit rule on a cycle the row is the stay row
  (`CountableSkeleton.stayRow`); one in-component child, the continuation, receives `ℓ − 1`, every
  other in-component child a uniform count below `ℓ`;
* **nothing to force** — at a node with `ℓ > 0` of an exit-free rule the row is the caller's; the
  continuation receives `ℓ`, the others a uniform count below `ℓ`;
* **spent** — at `ℓ = 0` the row is the caller's and every in-component child receives `0`;
* **reach a component** — at a node with the bit of a rule on no cycle, the row is the caller's
  conditioned on the productions with a child from which a rule on a cycle is reachable, and the bit
  passes to one such child.

The count is unbounded: the labels are `ℕ × Bool` at every rule, and the *decorated table* is a
weight table on the rooted labelled copy of `G` by these labels (the row the node chooses by, the
stay row at a forced stay, times the mass the label transitions give the child labels). Its
productions of nonzero weight are the *allowed* productions, and its live part is the *decorated
skeleton*. The *forced law* is the image under forgetting the labels: it gives a derivation `τ` of
`G` the sum, over the decorations of `τ`, of their decorated masses.

## Main definitions

* `CountableSkeleton.IsCyclicRule`, `CountableSkeleton.ReachesCyclic` — a rule on a cycle; a rule
  from which a rule on a cycle is reachable.
* `CountableSkeleton.Laps.DecoratedSkeleton` — a setting: minimum, positive width, switch.
* `CountableSkeleton.Laps.labelWindow` — the uniform weight on a window of counts with a fixed bit.
* `CountableSkeleton.Laps.DecoratedSkeleton.entryFactor`,
  `CountableSkeleton.Laps.DecoratedSkeleton.occFactor`,
  `CountableSkeleton.Laps.DecoratedSkeleton.designations`,
  `CountableSkeleton.Laps.DecoratedSkeleton.labelFactor` — the label transitions.
* `CountableSkeleton.Laps.DecoratedSkeleton.keptRow` — the row a labelled node chooses by.
* `CountableSkeleton.Laps.DecoratedSkeleton.startLaw` — the law of the start label.
* `CountableSkeleton.Laps.DecoratedSkeleton.table` — the decorated table on the rooted labelled
  copy.
* `CountableSkeleton.Laps.DecoratedSkeleton.decoratedLaw` — the decorated table as a law on the
  copy, where every exit rule on a cycle has stays of positive mass.
* `CountableSkeleton.Laps.DecoratedSkeleton.decoratedSkeleton` — the live part of the table.
* `CountableSkeleton.Laps.DecoratedSkeleton.forcedLaw` — the forced law on `Der(s)`.

## Main results

* `CountableSkeleton.Laps.tsum_labelWindow`,
  `CountableSkeleton.Laps.DecoratedSkeleton.tsum_labelFactor` — every window of positive width,
  and every label factor, sums to one.
* `CountableSkeleton.Laps.DecoratedSkeleton.tsum_keptRow` — for a law `P` whose exit rules on a
  cycle have stays of positive mass, every kept row sums to one.
* `CountableSkeleton.Laps.DecoratedSkeleton.decoratedLaw_rows` — the decorated law's rows are the
  table.
* `CountableSkeleton.Laps.DecoratedSkeleton.count_le_of_table_ne_zero` — along a production of
  nonzero weight no in-component child's count exceeds its parent's.
* `CountableSkeleton.Laps.DecoratedSkeleton.isClassWF_decoratedSkeleton` — on a skeleton in class WF
  (every finite skeleton), where the live part is formed and drops nothing, the decorated skeleton
  is in class WF at an unbounded count.
* `CountableSkeleton.Laps.DecoratedSkeleton.isClassWF_decoratedSkeleton_narrowPart` — on a
  skeleton in class WF, wherever the root's tree total of the decorated table is nonzero, the
  narrowed part of the decorated table from the root is in class WF (no hypothesis on other copies).
* `CountableSkeleton.Laps.DecoratedSkeleton.forcedLaw_eq_tsum_forget` — the forced law is the
  image of the decorated table under forgetting the labels.
* `CountableSkeleton.Laps.DecoratedSkeleton.tsum_forcedLaw`,
  `CountableSkeleton.Laps.DecoratedSkeleton.tsum_forcedLaw_mul_nodeCount_add` — its total mass is
  the tree total of the table at the root, and its node-count sum plus that total is the table's
  node-count sum from the root.
* `CountableSkeleton.Laps.DecoratedSkeleton.fiberMass_spent` — the fall-back: where every entry
  window is the single label `(0, false)`, a node with label `(0, false)` carries the caller's mass.
* `CountableSkeleton.Laps.DecoratedSkeleton.forcedLaw_spentSetting` — at minimum `0`, width `1` and
  switch off the forced law is the caller's derivation mass.

## Modeling decisions

* **Rules on a cycle.** A rule is on a cycle when it has a stay (`CountableSkeleton.IsStay`); the
  in-component children of a node are the children in its rule's component
  (`CountableSkeleton.component`). The ranges are indexed by `CountableSkeleton.Component`, so a
  setting gives every component a range; a component of rules on no cycle reads none of it.
* **One label type, unbounded.** Every rule carries labels `ℕ × Bool`; a rule on a cycle reads the
  count and a rule on no cycle the bit. A count of any size is a label, so no cap is imposed and the
  copy has countably many copies of every rule; the inert half of a label changes no row.
* **The designated child is summed, not recorded.** A production of the copy is a production of `G`
  with a label at every reference; its label factor averages, over the designations (the possible
  continuations, or the possible receivers of the bit), the product of the per-child factors.
* **Rows.** The forced stay reads `CountableSkeleton.stayRow` of the caller's row function; the
  reach row conditions the caller's row on its reach candidates where they carry mass and is the
  caller's row otherwise (the reach bit then has no effect). Nothing is formed from a law: the
  decorated table names the law of the labelled derivations, and the forced law is read through
  forgetting (a sum over decorations).
* **Junk conventions.** At a stay mass `0` the stay row is the zero row (the decorated law needs
  stays of positive mass at exit rules on a cycle, a hypothesis); `labelWindow` of width `0` is the
  zero weight (never reached: every width used is positive).

## Scope

* The finite decorated skeleton `PricedGrammars.Laps.DecoratedSkeleton.skeleton` (its labels are
  capped at the largest count) is not identified as a skeleton with the instance of this copy at a
  finite skeleton; the rows, the table and the masses of the two are joined, under a kept-mass
  hypothesis, in another module (`PricedGrammars/Countable/FiniteSkeletonLaps.lean`).
* Class WF of the decorated skeleton is proved on a skeleton in class WF where the part is formed
  and drops nothing (`h0`, by `CountableSkeleton.h0_iff`); without that hypothesis it is proved for
  the narrowed part, which is not identified here with the decorated skeleton; finiteness of the
  forced law's expected size is not claimed: on a countable skeleton it can fail
  (`PricedGrammars/Witness/CountableLapsInfiniteSizeWitness.lean`), and finishing is not proved in
  general.

## Tags

Laps, decorated skeleton, forced stay, remaining count, labelled copy, forced law, class WF
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} (G : CountableSkeleton.{u, v} V)

/-- **A rule on a cycle**: a rule with a stay, i.e. a production referencing a rule that reaches
back. -/
def IsCyclicRule (R : V) : Prop := ∃ p : G.Production R, G.IsStay p

/-- A rule **reaches a cycle** when some rule on a cycle is reachable from it. -/
def ReachesCyclic (S : V) : Prop := ∃ T, G.Reach S T ∧ G.IsCyclicRule T

namespace Laps

/-- **A setting of Laps** on a countable skeleton: a minimum and a positive width for every
component, and the switch of the reach bit at the start. -/
structure DecoratedSkeleton where
  /-- The minimum `L_C` of a component. -/
  minimum : G.Component → ℕ
  /-- The width `W_C` of a component. -/
  width : G.Component → ℕ
  /-- Every width is positive. -/
  width_pos : ∀ C, 0 < width C
  /-- The switch: whether a start on no cycle carries the reach bit. -/
  switch : Bool

/-- **A label**: a remaining count and a reach bit. -/
abbrev Label : Type := ℕ × Bool

/-- **The uniform weight on a window of counts with a fixed bit**: `1/w` at the labels `(m, b)` with
`a ≤ m < a + w`, and `0` elsewhere. -/
def labelWindow (b : Bool) (a w : ℕ) (v : Label) : ℝ≥0∞ :=
  if v.2 = b ∧ a ≤ v.1 ∧ v.1 < a + w then (w : ℝ≥0∞)⁻¹ else 0

/-- **A window of positive width sums to one.** -/
theorem tsum_labelWindow (b : Bool) {a w : ℕ} (hw : 0 < w) : ∑' v, labelWindow b a w v = 1 := by
  classical
  rw [tsum_eq_sum (s := Finset.Ico a (a + w) ×ˢ {b}) fun v hv => ?_]
  · rw [Finset.sum_congr rfl fun v hv => ?_, Finset.sum_const, Finset.card_product,
      Nat.card_Ico, Finset.card_singleton, mul_one, Nat.add_sub_cancel_left, nsmul_eq_mul]
    · exact ENNReal.mul_inv_cancel (by exact_mod_cast hw.ne') (ENNReal.natCast_ne_top w)
    · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at hv
      exact if_pos ⟨hv.2, hv.1⟩
  · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at hv
    exact if_neg fun h => hv ⟨h.2, h.1⟩

/-- A window of width one is the point mass at its label. -/
theorem labelWindow_one (b : Bool) (a : ℕ) (v : Label) :
    labelWindow b a 1 v = if v = (a, b) then 1 else 0 := by
  unfold labelWindow
  by_cases h : v = (a, b)
  · subst h
    simp
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h (Prod.ext (by omega) h1)

theorem labelWindow_ne_zero {b : Bool} {a w : ℕ} {v : Label} (h : labelWindow b a w v ≠ 0) :
    v.2 = b ∧ a ≤ v.1 ∧ v.1 < a + w := by
  unfold labelWindow at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

namespace DecoratedSkeleton

variable {G} (σ : DecoratedSkeleton G)

open Classical in
/-- The minimum of the component of a rule on a cycle; `0` at a rule on no cycle. -/
def entryMin (S : V) : ℕ := if G.IsCyclicRule S then σ.minimum (G.toComponent S) else 0

open Classical in
/-- The width of the component of a rule on a cycle; `1` at a rule on no cycle. -/
def entryWidth (S : V) : ℕ := if G.IsCyclicRule S then σ.width (G.toComponent S) else 1

theorem entryWidth_pos (S : V) : 0 < σ.entryWidth S := by
  unfold entryWidth
  split_ifs
  · exact σ.width_pos _
  · exact Nat.one_pos

/-- **The entry factor** of a child of rule `S` entering from outside its component: uniform on
`{L_C, …, L_C + W_C − 1}` with the bit off at a rule on a cycle; the label `(0, false)`
otherwise. -/
def entryFactor (S : V) (v : Label) : ℝ≥0∞ := labelWindow false (σ.entryMin S) (σ.entryWidth S) v

open Classical in
/-- The count a continuation receives below a node of rule `R` with label `j` of count `ℓ`: `ℓ − 1`
at an exit rule (`0` at `ℓ = 0`), `ℓ` otherwise. -/
def target (R : V) (j : Label) : ℕ := if G.IsExitRule R then j.1 - 1 else j.1

theorem target_le (R : V) (j : Label) : target (G := G) R j ≤ j.1 := by
  unfold target
  split_ifs <;> omega

open Classical in
/-- **The label factor of one child occurrence** `o` of a production of a node `⟨R, j⟩`, `ℓ` the
count of `j`, given the designated child `d`: at a rule on no cycle, the designated child, when on
no cycle, receives the bit and every other child enters; at a rule on a cycle, an in-component child
receives `0` at `ℓ = 0`, the target count when designated, and a uniform count below `ℓ` otherwise;
a child outside the component enters. -/
def occFactor (R : V) (j : Label) {p : G.Production R} (d : Option (ChildRef G p))
    (o : ChildRef G p) (v : Label) : ℝ≥0∞ :=
  if ¬ G.IsCyclicRule R then
    if d = some o ∧ ¬ G.IsCyclicRule o.1.1 then labelWindow true 0 1 v
    else σ.entryFactor o.1.1 v
  else if o.1.1 ∈ G.component R then
    if j.1 = 0 then labelWindow false 0 1 v
    else if d = some o then labelWindow false (target (G := G) R j) 1 v
    else labelWindow false 0 j.1 v
  else σ.entryFactor o.1.1 v

/-- A child occurrence that **may be designated**: at a node with the bit of a rule on no cycle, a
child that reaches a cycle; at a node with count `ℓ > 0` of a rule on a cycle, an in-component
child. -/
def IsDesignable (R : V) (j : Label) {p : G.Production R} (o : ChildRef G p) : Prop :=
  (¬ G.IsCyclicRule R ∧ j.2 = true ∧ G.ReachesCyclic o.1.1) ∨
    (G.IsCyclicRule R ∧ j.1 ≠ 0 ∧ o.1.1 ∈ G.component R)

open Classical in
/-- **The designations** of a production at a node: its designable child occurrences, or `{none}`
when there is none. -/
def designations (R : V) (j : Label) (p : G.Production R) : Finset (Option (ChildRef G p)) :=
  if (Finset.univ.filter fun o : ChildRef G p => IsDesignable R j o).Nonempty then
    (Finset.univ.filter fun o : ChildRef G p => IsDesignable R j o).image some
  else {none}

theorem designations_nonempty (R : V) (j : Label) (p : G.Production R) :
    (designations R j p).Nonempty := by
  classical
  unfold designations
  split_ifs with h
  · exact h.image _
  · exact Finset.singleton_nonempty _

theorem mem_designations_some {R : V} {j : Label} {p : G.Production R} {o : ChildRef G p} :
    some o ∈ designations R j p ↔ IsDesignable R j o := by
  classical
  unfold designations
  split_ifs with h
  · simp
  · simp only [Finset.mem_singleton, reduceCtorEq, false_iff]
    exact fun ho => h ⟨o, by simpa using ho⟩

theorem none_mem_designations {R : V} {j : Label} {p : G.Production R}
    (h : ∀ o : ChildRef G p, ¬ IsDesignable R j o) : none ∈ designations R j p := by
  classical
  unfold designations
  rw [if_neg]
  · exact Finset.mem_singleton_self _
  · rintro ⟨o, ho⟩
    exact h o (Finset.mem_filter.mp ho).2

theorem eq_none_of_mem_designations {R : V} {j : Label} {p : G.Production R}
    (h : ∀ o : ChildRef G p, ¬ IsDesignable R j o) {d : Option (ChildRef G p)}
    (hd : d ∈ designations R j p) : d = none := by
  rcases d with _ | o
  · rfl
  · exact absurd (mem_designations_some.mp hd) (h o)

theorem designations_eq_singleton_none {R : V} {j : Label} {p : G.Production R}
    (h : ∀ o : ChildRef G p, ¬ IsDesignable R j o) : designations R j p = {none} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨none_mem_designations h,
    fun _ hd => eq_none_of_mem_designations h hd⟩

/-- **The label factor** of a production `p` with child labels `c` at a node `⟨R, j⟩`: the average,
over the designations, of the product over the child occurrences of the occurrence factors. -/
def labelFactor (R : V) (j : Label) (p : G.Production R)
    (c : LabeledCopy.ValueTuple G (fun _ => Label) p) : ℝ≥0∞ :=
  ((designations R j p).card : ℝ≥0∞)⁻¹ * ∑ d ∈ designations R j p, ∏ o, σ.occFactor R j d o (c o)

/-- **Every occurrence factor sums to one** over the labels. -/
theorem tsum_occFactor (R : V) (j : Label) {p : G.Production R} (d : Option (ChildRef G p))
    (o : ChildRef G p) : ∑' v, σ.occFactor R j d o v = 1 := by
  have hent : ∑' v, σ.entryFactor o.1.1 v = 1 := tsum_labelWindow _ (σ.entryWidth_pos _)
  unfold occFactor
  split_ifs with h1 h2 h3 h4 h5
  all_goals first
    | exact hent
    | exact tsum_labelWindow _ Nat.one_pos
    | exact tsum_labelWindow _ (Nat.pos_of_ne_zero (by assumption))

/-- **The label factors of a production sum to one** over its child labels. -/
theorem tsum_labelFactor (R : V) (j : Label) (p : G.Production R) :
    ∑' c, σ.labelFactor R j p c = 1 := by
  unfold labelFactor
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have hd : ∀ d ∈ designations R j p,
      ∑' c : LabeledCopy.ValueTuple G (fun _ => Label) p, ∏ o, σ.occFactor R j d o (c o) = 1 := by
    intro d _
    rw [ENNReal.tsum_pi_prod (fun o v => σ.occFactor R j d o v)]
    exact Finset.prod_eq_one fun o _ => σ.tsum_occFactor R j d o
  rw [Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : ((designations R j p).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (designations_nonempty R j p).card_pos.ne'
  exact ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)

/-! ### Productions with one reference -/

omit σ in
/-- On a production whose reference multiset is one reference to `S₀`, a product over its references
of a function of the rule referenced is the value of that function at `S₀`. -/
theorem prod_ref_eq_of_mult_eq_single {R S₀ : V} {p : G.Production R}
    (hp : G.mult R p = Finsupp.single S₀ 1) (g : V → ℝ≥0∞) :
    ∏ z : ChildRef G p, g z.1.1 = g S₀ := by
  rw [G.prod_ref p g, hp, Finsupp.prod_single_index (by rw [pow_zero]), pow_one]

omit σ in
/-- If the reference multiset of a production is one rule, once, it has exactly one reference. -/
theorem card_ref_of_mult_eq_single {R S₀ : V} {p : G.Production R}
    (hp : G.mult R p = Finsupp.single S₀ 1) : Fintype.card (ChildRef G p) = 1 := by
  have h := prod_ref_eq_of_mult_eq_single hp (fun _ => 2)
  rw [Finset.prod_const, Finset.card_univ] at h
  have h2 : (2 : ℝ≥0∞) ^ Fintype.card (ChildRef G p) = 2 ^ 1 := by rw [h, pow_one]
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h2)

omit σ in
/-- A production with at most one reference has at most one designation. -/
theorem card_designations_le_one {R : V} {j : Label} {p : G.Production R}
    (h : Fintype.card (ChildRef G p) ≤ 1) : (designations R j p).card ≤ 1 := by
  classical
  unfold designations
  split_ifs
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
      (by rw [Finset.card_univ]; exact h))
  · rw [Finset.card_singleton]

/-- With at most one designation, the label factor is at least the product of the occurrence
factors at any designation. -/
theorem prod_occFactor_le_labelFactor {R : V} {j : Label} {p : G.Production R}
    (hD : (designations R j p).card ≤ 1) {d : Option (ChildRef G p)} (hd : d ∈ designations R j p)
    (c : LabeledCopy.ValueTuple G (fun _ => Label) p) :
    ∏ o, σ.occFactor R j d o (c o) ≤ σ.labelFactor R j p c := by
  unfold labelFactor
  rw [le_antisymm hD (designations_nonempty R j p).card_pos, Nat.cast_one, inv_one, one_mul]
  exact Finset.single_le_sum (f := fun d => ∏ o, σ.occFactor R j d o (c o))
    (fun _ _ => zero_le) hd

end DecoratedSkeleton

section OneReference

variable {G}

/-- The replicated production of `p` giving every reference the label `v`. -/
abbrev constProduction {R : V} (p : G.Production R) (v : Label) :
    LabeledCopy.ReplicatedProduction G (fun _ => Label) R :=
  ⟨p, fun _ => v⟩

/-- **The tree total along one reference**: for any table on the rooted labelled copy, a copy
`⟨R, j⟩` with a production `p` of one reference to `S₀` has tree total at least the weight of
`⟨p, v⟩` times the tree total of `⟨S₀, v⟩`. -/
theorem le_extinctionVector_of_mult_eq_single (s : V)
    (ω : ∀ x, (LabeledCopy.rootedCopy G (fun _ => Label) s).Production x → ℝ≥0∞) {R S₀ : V}
    {p : G.Production R} (hp : G.mult R p = Finsupp.single S₀ 1) (j v : Label) :
    ω (some ⟨R, j⟩) (constProduction p v) *
        (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector ω (some ⟨S₀, v⟩) ≤
      (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector ω (some ⟨R, j⟩) := by
  conv_rhs => rw [← generatingMap_extinctionVector]
  rw [generatingMap_apply]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (constProduction p v))
  rw [LabeledCopy.rootedCopy_mult_some, LabeledCopy.copyMult_prod]
  exact congrArg _ (DecoratedSkeleton.prod_ref_eq_of_mult_eq_single hp
    (fun S => (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector ω (some ⟨S, v⟩))).symm

/-- **The mean matrix along one reference**: for any table and any vector `y` on the copy, the
mean matrix at `⟨R, j⟩` acting on `y` is at least the weight of `⟨p, v⟩` times `y(⟨S₀, v⟩)`. -/
theorem le_meanMatrix_smul_of_mult_eq_single (s : V)
    (ω : ∀ x, (LabeledCopy.rootedCopy G (fun _ => Label) s).Production x → ℝ≥0∞) {R S₀ : V}
    {p : G.Production R} (hp : G.mult R p = Finsupp.single S₀ 1) (j v : Label)
    (y : Option (Σ _ : V, Label) → ℝ≥0∞) :
    ω (some ⟨R, j⟩) (constProduction p v) * y (some ⟨S₀, v⟩) ≤
      ((LabeledCopy.rootedCopy G (fun _ => Label) s).meanMatrix ω • y) (some ⟨R, j⟩) := by
  rw [meanMatrix_smul_apply]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) (ENNReal.le_tsum (constProduction p v))
  have hS : (S₀ : V) ∈ (G.mult R p).support := by
    rw [hp, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  have hpos : 0 < G.mult R p S₀ := by rw [hp, Finsupp.single_eq_same]; exact Nat.one_pos
  have hmem := LabeledCopy.refTarget_mem_support (constProduction p v)
    (⟨⟨S₀, hS⟩, ⟨0, hpos⟩⟩ : ChildRef G p)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hmem)
  refine le_mul_of_one_le_left zero_le ?_
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)

/-- **The tree total along two productions of one reference each**: the sum of the two weights
times the tree totals of the referenced copies is at most the tree total at `⟨R, j⟩`. -/
theorem add_le_extinctionVector_of_mult_eq_single (s : V)
    (ω : ∀ x, (LabeledCopy.rootedCopy G (fun _ => Label) s).Production x → ℝ≥0∞) {R S₁ S₂ : V}
    {p₁ p₂ : G.Production R} (hp₁ : G.mult R p₁ = Finsupp.single S₁ 1)
    (hp₂ : G.mult R p₂ = Finsupp.single S₂ 1) (hne : p₁ ≠ p₂) (j v₁ v₂ : Label) :
    ω (some ⟨R, j⟩) (constProduction p₁ v₁) *
        (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector ω (some ⟨S₁, v₁⟩) +
      ω (some ⟨R, j⟩) (constProduction p₂ v₂) *
        (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector ω (some ⟨S₂, v₂⟩) ≤
      (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector ω (some ⟨R, j⟩) := by
  classical
  conv_rhs => rw [← generatingMap_extinctionVector]
  rw [generatingMap_apply]
  have hne' : constProduction p₁ v₁ ≠ constProduction p₂ v₂ := fun h => hne (congrArg Sigma.fst h)
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum {constProduction p₁ v₁, constProduction p₂ v₂})
  rw [Finset.sum_pair hne']
  congr 1
  · rw [LabeledCopy.rootedCopy_mult_some, LabeledCopy.copyMult_prod]
    exact congrArg _ (DecoratedSkeleton.prod_ref_eq_of_mult_eq_single hp₁ (fun S =>
      (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector ω (some ⟨S, v₁⟩))).symm
  · rw [LabeledCopy.rootedCopy_mult_some, LabeledCopy.copyMult_prod]
    exact congrArg _ (DecoratedSkeleton.prod_ref_eq_of_mult_eq_single hp₂ (fun S =>
      (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector ω (some ⟨S, v₂⟩))).symm

/-- **The mean matrix along two productions of one reference each.** -/
theorem add_le_meanMatrix_smul_of_mult_eq_single (s : V)
    (ω : ∀ x, (LabeledCopy.rootedCopy G (fun _ => Label) s).Production x → ℝ≥0∞) {R S₁ S₂ : V}
    {p₁ p₂ : G.Production R} (hp₁ : G.mult R p₁ = Finsupp.single S₁ 1)
    (hp₂ : G.mult R p₂ = Finsupp.single S₂ 1) (hne : p₁ ≠ p₂) (j v₁ v₂ : Label)
    (y : Option (Σ _ : V, Label) → ℝ≥0∞) :
    ω (some ⟨R, j⟩) (constProduction p₁ v₁) * y (some ⟨S₁, v₁⟩) +
        ω (some ⟨R, j⟩) (constProduction p₂ v₂) * y (some ⟨S₂, v₂⟩) ≤
      ((LabeledCopy.rootedCopy G (fun _ => Label) s).meanMatrix ω • y) (some ⟨R, j⟩) := by
  classical
  have key : ∀ {S₀ : V} {p : G.Production R} (_ : G.mult R p = Finsupp.single S₀ 1) (v : Label),
      y (some ⟨S₀, v⟩) ≤ ∑ x ∈ (LabeledCopy.copyMult G (fun _ => Label)
        (constProduction p v)).support,
          (LabeledCopy.copyMult G (fun _ => Label) (constProduction p v) x : ℝ≥0∞) * y x := by
    intro S₀ p hp v
    have hS : (S₀ : V) ∈ (G.mult R p).support := by
      rw [hp, Finsupp.support_single _ one_ne_zero]
      exact Finset.mem_singleton_self _
    have hpos : 0 < G.mult R p S₀ := by rw [hp, Finsupp.single_eq_same]; exact Nat.one_pos
    have hmem := LabeledCopy.refTarget_mem_support (constProduction p v)
      (⟨⟨S₀, hS⟩, ⟨0, hpos⟩⟩ : ChildRef G p)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hmem)
    refine le_mul_of_one_le_left zero_le ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
  rw [meanMatrix_smul_apply]
  have hne' : constProduction p₁ v₁ ≠ constProduction p₂ v₂ := fun h => hne (congrArg Sigma.fst h)
  refine le_trans ?_ (ENNReal.sum_le_tsum {constProduction p₁ v₁, constProduction p₂ v₂})
  rw [Finset.sum_pair hne']
  exact add_le_add (mul_le_mul_of_nonneg_left (key hp₁ v₁) zero_le)
    (mul_le_mul_of_nonneg_left (key hp₂ v₂) zero_le)

end OneReference

namespace DecoratedSkeleton

variable {G} (σ : DecoratedSkeleton G)

/-! ### The kept row and the decorated table -/

/-- The productions of `R` with a child that reaches a cycle: the reach candidates. -/
def reachCandidates (R : V) : Set (G.Production R) :=
  {p | ∃ S, G.mult R p S ≠ 0 ∧ G.ReachesCyclic S}

variable (P : ∀ R, G.Production R → ℝ≥0∞)

/-- The mass of the reach candidates of a row function at `R`. -/
def reachMass (R : V) : ℝ≥0∞ := ∑' p, (reachCandidates (G := G) R).indicator (P R) p

open Classical in
/-- **The kept row** of a labelled node `⟨R, j⟩`: the stay row at a forced stay (a count `ℓ > 0` at
an exit rule on a cycle; the zero row where the stays carry no mass); the row conditioned on the
reach candidates at a node with the bit of a rule on no cycle, where those carry mass; the row of
`P` otherwise. -/
def keptRow (R : V) (j : Label) (p : G.Production R) : ℝ≥0∞ :=
  if j.1 ≠ 0 ∧ G.IsCyclicRule R ∧ G.IsExitRule R then G.stayRow P R p
  else if ¬ G.IsCyclicRule R ∧ j.2 = true ∧ reachMass P R ≠ 0 then
    (reachCandidates (G := G) R).indicator (P R) p / reachMass P R
  else P R p

omit σ in
/-- **Every kept row sums to one** for a law `P` whose exit rules on a cycle have stays of positive
mass. -/
theorem tsum_keptRow (Q : G.ProperLaw)
    (hstay : ∀ R, G.IsCyclicRule R → G.IsExitRule R → G.stayMass Q.rows R ≠ 0) (R : V)
    (j : Label) : ∑' p, keptRow Q.rows R j p = 1 := by
  have hle : ∀ (A : Set (G.Production R)), ∑' p, A.indicator (Q.rows R) p ≠ ⊤ := fun A =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun p =>
      Set.indicator_le_self A (Q.rows R) p).trans (Q.tsum_rows R).le)
  unfold keptRow
  split_ifs with h1 h2
  · exact G.tsum_stayRow Q.rows (hstay R h1.2.1 h1.2.2) (hle _)
  · simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel h2.2.2 (hle _)
  · exact Q.tsum_rows R

open Classical in
/-- **The law of the start label**: the entry window of the start when it is on a cycle; the label
`(0, switch)` otherwise. -/
def startLaw (s : V) (v : Label) : ℝ≥0∞ :=
  if G.IsCyclicRule s then σ.entryFactor s v else labelWindow σ.switch 0 1 v

theorem tsum_startLaw (s : V) : ∑' v, σ.startLaw s v = 1 := by
  unfold startLaw
  split_ifs
  · exact tsum_labelWindow _ (σ.entryWidth_pos _)
  · exact tsum_labelWindow _ Nat.one_pos

/-- **The decorated table** on the rooted labelled copy of `G` by the labels: the start law at the
root; at a copy `⟨R, j⟩` the replicated production `⟨p, c⟩` weighs the kept row at `p` times the
label factor of the child labels `c`. -/
def table (s : V) : ∀ x, (LabeledCopy.rootedCopy G (fun _ => Label) s).Production x → ℝ≥0∞
  | none, a => σ.startLaw s (ULift.down a)
  | some x, e => keptRow P x.1 x.2 e.1 * σ.labelFactor x.1 x.2 e.1 e.2

theorem table_some (s : V) (R : V) (j : Label)
    (e : LabeledCopy.ReplicatedProduction G (fun _ => Label) R) :
    σ.table P s (some ⟨R, j⟩) e = keptRow P R j e.1 * σ.labelFactor R j e.1 e.2 := rfl

theorem isWeightTableOn_table (s : V) :
    LabeledCopy.IsWeightTableOn (fun _ => Label) s (σ.startLaw s) (σ.table P s) := fun _ => rfl

/-- **The rows of the decorated table sum to one** at every rule of the copy, for a law `P` whose
exit rules on a cycle have stays of positive mass. -/
theorem tsum_table (Q : G.ProperLaw)
    (hstay : ∀ R, G.IsCyclicRule R → G.IsExitRule R → G.stayMass Q.rows R ≠ 0) (s : V)
    (x : Option (Σ _ : V, Label)) : ∑' e, σ.table Q.rows s x e = 1 := by
  cases x with
  | none =>
    change ∑' a : ULift (Label), σ.startLaw s (ULift.down a) = 1
    exact (Equiv.ulift.tsum_eq (σ.startLaw s)).trans (σ.tsum_startLaw s)
  | some x =>
    obtain ⟨R, j⟩ := x
    change ∑' e : LabeledCopy.ReplicatedProduction G (fun _ => Label) R,
      keptRow Q.rows R j e.1 * σ.labelFactor R j e.1 e.2 = 1
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_mul_left, σ.tsum_labelFactor, mul_one]
    exact tsum_keptRow Q hstay R j

/-- **The decorated law**: the decorated table read as a law on the rooted labelled copy, for a law
`P` whose exit rules on a cycle have stays of positive mass. -/
def decoratedLaw (Q : G.ProperLaw)
    (hstay : ∀ R, G.IsCyclicRule R → G.IsExitRule R → G.stayMass Q.rows R ≠ 0) (s : V) :
    (LabeledCopy.rootedCopy G (fun _ => Label) s).ProperLaw where
  productionLaw x := ⟨σ.table Q.rows s x,
    ENNReal.summable.hasSum_iff.mpr (σ.tsum_table Q hstay s x)⟩

/-- **The rows of the decorated law are the decorated table.** For a law `P` whose exit rules on a
cycle have stays of positive mass, the rows of the decorated law from a start `s` are the decorated
table of `P` from `s`. -/
theorem decoratedLaw_rows (Q : G.ProperLaw)
    (hstay : ∀ R, G.IsCyclicRule R → G.IsExitRule R → G.stayMass Q.rows R ≠ 0) (s : V) :
    (σ.decoratedLaw Q hstay s).rows = σ.table Q.rows s := rfl

omit σ P in
/-- Every rule on a cycle has stays of positive mass under a strictly positive law. -/
theorem stayMass_ne_zero_of_isPositiveLaw {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {R : V}
    (hR : G.IsCyclicRule R) : G.stayMass Q.rows R ≠ 0 := by
  obtain ⟨p, hp⟩ := hR
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum p))
  rw [Set.indicator_of_mem (show p ∈ {p | G.IsStay p} from hp)]
  exact hQ R p

/-! ### Counts along the table -/

omit P in
/-- **No in-component child's count exceeds its parent's** along a production of nonzero label
factor. -/
theorem count_le_of_labelFactor_ne_zero {R : V} {j : Label} {p : G.Production R}
    {c : LabeledCopy.ValueTuple G (fun _ => Label) p} (h : σ.labelFactor R j p c ≠ 0)
    {o : ChildRef G p} (ho : o.1.1 ∈ G.component R) : (c o).1 ≤ j.1 := by
  classical
  unfold labelFactor at h
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h' := (Finset.prod_ne_zero_iff.mp hd) o (Finset.mem_univ o)
  have hcyc : G.IsCyclicRule R := ⟨p, o.1.1, Finsupp.mem_support_iff.mp o.1.2, ho.2⟩
  unfold occFactor at h'
  rw [if_neg (not_not.mpr hcyc), if_pos ho] at h'
  split_ifs at h' with h1 h2
  · have := labelWindow_ne_zero h'
    omega
  · have := labelWindow_ne_zero h'
    have := target_le (G := G) R j
    omega
  · have := labelWindow_ne_zero h'
    omega

/-- **Along a production of nonzero weight no in-component child's count exceeds its parent's.** -/
theorem count_le_of_table_ne_zero (s R : V) (j : Label)
    (e : LabeledCopy.ReplicatedProduction G (fun _ => Label) R) (o : ChildRef G e.1)
    (he : σ.table P s (some ⟨R, j⟩) e ≠ 0) (ho : o.1.1 ∈ G.component R) : (e.2 o).1 ≤ j.1 :=
  σ.count_le_of_labelFactor_ne_zero (right_ne_zero_of_mul he) ho

/-- **The decorated skeleton**: the live part of the decorated table from the root; its
productions are the allowed ones (nonzero weight). The hypothesis `h0` says that the part is
formed and drops nothing: by `CountableSkeleton.h0_iff` it is equivalent to the root's tree total
being nonzero together with every live copy being kept, so that no copy reached from the root is
one from which no derivation finishes. The reading at any table, with no hypothesis on the other
copies, is `CountableSkeleton.Laps.DecoratedSkeleton.isClassWF_decoratedSkeleton_narrowPart`. -/
abbrev decoratedSkeleton (s : V)
    (h0 : ∀ x, (LabeledCopy.rootedCopy G (fun _ => Label) s).IsLive (σ.table P s) none x →
      (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector (σ.table P s) x ≠ 0) :=
  (LabeledCopy.rootedCopy G (fun _ => Label) s).livePart (σ.table P s) none h0

/-- **The narrowed part of the decorated table is in class WF**: on a skeleton in class WF (every
finite skeleton), wherever the root's tree total of the decorated table is nonzero, the narrowed
part of the decorated table from the root is in class WF — chains descend lexicographically in
(component of `G`, count). No hypothesis on the other copies. -/
theorem isClassWF_decoratedSkeleton_narrowPart (hG : G.IsClassWF) (s : V)
    (hs : (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector (σ.table P s) none ≠ 0) :
    ((LabeledCopy.rootedCopy G (fun _ => Label) s).narrowPart (σ.table P s) none hs).IsClassWF := by
  have hκ : ∀ (_ : V) (n : ℕ), {a : Label | a.1 = n}.Finite := fun _ n =>
    ((Set.finite_singleton n).prod (Set.finite_univ (α := Bool))).subset
      fun a ha => Set.mem_prod.mpr ⟨Set.mem_singleton_iff.mpr ha, Set.mem_univ _⟩
  exact LabeledCopy.isClassWF_livePart_of_count_le (Φ := fun _ => Label) hG (fun _ a => a.1)
    hκ s (σ.table P s) hs fun R a e z he hz => σ.count_le_of_table_ne_zero P s R a e z he hz

/-- **Laps' remaining count with an unbounded range is well-founded**: on a skeleton in class WF
(every finite skeleton), where the part is formed and drops nothing (`h0`, equivalent by
`CountableSkeleton.h0_iff` to a nonzero tree total at the root with every live copy kept), the
decorated skeleton is in class WF — chains descend lexicographically in (component of `G`, count).
It is `isClassWF_decoratedSkeleton_narrowPart` read along
`CountableSkeleton.narrowPartIsoLivePart`: under `h0` the narrowed part and the live part are
isomorphic skeletons. -/
theorem isClassWF_decoratedSkeleton (hG : G.IsClassWF) (s : V)
    (h0 : ∀ x, (LabeledCopy.rootedCopy G (fun _ => Label) s).IsLive (σ.table P s) none x →
      (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector (σ.table P s) x ≠ 0) :
    (σ.decoratedSkeleton P s h0).IsClassWF :=
  (narrowPartIsoLivePart _ (σ.table P s) none h0).isClassWF
    (σ.isClassWF_decoratedSkeleton_narrowPart P hG s _)

/-! ### The forced law -/

/-- **The forced law** of the setting at a row function `P` from `s`: a derivation `τ` of `G` gets
the sum, over its decorations, of their decorated masses — the start weight of the start label
times the fibre mass of `τ` at that label under the decorated table. -/
def forcedLaw (s : V) (τ : G.Derivation s) : ℝ≥0∞ :=
  ∑' a : Label, σ.startLaw s a * LabeledCopy.fiberMass s (σ.table P s) τ a

open Classical in
/-- **The forced law is the image of the decorated table under forgetting the labels**: `τ` gets
the total weight of the derivations of the copy from the root forgetting to `τ`. -/
theorem forcedLaw_eq_tsum_forget (s : V) (τ : G.Derivation s) :
    σ.forcedLaw P s τ = ∑' τ' : (LabeledCopy.rootedCopy G (fun _ => Label) s).Derivation none,
      (if LabeledCopy.forget s τ' = τ then
        (LabeledCopy.rootedCopy G (fun _ => Label) s).derivMass (σ.table P s) τ' else 0) :=
  (LabeledCopy.tsum_fiber_none_eq s (σ.table P s) τ).symm

/-- **The total mass of the forced law is the tree total of the decorated table at the root.** -/
theorem tsum_forcedLaw (s : V) :
    ∑' τ, σ.forcedLaw P s τ =
      (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector (σ.table P s) none := by
  classical
  simp_rw [forcedLaw_eq_tsum_forget]
  rw [ENNReal.tsum_comm, ← tsum_derivMass]
  refine tsum_congr fun τ' => ?_
  rw [tsum_eq_single (LabeledCopy.forget s τ') fun τ hτ => if_neg (Ne.symm hτ), if_pos rfl]

/-- **The node count of the forced law**: its node-count sum plus its total mass is the table's
node-count sum over the derivations of the copy from the root. -/
theorem tsum_forcedLaw_mul_nodeCount_add (s : V) :
    ∑' τ, σ.forcedLaw P s τ * (τ.nodeCount : ℝ≥0∞) +
        (LabeledCopy.rootedCopy G (fun _ => Label) s).extinctionVector (σ.table P s) none =
      ∑' τ' : (LabeledCopy.rootedCopy G (fun _ => Label) s).Derivation none,
        (LabeledCopy.rootedCopy G (fun _ => Label) s).derivMass (σ.table P s) τ' *
          (τ'.nodeCount : ℝ≥0∞) := by
  classical
  rw [← tsum_derivMass]
  simp_rw [forcedLaw_eq_tsum_forget, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_add]
  refine tsum_congr fun τ' => ?_
  rw [tsum_eq_single (LabeledCopy.forget s τ') fun τ hτ => by rw [if_neg (Ne.symm hτ), zero_mul],
    if_pos rfl, LabeledCopy.nodeCount_forget s τ']
  simp only [Option.isNone_none, if_true, Nat.cast_add, Nat.cast_one]
  ring

/-! ### The fall-back below a spent node -/

theorem keptRow_spent (R : V) (p : G.Production R) : keptRow P R (0, false) p = P R p := by
  unfold keptRow
  rw [if_neg (by simp), if_neg (by simp)]

/-- **The fall-back**: where every child that leaves its parent's component enters with the single
label `(0, false)`, a node with label `(0, false)` carries the caller's mass — the fibre mass of `τ`
at `(0, false)` is `P(τ)`. -/
theorem fiberMass_spent (s : V)
    (hent : ∀ R (p : G.Production R) S, G.mult R p S ≠ 0 → S ∉ G.component R →
      ∀ v, σ.entryFactor S v = labelWindow false 0 1 v) {R : V} (τ : G.Derivation R) :
    LabeledCopy.fiberMass s (σ.table P s) τ (0, false) = G.derivMass P τ := by
  classical
  induction τ with
  | @node R p ch ih =>
    have hnd : ∀ o : ChildRef G p, ¬ IsDesignable R ((0 : ℕ), false) o := by
      rintro o (h | h)
      · exact absurd h.2.1 (by simp)
      · exact absurd h.2.1 (by simp)
    have hocc : ∀ (o : ChildRef G p) v,
        σ.occFactor R (0, false) none o v = labelWindow false 0 1 v := by
      intro o v
      have hS : G.mult R p o.1.1 ≠ 0 := Finsupp.mem_support_iff.mp o.1.2
      unfold occFactor
      by_cases h1 : G.IsCyclicRule R
      · rw [if_neg (not_not.mpr h1)]
        by_cases h2 : o.1.1 ∈ G.component R
        · rw [if_pos h2, if_pos rfl]
        · rw [if_neg h2]
          exact hent R p o.1.1 hS h2 v
      · rw [if_pos h1, if_neg (by simp)]
        exact hent R p o.1.1 hS (fun hm => h1 ⟨p, o.1.1, hS, hm.2⟩) v
    have hlf : ∀ c, σ.labelFactor R (0, false) p c = ∏ o, labelWindow false 0 1 (c o) := by
      intro c
      rw [labelFactor, designations_eq_singleton_none hnd, Finset.card_singleton,
        Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
      exact Finset.prod_congr rfl fun o _ => hocc o (c o)
    rw [LabeledCopy.fiberMass_node, G.derivMass_node_eq_prod_ref]
    rw [tsum_eq_single (fun _ => ((0 : ℕ), false))]
    · rw [table_some, keptRow_spent, hlf]
      simp only [labelWindow_one, if_true, Finset.prod_const_one, mul_one]
      congr 1
      exact Finset.prod_congr rfl fun o _ => ih o.1.1 o.2
    · intro c hc
      obtain ⟨o, ho⟩ : ∃ o, c o ≠ ((0 : ℕ), false) := by
        by_contra h
        push Not at h
        exact hc (funext h)
      rw [table_some, hlf, Finset.prod_eq_zero (Finset.mem_univ o) (by rw [labelWindow_one,
        if_neg ho]), mul_zero, zero_mul]

/-- **At minimum `0`, width `1` and switch off the forced law is the caller's derivation mass.** -/
theorem forcedLaw_spentSetting (hmin : ∀ C, σ.minimum C = 0) (hwid : ∀ C, σ.width C = 1)
    (hsw : σ.switch = false) (s : V) (τ : G.Derivation s) :
    σ.forcedLaw P s τ = G.derivMass P τ := by
  have hentry : ∀ S v, σ.entryFactor S v = labelWindow false 0 1 v := by
    intro S v
    unfold entryFactor entryMin entryWidth
    split_ifs
    · rw [hmin, hwid]
    · rfl
  have hstart : ∀ v, σ.startLaw s v = labelWindow false 0 1 v := by
    intro v
    unfold startLaw
    split_ifs
    · exact hentry s v
    · rw [hsw]
  rw [forcedLaw, tsum_eq_single ((0 : ℕ), false)]
  · rw [hstart, labelWindow_one, if_pos rfl, one_mul,
      fiberMass_spent σ P s (fun _ _ S _ _ v => hentry S v)]
  · intro a ha
    rw [hstart, labelWindow_one, if_neg ha, zero_mul]

/-! ### Label factors along one reference -/

/-- **The continuation's factor**: at a node `⟨R, j⟩` with count `ℓ > 0` of a rule on a cycle, a
production of one reference to a rule of `R`'s component, giving its child the target count with the
bit off, has label factor at least one. -/
theorem one_le_labelFactor_target {R S₀ : V} {p : G.Production R}
    (hp : G.mult R p = Finsupp.single S₀ 1) (hR : G.IsCyclicRule R) (hS : S₀ ∈ G.component R)
    {j : Label} (hj : j.1 ≠ 0) :
    1 ≤ σ.labelFactor R j p (fun _ => (target (G := G) R j, false)) := by
  classical
  have hS' : (S₀ : V) ∈ (G.mult R p).support := by
    rw [hp, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  have hpos : 0 < G.mult R p S₀ := by rw [hp, Finsupp.single_eq_same]; exact Nat.one_pos
  set z₀ : ChildRef G p := ⟨⟨S₀, hS'⟩, ⟨0, hpos⟩⟩
  have hcard := card_ref_of_mult_eq_single hp
  have : Subsingleton (ChildRef G p) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hd : some z₀ ∈ designations R j p := mem_designations_some.mpr (Or.inr ⟨hR, hj, hS⟩)
  refine le_trans (le_of_eq ?_) (σ.prod_occFactor_le_labelFactor
    (card_designations_le_one hcard.le) hd _)
  rw [Fintype.prod_subsingleton _ z₀]
  unfold occFactor
  rw [if_neg (not_not.mpr hR), if_pos hS, if_neg hj, if_pos rfl, labelWindow_one, if_pos rfl]

/-- **The spent factor**: at a node `⟨R, (0, false)⟩` of a rule on a cycle, a production of one
reference to a rule of `R`'s component, giving its child `(0, false)`, has label factor at least
one. -/
theorem one_le_labelFactor_spent {R S₀ : V} {p : G.Production R}
    (hp : G.mult R p = Finsupp.single S₀ 1) (hR : G.IsCyclicRule R) (hS : S₀ ∈ G.component R) :
    1 ≤ σ.labelFactor R (0, false) p (fun _ => ((0 : ℕ), false)) := by
  classical
  have hS' : (S₀ : V) ∈ (G.mult R p).support := by
    rw [hp, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  have hpos : 0 < G.mult R p S₀ := by rw [hp, Finsupp.single_eq_same]; exact Nat.one_pos
  set z₀ : ChildRef G p := ⟨⟨S₀, hS'⟩, ⟨0, hpos⟩⟩
  have hcard := card_ref_of_mult_eq_single hp
  have : Subsingleton (ChildRef G p) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hnd : ∀ o : ChildRef G p, ¬ IsDesignable R ((0 : ℕ), false) o := by
    rintro o (h | h)
    · exact absurd h.2.1 (by simp)
    · exact absurd h.2.1 (by simp)
  refine le_trans (le_of_eq ?_) (σ.prod_occFactor_le_labelFactor
    (card_designations_le_one hcard.le) (none_mem_designations hnd) _)
  rw [Fintype.prod_subsingleton _ z₀]
  unfold occFactor
  rw [if_neg (not_not.mpr hR), if_pos hS, if_pos rfl, labelWindow_one, if_pos rfl]

end DecoratedSkeleton

end Laps

end CountableSkeleton

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LapsDecoratedCopy
import PricedGrammars.Countable.AutomatonCopy

/-!
# The count along a cycle of the Laps table

In the decorated table of Laps a labelled rule carries a remaining count. Along the productions of
nonzero weight an exit rule lowers a positive count, and no count grows inside a component. So two
labelled rules on one cycle of the table lie over one component at one count, and at a positive
count such a cycle meets no exit rule.

## Main results

* `CountableSkeleton.Laps.DecoratedSkeleton.component_and_count_of_live_cycle` — the component and
  the count on a cycle of the table.
* `CountableSkeleton.Laps.DecoratedSkeleton.count_lt_of_labelFactor_ne_zero` — an exit rule lowers a
  positive count.

## Modeling decisions

* The table is `CountableSkeleton.Laps.DecoratedSkeleton.table` at any row function `P ≥ 0`; a step
  goes from a labelled rule to a reference of a production of nonzero weight. The counts range over
  all natural numbers.

## Scope

* At count zero a cycle may meet exit rules.
* Nothing is asked of the skeleton or of the tree totals.

## Tags

Laps, remaining count, component, exit rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open PricedGrammars.CountableSkeleton.LabeledCopy

namespace PricedGrammars

namespace CountableSkeleton

universe u v
variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace Laps

namespace DecoratedSkeleton

variable (σ : DecoratedSkeleton G)

/-- **An exit rule lowers a positive count**: along a production of nonzero label factor at an exit
rule with a positive count, every child in the component has a smaller count. -/
theorem count_lt_of_labelFactor_ne_zero {R : V} {j : Label} (hj : j.1 ≠ 0) (hR : G.IsExitRule R)
    {p : G.Production R} {c : LabeledCopy.ValueTuple G (fun _ => Label) p}
    (h : σ.labelFactor R j p c ≠ 0) {o : ChildRef G p} (ho : o.1.1 ∈ G.component R) :
    (c o).1 < j.1 := by
  classical
  unfold labelFactor at h
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h' := (Finset.prod_ne_zero_iff.mp hd) o (Finset.mem_univ o)
  have hcyc : G.IsCyclicRule R := ⟨p, o.1.1, Finsupp.mem_support_iff.mp o.1.2, ho.2⟩
  unfold occFactor at h'
  rw [if_neg (not_not.mpr hcyc), if_pos ho, if_neg hj] at h'
  split_ifs at h' with h2
  · have := labelWindow_ne_zero h'
    simp only [target, if_pos hR] at this
    omega
  · have := labelWindow_ne_zero h'
    omega

/-- **A cycle of the table lies over one component at one count**: if two labelled rules reach each
other along productions of nonzero weight, the first by a path of at least one step, their rules are
in one component and their counts are equal; and if that count is positive, the rule is no exit
rule. -/
theorem component_and_count_of_live_cycle (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) {R S : V}
    {j k : Label}
    (h1 : Relation.TransGen (fun x y => ∃ e, σ.table P s x e ≠ 0 ∧
      (rootedCopy G (fun _ => Label) s).mult x e y ≠ 0) (some ⟨R, j⟩) (some ⟨S, k⟩))
    (h2 : Relation.ReflTransGen (fun x y => ∃ e, σ.table P s x e ≠ 0 ∧
      (rootedCopy G (fun _ => Label) s).mult x e y ≠ 0) (some ⟨S, k⟩) (some ⟨R, j⟩)) :
    S ∈ G.component R ∧ k.1 = j.1 ∧ (j.1 ≠ 0 → ¬ G.IsExitRule R) := by
  let E : Option (Σ _ : V, Label) → Option (Σ _ : V, Label) → Prop := fun x y =>
    ∃ e, σ.table P s x e ≠ 0 ∧ (rootedCopy G (fun _ => Label) s).mult x e y ≠ 0
  have hE : ∀ (T : V) (a : Label) (y : Option (Σ _ : V, Label)), E (some ⟨T, a⟩) y →
      ∃ (U : V) (b : Label), y = some ⟨U, b⟩ ∧ G.Refs T U ∧ (G.Reach U T →
        b.1 ≤ a.1 ∧ (a.1 ≠ 0 → G.IsExitRule T → b.1 < a.1)) := by
    rintro T a y ⟨e, he, hy⟩
    rw [rootedCopy_mult_some] at hy
    obtain ⟨z, rfl⟩ := exists_refTarget_of_copyMult_ne_zero _ hy
    have href : G.Refs T z.1.1 := ⟨e.1, Finsupp.mem_support_iff.mp z.1.2⟩
    refine ⟨z.1.1, e.2 z, rfl, href, fun hr => ?_⟩
    have hz : z.1.1 ∈ G.component T := ⟨.single href, hr⟩
    exact ⟨σ.count_le_of_table_ne_zero P s T a e z he hz, fun ha hx =>
      σ.count_lt_of_labelFactor_ne_zero ha hx (right_ne_zero_of_mul he) hz⟩
  have hreach : ∀ (y : Option (Σ _ : V, Label)) (T : V) (a : Label),
      Relation.ReflTransGen E (some ⟨T, a⟩) y → ∃ (U : V) (b : Label), y = some ⟨U, b⟩ ∧
        G.Reach T U ∧ (G.Reach U T → b.1 ≤ a.1) := by
    intro y T a h
    induction h with
    | refl => exact ⟨T, a, rfl, .refl, fun _ => le_rfl⟩
    | tail _ h ih =>
      obtain ⟨U, b, rfl, hr, hle⟩ := ih
      obtain ⟨W, c, rfl, href, hc⟩ := hE U b _ h
      exact ⟨W, c, rfl, hr.tail href, fun hWT =>
        ((hc (hWT.trans hr)).1).trans (hle (.head href hWT))⟩
  obtain ⟨z, hz, hzS⟩ := Relation.TransGen.head'_iff.mp h1
  obtain ⟨T, a, rfl, hRT, hT⟩ := hE R j z hz
  obtain ⟨_, _, h3, hTS, hTS'⟩ := hreach _ T a hzS
  cases h3
  obtain ⟨_, _, h4, hSR, hSR'⟩ := hreach _ S k h2
  cases h4
  have hRS : G.Reach R S := .head hRT hTS
  have e1 := hT (hTS.trans hSR)
  have e2 := hTS' (hSR.trans (.single hRT))
  have e3 := hSR' hRS
  refine ⟨⟨hRS, hSR⟩, by omega, fun hj hx => ?_⟩
  have := e1.2 hj hx
  omega

end DecoratedSkeleton

end Laps

end CountableSkeleton

end PricedGrammars

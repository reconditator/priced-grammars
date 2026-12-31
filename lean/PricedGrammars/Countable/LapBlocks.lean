/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.StayRow
import PricedGrammars.Classical.Data.FinsuppList

/-!
# A lap is a block of the inlining onto the exit rules

Read a component `C` of a countable skeleton at its exit rules: the core rule set is the set of the
exit rules of `C` (finite or not), and a block at a rule of `C` is a finite derivation of the killed
region, cut at every reference to an exit rule. Where every production of a rule of `C` references
`C` at most once (multiplicity counted; a linear component), a block rooted at an exit has no
core-rule leaf, and a block rooted at a stay is a *lap*: the stay, the walk through exit-free rules
to the next exit rule, and complete side subtrees below `C`; it has exactly one core-rule leaf, at
an exit rule. The stay row of a row function at an exit rule (a forced stay) followed by the
caller's rows is then the inlined row conditioned on the laps, where the caller's pieces below the
exit rules finish.

## Main definitions

* `CountableSkeleton.exitRuleSet` — the exit rules of the component of a rule.

## Main results

* `CountableSkeleton.blockMult_eq_zero_of_not_reach` — a block at a rule that does not reach the
  component has no core-rule leaf, for any core rule set inside the component.
* `CountableSkeleton.blockMult_node_of_isExit` — a block rooted at an exit of a rule of the
  component has no core-rule leaf.
* `CountableSkeleton.exists_blockMult_node_eq_single_of_isStay`,
  `CountableSkeleton.blockMult_node_ne_zero_iff_isStay` — in a component referenced at most once by
  each of its productions, a block rooted at a stay has exactly one core-rule leaf, at an exit rule;
  the blocks that end at an exit rule are exactly those rooted at a stay.
* `CountableSkeleton.blockLaw_update_stayRow_node` — at a core rule `R`, replacing `R`'s row by
  its stay row divides the block law of a stay-rooted block by the stay mass and kills the
  exit-rooted ones; any row function.
* `CountableSkeleton.tsum_blockLaw_blockMult_ne_zero` — in such a component, where the row mass is
  one at every rule outside the exit rules, the laps carry the stay mass.
* `CountableSkeleton.blockLaw_update_stayRow_eq_conditioned` — under the same hypotheses, the stay
  row followed by the caller's rows is the inlined row conditioned on the laps.
* `CountableSkeleton.lap_isBlock` — the three facts together.

## Modeling decisions

* **The exit-rule set as the core rule set.** The blocks are those of `CountableSkeleton.Block`
  at the set `exitRuleSet R₀`, which may be infinite; the definition of a block takes any set, and
  nothing here forms the inlined grammar.
* **Linearity as a hypothesis on counts.** "Every production of a rule of `C` references `C` at
  most once" is `((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1` at every rule `U` of `C`.
  Cyclicity is not assumed: an acyclic component has no stay and the statements hold trivially.
* **Rows, not a law.** The stay row and the block law are row functions in `[0, ∞]`; "conditioned"
  is the identity between the given rows: the block law at the rows with the exit rule's row
  replaced by its stay row equals the block law over its total on the laps. Nothing is formed.
* **The finishing of the pieces below the exit rules** is the hypothesis `rm(S) = 1` at every rule
  `S` outside the exit rules (`CountableSkeleton.rowMass`, the tree total of the killed
  region); it is what makes the laps carry the stay mass.

## Scope

The counting of forced stays along a path of laps is read through the one core-rule leaf of each
lap; no statement on paths is made here. Without the finishing hypothesis neither that the laps
carry the stay mass nor the identity is claimed here. Laps' forced law itself is not built here.

## Tags

countable skeleton, component, exit rule, stay, lap, block, inlining, stay row
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

variable (G) in
/-- **The exit rules of a component**: the rules of the component of `R₀` that have an exit. -/
def exitRuleSet (R₀ : V) : Set V := {U | U ∈ G.component R₀ ∧ G.IsExitRule U}

/-- The exit rules lie in the component. -/
theorem exitRuleSet_subset (R₀ : V) : G.exitRuleSet R₀ ⊆ G.component R₀ := fun _ h => h.1

/-- A rule of the component that is not an exit rule is exit-free. -/
theorem isStay_of_mem_component_of_notMem_exitRuleSet {R₀ U : V} (hU : U ∈ G.component R₀)
    (hU' : U ∉ G.exitRuleSet R₀) (p : G.Production U) : G.IsStay p := by
  by_contra h
  exact hU' ⟨hU, p, h⟩

/-! ### Reference multisets of blocks -/

section Bodies

variable {R₀ : V} {V₀ : Set V}

open Classical in
/-- A reference kept by the killed region is a reference of `G` outside the core rule set. -/
theorem mult_ne_zero_of_mem_killedRegion_support {U T : V} {p : G.Production U}
    (hT : T ∈ ((G.killedRegion V₀).mult U p).support) : G.mult U p T ≠ 0 ∧ T ∉ V₀ := by
  have := Finsupp.mem_support_iff.mp hT
  rw [killedRegion_mult_apply] at this
  split_ifs at this with h
  · exact absurd rfl this
  · exact ⟨this, h⟩

open Classical in
/-- **A block at a rule that does not reach the component has no core-rule leaf**, for any core
rule set inside the component. -/
theorem blockMult_eq_zero_of_not_reach (hV₀ : V₀ ⊆ G.component R₀) {U : V}
    (d : G.Block V₀ U) (hU : ¬ G.Reach U R₀) : G.blockMult V₀ d = 0 := by
  induction d with
  | @node U p ch ih =>
    ext S
    rw [blockMult_node_apply, Finsupp.coe_zero, Pi.zero_apply]
    have h1 : (if S ∈ V₀ then G.mult U p S else 0) = 0 := by
      split_ifs with hS
      · by_contra hne
        exact hU (Relation.ReflTransGen.head ⟨p, hne⟩ (hV₀ hS).2)
      · rfl
    rw [h1, zero_add]
    refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun i _ => ?_
    have hT' := (mult_ne_zero_of_mem_killedRegion_support hT).1
    rw [ih T i fun h => hU (Relation.ReflTransGen.head ⟨p, hT'⟩ h), Finsupp.coe_zero,
      Pi.zero_apply]

/-- A rule referenced by a production of a rule of the component reaches the component only if it
lies in it. -/
theorem mem_component_of_reach {U T : V} (hU : U ∈ G.component R₀) {p : G.Production U}
    (hT : G.mult U p T ≠ 0) (h : G.Reach T R₀) : T ∈ G.component R₀ :=
  ⟨hU.1.tail ⟨p, hT⟩, h⟩

open Classical in
/-- **A block rooted at an exit has no core-rule leaf**: at a rule of the component, for any core
rule set inside the component. -/
theorem blockMult_node_of_isExit (hV₀ : V₀ ⊆ G.component R₀) {U : V} (hU : U ∈ G.component R₀)
    {p : G.Production U} (hp : G.IsExit p)
    (ch : ∀ S, Fin ((G.killedRegion V₀).mult U p S) → G.Block V₀ S) :
    G.blockMult V₀ (.node p ch) = 0 := by
  have hnr : ∀ T, G.mult U p T ≠ 0 → ¬ G.Reach T R₀ := fun T hT h =>
    hp ⟨T, hT, (mem_component_of_reach hU hT h).2.trans hU.1⟩
  ext S
  rw [blockMult_node_apply, Finsupp.coe_zero, Pi.zero_apply]
  have h1 : (if S ∈ V₀ then G.mult U p S else 0) = 0 := by
    split_ifs with hS
    · by_contra hne
      exact hnr S hne (hV₀ hS).2
    · rfl
  rw [h1, zero_add]
  refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun i _ => ?_
  have hT' := (mult_ne_zero_of_mem_killedRegion_support hT).1
  rw [blockMult_eq_zero_of_not_reach hV₀ _ (hnr T hT'), Finsupp.coe_zero, Pi.zero_apply]

open Classical in
/-- **A stay of a linear component references the component once**: where every production of
every rule of the component references the component at most once (multiplicity counted), a stay
at a rule of the component references exactly one rule `T` of the component, once. -/
theorem exists_filter_mult_eq_single_of_isStay
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    {U : V} (hU : U ∈ G.component R₀) {p : G.Production U} (hp : G.IsStay p) :
    ∃ T ∈ G.component R₀,
      (G.mult U p).filter (· ∈ G.component R₀) = Finsupp.single T 1 := by
  obtain ⟨T, hT, hTU⟩ := hp
  have hTC : T ∈ G.component R₀ := mem_component_of_reach hU hT (hTU.trans hU.2)
  refine ⟨T, hTC, Finsupp.eq_single_of_degree_le_one (hlin U hU p) ?_⟩
  rw [Finsupp.filter_apply_pos _ _ hTC]
  exact hT

open Classical in
/-- The step of the walk: a block rooted at a stay of a rule of a linear component, whose children
inside the component outside the exit rules each end at one exit rule, ends at one exit rule. -/
theorem exists_blockMult_node_eq_single_of_isStay_of_children
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    {U : V} (hU : U ∈ G.component R₀) {p : G.Production U} (hp : G.IsStay p)
    (ch : ∀ S, Fin ((G.killedRegion (G.exitRuleSet R₀)).mult U p S) →
      G.Block (G.exitRuleSet R₀) S)
    (hch : ∀ T i, T ∈ G.component R₀ → T ∉ G.exitRuleSet R₀ →
      ∃ T' ∈ G.exitRuleSet R₀, G.blockMult (G.exitRuleSet R₀) (ch T i) = Finsupp.single T' 1) :
    ∃ T' ∈ G.exitRuleSet R₀,
      G.blockMult (G.exitRuleSet R₀) (.node p ch) = Finsupp.single T' 1 := by
  have hV₀ : G.exitRuleSet R₀ ⊆ G.component R₀ := exitRuleSet_subset R₀
  obtain ⟨T, hTC, hTsingle⟩ := exists_filter_mult_eq_single_of_isStay hlin hU hp
  have hbT : G.mult U p T = 1 := by
    have := congrArg (· T) hTsingle
    simp only [Finsupp.filter_apply_pos _ _ hTC, Finsupp.single_eq_same] at this
    exact this
  have honly : ∀ T', T' ∈ G.component R₀ → G.mult U p T' ≠ 0 → T' = T := by
    intro T' hT' hne
    by_contra hTT
    have := congrArg (· T') hTsingle
    simp only [Finsupp.filter_apply_pos _ _ hT', Finsupp.single_eq_of_ne hTT] at this
    exact hne this
  have hzero : ∀ T'' ∈ ((G.killedRegion (G.exitRuleSet R₀)).mult U p).support, T'' ≠ T →
      ∀ i, G.blockMult (G.exitRuleSet R₀) (ch T'' i) = 0 := by
    intro T'' hT'' hne i
    have h1 := mult_ne_zero_of_mem_killedRegion_support hT''
    exact blockMult_eq_zero_of_not_reach hV₀ _ fun h =>
      hne (honly T'' (mem_component_of_reach hU h1.1 h) h1.1)
  by_cases hTV : T ∈ G.exitRuleSet R₀
  · refine ⟨T, hTV, ?_⟩
    ext S
    rw [blockMult_node_apply]
    have hsum : ∑ T'' ∈ ((G.killedRegion (G.exitRuleSet R₀)).mult U p).support, ∑ i,
        G.blockMult (G.exitRuleSet R₀) (ch T'' i) S = 0 := by
      refine Finset.sum_eq_zero fun T'' hT'' => Finset.sum_eq_zero fun i _ => ?_
      have hne : T'' ≠ T := fun h =>
        (mult_ne_zero_of_mem_killedRegion_support hT'').2 (h ▸ hTV)
      rw [hzero T'' hT'' hne i, Finsupp.coe_zero, Pi.zero_apply]
    rw [hsum, add_zero]
    by_cases hST : S = T
    · subst hST
      rw [if_pos hTV, hbT, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hST]
      split_ifs with hS
      · by_contra hne
        exact hST (honly S (hV₀ hS) hne)
      · rfl
  · have hTk : T ∈ ((G.killedRegion (G.exitRuleSet R₀)).mult U p).support := by
      rw [Finsupp.mem_support_iff, killedRegion_mult_apply, if_neg hTV, hbT]
      exact one_ne_zero
    have hkT : (G.killedRegion (G.exitRuleSet R₀)).mult U p T = 1 := by
      rw [killedRegion_mult_apply, if_neg hTV, hbT]
    obtain ⟨T', hT'V, hT'⟩ := hch T ⟨0, by rw [hkT]; exact Nat.one_pos⟩ hTC hTV
    refine ⟨T', hT'V, ?_⟩
    ext S
    rw [blockMult_node_apply]
    have hfirst : (if S ∈ (G.exitRuleSet R₀) then G.mult U p S else 0) = 0 := by
      split_ifs with hS
      · by_contra hne
        exact hTV (honly S (hV₀ hS) hne ▸ hS)
      · rfl
    rw [hfirst, zero_add, Finset.sum_eq_single T (fun T'' hT'' hne => Finset.sum_eq_zero
      fun i _ => by rw [hzero T'' hT'' hne i, Finsupp.coe_zero, Pi.zero_apply])
      (fun h => absurd hTk h)]
    rw [Finset.sum_eq_single ⟨0, by rw [hkT]; exact Nat.one_pos⟩ (fun i _ hi => absurd
      (Fin.ext (by have := Nat.lt_of_lt_of_eq i.2 hkT; simp only; omega)) hi)
      (fun h => absurd (Finset.mem_univ _) h), hT']

open Classical in
/-- **The walk through exit-free rules ends at one exit rule**: in a linear component, a block at a
rule of the component that is not an exit rule has exactly one core-rule leaf for the inlining onto
the exit rules, at an exit rule. -/
theorem exists_blockMult_eq_single_of_notMem_exitRuleSet
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    {U : V} (d : G.Block (G.exitRuleSet R₀) U) (hU : U ∈ G.component R₀)
    (hU' : U ∉ G.exitRuleSet R₀) :
    ∃ T' ∈ G.exitRuleSet R₀, G.blockMult (G.exitRuleSet R₀) d = Finsupp.single T' 1 := by
  induction d with
  | @node U p ch ih =>
    exact exists_blockMult_node_eq_single_of_isStay_of_children hlin hU
      (isStay_of_mem_component_of_notMem_exitRuleSet hU hU' p) ch
      fun T i hT hT' => ih T i hT hT'

open Classical in
/-- **A block rooted at a stay ends at one exit rule** (the lap): in a linear component, a block
of the inlining onto the exit rules rooted at a stay of a rule of the component — the stay, the
walk through exit-free rules and complete side subtrees below the component — has exactly one
core-rule leaf, at an exit rule. -/
theorem exists_blockMult_node_eq_single_of_isStay
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    {U : V} (hU : U ∈ G.component R₀) {p : G.Production U} (hp : G.IsStay p)
    (ch : ∀ S, Fin ((G.killedRegion (G.exitRuleSet R₀)).mult U p S) →
      G.Block (G.exitRuleSet R₀) S) :
    ∃ T' ∈ G.exitRuleSet R₀,
      G.blockMult (G.exitRuleSet R₀) (.node p ch) = Finsupp.single T' 1 :=
  exists_blockMult_node_eq_single_of_isStay_of_children hlin hU hp ch
    fun T i hT hT' => exists_blockMult_eq_single_of_notMem_exitRuleSet hlin (ch T i) hT hT'

open Classical in
/-- **The blocks that end at an exit rule are the laps**: in a linear component, a block of the
inlining onto the exit rules, at a rule of the component, has a core-rule leaf exactly when its root
production is a stay. -/
theorem blockMult_node_ne_zero_iff_isStay
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    {U : V} (hU : U ∈ G.component R₀) (p : G.Production U)
    (ch : ∀ S, Fin ((G.killedRegion (G.exitRuleSet R₀)).mult U p S) →
      G.Block (G.exitRuleSet R₀) S) :
    G.blockMult (G.exitRuleSet R₀) (.node p ch) ≠ 0 ↔ G.IsStay p := by
  refine ⟨fun h => by_contra fun hp =>
    h (blockMult_node_of_isExit (exitRuleSet_subset R₀) hU hp ch), fun hp => ?_⟩
  obtain ⟨T', -, h⟩ := exists_blockMult_node_eq_single_of_isStay hlin hU hp ch
  rw [h]
  exact Finsupp.single_ne_zero.mpr one_ne_zero

end Bodies

/-! ### The stay row is the inlined row conditioned on the laps -/

section Rows

variable {V₀ : Set V}

open Classical in
/-- Changing the row of a core rule does not change the mass of a piece below a rule outside the
core rule set. -/
theorem derivMass_killedRegion_update_of_notMem {R : V} (hR : R ∈ V₀)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (r : G.Production R → ℝ≥0∞) {S : V} (d : G.Block V₀ S)
    (hS : S ∉ V₀) :
    (G.killedRegion V₀).derivMass (Function.update Q R r) d =
      (G.killedRegion V₀).derivMass Q d := by
  induction d with
  | @node S p ch ih =>
    rw [derivMass_node, derivMass_node, Function.update_of_ne fun h => hS (by rw [h]; exact hR)]
    exact congrArg _ (Finset.prod_congr rfl fun T hT => Finset.prod_congr rfl fun i _ =>
      ih T i (mult_ne_zero_of_mem_killedRegion_support hT).2)

open Classical in
/-- **A forced stay, then the caller's walk**: at a core rule `R`, the block law at the rows with
`R`'s row replaced by its stay row is the block law over the stay mass at a block rooted at a
stay, and zero at a block rooted at an exit. -/
theorem blockLaw_update_stayRow_node (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : R ∈ V₀)
    (p : G.Production R) (ch : ∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S) :
    G.blockLaw (Function.update Q R (G.stayRow Q R)) V₀ R (.node p ch) =
      if G.IsStay p then G.blockLaw Q V₀ R (.node p ch) / G.stayMass Q R else 0 := by
  simp only [blockLaw]
  rw [derivMass_node, derivMass_node, Function.update_self]
  have hch : ∏ S ∈ ((G.killedRegion V₀).mult R p).support, ∏ i,
      (G.killedRegion V₀).derivMass (Function.update Q R (G.stayRow Q R)) (ch S i) =
      ∏ S ∈ ((G.killedRegion V₀).mult R p).support, ∏ i,
        (G.killedRegion V₀).derivMass Q (ch S i) :=
    Finset.prod_congr rfl fun S hS => Finset.prod_congr rfl fun i _ =>
      derivMass_killedRegion_update_of_notMem hR Q _ (ch S i)
        (mult_ne_zero_of_mem_killedRegion_support hS).2
  rw [hch]
  split_ifs with hp
  · rw [stayRow_of_isStay Q hp, div_eq_mul_inv, div_eq_mul_inv]
    ring
  · rw [stayRow_of_not_isStay Q hp, zero_mul]

/-- The blocks rooted at a production `p` carry `Q(p|R)` times the row masses of its children
outside the core rule set. -/
theorem tsum_blockLaw_node (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (p : G.Production R) :
    ∑' c : (∀ x : Σ S : ((G.killedRegion V₀).mult R p).support,
        Fin ((G.killedRegion V₀).mult R p S), G.Block V₀ x.1.1),
      G.blockLaw Q V₀ R (.node p (((G.killedRegion V₀).childrenEquiv p).symm c)) =
      Q R p * ((G.killedRegion V₀).mult R p).prod fun S k => G.rowMass Q V₀ S ^ k := by
  simp only [blockLaw, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
  rw [ENNReal.tsum_mul_left,
    tsum_prod_ref (G := G.killedRegion V₀) p fun S τ => (G.killedRegion V₀).derivMass Q τ]
  rfl

end Rows

section Laps

variable {R₀ : V}

open Classical in
/-- **The laps carry the stay mass**: in a linear component, where the caller's pieces below the
exit rules finish (`rm(S) = 1` at every rule outside the exit rules), the blocks of the inlining
onto the exit rules that end at an exit rule carry, at a rule of the component, total mass the
stay mass. -/
theorem tsum_blockLaw_blockMult_ne_zero
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    (Q : ∀ R, G.Production R → ℝ≥0∞)
    (hrow : ∀ S ∉ G.exitRuleSet R₀, G.rowMass Q (G.exitRuleSet R₀) S = 1)
    {R : V} (hR : R ∈ G.component R₀) :
    ∑' blk : G.Block (G.exitRuleSet R₀) R,
        (if G.blockMult (G.exitRuleSet R₀) blk ≠ 0 then G.blockLaw Q (G.exitRuleSet R₀) R blk
          else 0) = G.stayMass Q R := by
  rw [tsum_derivation_eq (G := G.killedRegion (G.exitRuleSet R₀)) R, stayMass]
  refine tsum_congr fun p => ?_
  by_cases hp : G.IsStay p
  · rw [Set.indicator_of_mem (show p ∈ {p : G.Production R | G.IsStay p} from hp)]
    have h1 : ∀ c, G.blockMult (G.exitRuleSet R₀)
        (.node p (((G.killedRegion (G.exitRuleSet R₀)).childrenEquiv p).symm c)) ≠ 0 :=
      fun c => (blockMult_node_ne_zero_iff_isStay hlin hR p _).mpr hp
    simp only [h1, ne_eq, not_false_eq_true, if_true]
    rw [tsum_blockLaw_node]
    have hprod : (((G.killedRegion (G.exitRuleSet R₀)).mult R p).prod fun S k =>
        G.rowMass Q (G.exitRuleSet R₀) S ^ k) = 1 :=
      Finset.prod_eq_one fun S hS => by
        dsimp only
        rw [hrow S (mult_ne_zero_of_mem_killedRegion_support hS).2, one_pow]
    rw [hprod, mul_one]
  · rw [Set.indicator_of_notMem (show p ∉ {p : G.Production R | G.IsStay p} from hp)]
    refine ENNReal.tsum_eq_zero.mpr fun c => if_neg ?_
    exact not_not.mpr (by_contra fun h => hp ((blockMult_node_ne_zero_iff_isStay hlin hR p _).mp h))

open Classical in
/-- **The stay row is the inlined row conditioned on the laps**: in a linear component, where the
caller's pieces below the exit rules finish, at an exit rule `R` the block law at the rows with
`R`'s row replaced by its stay row (a forced stay, then the caller's walk) is the inlined row
`Q^{V₀}(·|R)` conditioned on the blocks that end at an exit rule: `Q^{V₀}(blk|R)` over their total
on those blocks, zero on the others. -/
theorem blockLaw_update_stayRow_eq_conditioned
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    (Q : ∀ R, G.Production R → ℝ≥0∞)
    (hrow : ∀ S ∉ G.exitRuleSet R₀, G.rowMass Q (G.exitRuleSet R₀) S = 1)
    {R : V} (hR : R ∈ G.exitRuleSet R₀) (blk : G.Block (G.exitRuleSet R₀) R) :
    G.blockLaw (Function.update Q R (G.stayRow Q R)) (G.exitRuleSet R₀) R blk =
      if G.blockMult (G.exitRuleSet R₀) blk ≠ 0 then
        G.blockLaw Q (G.exitRuleSet R₀) R blk /
          ∑' blk' : G.Block (G.exitRuleSet R₀) R,
            (if G.blockMult (G.exitRuleSet R₀) blk' ≠ 0 then
              G.blockLaw Q (G.exitRuleSet R₀) R blk' else 0)
      else 0 := by
  cases blk with
  | node p ch =>
    rw [blockLaw_update_stayRow_node Q hR p ch, tsum_blockLaw_blockMult_ne_zero hlin Q hrow hR.1]
    exact if_congr (blockMult_node_ne_zero_iff_isStay hlin hR.1 p ch).symm rfl rfl

open Classical in
/-- **A lap is a block of the inlining onto the exit rules** (the clause whole). In a component
whose productions reference it at most once (a linear component): a block of the inlining onto the
exit rules, at a rule of the component, rooted at an exit has no core-rule leaf; rooted at a stay
(the stay, the walk through exit-free rules, complete side subtrees below the component) it has
exactly one, at an exit rule; and where the caller's pieces below the exit rules finish, the stay
row at an exit rule is the inlined row conditioned on the blocks that end at an exit rule. -/
theorem lap_isBlock
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1) :
    (∀ {U : V}, U ∈ G.component R₀ → ∀ {p : G.Production U}, G.IsExit p →
      ∀ ch : ∀ S, Fin ((G.killedRegion (G.exitRuleSet R₀)).mult U p S) →
        G.Block (G.exitRuleSet R₀) S, G.blockMult (G.exitRuleSet R₀) (.node p ch) = 0) ∧
    (∀ {U : V}, U ∈ G.component R₀ → ∀ {p : G.Production U}, G.IsStay p →
      ∀ ch : ∀ S, Fin ((G.killedRegion (G.exitRuleSet R₀)).mult U p S) →
        G.Block (G.exitRuleSet R₀) S, ∃ T ∈ G.exitRuleSet R₀,
          G.blockMult (G.exitRuleSet R₀) (.node p ch) = Finsupp.single T 1) ∧
    (∀ Q : ∀ R, G.Production R → ℝ≥0∞,
      (∀ S ∉ G.exitRuleSet R₀, G.rowMass Q (G.exitRuleSet R₀) S = 1) →
      ∀ {R : V}, R ∈ G.exitRuleSet R₀ → ∀ blk : G.Block (G.exitRuleSet R₀) R,
        G.blockLaw (Function.update Q R (G.stayRow Q R)) (G.exitRuleSet R₀) R blk =
          if G.blockMult (G.exitRuleSet R₀) blk ≠ 0 then
            G.blockLaw Q (G.exitRuleSet R₀) R blk /
              ∑' blk' : G.Block (G.exitRuleSet R₀) R,
                (if G.blockMult (G.exitRuleSet R₀) blk' ≠ 0 then
                  G.blockLaw Q (G.exitRuleSet R₀) R blk' else 0)
          else 0) :=
  ⟨fun hU _ hp ch => blockMult_node_of_isExit (exitRuleSet_subset R₀) hU hp ch,
    fun hU _ hp ch => exists_blockMult_node_eq_single_of_isStay hlin hU hp ch,
    fun Q hrow _ hR blk => blockLaw_update_stayRow_eq_conditioned hlin Q hrow hR blk⟩

end Laps

end CountableSkeleton

end PricedGrammars

end

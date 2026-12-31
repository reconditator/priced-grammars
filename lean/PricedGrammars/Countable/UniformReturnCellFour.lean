/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.HubFloorFinishing
import PricedGrammars.Countable.OpenBlockZeroOne

/-!
# Uniform return where every rule can finish, and the local rate in cell 4

Two readings that need neither finitely many productions at every rule nor a productive skeleton.

At a law whose derivation finishes with positive probability from every rule (`q(R) > 0`), with
`M_Q` irreducible, boundedly many references per production and a uniform return to a finite rule
set, at every rule `o` the derivation from `o` cut at `{o}` finishes with probability one or the
first-return mass `frm_o(1)` is infinite. And in cell 4 (global rate one at every rule, the law does
not finish) the local rate is at most one at every rule, for every row function.

## Main results

* `CountableSkeleton.unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_uniformReturn_of_pos` —
  countably many rules, `q(R) > 0` at every rule, `M_Q` irreducible, at most `bd` references per
  production, a finite rule set `V₀` with expected `V₀`-mass at least `c > 0` within `n₀`
  generations from every rule: at every rule `o`, `em_{{o}}(o) = 0` or `frm_o(1) = ∞`.
* `CountableSkeleton.localRate_le_one_of_isCell4` — every row function in cell 4 has
  `ρ_loc(R) ≤ 1` at every rule `R`.

## Modeling decisions

* "Every rule can finish" is `0 < extinctionVector Q.rows R` at every rule. At a strictly positive
  law it is equivalent to a productive skeleton
  (`CountableSkeleton.IsPositiveLaw.productive_iff_forall_extinctionVector_pos`), so the first
  result has `CountableSkeleton.unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_uniformReturn`
  as its case at a strictly positive law on a productive skeleton.
* The local and global rates at a rule are the convergence norm and the row growth rate of the
  mean matrix (`CountableSkeleton.localRate`, `CountableSkeleton.globalRate`); the first never
  exceeds the second for any kernel (`NonnegKernel.convergenceNorm_le_rowGrowthRate`).
* The uniform return is `c ≤ Σ_{k<n₀} Σ_{S∈V₀} M_Q^k(R, S)` at every rule `R`.

## Scope

* Irreducibility of `M_Q`, the bound on the number of references per production and the finiteness
  of `V₀` are kept in the first result; whether any of them can be dropped is not treated here.
* The cell-4 bound is one-sided: it says nothing about which laws are in cell 4.

## Tags

uniform return, open block, first-return mass, cell 4, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **In cell 4 the local rate is at most one at every rule**: for every row function in cell 4
(global rate one at every rule, and the law does not finish), the local rate is at most one at every
rule. -/
theorem localRate_le_one_of_isCell4 {Q : ∀ R, G.Production R → ℝ≥0∞} (h : G.IsCell4 Q) (R : V) :
    G.localRate Q R ≤ 1 :=
  (NonnegKernel.convergenceNorm_le_rowGrowthRate (G.meanMatrix Q) R).trans_eq (h.1 R)

variable [Countable V]

/-- **Uniform return where every rule can finish: no open block at the rule, or an infinite
first-return mass**: at an irreducible law whose derivation finishes with positive probability
from every rule, with at most `bd` references per production and expected `V₀`-mass at least `c > 0`
within `n₀` generations from every rule (`V₀` finite), at every rule `o` either the derivation from
`o` cut at `{o}` finishes with probability one or the first-return mass `frm_o(1)` is infinite. -/
theorem unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_uniformReturn_of_pos
    {Q : G.ProperLaw} (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {V₀ : Set V} (hV₀ : V₀.Finite) {bd n₀ : ℕ}
    (hbd : G.RefsBoundedBy bd) {c : ℝ≥0∞} (hc : 0 < c)
    (hmass : ∀ R, c ≤ ∑ k ∈ Finset.range n₀, ∑' S, V₀.indicator ((G.meanMatrix Q.rows ^ k) R) S)
    (o : V) : G.unfinishedMass Q.rows {o} o = 0 ∨ G.firstReturnMass Q.rows o = ⊤ := by
  by_cases hf : G.firstReturnMass Q.rows o = ⊤
  · exact Or.inr hf
  left
  have hne : V₀.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have := hmass o
    simp only [h0, Set.indicator_empty, tsum_zero, Finset.sum_const_zero,
      nonpos_iff_eq_zero] at this
    exact hc.ne' this
  set B : ℝ≥0∞ := ∑ k ∈ Finset.range n₀, (bd : ℝ≥0∞) ^ k
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd)
  have hcB : 0 < c / B := ENNReal.div_pos hc.ne' hB
  obtain ⟨hlt, hle⟩ := avoidanceVector_le_one_sub_of_hubFloor (A := V₀) hcB
    (div_add_avoidanceVector_le_one_of_uniformReturn Q V₀ hbd hmass)
  have hno : ¬ G.HasOpenBlock Q.rows V₀ := fun ⟨R, _, hR⟩ =>
    hR (finiteLeafUnfinishedMass_eq_zero_of_avoidanceVector_le Q V₀ hlt hle R)
  have hV : IsCoreRuleSet ({o} : Set V) := ⟨Set.finite_singleton o, Set.singleton_nonempty o⟩
  have hfin : G.finiteLeafUnfinishedMass Q.rows {o} o = 0 := by
    by_contra h0
    exact hno ((hasOpenBlock_iff_of_isCoreRuleSet hirr hq hV ⟨hV₀, hne⟩).1
      ⟨o, Set.mem_singleton o, h0⟩)
  have hinf : G.infiniteLeafUnfinishedMass Q.rows {o} o = 0 := by
    refine infiniteLeafUnfinishedMass_eq_zero Q {o} ?_
    rw [potential_taboo_apply_eq_firstEntranceKernel_smul Q.rows {o} ⟨o, Set.mem_singleton o⟩,
      NonnegKernel.smul_apply, tsum_eq_single ⟨o, Set.mem_singleton o⟩ fun j hj =>
        absurd (Subtype.ext (Set.mem_singleton_iff.1 j.2)) hj,
      mul_one, NonnegKernel.firstEntranceKernel_singleton_apply_self]
    exact hf
  rw [← finiteLeafUnfinishedMass_add_infiniteLeafUnfinishedMass, hfin, hinf, add_zero]

end CountableSkeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.HubFloorFinishing
import PricedGrammars.Countable.OpenBlockZeroOne
import PricedGrammars.Countable.UniformReturnVisits

/-!
# Visits at an irreducible mean matrix, with no rule asked to finish

At a proper law whose mean matrix is irreducible, almost surely a derivation that visits one rule at
infinitely many depths visits every rule at infinitely many depths. So local survival, the local
extinction probabilities and strong local survival do not depend on the rule or the finite rule set
at which they are read. Nothing is asked of the finishing probabilities, which may be zero: the
skeleton need not be productive.

## Main results

Throughout: countably many rules and a proper law `Q`.

* `PricedGrammars.CountableSkeleton.ae_mem_locallyExtinct_singleton_of_pow_ne_zero` — if
  `M_Q^k(o, S) ≠ 0` for some `k` and some `S ∈ A`, then from every rule, almost surely, a derivation
  that visits `A` at finitely many depths visits `o` at finitely many depths.
* `PricedGrammars.CountableSkeleton.localExtinctionProb_eq_of_isIrreducible` — at an irreducible
  `M_Q`, `q(R, A) = q(R, B)` for all finite nonempty rule sets `A` and `B`.
* `PricedGrammars.CountableSkeleton.hasStrongLocalSurvival_of_localExtinctionProb_singleton_eq` —
  at an irreducible `M_Q`, `q(R, {o}) = q(R)` at every rule `R`, for one rule `o`, is strong local
  survival;
  `CountableSkeleton.hasStrongLocalSurvival_of_blockGrowthRate_lt_one_of_isIrreducible` — at a
  strictly positive law with `ρ_blk(o) < 1` it holds.
* `CountableSkeleton.unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_isIrreducible` — with at
  most `bd` references per production and a uniform return to a finite rule set, at an irreducible
  `M_Q`: at every rule `o`, `em_{{o}}(o) = 0` or `frm_o(1) = ∞`.

## Modeling decisions

* Visiting `A` at finitely many depths is `MarkedGaltonWatson.LocallyExtinct G.mult A R` under the
  production array of the law, and its probability is `CountableSkeleton.localExtinctionProb`.
* Irreducibility is that of the mean matrix, so a production of probability zero does not count.

## Scope

* The open-block bit is not treated here: without a positive finishing probability at every rule it
  can depend on the rule set
  (`PricedGrammars.CountableSkeleton.BranchingClimbWitness.hasOpenBlock_and_not_hasOpenBlock`).
* Reducible laws are treated only through `M_Q^k(o, S) ≠ 0`.

## Tags

local survival, strong local survival, irreducible mean matrix, zero-one law, uniform return
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} [Countable V]

/-- **Visits to a rule force visits to the rules it reaches**: if some power of the mean matrix has
a nonzero entry from `o` to a rule of `A`, then from every rule, almost surely, a derivation tree
with nodes of `A` at finitely many depths has `o`-nodes at finitely many depths. -/
theorem ae_mem_locallyExtinct_singleton_of_pow_ne_zero (Q : G.ProperLaw) {o S : V} {A : Set V}
    (hS : S ∈ A) {k : ℕ} (hk : (G.meanMatrix Q.rows ^ k) o S ≠ 0) (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw,
      ω ∈ LocallyExtinct G.mult A R → ω ∈ LocallyExtinct G.mult {o} R := by
  rw [← lintegral_generationVector_mult Q k o S] at hk
  obtain ⟨u, -, hu, hpos⟩ :=
    exists_measure_isNode_pos_of_lintegral_generationVector_ne_zero Q.productionMeasure hk
  have hlt := measure_avoidsFrom_zero_lt_one_of_measure_isNode_pos _ measurableChildren_mult
    (A := A) (hu ▸ hS) hpos
  have h : ∀ᵐ ω ∂Q.productionArrayLaw, ∀ n,
      ω ∈ AvoidsFrom G.mult A n R → ω ∈ LocallyExtinct G.mult {o} R :=
    ae_all_iff.2 fun n => ae_mem_locallyExtinct_of_avoid_lt_one Q.productionMeasure
      measurableChildren_mult A n R o hlt
  filter_upwards [h] with ω h hω
  rw [locallyExtinct_eq_iUnion_avoidsFrom, Set.mem_iUnion] at hω
  exact hω.elim h

/-- **At an irreducible mean matrix, finitely many visits to one rule set are finitely many to every
finite one**: almost surely a derivation tree that visits a nonempty set `A` of rules at finitely
many depths visits a finite set `B` of rules at finitely many depths, from every rule. -/
theorem ae_mem_locallyExtinct_of_isIrreducible {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {A B : Set V} (hA : A.Nonempty) (hB : B.Finite)
    (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw,
      ω ∈ LocallyExtinct G.mult A R → ω ∈ LocallyExtinct G.mult B R := by
  filter_upwards [ae_mem_locallyExtinct_union_of_avoid_lt_one Q.productionMeasure
    measurableChildren_mult hB (fun T _ => productionArrayLaw_avoidsFrom_zero_lt_one hirr hA T) R]
    with ω h hω
  rw [mem_locallyExtinct_iff_finite]
  exact (mem_locallyExtinct_iff_finite.1 (h hω)).subset fun u hu => ⟨hu.1, Or.inr hu.2⟩

/-- **One local extinction probability at an irreducible mean matrix**: `q(R, A) = q(R, B)` for all
finite nonempty rule sets `A` and `B`. -/
theorem localExtinctionProb_eq_of_isIrreducible {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {A B : Set V} (hA : IsCoreRuleSet A)
    (hB : IsCoreRuleSet B) (R : V) :
    G.localExtinctionProb Q.rows A R = G.localExtinctionProb Q.rows B R := by
  rw [← productionArrayLaw_locallyExtinct, ← productionArrayLaw_locallyExtinct]
  exact le_antisymm (measure_mono_ae (ae_mem_locallyExtinct_of_isIrreducible hirr hA.2 hB.1 R))
    (measure_mono_ae (ae_mem_locallyExtinct_of_isIrreducible hirr hB.2 hA.1 R))

/-- **Strong local survival read at one rule**: at an irreducible mean matrix, if
`q(R, {o}) = q(R)` at every rule `R`, for one rule `o`, the law has strong local survival. -/
theorem hasStrongLocalSurvival_of_localExtinctionProb_singleton_eq {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (h : ∀ R, G.localExtinctionProb Q.rows {o} R = G.extinctionVector Q.rows R) :
    G.HasStrongLocalSurvival Q.rows := fun _ hA hAne R =>
  (localExtinctionProb_eq_of_isIrreducible hirr ⟨hA, hAne⟩
    ⟨Set.finite_singleton o, Set.singleton_nonempty o⟩ R).trans (h R)

/-- **Below block growth rate one local survival is strong**, at a strictly positive law with an
irreducible mean matrix, on any skeleton. -/
theorem hasStrongLocalSurvival_of_blockGrowthRate_lt_one_of_isIrreducible {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (ho : G.blockGrowthRate Q.rows o < 1) : G.HasStrongLocalSurvival Q.rows :=
  hasStrongLocalSurvival_of_localExtinctionProb_singleton_eq hirr
    (localExtinctionProb_singleton_eq_of_blockGrowthRate_lt_one hQ hirr ho)

/-- **Uniform return to a finite rule set: no unfinished mass at the rule, or an infinite
first-return mass**: at an irreducible mean matrix, with at most `bd` references per production and
expected `V₀`-mass at least `c > 0` within `n₀` generations from every rule (`V₀` finite), at every
rule `o` either the derivation from `o` cut at `{o}` finishes with probability one or `frm_o(1)` is
infinite. No rule need be able to finish. -/
theorem unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_isIrreducible
    {Q : G.ProperLaw} (hirr : (G.meanMatrix Q.rows).IsIrreducible) {V₀ : Set V}
    (hV₀ : V₀.Finite) {bd n₀ : ℕ}
    (hbd : G.RefsBoundedBy bd) {c : ℝ≥0∞} (hc : 0 < c)
    (hmass : ∀ R, c ≤ ∑ k ∈ Finset.range n₀, ∑' S, V₀.indicator ((G.meanMatrix Q.rows ^ k) R) S)
    (o : V) : G.unfinishedMass Q.rows {o} o = 0 ∨ G.firstReturnMass Q.rows o = ⊤ := by
  by_cases hf : G.firstReturnMass Q.rows o = ⊤
  · exact Or.inr hf
  left
  have hfin : G.finiteLeafUnfinishedMass Q.rows {o} o = 0 := by
    refine finiteLeafUnfinishedMass_eq_zero_of_ae Q {o} (fun S => ?_) o
    filter_upwards [ae_mem_extinct_or_not_mem_locallyExtinct_of_uniformReturn Q V₀ hbd hc hmass S,
      ae_mem_locallyExtinct_of_isIrreducible hirr (Set.singleton_nonempty o) hV₀ S] with ω h1 h2
    exact h1.imp_right fun h hω => h (h2 hω)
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

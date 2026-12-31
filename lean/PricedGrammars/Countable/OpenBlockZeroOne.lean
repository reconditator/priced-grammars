/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KilledTree
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.CoreRuleSetEvents
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.HubFloorFinishing

/-!
# The open-block bit: survival with finitely many visits, strong local survival, cells 7s and 7n

At an irreducible law (`M_Q` irreducible) whose derivation finishes with positive probability from
every rule (true at a strictly positive law on a productive skeleton,
`CountableSkeleton.IsPositiveLaw.extinctionVector_pos`), the open-block bit `HasOpenBlock Q V₀`
is read as an event of the derivation tree of the law
(`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`). It is the event that the
derivation survives while visiting `V₀` at finitely many depths, with positive probability,
from any rule. Hence it does not depend on the core rule set, it is the negation of strong local
survival, and within cell 7 it splits cell 7s from cell 7n. A rule may have infinitely many
productions and no condition on the local rate is used.

## Main results

Throughout: countably many rules, `M_Q` irreducible, and `q(R) > 0` at every rule.

* `CountableSkeleton.productionArrayLaw_locallyExtinct_diff_extinct_pos_iff_hasOpenBlock` —
  `V₀` nonempty: at every rule, the derivation survives with `V₀` visited at finitely many
  depths with positive probability iff `Q` has an open block at `V₀`;
  `PricedGrammars.CountableSkeleton.extinctionVector_lt_localExtinctionProb_iff_hasOpenBlock` —
  the same as `q(R) < q(R, V₀)`.
* `PricedGrammars.CountableSkeleton.hasOpenBlock_iff_of_isCoreRuleSet` — two core rule sets carry
  the same open-block bit.
* `PricedGrammars.CountableSkeleton.hasStrongLocalSurvival_iff_not_hasOpenBlock`,
  `PricedGrammars.CountableSkeleton.isCell7s_iff_not_hasOpenBlock`,
  `PricedGrammars.CountableSkeleton.isCell7n_iff_hasOpenBlock` — strong local survival is no open
  block; in cell 7, cell 7s is no open block and cell 7n an open block.
* `PricedGrammars.CountableSkeleton.forall_localExtinctionProb_eq_iff_hasStrongLocalSurvival` —
  strong local survival read from one rule is strong local survival from every rule.
* `PricedGrammars.CountableSkeleton.hasStrongLocalSurvival_of_blockGrowthRate_lt_one` — at a
  strictly positive irreducible law on a productive skeleton with `ρ_blk(o) < 1`, local survival
  is strong.
* `CountableSkeleton.unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_uniformReturn` — at a
  strictly positive irreducible law on a productive skeleton with at most `bd` references per
  production and a uniform return to a finite rule set, at every rule `o`: `em_{{o}}(o) = 0` or
  `frm_o(1) = ∞`.
* `PricedGrammars.CountableSkeleton.lintegral_encard_entranceLine_singleton` — for every law and
  rule `o` (no hypothesis beyond countably many rules), the expected number of first `o`-nodes
  below an `o`-node is `frm_o(1)`: the mean of the offspring law of the embedded tree of `o`-nodes
  (`MarkedGaltonWatson.lintegral_powENat_entranceGeneration_succ`).

## Modeling decisions

* "Survives and visits `V₀` at finitely many depths" is
  `LocallyExtinct G.mult V₀ R \ Extinct G.mult R` under the production array of the law; its
  probability is `q(R, V₀) − q(R)` (`productionArrayLaw_locallyExtinct_diff_extinct_add`), so the
  analytic and the event forms are one statement read twice.
* The piece cut at `V₀` is the tree of the killed region on the same production array; its
  reference multisets are `MarkedGaltonWatson.killedChildren V₀ G.mult`
  (`killedRegion_mult_eq_killedChildren`).
* The hypothesis `q > 0` at every rule stands for the pair "strictly positive law, productive
  skeleton", the only use of either.

## Scope

* The rule set must be nonempty (the bit at the empty set is zero); finiteness of `V₀` is used
  only where two rule sets are compared.
* Reducible laws are not treated: irreducibility is used to reach every rule from every rule.
* No rule-local criterion for the open-block bit at local rate above one is given.

## Tags

open block, strong local survival, cells, zero-one law, killed region, local survival
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The tree of the killed region at `V₀` is the tree killed at `V₀`. -/
theorem killedRegion_mult_eq_killedChildren (V₀ : Set V) :
    (G.killedRegion V₀).mult = killedChildren V₀ G.mult := rfl

variable [Countable V]

/-- **At an irreducible law the derivation meets every nonempty rule set with positive
probability**: from every rule the tree avoids a nonempty set `A` with probability below one. -/
theorem productionArrayLaw_avoidsFrom_zero_lt_one {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {A : Set V} (hA : A.Nonempty) (T : V) :
    Q.productionArrayLaw (AvoidsFrom G.mult A 0 T) < 1 := by
  obtain ⟨S, hS⟩ := hA
  obtain ⟨k, hk⟩ := hirr.exists_pow_apply_ne_zero T S
  rw [← lintegral_generationVector_mult Q k T S] at hk
  obtain ⟨u, -, hu, hpos⟩ :=
    exists_measure_isNode_pos_of_lintegral_generationVector_ne_zero Q.productionMeasure hk
  exact measure_avoidsFrom_zero_lt_one_of_measure_isNode_pos _ measurableChildren_mult
    (hu ▸ hS) hpos

/-- **Survival with finitely many visits does not depend on the start**: at an irreducible law
whose derivation finishes with positive probability from every rule, if from one rule the
derivation survives with `A` visited at finitely many depths with positive probability, it
does so from every rule. -/
theorem productionArrayLaw_locallyExtinct_diff_extinct_pos_of_pos {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    {A : Set V} {R : V}
    (h : 0 < Q.productionArrayLaw (LocallyExtinct G.mult A R \ Extinct G.mult R)) (S : V) :
    0 < Q.productionArrayLaw (LocallyExtinct G.mult A S \ Extinct G.mult S) := by
  obtain ⟨k, hk⟩ := hirr.exists_pow_apply_ne_zero S R
  rw [← lintegral_generationVector_mult Q k S R] at hk
  obtain ⟨u, -, hu, hpos⟩ :=
    exists_measure_isNode_pos_of_lintegral_generationVector_ne_zero Q.productionMeasure hk
  refine measure_locallyExtinct_diff_extinct_pos_of_isNode _ measurableChildren_mult hpos
    (hu ▸ h) fun T => ?_
  rw [← ProperLaw.productionArrayLaw, productionArrayLaw_extinct]
  exact hq T

/-- **The open-block bit is the event "survives, visiting `V₀` at finitely many depths"**: at
an irreducible law whose derivation finishes with positive probability from every rule, and a
nonempty rule set `V₀`, from every rule the derivation survives with `V₀` visited at finitely many
depths with positive probability iff the law has an open block at `V₀`. -/
theorem productionArrayLaw_locallyExtinct_diff_extinct_pos_iff_hasOpenBlock {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    {V₀ : Set V} (hV₀ : V₀.Nonempty) (R : V) :
    0 < Q.productionArrayLaw (LocallyExtinct G.mult V₀ R \ Extinct G.mult R) ↔
      G.HasOpenBlock Q.rows V₀ := by
  have hq' : ∀ S, 0 < markArrayLaw Q.productionMeasure (Extinct G.mult S) := fun S => by
    rw [← ProperLaw.productionArrayLaw, productionArrayLaw_extinct]
    exact hq S
  constructor
  · intro h
    obtain ⟨S, hS⟩ := hV₀
    have hS' := productionArrayLaw_locallyExtinct_diff_extinct_pos_of_pos hirr hq h S
    obtain ⟨T, hT, hne⟩ :=
      exists_measure_finite_diff_extinct_killedChildren_ne_zero Q.productionMeasure hS hS'.ne'
    exact (hasOpenBlock_iff Q V₀).2 ⟨T, hT, pos_iff_ne_zero.2 hne⟩
  · intro h
    obtain ⟨T, hT, hpos⟩ := (hasOpenBlock_iff Q V₀).1 h
    have hT' : 0 < Q.productionArrayLaw (LocallyExtinct G.mult V₀ T \ Extinct G.mult T) := by
      refine measure_locallyExtinct_diff_extinct_pos_of_finite_entersAt _ measurableChildren_mult
        (lt_of_lt_of_le hpos (measure_mono fun ω hω => ⟨hω.2, ?_⟩)) hq'
      exact finite_entersAt_of_finite_coreLeaves hω.1
    exact productionArrayLaw_locallyExtinct_diff_extinct_pos_of_pos hirr hq hT' R

/-- The local extinction probability equals the extinction probability iff surviving with `A`
visited at finitely many depths is a null event. -/
theorem localExtinctionProb_eq_extinctionVector_iff (Q : G.ProperLaw) (A : Set V) (R : V) :
    G.localExtinctionProb Q.rows A R = G.extinctionVector Q.rows R ↔
      Q.productionArrayLaw (LocallyExtinct G.mult A R \ Extinct G.mult R) = 0 := by
  have h := productionArrayLaw_locallyExtinct_diff_extinct_add Q A R
  have hq : G.extinctionVector Q.rows R ≠ ⊤ := by
    rw [← productionArrayLaw_extinct]
    exact measure_ne_top _ _
  constructor
  · intro he
    rw [he] at h
    exact (ENNReal.add_left_inj hq).1 (h.trans (zero_add _).symm)
  · intro h0
    rw [← h, h0, zero_add]

/-- **The open-block bit as `q(R) < q(R, V₀)`, at every rate**: at an irreducible law whose
derivation finishes with positive probability from every rule, and a nonempty rule set `V₀`, at
every rule the extinction probability is below the probability of visiting `V₀` at finitely many
depths iff the law has an open block at `V₀`. -/
theorem extinctionVector_lt_localExtinctionProb_iff_hasOpenBlock {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    {V₀ : Set V} (hV₀ : V₀.Nonempty) (R : V) :
    G.extinctionVector Q.rows R < G.localExtinctionProb Q.rows V₀ R ↔
      G.HasOpenBlock Q.rows V₀ := by
  rw [← productionArrayLaw_locallyExtinct_diff_extinct_pos_iff_hasOpenBlock hirr hq hV₀ R,
    lt_iff_le_and_ne, pos_iff_ne_zero, Ne, Ne,
    ← localExtinctionProb_eq_extinctionVector_iff, eq_comm (a := G.extinctionVector Q.rows R)]
  exact and_iff_right (extinctionVector_le_localExtinctionProb Q.rows V₀ R)

/-- **The open-block bit does not depend on the core rule set, at every rate**: at an irreducible
law whose derivation finishes with positive probability from every rule, two core rule sets carry
the same open-block bit. -/
theorem hasOpenBlock_iff_of_isCoreRuleSet {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    {V₀ V₁ : Set V} (hV₀ : IsCoreRuleSet V₀) (hV₁ : IsCoreRuleSet V₁) :
    G.HasOpenBlock Q.rows V₀ ↔ G.HasOpenBlock Q.rows V₁ := by
  obtain ⟨R, -⟩ := hV₀.2
  rw [← productionArrayLaw_locallyExtinct_diff_extinct_pos_iff_hasOpenBlock hirr hq hV₀.2 R,
    ← productionArrayLaw_locallyExtinct_diff_extinct_pos_iff_hasOpenBlock hirr hq hV₁.2 R,
    ← measure_locallyExtinct_union_diff_extinct Q.productionMeasure measurableChildren_mult hV₁.1
      (fun T _ => productionArrayLaw_avoidsFrom_zero_lt_one hirr hV₀.2 T) R, Set.union_comm,
    measure_locallyExtinct_union_diff_extinct Q.productionMeasure measurableChildren_mult hV₀.1
      (fun T _ => productionArrayLaw_avoidsFrom_zero_lt_one hirr hV₁.2 T) R]

/-- **Strong local survival is no open block, at every rate**: at an irreducible law whose
derivation finishes with positive probability from every rule, the law has strong local survival
iff it has no open block at a core rule set `V₀`. -/
theorem hasStrongLocalSurvival_iff_not_hasOpenBlock {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) :
    G.HasStrongLocalSurvival Q.rows ↔ ¬ G.HasOpenBlock Q.rows V₀ := by
  rw [hasStrongLocalSurvival_iff]
  constructor
  · intro h hb
    obtain ⟨R, -⟩ := hV₀.2
    have := (productionArrayLaw_locallyExtinct_diff_extinct_pos_iff_hasOpenBlock hirr hq hV₀.2
      R).2 hb
    exact this.ne' (h V₀ hV₀.1 hV₀.2 R)
  · intro h A hA hAne R
    by_contra hne
    exact h ((hasOpenBlock_iff_of_isCoreRuleSet hirr hq ⟨hA, hAne⟩ hV₀).1
      ((productionArrayLaw_locallyExtinct_diff_extinct_pos_iff_hasOpenBlock hirr hq hAne R).1
        (pos_iff_ne_zero.2 hne)))

/-- **Cell 7s is no open block**: at an irreducible law in cell 7 whose derivation finishes with
positive probability from every rule, the law is in cell 7s iff it has no open block at a core
rule set `V₀`. -/
theorem isCell7s_iff_not_hasOpenBlock {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) (h7 : G.IsCell7 Q.rows) :
    G.IsCell7s Q.rows ↔ ¬ G.HasOpenBlock Q.rows V₀ := by
  rw [IsCell7s, and_iff_right h7, hasStrongLocalSurvival_iff_not_hasOpenBlock hirr hq hV₀]

/-- **Cell 7n is an open block**: at an irreducible law in cell 7 whose derivation finishes with
positive probability from every rule, the law is in cell 7n iff it has an open block at a core
rule set `V₀`. -/
theorem isCell7n_iff_hasOpenBlock {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) (h7 : G.IsCell7 Q.rows) :
    G.IsCell7n Q.rows ↔ G.HasOpenBlock Q.rows V₀ := by
  rw [IsCell7n, and_iff_right h7, hasStrongLocalSurvival_iff_not_hasOpenBlock hirr hq hV₀,
    not_not]

/-- **Strong local survival does not depend on the start rule**: at an irreducible law whose
derivation finishes with positive probability from every rule, if from one rule `R` every finite
nonempty rule set is visited at infinitely many depths almost surely on survival
(`q(R, A) = q(R)`), then so it is from every rule. -/
theorem forall_localExtinctionProb_eq_iff_hasStrongLocalSurvival {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (R : V) :
    (∀ A : Set V, A.Finite → A.Nonempty →
        G.localExtinctionProb Q.rows A R = G.extinctionVector Q.rows R) ↔
      G.HasStrongLocalSurvival Q.rows := by
  refine ⟨fun h A hA hAne S => ?_, fun h A hA hAne => h A hA hAne R⟩
  rw [localExtinctionProb_eq_extinctionVector_iff]
  by_contra hne
  have := productionArrayLaw_locallyExtinct_diff_extinct_pos_of_pos hirr hq
    (pos_iff_ne_zero.2 hne) R
  exact this.ne' ((localExtinctionProb_eq_extinctionVector_iff Q A R).1 (h A hA hAne))

/-- **Below block growth rate one local survival is strong**: at an irreducible strictly positive
law on a productive skeleton with `ρ_blk(o) < 1`, the law has strong local survival. -/
theorem hasStrongLocalSurvival_of_blockGrowthRate_lt_one (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (ho : G.blockGrowthRate Q.rows o < 1) : G.HasStrongLocalSurvival Q.rows := by
  have hq : ∀ R, 0 < G.extinctionVector Q.rows R := fun R => hQ.extinctionVector_pos (hG R)
  have hV : IsCoreRuleSet ({o} : Set V) := ⟨Set.finite_singleton o, Set.singleton_nonempty o⟩
  rw [hasStrongLocalSurvival_iff_not_hasOpenBlock hirr hq hV,
    ← productionArrayLaw_locallyExtinct_diff_extinct_pos_iff_hasOpenBlock hirr hq hV.2 o,
    pos_iff_ne_zero, not_not, ← localExtinctionProb_eq_extinctionVector_iff]
  exact localExtinctionProb_singleton_eq_of_blockGrowthRate_lt_one hQ hirr ho o

/-- **Uniform return to a finite rule set: no open block at the rule, or an infinite first-return
mass**: at an irreducible strictly positive law on a productive skeleton with at most `bd`
references per production, and expected `V₀`-mass at least `c > 0` within `n₀` generations from
every rule (`V₀` finite), at every rule `o` either the derivation from `o` cut at `{o}` finishes
with probability one or the first-return mass `frm_o(1)` is infinite. -/
theorem unfinishedMass_eq_zero_or_firstReturnMass_eq_top_of_uniformReturn (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    {V₀ : Set V} (hV₀ : V₀.Finite) {bd n₀ : ℕ} (hbd : G.RefsBoundedBy bd) {c : ℝ≥0∞}
    (hc : 0 < c)
    (hmass : ∀ R, c ≤ ∑ k ∈ Finset.range n₀, ∑' S, V₀.indicator ((G.meanMatrix Q.rows ^ k) R) S)
    (o : V) : G.unfinishedMass Q.rows {o} o = 0 ∨ G.firstReturnMass Q.rows o = ⊤ := by
  by_cases hf : G.firstReturnMass Q.rows o = ⊤
  · exact Or.inr hf
  left
  have hq : ∀ R, 0 < G.extinctionVector Q.rows R := fun R => hQ.extinctionVector_pos (hG R)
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

/-- **The mean number of first `o`-nodes below an `o`-node is the first-return mass**: under the
production array of a law, the expected number of nodes of the entrance line into `{o}` below a
root of rule `o` (counted in `[0, ∞]`, infinite pieces included) is `frm_o(1)`. -/
theorem lintegral_encard_entranceLine_singleton (Q : G.ProperLaw) (o : V) :
    ∫⁻ ω, ((entranceLine G.mult {o} o ω).encard : ℝ≥0∞) ∂Q.productionArrayLaw =
      G.firstReturnMass Q.rows o := by
  simp_rw [entranceLine_eq_setOf_entersAt, encard_entersAt_singleton]
  have h := lintegral_tsum_sum_generation_killedRegion_mult Q {o} ⟨o, rfl⟩ ⟨o, rfl⟩
  rw [NonnegKernel.firstEntranceKernel_singleton_apply_self] at h
  exact h

end CountableSkeleton

end PricedGrammars

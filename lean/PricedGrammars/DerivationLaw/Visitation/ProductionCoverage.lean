/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.Probability.CoveringTime
public import PricedGrammars.Pricing.ConditionedKeptLaw
import PricedGrammars.Classical.Probability.CoveringTimeLaw
import PricedGrammars.Classical.Probability.RejectionSamplingLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann

/-!
# Production coverage: avoiding productions, using them, and collecting them all

Under proper subcritical rows `Q`, a derivation drawn from a rule `s` either applies a given
production `q` somewhere or it does not. This file reads the chance of each through the kept
probability `Skeleton.keptProb` of `PricedGrammars.Pricing.ConditionedKeptLaw`, the tree total of
the rows with some productions' terms left out:

* the derivations from `s` that use no production of a finite set `A` have mass
  `keptProb Q (G.avoidKept A) s`, the kept probability of `A`'s complement (the least solution
  of the finishing system with `A`'s terms left out, `Skeleton.isLeast_keptProb` of
  `PricedGrammars.Pricing.NamedLawSupport`);
* a draw uses `q` with probability `1 − keptProb Q (G.avoidKept {q}) s`, which is positive when
  the rule of `q` is reachable from `s` (strictly positive rows);
* under independent draws from `s`, the mean number of draws until every production of `A` has been
  used is, at strictly positive rows,
  `Σ_{∅ ≠ B ⊆ A} (−1)^{|B|+1} / (1 − keptProb Q (G.avoidKept B) s)`, finite when every production of
  `A` is reachable from `s`, and `(1 − keptProb Q (G.avoidKept {q}) s)⁻¹` for one production; when
  some production of `A` is not reachable from `s` it is never used and the mean is infinite.

## Main definitions

* `Skeleton.avoidKept` — the kept family off a finite set of productions: at each rule, the
  productions outside the set.

## Main results

* `Skeleton.derivationMeasure_forall_notMem_uses` — at proper subcritical rows, the derivation law
  of the derivations using no production of `A` is the kept probability of `A`'s complement (read
  through `Skeleton.derivationMeasure_setOf_forall_mem_uses` of
  `PricedGrammars.Pricing.ConditionedKeptLaw`).
* `Skeleton.derivationMeasure_mem_uses` — at proper subcritical rows, a draw uses `q` with
  probability one minus the kept probability of the complement of `{q}`.
* `Skeleton.derivationMeasure_mem_uses_pos`, `Skeleton.keptProb_avoidKept_lt_one`,
  `Skeleton.keptProb_avoidKept_singleton_lt_one` — at proper, strictly positive, subcritical rows,
  a production whose rule is reachable from `R` is used with positive probability, so the
  avoidance mass of any set containing it is below one at `R`.
* `Skeleton.lintegral_coverTime_singleton_uses` — at proper subcritical rows, the mean number of
  independent draws until `q` is used is `(1 − keptProb Q (G.avoidKept {q}) s)⁻¹` in `[0, ∞]`.
* `Skeleton.lintegral_coverTime_uses_ne_top`, `Skeleton.toReal_lintegral_coverTime_uses` — at
  proper, strictly positive, subcritical rows and for a finite set `A` of productions each of
  whose rules is reachable from `s`, the mean covering time of `A` is finite and equals the
  inclusion–exclusion sum.
* `Skeleton.reach_of_mem_uses` — a derivation applies only productions of rules its root reaches.
* `Skeleton.isMaskProductive_avoidKept_iff` — the start derives once the productions of `A` are
  masked exactly when some derivation from it uses none of them; no law is read.
* `Skeleton.lintegral_coverTime_uses_eq_top`, `Skeleton.lintegral_coverTime_uses_ne_top_iff` — at
  proper subcritical rows the mean covering time of a set with a production of an unreached rule is
  infinite; at strictly positive rows it is finite exactly when every production of the set has a
  reached rule.

## Modeling decisions

* **The law.** The law of a draw from `s` is `G.derivationMeasure Q hQp s` at proper rows `Q`;
  the statements that read it as a probability measure carry subcriticality
  (`G.IsSubcriticalLaw Q`), and those that need a production to be used with positive chance
  carry strict positivity (`G.IsPositiveLaw Q`). Pricing outputs and the rows a cut pricing draws
  on a skeleton have all three properties.
* **Using a production.** A derivation uses `q` when `q ∈ τ.uses`, the multiset of its
  applications; it uses no production of `A` when `∀ q ∈ A, q ∉ τ.uses`.
* **Avoidance through the kept probability.** The avoidance mass of `A` is
  `keptProb Q (G.avoidKept A)`, the tree total of the rows with `A`'s terms left out,
  unrenormalised; no row is renormalised or replaced.
* **Reachability** is `G.Reach R q.1`, reflexive, so a production of `R` itself counts.
* **Draws and covering time.** Independent draws are `Measure.infinitePi` of copies of the law
  from `s`; the covering time is `ProbabilityTheory.RejectionSampling.coverTime` of the events
  `{τ | q ∈ τ.uses}`, counted in draws. The inclusion–exclusion sum has signs, so it is stated for
  the real part of the mean, together with finiteness.

## Scope

* The positivity results need strictly positive rows; with a zero row entry a reachable
  production may never be used.
* The mean covering time of a set of productions is computed only when the rule of every
  production of the set is reachable from the start; otherwise it is infinite. For one production
  the identity `Skeleton.lintegral_coverTime_singleton_uses` carries no reachability hypothesis.

## Tags

production coverage, avoidance, kept probability, coupon collector, covering time
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

section Avoid

variable {V : Type*} [Fintype V] (G : Skeleton V)

open scoped Classical in
/-- **The kept family off a finite set of productions**: at a rule `R`, the productions `p` of `R`
with `⟨R, p⟩ ∉ A`, the complement of `A` read rule by rule. -/
noncomputable def avoidKept (A : Finset (Σ T : V, G.Production T)) (R : V) :
    Finset (G.Production R) :=
  Finset.univ.filter fun p => (⟨R, p⟩ : Σ T : V, G.Production T) ∉ A

end Avoid

section Law

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The avoidance mass.** At proper subcritical rows, the derivations from `s` that use no
production of the finite set `A` have mass `keptProb Q (G.avoidKept A) s`, the kept probability
of `A`'s complement. -/
theorem derivationMeasure_forall_notMem_uses (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (A : Finset (Σ T : V, G.Production T)) (s : V) :
    G.derivationMeasure Q hQp s {τ | ∀ q ∈ A, q ∉ τ.uses} =
      G.keptProb Q (G.avoidKept A) s := by
  rw [← derivationMeasure_setOf_forall_mem_uses hQp hsub]
  congr 1
  ext τ
  classical
  simp only [Set.mem_ofPred_eq, avoidKept, Finset.mem_filter_univ]
  exact ⟨fun h q hq hqA => h q hqA hq, fun h q hqA hq => h q hq hqA⟩

/-- **The chance a draw uses a production.** At proper subcritical rows, a derivation from `s`
applies `q` with probability one minus the kept probability at `s` of the complement of
`{q}`. -/
theorem derivationMeasure_mem_uses (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) (q : Σ T : V, G.Production T) :
    G.derivationMeasure Q hQp s {τ | q ∈ τ.uses} =
      1 - G.keptProb Q (G.avoidKept {q}) s := by
  have := isProbabilityMeasure_derivationMeasure hQp hsub s
  rw [← derivationMeasure_forall_notMem_uses hQp hsub, ← prob_compl_eq_one_sub
    (MeasurableSet.of_discrete : MeasurableSet {τ : G.Derivation s | ∀ q' ∈ ({q} : Finset _),
      q' ∉ τ.uses})]
  congr 1
  ext τ
  simp

/-- **A reachable production is used with positive probability.** At proper, strictly positive,
subcritical rows, a derivation from `s` applies a production `q` whose rule is reachable from `s`
with positive probability. -/
theorem derivationMeasure_mem_uses_pos (hQp : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} {q : Σ T : V, G.Production T} (hR : G.Reach s q.1) :
    0 < G.derivationMeasure Q hQp s {τ | q ∈ τ.uses} := by
  have hU : 0 < G.expectedUses Q hQp s q.2 := by
    rw [VisitationNeumann.expectedUses_eq_expectedVisits_mul G hQp hsub s q.2]
    exact mul_pos (DivergenceRigidity.expectedVisits_pos_of_reach hQp hpos hsub hR)
      (hpos q.1 q.2)
  refine pos_iff_ne_zero.2 fun h0 => hU.ne' ?_
  have hae : (fun τ : G.Derivation s => (τ.useCount ⟨q.1, q.2⟩ : ℝ≥0∞)) =ᵐ[G.derivationMeasure
      Q hQp s] 0 := by
    refine ae_iff.2 (measure_mono_null (fun τ hτ => ?_) h0)
    classical
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Nat.cast_eq_zero, Derivation.useCount,
      Multiset.count_eq_zero, not_not] at hτ
    exact hτ
  rw [expectedUses, lintegral_congr_ae hae, Pi.zero_def, lintegral_zero, ENNReal.toReal_zero]

/-- **The avoidance mass is below one where the set is reachable.** At proper, strictly
positive, subcritical rows, the kept probability of the complement of `A` is below one at every
rule `R` from which the rule of some production of `A` is reachable. -/
theorem keptProb_avoidKept_lt_one (hQp : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {A : Finset (Σ T : V, G.Production T)} {R : V}
    (h : ∃ q ∈ A, G.Reach R q.1) : G.keptProb Q (G.avoidKept A) R < 1 := by
  obtain ⟨q, hqA, hR⟩ := h
  have := isProbabilityMeasure_derivationMeasure hQp hsub R
  rw [← derivationMeasure_forall_notMem_uses hQp hsub]
  calc G.derivationMeasure Q hQp R {τ | ∀ q ∈ A, q ∉ τ.uses}
      ≤ G.derivationMeasure Q hQp R {τ | q ∈ τ.uses}ᶜ :=
        measure_mono fun τ hτ => hτ q hqA
    _ = 1 - G.derivationMeasure Q hQp R {τ | q ∈ τ.uses} :=
        prob_compl_eq_one_sub MeasurableSet.of_discrete
    _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
        (derivationMeasure_mem_uses_pos hQp hpos hsub hR).ne'

/-- **The avoidance mass of one reachable production is below one.** Here `Q` is proper, strictly
positive and subcritical. -/
theorem keptProb_avoidKept_singleton_lt_one (hQp : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {R : V} {q : Σ T : V, G.Production T} (hR : G.Reach R q.1) :
    G.keptProb Q (G.avoidKept {q}) R < 1 :=
  keptProb_avoidKept_lt_one hQp hpos hsub ⟨q, Finset.mem_singleton_self q, hR⟩

/-- **The mean waiting time for one production.** At proper subcritical rows, under independent
draws from `s`, the mean number of draws until a draw applies `q` is
`(1 − keptProb Q (G.avoidKept {q}) s)⁻¹`, in `[0, ∞]` (infinite when `q` is never used). -/
theorem lintegral_coverTime_singleton_uses (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (q : Σ T : V, G.Production T) :
    ∫⁻ ω, (ProbabilityTheory.RejectionSampling.coverTime {q}
        (fun q' => {τ : G.Derivation s | q' ∈ τ.uses}) ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) =
      (1 - G.keptProb Q (G.avoidKept {q}) s)⁻¹ := by
  have := isProbabilityMeasure_derivationMeasure hQp hsub s
  simp_rw [ProbabilityTheory.RejectionSampling.coverTime_singleton_eq_costUntilAccept]
  rw [ProbabilityTheory.RejectionSampling.lintegral_costUntilAccept, lintegral_const,
    measure_univ, mul_one, derivationMeasure_mem_uses hQp hsub s q, one_div]

/-- **The mean covering time of a set of productions is finite** at proper, strictly positive,
subcritical rows, when the rule of every production of `A` is reachable from `s`. -/
theorem lintegral_coverTime_uses_ne_top (hQp : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} {A : Finset (Σ T : V, G.Production T)}
    (hA : ∀ q ∈ A, G.Reach s q.1) :
    ∫⁻ ω, (ProbabilityTheory.RejectionSampling.coverTime A
        (fun q => {τ : G.Derivation s | q ∈ τ.uses}) ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ≠ ⊤ := by
  have := isProbabilityMeasure_derivationMeasure hQp hsub s
  exact ProbabilityTheory.RejectionSampling.lintegral_coverTime_ne_top _
    (fun _ _ => MeasurableSet.of_discrete)
    fun q hq => (derivationMeasure_mem_uses_pos hQp hpos hsub (hA q hq)).ne'

/-- **The mean covering time of a set of productions.** At proper, strictly positive,
subcritical rows, when the rule of every production of `A` is reachable from `s`, the mean number
of independent draws from `s` until every production of `A` has been used is
`Σ_{∅ ≠ B ⊆ A} (−1)^{|B|+1} / (1 − keptProb Q (G.avoidKept B) s)`. -/
theorem toReal_lintegral_coverTime_uses (hQp : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} {A : Finset (Σ T : V, G.Production T)}
    (hA : ∀ q ∈ A, G.Reach s q.1) :
    (∫⁻ ω, (ProbabilityTheory.RejectionSampling.coverTime A
        (fun q => {τ : G.Derivation s | q ∈ τ.uses}) ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)).toReal =
      ∑ B ∈ A.powerset with B.Nonempty,
        (-1 : ℝ) ^ (B.card + 1) / (1 - (G.keptProb Q (G.avoidKept B) s).toReal) := by
  have := isProbabilityMeasure_derivationMeasure hQp hsub s
  rw [ProbabilityTheory.RejectionSampling.toReal_lintegral_coverTime _
    (fun _ _ => MeasurableSet.of_discrete)
    fun q hq => (derivationMeasure_mem_uses_pos hQp hpos hsub (hA q hq)).ne']
  refine Finset.sum_congr rfl fun B _ => ?_
  have hk : G.keptProb Q (G.avoidKept B) s =
      G.derivationMeasure Q hQp s (⋃ q ∈ B, {τ : G.Derivation s | q ∈ τ.uses})ᶜ := by
    rw [← derivationMeasure_forall_notMem_uses hQp hsub]
    congr 1
    ext τ
    simp
  rw [hk, prob_compl_eq_one_sub MeasurableSet.of_discrete,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    sub_sub_cancel, measureReal_def]

omit [DecidableEq V] in
/-- **A derivation applies only productions of rules its root reaches.** -/
theorem reach_of_mem_uses {R : V} (τ : G.Derivation R) {q : Σ T : V, G.Production T}
    (h : q ∈ τ.uses) : G.Reach R q.1 := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.uses, Multiset.mem_cons, Multiset.mem_sum] at h
    rcases h with rfl | ⟨c, -, hc⟩
    · exact CountFlow.UsedReaches.refl
    · refine CountFlow.UsedReaches.trans
        (CountFlow.UsedReaches.step CountFlow.UsedReaches.refl p trivial ?_) (ih c.1 c.2 hc)
      exact fun h0 => (Fin.cast h0 c.2).elim0

omit [DecidableEq V] in
/-- The start derives once a set of productions is masked exactly when some derivation from it uses
none of them. -/
theorem isMaskProductive_avoidKept_iff (A : Finset (Σ T : V, G.Production T)) (s : V) :
    G.IsMaskProductive (G.avoidKept A) s ↔ ∃ τ : G.Derivation s, ∀ q ∈ A, q ∉ τ.uses := by
  classical
  constructor
  · intro h
    induction h with
    | @step R p hp _ ih =>
      choose f hf using ih
      refine ⟨.node p fun S i => f S (Nat.ne_zero_of_lt i.2), fun q hq hmem => ?_⟩
      rw [Derivation.uses_node, Multiset.mem_cons, Multiset.mem_sum] at hmem
      rcases hmem with rfl | ⟨c, -, hc⟩
      · exact (Finset.mem_filter.1 hp).2 hq
      · exact hf c.1 (Nat.ne_zero_of_lt c.2.2) q hq hc
  · rintro ⟨τ, hτ⟩
    exact (isMaskProductive_and_uses_mem_keptProductiveMask (G.avoidKept A) τ fun u hu =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hA => hτ u hA hu⟩).1

/-- **A production of an unreached rule is never collected**: at proper subcritical rows, when some
production of `A` has a rule that `s` does not reach, the mean number of independent draws from `s`
until every production of `A` has been used is infinite. -/
theorem lintegral_coverTime_uses_eq_top (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    {s : V} {A : Finset (Σ T : V, G.Production T)} (hA : ∃ q ∈ A, ¬ G.Reach s q.1) :
    ∫⁻ ω, (ProbabilityTheory.RejectionSampling.coverTime A
        (fun q => {τ : G.Derivation s | q ∈ τ.uses}) ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) = ⊤ := by
  have := isProbabilityMeasure_derivationMeasure hQp hsub s
  obtain ⟨q, hq, hs⟩ := hA
  have htop : ∀ ω : ℕ → G.Derivation s, (ProbabilityTheory.RejectionSampling.coverTime A
      (fun q => {τ : G.Derivation s | q ∈ τ.uses}) ω : ℝ≥0∞) = ⊤ := fun ω => by
    rw [(ProbabilityTheory.RejectionSampling.coverTime_eq_top_iff A _ ω).2
      ⟨q, hq, fun k hk => hs (reach_of_mem_uses (ω k) hk)⟩, ENat.toENNReal_top]
  simp only [htop, lintegral_const, measure_univ, mul_one]

/-- **When a set of productions is collected in finite mean time**: at proper, strictly positive,
subcritical rows, exactly when the rule of every production of the set is reachable from `s`. -/
theorem lintegral_coverTime_uses_ne_top_iff (hQp : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} {A : Finset (Σ T : V, G.Production T)} :
    ∫⁻ ω, (ProbabilityTheory.RejectionSampling.coverTime A
        (fun q => {τ : G.Derivation s | q ∈ τ.uses}) ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ≠ ⊤ ↔
      ∀ q ∈ A, G.Reach s q.1 := by
  refine ⟨fun h q hq => ?_, lintegral_coverTime_uses_ne_top hQp hpos hsub⟩
  by_contra hs
  exact h (lintegral_coverTime_uses_eq_top hQp hsub ⟨q, hq, hs⟩)

end Law

end Skeleton

end PricedGrammars

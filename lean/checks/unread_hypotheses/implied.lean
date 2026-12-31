/- The lemmas that the rows of the rule `implied` name: each proves a hypothesis of the list from
   the other hypotheses of its theorem. check.py puts them in front of the reader; they
   are no part of the library. -/

namespace UnreadHypotheses.Implied

open MeasureTheory PricedGrammars Skeleton

/-- Where the output of a pricing is the size tilt of a table, every derivation has positive weight
in the table. -/
theorem prob_pos_of_chart_eq_sizeTiltRows {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {γ m ω : G.ProdFun} {x : ℝ} (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (h : G.chart γ m = G.sizeTiltRows ω x) (τ : G.Derivation s) :
    0 < τ.prob ω :=
  have : Nonempty V := ⟨s⟩
  have hpos : G.IsPositiveLaw (G.sizeTiltRows ω x) :=
    h ▸ chart_pos_of_isShareVector hadm.productive hadm.charge_pos hm
  RootConditioning.prob_pos (pos_of_isPositiveLaw_sizeTiltRows hpos).2.2.2 τ

/-- The output of a pricing charges every derivation. -/
theorem derivationMeasure_chart_singleton_ne_zero {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {γ m : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hP : G.IsProperLaw (G.chart γ m)) (τ : G.Derivation s) :
    G.derivationMeasure (G.chart γ m) hP s {τ} ≠ 0 := by
  obtain ⟨_, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  rw [RootConditioning.derivationMeasure_singleton G hP hsub]
  exact (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hpos τ)).ne'

/-- Draws that have a probability law are made under a probability measure. -/
theorem isProbabilityMeasure_of_isDataSample {V : Type} [Fintype V] {G : Skeleton V}
    {Ω : Type} [MeasurableSpace Ω] {s : V} {Pr : Measure Ω} {τs : ℕ → Ω → G.Derivation s}
    {Q : Measure (G.Derivation s)} [IsProbabilityMeasure Q] (h : G.IsDataSample Pr τs Q) :
    IsProbabilityMeasure Pr :=
  (h.hasLaw 0).isProbabilityMeasure

end UnreadHypotheses.Implied

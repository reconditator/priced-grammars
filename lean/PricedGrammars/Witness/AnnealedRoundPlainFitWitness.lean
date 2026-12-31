/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.TemperedCounts
public import PricedGrammars.Witness.TwoLeafWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnnealedRound
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.StructureChange.ConstrainedForgetBijection

/-!
# Witness: an annealed round that lowers the plain fit

On `s → a | b` let the start give `a` the probability `1/4`, and let the observations be `a` with
weight `ω`, `b` with weight `3ω`, and "either" with weight `1 - 4ω`, for some `0 < ω < 1/4`. The
plain fit is `x^ω (1 - x)^{3ω}` at the probability `x` of `a`, whose one maximiser is the start. The
annealed round at the exponent `θ` installs the share vector whose output gives `a` the probability
`ω + (1 - 4ω) / (1 + 3^θ)`, which is `1/4` only at `θ = 1`. So at every `θ > 0` other than one the
annealed round lowers the plain fit.

## Main definitions

* `AnnealedRoundPlainFitWitness.data` — the three weighted observations.
* `AnnealedRoundPlainFitWitness.leaf`, `AnnealedRoundPlainFitWitness.leafEquiv` — the two
  derivations; `AnnealedRoundPlainFitWitness.automaton` — the automaton accepting a set of them.

## Main results

* `AnnealedRoundPlainFitWitness.annealedRound_lowers_emLikelihood` — the strict fall, for every
  `θ > 0` other than one, every `ω` in `(0, 1/4)`, every positive charge and every base share
  vector.
* `AnnealedRoundPlainFitWitness.exists_automata`, `AnnealedRoundPlainFitWitness.exists_start` — the
  automata and, at the unit charge, the start that the statement speaks of exist.

## Modeling decisions

* **The round** is the count-system shares of the tempered counts, as in
  `Skeleton.annealedRound_theory`; the plain fit is `Skeleton.emLikelihood`.
* **The exponent** `θ` is the power the probabilities of the derivations are raised to.

## Scope

* One skeleton, one family of weighted observations and one start. The start is a hypothesis on the
  output of the share vector; `Skeleton.annealedRound_theory` says that the tempered fit does not
  fall at the same round, and this is not restated here.

## Tags

witness, annealing, tempering, likelihood
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace AnnealedRoundPlainFitWitness

open Skeleton ReplicatingDivergenceWitness

/-- The derivation of `s → a | b` that applies the production `x`. -/
def leaf (x : Fin 2) : divGraph.Derivation () :=
  .node (G := divGraph) (R := ()) x fun _ i => Fin.elim0 i

/-- Every derivation of `s → a | b` applies one of the two productions. -/
theorem exists_leaf (τ : divGraph.Derivation ()) : ∃ x, leaf x = τ := by
  cases τ with
  | node p ch =>
    refine ⟨p, ?_⟩
    unfold leaf
    congr 1
    funext S i
    exact Fin.elim0 i

/-- The two derivations of `s → a | b` are different. -/
theorem leaf_injective : Function.Injective leaf := fun x y h => by
  unfold leaf at h
  injection h

/-- The derivations of `s → a | b` are its two productions. -/
noncomputable def leafEquiv : Fin 2 ≃ divGraph.Derivation () :=
  Equiv.ofBijective leaf ⟨leaf_injective, exists_leaf⟩

/-- On `s → a | b` the probability of a derivation is the probability of its production. -/
theorem prob_leaf (Q : divGraph.ProdFun) (x : Fin 2) : (leaf x).prob Q = Q () x := by
  unfold leaf
  rw [Derivation.prob_node, Finset.prod_eq_one (fun o _ => Fin.elim0 o.2), mul_one]

/-- On `s → a | b`, under every measure the expected count of a production is the mass of its
derivation. -/
theorem lintegral_useCount (μ : Measure (divGraph.Derivation ())) (x : Fin 2) :
    ∫⁻ τ, (τ.useCount ⟨(), x⟩ : ℝ≥0∞) ∂μ = μ {leaf x} := by
  have h : (fun τ : divGraph.Derivation () => (τ.useCount ⟨(), x⟩ : ℝ≥0∞)) =
      Set.indicator {leaf x} 1 := by
    funext τ
    obtain ⟨y, rfl⟩ := exists_leaf τ
    have hu : (leaf y).uses = {(⟨(), y⟩ : Σ T : Unit, divGraph.Production T)} := by
      unfold leaf
      rw [Derivation.uses_node, Finset.sum_eq_zero (fun o _ => Fin.elim0 o.2)]
      rfl
    have k1 : ∀ {α : Type} (_ : DecidableEq α) (a : α), Multiset.count a {a} = 1 :=
      fun _ a => Multiset.count_singleton_self a
    have k0 : ∀ {α : Type} (_ : DecidableEq α) (a b : α), a ≠ b → Multiset.count a {b} = 0 :=
      fun _ a b hab => Multiset.count_eq_zero_of_notMem fun h => hab (Multiset.mem_singleton.1 h)
    have hc : (leaf y).useCount ⟨(), x⟩ = if x = y then 1 else 0 := by
      unfold Derivation.useCount
      rw [hu]
      split_ifs with hxy
      · subst hxy
        exact k1 _ _
      · refine k0 _ _ _ fun h' => hxy ?_
        injection h' with _ h'
    rw [hc]
    by_cases hxy : x = y
    · subst hxy
      rw [Set.indicator_of_mem (Set.mem_singleton _), if_pos rfl]
      simp
    · rw [if_neg hxy,
        Set.indicator_of_notMem (show leaf y ∉ ({leaf x} : Set (divGraph.Derivation ())) from
          fun h => hxy (leaf_injective h).symm)]
      simp
  rw [h, lintegral_indicator_one (MeasurableSet.of_discrete)]

/-- **The observations**: `a` with weight `ω`, `b` with weight `3ω`, and "either" with weight
`1 - 4ω`. -/
def data (ω : ℝ) (h0 : 0 < ω) (h1 : ω < 1 / 4) : divGraph.ObservationData () where
  size := 3
  obs := ![PartialObservation.singleton (leaf 0), PartialObservation.singleton (leaf 1),
    ⟨Set.univ, leaf 0, trivial⟩]
  weight := ![ω, 3 * ω, 1 - 4 * ω]
  weight_pos i := by
    fin_cases i
    · exact h0
    · exact mul_pos three_pos h0
    · change 0 < 1 - 4 * ω
      linarith
  weight_sum := by
    rw [Fin.sum_univ_three]
    change ω + 3 * ω + (1 - 4 * ω) = 1
    ring

/-- The automaton that accepts the derivations whose production lies in `A`. -/
def automaton (A : Finset (Fin 2)) : divGraph.TreeAutomaton (Fin 2) where
  step _ p _ := p
  accepting := A

/-- For a set `A` of productions of `s → a | b`, the automaton `automaton A` accepts exactly the
derivations whose production lies in `A`. -/
theorem automaton_isAcceptedBy (A : Finset (Fin 2)) (x : Fin 2) :
    (automaton A).IsAcceptedBy (leaf x) ↔ x ∈ A := by
  have h : (automaton A).evalState (leaf x) = some x := by
    unfold leaf
    rw [TreeAutomaton.evalState, dif_pos fun o => Fin.elim0 o.2]
    rfl
  unfold TreeAutomaton.IsAcceptedBy
  rw [h]
  constructor
  · rintro ⟨q, hq, h⟩
    exact Option.some_injective _ h ▸ hq
  · exact fun hx => ⟨x, hx, rfl⟩

/-- **The observations `data` on `s → a | b` are recognised by automata**, for every weight `ω` of
`a` with `0 < ω < 1/4`. -/
theorem exists_automata (ω : ℝ) (h0 : 0 < ω) (h1 : ω < 1 / 4) :
    ∃ 𝒜 : Fin (data ω h0 h1).size → divGraph.TreeAutomaton (Fin 2),
      ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = ((data ω h0 h1).obs i).carrier := by
  refine ⟨(![automaton {0}, automaton {1}, automaton Finset.univ] :
    Fin 3 → divGraph.TreeAutomaton (Fin 2)), fun i => ?_⟩
  have key : ∀ (A : Finset (Fin 2)) (O : Set (divGraph.Derivation ())),
      (∀ x, x ∈ A ↔ leaf x ∈ O) → {τ | (automaton A).IsAcceptedBy τ} = O := fun A O h => by
    ext τ
    obtain ⟨x, rfl⟩ := exists_leaf τ
    exact (automaton_isAcceptedBy A x).trans (h x)
  change Fin 3 at i
  fin_cases i
  · exact key {0} {leaf 0} fun x => by
      rw [Finset.mem_singleton, Set.mem_singleton_iff, leaf_injective.eq_iff]
  · exact key {1} {leaf 1} fun x => by
      rw [Finset.mem_singleton, Set.mem_singleton_iff, leaf_injective.eq_iff]
  · exact key Finset.univ Set.univ fun x => by simp

/-- **The start exists**: on `s → a | b`, at the unit charge, some share vector gives `a` the
probability `1/4`. -/
theorem exists_start : ∃ m, divGraph.IsShareVector m ∧
    divGraph.chart divGraph.unitCharge m () (0 : Fin 2) = 1 / 4 := by
  set m : divGraph.ProdFun := fun _ p => if p = (0 : Fin 2) then 1 / 2 else 3 / 2 with hm
  have hn : ∀ R, divGraph.n R = 2 := fun _ => Fintype.card_fin 2
  have hW : divGraph.chargedLfp divGraph.unitCharge m = fun _ => 1 := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
      (fun R p => by simp only [hm]; split_ifs <;> norm_num) ⟨fun _ => zero_le_one, fun R => ?_⟩
    simp [chargedPhiAtShares, prodCharge, hn, hm, Fin.sum_univ_two]
    norm_num
  refine ⟨m, ⟨fun R p => by simp only [hm]; split_ifs <;> norm_num, fun R => ?_⟩, ?_⟩
  · rw [hn]
    simp only [hm, Fin.sum_univ_two]
    norm_num
  · rw [chart_eq, hW]
    simp [pricingOutput_apply, prodCharge, unitCharge, hn, hm]
    norm_num

/-- The skeleton `s → a | b` is admissible at every positive charge. -/
theorem isAdmissibleGrammar {γ : divGraph.ProdFun} (hγ : divGraph.IsPositiveCharge γ) :
    divGraph.IsAdmissibleGrammar () γ where
  preconditioned := fun _ => CountFlow.UsedReaches.refl
  productive := fun _ => .step (0 : Fin 2) fun _ h => absurd rfl h
  activeCharge := fun R _ _ => hγ R _

/-- The plain fit at a law on the derivations is `x^ω y^{3ω}`, for `x`, `y` the masses of the two
derivations of `s → a | b`, and `0 < ω < 1/4`. -/
theorem observationLikelihood_data {ω : ℝ} (h0 : 0 < ω) (h1 : ω < 1 / 4)
    (μ : Measure (divGraph.Derivation ())) [IsProbabilityMeasure μ] {x y : ℝ} (hx0 : 0 ≤ x)
    (hy0 : 0 ≤ y) (hx : μ {leaf 0} = ENNReal.ofReal x) (hy : μ {leaf 1} = ENNReal.ofReal y) :
    (data ω h0 h1).observationLikelihood μ = x ^ ω * y ^ (3 * ω) := by
  rw [ObservationData.observationLikelihood_eq]
  refine (Fin.prod_univ_three fun i : Fin 3 =>
    (μ ((data ω h0 h1).obs i).carrier).toReal ^ (data ω h0 h1).weight i).trans ?_
  change (μ {leaf 0}).toReal ^ ω * (μ {leaf 1}).toReal ^ (3 * ω) *
    (μ Set.univ).toReal ^ (1 - 4 * ω) = _
  rw [hx, hy, measure_univ, ENNReal.toReal_ofReal hx0, ENNReal.toReal_ofReal hy0,
    ENNReal.toReal_one, Real.one_rpow, mul_one]

/-- `x^ω (1 - x)^{3ω}` is strictly below its value at `1/4` at every other `x` in `(0, 1)`, for
`ω > 0`. -/
theorem fit_lt {ω x : ℝ} (h0 : 0 < ω) (hx0 : 0 < x) (hx1 : x < 1) (hx : x ≠ 1 / 4) :
    x ^ ω * (1 - x) ^ (3 * ω) < (1 / 4) ^ ω * (3 / 4) ^ (3 * ω) := by
  have hy : 0 < 1 - x := sub_pos.2 hx1
  have h2 : Real.log (4 * x) < 4 * x - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) fun h => hx (by linarith)
  have h3 : Real.log (4 / 3 * (1 - x)) ≤ 4 / 3 * (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx0, Real.log_rpow hy, Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  rw [Real.log_mul (by norm_num) hx0.ne'] at h2
  rw [Real.log_mul (by norm_num) hy.ne'] at h3
  have h4 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
  have h5 : Real.log (3 / 4) = -Real.log (4 / 3) := by rw [← Real.log_inv]; norm_num
  rw [h4, h5]
  nlinarith

/-- `3^θ = 3` only at `θ = 1`, so the tempered share of `a` in "either" is `1/4` only there. -/
theorem tempered_ne {θ : ℝ} (hθ : θ ≠ 1) :
    (1 / 4 : ℝ) ^ θ / ((1 / 4) ^ θ + (3 / 4) ^ θ) ≠ 1 / 4 := by
  intro h
  have ha : (0 : ℝ) < (1 / 4) ^ θ := by positivity
  have hb : (3 / 4 : ℝ) ^ θ = 3 ^ θ * (1 / 4) ^ θ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [hb, div_eq_iff (by positivity)] at h
  have h3 : (3 : ℝ) ^ θ = 3 ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    refine mul_right_cancel₀ ha.ne' ?_
    linarith
  exact hθ ((Real.rpow_right_inj (by norm_num) (by norm_num)).1 h3)

/-- A sum over the derivations of `s → a | b` has two terms. -/
theorem tsum_derivation (f : divGraph.Derivation () → ℝ≥0∞) :
    ∑' τ, f τ = f (leaf 0) + f (leaf 1) := by
  rw [← leafEquiv.tsum_eq, tsum_fintype, Fin.sum_univ_two]
  rfl

/-- The tempered law of one seen derivation of `s → a | b` is the point mass at it, where the weight
`f` of that derivation is neither zero nor infinite. -/
theorem tempered_singleton {f : divGraph.Derivation () → ℝ≥0∞} (x y : Fin 2)
    (h0 : f (leaf y) ≠ 0) (ht : f (leaf y) ≠ ⊤) :
    (({leaf y} : Set (divGraph.Derivation ())).indicator (fun σ => f σ /
      ∑' τ, ({leaf y} : Set (divGraph.Derivation ())).indicator f τ) (leaf x)).toReal =
        if x = y then 1 else 0 := by
  have hs : ∑' τ, ({leaf y} : Set (divGraph.Derivation ())).indicator f τ = f (leaf y) := by
    rw [tsum_eq_single (leaf y) fun τ hτ => Set.indicator_of_notMem (by simpa using hτ) _,
      Set.indicator_of_mem (Set.mem_singleton _)]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, Set.indicator_of_mem (Set.mem_singleton _), hs, ENNReal.div_self h0 ht,
      ENNReal.toReal_one]
  · rw [if_neg h, Set.indicator_of_notMem (s := {leaf y}) fun h' => h (leaf_injective h'),
      ENNReal.toReal_zero]

/-- **An annealed round lowers the plain fit at every exponent other than one.** On `s → a | b`, at
a positive charge `γ` and base shares `m⁰`, let the share vector `m` be priced at `(1/4, 3/4)`, and
let `a` be observed with weight `ω`, `b` with weight `3ω` and "either" with weight `1 - 4ω`, for
some `0 < ω < 1/4`. For every `θ > 0` other than one, every automata recognising the observations
and every positive charges of their constrained grammars, the observed likelihood at the
count-system shares of the tempered counts is strictly below the observed likelihood at `m`. -/
theorem annealedRound_lowers_emLikelihood {decP : DecidableEq (Σ S : Unit, divGraph.Production S)}
    {γ m m0 : divGraph.ProdFun} (hγ : divGraph.IsPositiveCharge γ) (hm : divGraph.IsShareVector m)
    (hm0 : divGraph.IsShareVector m0) (hstart : divGraph.chart γ m () (0 : Fin 2) = 1 / 4)
    {ω : ℝ} (h0 : 0 < ω) (h1 : ω < 1 / 4) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≠ 1)
    {Q : Fin (data ω h0 h1).size → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    [∀ i, Nonempty (Q i)] (𝒜 : ∀ i, divGraph.TreeAutomaton (Q i))
    (hO : ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = ((data ω h0 h1).obs i).carrier)
    (γ' : ∀ i, ((𝒜 i).constrainedGrammar ()
      (TreeAutomaton.not_isConstrainRefused_of_observationData (data ω h0 h1) 𝒜 hO i)).ProdFun)
    (hγ' : ∀ i, ((𝒜 i).constrainedGrammar ()
      (TreeAutomaton.not_isConstrainRefused_of_observationData (data ω h0 h1) 𝒜 hO
        i)).IsPositiveCharge (γ' i)) :
    divGraph.emLikelihood γ (data ω h0 h1) (divGraph.countSystemShares γ m0
        (escortCountTable (data ω h0 h1) 𝒜
          (TreeAutomaton.not_isConstrainRefused_of_observationData (data ω h0 h1) 𝒜 hO)
          (divGraph.chart γ m) θ γ')) <
      divGraph.emLikelihood γ (data ω h0 h1) m := by
  have hadm := isAdmissibleGrammar hγ
  have hs := TreeAutomaton.not_isConstrainRefused_of_observationData (data ω h0 h1) 𝒜 hO
  have hfinD : Finite (divGraph.Derivation ()) := Finite.of_equiv _ leafEquiv
  have hfin : ∀ i, Finite (((𝒜 i).constrainedGrammar () (hs i)).Derivation
      ((𝒜 i).constrainedStart () (hs i))) := fun i => by
    refine Finite.of_injective (fun τ' => (𝒜 i).constrainedForget () (hs i) τ') fun τ₁ τ₂ h => ?_
    obtain ⟨τ, hτ, -⟩ := (𝒜 i).constrainedForget_isSome () (hs i) τ₁
    exact (𝒜 i).constrainedForget_injective () (hs i) hτ ((h.symm.trans hτ : _))
  obtain ⟨⟨hg, -⟩, huse, -⟩ := annealedRound_theory divGraph () γ m m0 hadm hm hm0
    (data ω h0 h1) 𝒜 hO θ hθ0
    (fun i => Or.inr (hfin i)) γ' hγ'
  set N := escortCountTable (data ω h0 h1) 𝒜
    (TreeAutomaton.not_isConstrainRefused_of_observationData (data ω h0 h1) 𝒜 hO)
    (divGraph.chart γ m) θ γ' with hN
  set mp := divGraph.countSystemShares γ m0 N with hmp
  -- the rows at the start
  obtain ⟨hPP, hPpos, hPsub⟩ := drawnChart_safe hadm false hm
  have hstart1 : divGraph.chart γ m () (1 : Fin 2) = 3 / 4 := by
    have h := hPP.2 ()
    have h' : divGraph.chart γ m () (0 : Fin 2) + divGraph.chart γ m () (1 : Fin 2) = 1 :=
      (Fin.sum_univ_two fun p : Fin 2 => divGraph.chart γ m () p).symm.trans h
    linarith
  -- the fit at the start
  have hfit0 : divGraph.emLikelihood γ (data ω h0 h1) m = (1 / 4) ^ ω * (3 / 4) ^ (3 * ω) := by
    have hmass : ∀ x : Fin 2, divGraph.repricedMeasure γ m () {leaf x} =
        ENNReal.ofReal (divGraph.chart γ m () x) := fun x => by
      rw [repricedMeasure_eq_shareLaw, shareLaw_of_isProperLaw _ _ _ _ _ hPP,
        RootConditioning.derivationMeasure_singleton _ hPP hPsub, prob_leaf]
      rfl
    have : IsProbabilityMeasure (divGraph.repricedMeasure γ m ()) := by
      rw [repricedMeasure_eq_shareLaw, shareLaw_of_isProperLaw _ _ _ _ _ hPP]
      exact isProbabilityMeasure_derivationMeasure hPP hPsub ()
    exact observationLikelihood_data h0 h1 _ (by norm_num) (by norm_num)
      ((hmass 0).trans (by rw [hstart])) ((hmass 1).trans (by rw [hstart1]))
  -- the tempered counts
  set f : divGraph.Derivation () → ℝ≥0∞ :=
    fun σ => ENNReal.ofReal (σ.prob (divGraph.chart γ m)) ^ θ with hf
  have hcount : ∀ i, ∀ x : Fin 2, (𝒜 i).escortCopyUses () (hs i) (divGraph.chart γ m) θ
      (γ' i) () x =
        (((data ω h0 h1).obs i).carrier.indicator (fun σ => f σ /
          ∑' τ, ((data ω h0 h1).obs i).carrier.indicator f τ) (leaf x)).toReal := by
    intro i x
    obtain ⟨-, ν, -, -, hν, hνc⟩ := TreeAutomaton.escort_counts_theory () γ m hadm hm (𝒜 i) (hO i)
      ((data ω h0 h1).obs i).nonempty θ (Or.inr ⟨hfin i, hθ0.le⟩)
    rw [← hνc (γ' i) (hγ' i) () x, ← hν (leaf x), ← lintegral_useCount ν x,
      expectedCountsUnder_apply]
    simp_rw [← VisitationNeumann.useCount_cast]
  set a : ℝ := (1 / 4) ^ θ with ha
  set b : ℝ := (3 / 4) ^ θ with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hf0 : f (leaf 0) = ENNReal.ofReal a := by
    simp only [hf]
    rw [prob_leaf, hstart, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have hf1 : f (leaf 1) = ENNReal.ofReal b := by
    simp only [hf]
    rw [prob_leaf, hstart1, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have h00 : f (leaf 0) ≠ 0 := by rw [hf0]; exact (ENNReal.ofReal_pos.2 ha0).ne'
  have h10 : f (leaf 1) ≠ 0 := by rw [hf1]; exact (ENNReal.ofReal_pos.2 hb0).ne'
  have h0t : f (leaf 0) ≠ ⊤ := by rw [hf0]; exact ENNReal.ofReal_ne_top
  have h1t : f (leaf 1) ≠ ⊤ := by rw [hf1]; exact ENNReal.ofReal_ne_top
  have huniv : ∀ x : Fin 2, ((Set.univ : Set (divGraph.Derivation ())).indicator
      (fun σ => f σ / ∑' τ, (Set.univ : Set (divGraph.Derivation ())).indicator f τ)
        (leaf x)).toReal = (f (leaf x)).toReal / (a + b) := fun x => by
    rw [Set.indicator_univ, Set.indicator_univ, tsum_derivation, hf0, hf1,
      ← ENNReal.ofReal_add ha0.le hb0.le, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (add_pos ha0 hb0).le]
  have hNx : ∀ x : Fin 2, N () x = ω * (if x = 0 then 1 else 0) +
      3 * ω * (if x = 1 then 1 else 0) + (1 - 4 * ω) * ((f (leaf x)).toReal / (a + b)) := by
    intro x
    have h : N () x = ∑ i, (data ω h0 h1).weight i *
        (((data ω h0 h1).obs i).carrier.indicator (fun σ => f σ /
        ∑' τ, ((data ω h0 h1).obs i).carrier.indicator f τ) (leaf x)).toReal :=
      Finset.sum_congr rfl fun i _ => by rw [hcount]
    rw [h, ← huniv x, ← tempered_singleton x 0 h00 h0t, ← tempered_singleton x 1 h10 h1t]
    exact Fin.sum_univ_three fun i : Fin 3 => (data ω h0 h1).weight i *
      (((data ω h0 h1).obs i).carrier.indicator
      (fun σ => f σ / ∑' τ, ((data ω h0 h1).obs i).carrier.indicator f τ) (leaf x)).toReal
  set r : ℝ := a / (a + b) with hr
  have hab : 0 < a + b := add_pos ha0 hb0
  have hr0 : 0 < r := div_pos ha0 hab
  have hr1 : r < 1 := (div_lt_one hab).2 (by linarith)
  have hrb : b / (a + b) = 1 - r := by rw [hr, eq_sub_iff_add_eq, ← add_div, add_comm b a,
    div_self hab.ne']
  have hN0 : N () (0 : Fin 2) = ω + (1 - 4 * ω) * r := by
    rw [hNx, hf0, ENNReal.toReal_ofReal ha0.le]
    simp [hr]
  have hN1 : N () (1 : Fin 2) = 1 - (ω + (1 - 4 * ω) * r) := by
    rw [hNx, hf1, ENNReal.toReal_ofReal hb0.le, hrb]
    simp only [one_ne_zero, if_false, if_true]
    ring
  set x : ℝ := ω + (1 - 4 * ω) * r with hx
  have hw : 0 < 1 - 4 * ω := by linarith
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by nlinarith
  have hxne : x ≠ 1 / 4 := by
    intro h
    refine tempered_ne hθ1 (mul_left_cancel₀ hw.ne' ?_)
    change (1 - 4 * ω) * r = _
    linarith
  -- the fit after the round
  have hmass : ∀ y : Fin 2, divGraph.repricedMeasure γ mp () {leaf y} =
      ENNReal.ofReal (N () y) := fun y => by
    rw [repricedMeasure_eq_shareLaw, ← lintegral_useCount]
    exact huse () y
  have : IsProbabilityMeasure (divGraph.repricedMeasure γ mp ()) := ⟨by
    have hU : (Set.univ : Set (divGraph.Derivation ())) = {leaf 0} ∪ {leaf 1} := by
      ext τ
      obtain ⟨y, rfl⟩ := exists_leaf τ
      fin_cases y
      · exact ⟨fun _ => Or.inl rfl, fun _ => trivial⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => trivial⟩
    rw [hU, measure_union (by simpa using fun h => absurd (leaf_injective h) (by decide))
      MeasurableSet.of_discrete, hmass, hmass, hN0, hN1,
      ← ENNReal.ofReal_add hx0.le (sub_pos.2 hx1).le, add_sub_cancel, ENNReal.ofReal_one]⟩
  rw [hfit0]
  refine (observationLikelihood_data h0 h1 _ hx0.le (sub_pos.2 hx1).le ((hmass 0).trans
    (by rw [hN0])) ((hmass 1).trans (by rw [hN1]))).trans_lt (fit_lt h0 hx0 hx1 hxne)

end AnnealedRoundPlainFitWitness

end PricedGrammars

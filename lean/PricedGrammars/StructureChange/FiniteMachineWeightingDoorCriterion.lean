/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.FiniteMachineWeighting
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.BranchingProcess.PointFloor
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Pricing.UnitChargePositive
import PricedGrammars.StructureChange.FiberMassDecay
import PricedGrammars.StructureChange.FiniteMachineWeightingImage
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# When a finite-machine weighting has a door share vector

Let `P ≥ 0` be a production function on a grammar `G`, `(Q, α, w)` a finite-machine weighting with
run weight `W`, `s` a rule, and `Z = Σ_τ P(τ)·W(τ)` the total over the derivations from `s`. When
`Z > 0` and the size-weighted total `Σ_τ |τ|·P(τ)·W(τ)` is finite, the probability measure with
masses `P(τ)·W(τ)/Z` is the draw law of the weighting's named-law table, and at every positive
charge exactly one share vector of the trim part prices to its rows. This module proves the
converse, in the strongest form the finiteness of the grammar allows: if the measure with masses
`P·W/Z` is the image, under any map at all, of the derivation law of some proper subcritical law on
some grammar with finitely many rules, then `Z > 0` and the size-weighted total is finite. The two
facts behind it are that the mass `P(τ)·W(τ)` of one derivation decays exponentially in its number
of nodes as soon as `Z` is finite, and that a derivation of positive probability on a finite grammar
is at least exponentially likely in its number of nodes.

## Main definitions

* `Skeleton.IsSubcriticalImage` — a measure that is the image, under some map, of the derivation
  law of a proper subcritical law on some grammar with finitely many rules.
* `Skeleton.FiniteMachineWeighting.namedLawTable` — the named law of the product table on the
  rooted labelled copy, with the start law at the root.
* `Skeleton.FiniteMachineWeighting.HasDoorShareVector` — the trim part is formed, and at every
  positive charge on it it is admissible and exactly one share vector prices to the named law, whose
  derivation law forgets to `P·W/Z`.

## Main results

* `Skeleton.FiniteMachineWeighting.hasDoorShareVector_tfae` — `P ≥ 0`, any grammar, `Q` nonempty:
  the following are equivalent. `Z ≠ 0` and the size-weighted total is finite; the weighting has a
  door share vector; some measure with masses proportional to `P(τ)·W(τ)` is the image of a
  subcritical law.
* `Skeleton.FiniteMachineWeighting.exists_prob_mul_runWeight_le_mul_pow` — `P ≥ 0`, `Z < ∞`:
  `P(τ)·W(τ) ≤ C·ρ^{|τ|}` for some `C ≥ 0` and `0 < ρ < 1`.
* `Skeleton.IsSubcriticalImage.tsum_mul_ne_top` — an image of a subcritical law whose masses are at
  most `C·ρ^{size x}` with `0 < ρ < 1` has a finite expected size, whatever the map.
* `Skeleton.FiniteMachineWeighting.isSubcriticalImage_withDensity_iff` — `P` proper and
  subcritical: the measure of density `W/Z` against the derivation law of `P` is the image of a
  subcritical law exactly under the same condition.
* `Skeleton.FiniteMachineWeighting.hasDoorShareVector_of_runWeight_le` — `P` proper and
  subcritical, `W` bounded on the derivations from `s`, `Z ≠ 0`: a door share vector.
* `Skeleton.FiniteMachineWeighting.exists_isProbabilityMeasure_iff` — `P ≥ 0`: a probability
  measure with masses proportional to `P(τ)·W(τ)` exists exactly when `0 < Z < ∞`.

## Modeling decisions

* **The image.** `IsSubcriticalImage` quantifies over every finite rule set, every proper
  subcritical law on it (zero entries allowed), every start rule and every function on the
  derivations, with no condition tying any of them to `G`, to the weighting or to the size of a
  derivation. A pricing output at a positive charge and a share vector on a productive grammar is
  such a law (`ChargedChartBijection.chart_mem`), so the converse covers every such pricing. The
  rule set lives in `Type`; the derivations are countable and discrete, so every function is
  measurable.
* **Proportional masses.** The third condition asks for a measure and a constant `c` in `[0, ∞]`
  with masses `c·P(τ)·W(τ)`; an image of a subcritical law is a probability measure, so `c = 1/Z`.
* **The door share vector.** `HasDoorShareVector` states the masses through forgetting: the
  derivation law of the pricing on the trim part, mapped by `LabeledCopy.liveForget`, gives `τ` the
  mass `P(τ)·W(τ)/Z`. The charge on the trim part is any positive charge.
* `P` is any nonnegative production function; the pricing output of an admissible grammar is one
  instance. Nothing here forms or changes a law of `G`: the product table and its named law are read
  off `P` and `w`.

## Scope

* The weightings have finitely many states, and the grammars of `IsSubcriticalImage` finitely many
  rules; neither countable machines nor countable rule sets are treated.
* The condition is on two series; no procedure deciding it is given here.
* A positive finite total is not enough: `LetterWeightWitness.letterAutomaton_at_wall` has
  `0 < Z < ∞`, an infinite size-weighted total and no door share vector. A bounded run weight is not
  necessary: `LetterWeightWitness.exists_letterAutomaton_unbounded`.

## Tags

finite-machine weighting, door share vector, named law, subcritical law, size-weighted total,
exponential decay, draw law
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

section Image

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The image of a subcritical law**: `ν` is the image, under some function `f`, of the derivation
law from some rule `h` of a proper subcritical law `P` on some grammar `H` with finitely many rules.
Nothing is asked of `f`. -/
def IsSubcriticalImage {X : Type*} [MeasurableSpace X] (ν : Measure X) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Skeleton U) (P : H.ProdFun)
    (hP : H.IsProperLaw P) (h : U) (f : H.Derivation h → X),
    H.IsSubcriticalLaw P ∧ ν = Measure.map f (H.derivationMeasure P hP h)

/-- **An image of a subcritical law whose masses decay exponentially in a size has a finite expected
size**, whatever the map: a derivation `t` of positive likelihood has likelihood at least `δ^{|t|}`
for one `δ > 0`, so a point of size `n` in its image forces `n` to be at most a constant times
`|t|`. -/
theorem IsSubcriticalImage.tsum_mul_ne_top {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {ν : Measure X} (hν : IsSubcriticalImage ν) (size : X → ℕ)
    {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hle : ∀ x, ν {x} ≤ ENNReal.ofReal (C * ρ ^ size x)) :
    ∑' x, (size x : ℝ≥0∞) * ν {x} ≠ ⊤ := by
  classical
  obtain ⟨U, _, _, H, P, hP, h, f, hsub, rfl⟩ := hν
  have hf : Measurable f := Measurable.of_discrete
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_pow_nodeCount_le_prob hP.1
  set μ := H.derivationMeasure P hP h with hμ
  have hsing : ∀ t, μ {t} = ENNReal.ofReal (t.prob P) :=
    RootConditioning.derivationMeasure_singleton H hP hsub
  -- a derivation of positive mass is sent to a point at most `A` times its size
  obtain ⟨A, hA⟩ := exists_pow_lt_of_lt_one (show 0 < δ / max C 1 by positivity) hρ1
  have hbound : ∀ t : H.Derivation h, t.prob P ≠ 0 →
      size (f t) ≤ A * DerivationLaw.nodeCount t := by
    intro t ht
    by_contra hlt
    have h1 : ENNReal.ofReal (t.prob P) ≤ ENNReal.ofReal (C * ρ ^ size (f t)) := by
      rw [← hsing]
      refine le_trans ?_ (hle (f t))
      rw [Measure.map_apply hf (measurableSet_singleton _)]
      exact measure_mono fun x hx => congrArg f (Set.mem_singleton_iff.1 hx)
    have hpos : 0 < t.prob P := (Derivation.prob_nonneg hP.1 t).lt_of_ne' ht
    have h2 : t.prob P ≤ C * ρ ^ size (f t) := by
      by_contra hc
      exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hpos).2 (not_le.1 hc)))
    have hn : 1 ≤ DerivationLaw.nodeCount t := one_le_nodeCount t
    set n := DerivationLaw.nodeCount t
    have hM : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    have h3 : ρ ^ size (f t) ≤ (ρ ^ A) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hρ0.le hρ1.le (not_le.1 hlt).le
    have h4 : (ρ ^ A) ^ n < (δ / max C 1) ^ n := pow_lt_pow_left₀ hA (by positivity) (by omega)
    have h5 : (δ / max C 1) ^ n * max C 1 ≤ δ ^ n := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by
        simpa using pow_le_pow_right₀ hM hn) (by positivity)
    have h6 : C * ρ ^ size (f t) ≤ max C 1 * ρ ^ size (f t) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h7 := hδ t ht
    have h8 : max C 1 * ρ ^ size (f t) < max C 1 * (δ / max C 1) ^ n :=
      mul_lt_mul_of_pos_left (h3.trans_lt h4) (by positivity)
    linarith [mul_comm (max C 1) ((δ / max C 1) ^ n)]
  have hint : ∑' x, (size x : ℝ≥0∞) * Measure.map f μ {x} = ∫⁻ t, (size (f t) : ℝ≥0∞) ∂μ := by
    rw [← lintegral_countable', lintegral_map Measurable.of_discrete hf]
  rw [hint, lintegral_countable']
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A)
    (tsum_nodeCount_mul_ofReal_prob_ne_top hP hsub h)) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun t => ?_
  rw [hsing]
  by_cases ht : t.prob P = 0
  · simp [ht]
  · rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast hbound t ht

end Image

namespace FiniteMachineWeighting

open ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] [Nonempty Q] (M : G.FiniteMachineWeighting Q)

/-- **At a finite total the masses decay exponentially in the number of nodes**: for a nonnegative
production function `P` and a total `Z < ∞` there are `C ≥ 0` and `0 < ρ < 1` with
`P(τ)·W(τ) ≤ C·ρ^{|τ|}` at every derivation `τ` from a start `s`, with `W(τ)` the run weight and
`|τ|` the number of nodes. -/
theorem exists_prob_mul_runWeight_le_mul_pow {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) {s : V}
    (hZ : M.total P s ≠ ⊤) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ τ : G.Derivation s,
      τ.prob P * M.runWeight τ ≤ C * ρ ^ DerivationLaw.nodeCount τ := by
  set μ := M.productTable P
  have hμ : ∀ x e, 0 ≤ μ x e := M.productTable_nonneg hP
  obtain ⟨C, ρ, hC, hρ0, hρ1, hle⟩ := exists_fiberMass_le_mul_pow
    (ν := (replicateGraph G fun _ => Q).namedRows μ) (NamedLaw.namedRows_nonneg hμ) fun x => by
      by_cases h : NamedLaw.treeTotal μ x = 0 ∨ NamedLaw.treeTotal μ x = ⊤
      · have hrow : ∀ e, (replicateGraph G fun _ => Q).namedRows μ x e = 0 := fun e => by
          rw [NamedLaw.namedRows_apply_treeTotal _ hμ]
          rcases h with h | h <;> simp [h]
        have h1 := congrFun (TreeSystem.treeStep_treeTotal (G := replicateGraph G fun _ => Q)
          fun T e => ENNReal.ofReal ((replicateGraph G fun _ => Q).namedRows μ T e)) x
        rw [TreeSystem.treeStep_apply] at h1
        simp only [hrow, ENNReal.ofReal_zero, zero_mul, Finset.sum_const_zero] at h1
        rw [NamedLaw.treeTotal, ← h1]
        exact ENNReal.zero_ne_top
      · push Not at h
        rw [treeTotal_namedRows_eq_one hμ h.1 h.2]
        exact ENNReal.one_ne_top
  have hq : ∀ q τ, M.start q * fiberMass μ (R := s) τ q ≤
      M.start q * (NamedLaw.treeTotal μ ⟨s, q⟩).toReal * C * ρ ^ DerivationLaw.nodeCount τ := by
    intro q τ
    by_cases h0 : M.start q = 0
    · simp [h0]
    have hfin : NamedLaw.treeTotal μ ⟨s, q⟩ ≠ ⊤ := by
      intro ht
      have h1 := M.start_mul_treeTotal_le_total P s q
      rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2
        ((M.start_nonneg q).lt_of_ne' h0)).ne', top_le_iff] at h1
      exact hZ h1
    rw [← fiberMass_namedRows_mul hμ τ q hfin]
    have h1 := mul_le_mul_of_nonneg_left (hle τ q) (mul_nonneg (M.start_nonneg q)
      (ENNReal.toReal_nonneg (a := NamedLaw.treeTotal μ ⟨s, q⟩)))
    linarith
  refine ⟨∑ q, M.start q * (NamedLaw.treeTotal μ ⟨s, q⟩).toReal * C, ρ,
    Finset.sum_nonneg fun q _ => mul_nonneg (mul_nonneg (M.start_nonneg q)
      ENNReal.toReal_nonneg) hC, hρ0, hρ1, fun τ => ?_⟩
  rw [← M.sum_start_mul_fiberMass_productTable P τ, Finset.sum_mul]
  exact Finset.sum_le_sum fun q _ => hq q τ

/-- **The named-law table** of a weighting at a production function `P` and a start `s`: on the
rooted labelled copy with the states as labels, the named law of the product table `P·w`, with the
start law at the root. Its live part is the trim part. -/
noncomputable abbrev namedLawTable (P : G.ProdFun) (s : V) :
    (LabeledCopy.rootedCopy G (fun _ => Q) s).ProdFun :=
  LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
    ((replicateGraph G fun _ => Q).namedRows (M.productTable P))

/-- **The weighting has a door share vector** at a production function `P` and a start `s`: the live
part of its named-law table (the trim part) is formed; at every positive charge on it, it is an
admissible grammar and exactly one share vector prices to the named law there, with the derivation
law of that pricing, its labels forgotten, giving every derivation `τ` of `G` from `s` the mass
`P(τ)·W(τ)/Z`, with `W` the run weight and `Z` the total. -/
def HasDoorShareVector (P : G.ProdFun) (s : V) : Prop :=
  ∃ hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask (M.namedLawTable P s)) none,
    ∀ γ' : (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).ProdFun,
      (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).IsPositiveCharge γ' →
      (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).IsAdmissibleGrammar
          (LabeledCopy.liveStart G (fun _ => Q) s (M.namedLawTable P s) hr) γ' ∧
      ∃! m' : (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).ProdFun,
        (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).IsShareVector m' ∧
        (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).chart γ' m' =
          LabeledCopy.liveRows G (fun _ => Q) s (M.namedLawTable P s) hr ∧
        ∃ hP' : (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).IsProperLaw
            ((LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).chart γ' m'),
          ∀ τ : G.Derivation s,
            Measure.map (LabeledCopy.liveForget G (fun _ => Q) s (M.namedLawTable P s) hr)
              ((LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).derivationMeasure
                _ hP' (LabeledCopy.liveStart G (fun _ => Q) s (M.namedLawTable P s) hr)) {τ} =
              ENNReal.ofReal (τ.prob P * M.runWeight τ) / M.total P s

/-- **A nonzero total and a finite size-weighted total give a door share vector**, at a nonnegative
production function. -/
theorem hasDoorShareVector_of_sizeTotal {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) {s : V}
    (hZ : M.total P s ≠ 0)
    (hsize : ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤) : M.HasDoorShareVector P s := by
  obtain ⟨-, hr, -, hQ, -, hsing⟩ := M.image_theory hP hZ hsize
  obtain ⟨-, -, hr', -, hprod, -, -, -, hdoor⟩ := M.door_theory hP hZ hsize
  refine ⟨hr, fun γ' hγ' => ⟨⟨LabeledCopy.isPreconditioned_livePart G _ s _ hr, hprod,
    fun R _ p => hγ' R p⟩, ?_⟩⟩
  obtain ⟨m', ⟨hm', hch⟩, huniq⟩ := hdoor γ' hγ'
  refine ⟨m', ⟨hm', hch, ?_⟩, fun m'' h => huniq m'' ⟨h.1, h.2.1⟩⟩
  have hdraw : ∀ (L : (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).ProdFun)
      (_ : L = LabeledCopy.liveRows G (fun _ => Q) s (M.namedLawTable P s) hr),
      ∃ hP' : (LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).IsProperLaw L,
        ∀ τ : G.Derivation s,
          Measure.map (LabeledCopy.liveForget G (fun _ => Q) s (M.namedLawTable P s) hr)
            ((LabeledCopy.livePart G (fun _ => Q) s (M.namedLawTable P s) hr).derivationMeasure
              L hP' (LabeledCopy.liveStart G (fun _ => Q) s (M.namedLawTable P s) hr)) {τ} =
            ENNReal.ofReal (τ.prob P * M.runWeight τ) / M.total P s := by
    rintro L rfl
    exact ⟨hQ, hsing⟩
  exact hdraw _ hch

variable {M} in
/-- For a weighting with a door share vector at a production function `P`, some measure with masses
proportional to `P(τ)·W(τ)`, with `W` the run weight, is the image of a subcritical law: the pricing
on the trim part, through forgetting. -/
theorem HasDoorShareVector.exists_isSubcriticalImage {P : G.ProdFun} {s : V}
    (h : M.HasDoorShareVector P s) :
    ∃ (ν : Measure (G.Derivation s)) (c : ℝ≥0∞), IsSubcriticalImage ν ∧
      ∀ τ, ν {τ} = c * ENNReal.ofReal (τ.prob P * M.runWeight τ) := by
  obtain ⟨hr, h⟩ := h
  obtain ⟨hadm, m', ⟨hm', -, hP', hmass⟩, -⟩ := h _ (isPositiveCharge_unitCharge _)
  refine ⟨_, (M.total P s)⁻¹, ⟨_, inferInstance, inferInstance, _, _, hP', _,
    LabeledCopy.liveForget G (fun _ => Q) s (M.namedLawTable P s) hr,
    (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm').2.2, rfl⟩, fun τ => ?_⟩
  rw [hmass τ, div_eq_mul_inv, mul_comm]

/-- **The converse**: for a nonnegative production function `P` and the run weight `W` of a
weighting, if a measure with masses proportional to `P(τ)·W(τ)` is the image of a subcritical law,
under any map, the total is nonzero and the size-weighted total is finite. -/
theorem total_ne_zero_and_sizeTotal_ne_top_of_isSubcriticalImage {P : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) {s : V} {ν : Measure (G.Derivation s)} (hν : IsSubcriticalImage ν)
    {c : ℝ≥0∞} (hc : ∀ τ, ν {τ} = c * ENNReal.ofReal (τ.prob P * M.runWeight τ)) :
    M.total P s ≠ 0 ∧ ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤ := by
  have hprob : IsProbabilityMeasure ν := by
    obtain ⟨U, _, _, H, L, hL, h, f, hsub, rfl⟩ := hν
    have := isProbabilityMeasure_derivationMeasure hL hsub h
    exact Measure.isProbabilityMeasure_map (Measurable.of_discrete (f := f)).aemeasurable
  have h1 : c * M.total P s = 1 := by
    have h2 : ∫⁻ _, 1 ∂ν = 1 := by simp
    rw [lintegral_countable'] at h2
    simp_rw [hc, one_mul] at h2
    rwa [ENNReal.tsum_mul_left, ← M.total_eq_tsum hP] at h2
  have hc0 : c ≠ 0 := by rintro rfl; simp at h1
  have hZ0 : M.total P s ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  have hZt : M.total P s ≠ ⊤ := by
    intro ht; rw [ht, ENNReal.mul_top hc0] at h1; exact ENNReal.top_ne_one h1
  have hct : c ≠ ⊤ := by
    rintro rfl; rw [ENNReal.top_mul hZ0] at h1; exact ENNReal.top_ne_one h1
  obtain ⟨C, ρ, -, hρ0, hρ1, hle⟩ := M.exists_prob_mul_runWeight_le_mul_pow hP hZt
  have h3 := hν.tsum_mul_ne_top (fun τ => DerivationLaw.nodeCount τ) (C := c.toReal * C) hρ0 hρ1
    fun τ => by
      rw [hc, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hle τ))
  refine ⟨hZ0, fun ht => h3 ?_⟩
  simp_rw [hc, mul_left_comm _ c]
  rw [ENNReal.tsum_mul_left, ht, ENNReal.mul_top hc0]

/-- **Which weightings have a door share vector.** For a nonnegative production function `P` and the
run weight `W`, equivalent are: the total `Z` is nonzero and the size-weighted total
`Σ_τ |τ|·P(τ)·W(τ)` is finite; the weighting has a door share vector; some measure with masses
proportional to `P(τ)·W(τ)` is the image, under some map, of the derivation law of a proper
subcritical law on some grammar with finitely many rules. -/
theorem hasDoorShareVector_tfae {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (s : V) :
    [M.total P s ≠ 0 ∧ ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤,
      M.HasDoorShareVector P s,
      ∃ (ν : Measure (G.Derivation s)) (c : ℝ≥0∞), IsSubcriticalImage ν ∧
        ∀ τ, ν {τ} = c * ENNReal.ofReal (τ.prob P * M.runWeight τ)].TFAE := by
  tfae_have 1 → 2 := fun h => M.hasDoorShareVector_of_sizeTotal hP h.1 h.2
  tfae_have 2 → 3 := fun h => h.exists_isSubcriticalImage
  tfae_have 3 → 1 := fun ⟨_, _, hν, hc⟩ =>
    M.total_ne_zero_and_sizeTotal_ne_top_of_isSubcriticalImage hP hν hc
  tfae_finish

/-- **The density reading.** For a proper subcritical law `P`, the measure of density `W/Z`, the run
weight over the total, against the derivation law of `P` is the image of a subcritical law exactly
when the total is nonzero and the size-weighted total is finite. -/
theorem isSubcriticalImage_withDensity_iff {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) :
    IsSubcriticalImage ((G.derivationMeasure P hP s).withDensity fun τ =>
        ENNReal.ofReal (M.runWeight τ) / M.total P s) ↔
      M.total P s ≠ 0 ∧ ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤ := by
  have hd : ∀ τ : G.Derivation s, ((G.derivationMeasure P hP s).withDensity fun τ =>
      ENNReal.ofReal (M.runWeight τ) / M.total P s) {τ} =
      (M.total P s)⁻¹ * ENNReal.ofReal (τ.prob P * M.runWeight τ) := fun τ => by
    rw [withDensity_apply _ (measurableSet_singleton τ), lintegral_singleton,
      RootConditioning.derivationMeasure_singleton G hP hsub,
      ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ), div_eq_mul_inv]
    ring
  refine ⟨fun h => M.total_ne_zero_and_sizeTotal_ne_top_of_isSubcriticalImage hP.1 h hd,
    fun h => ?_⟩
  obtain ⟨hr, h2⟩ := M.hasDoorShareVector_of_sizeTotal hP.1 h.1 h.2
  obtain ⟨hadm, m', ⟨hm', -, hP', hmass⟩, -⟩ := h2 _ (isPositiveCharge_unitCharge _)
  refine ⟨_, inferInstance, inferInstance, _, _, hP', _,
    LabeledCopy.liveForget G (fun _ => Q) s (M.namedLawTable P s) hr,
    (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm').2.2, ?_⟩
  refine Measure.ext_of_singleton fun τ => ?_
  rw [hd, hmass τ, div_eq_mul_inv, mul_comm]

/-- **Bounded run weights are enough**: a proper subcritical law `P`, a run weight bounded above on
the derivations from a start `s` and a nonzero total give a door share vector. -/
theorem hasDoorShareVector_of_runWeight_le {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) {s : V} {C : ℝ} (hC : ∀ τ : G.Derivation s, M.runWeight τ ≤ C)
    (hZ : M.total P s ≠ 0) : M.HasDoorShareVector P s := by
  refine M.hasDoorShareVector_of_sizeTotal hP.1 hZ (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (tsum_nodeCount_mul_ofReal_prob_ne_top hP hsub s) (ENNReal.ofReal_ne_top (r := C))) ?_)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hC τ) (Derivation.prob_nonneg hP.1 τ)))

/-- **A probability measure with masses proportional to `P(τ)·W(τ)` exists exactly at a nonzero
finite total.** Here `P` is a nonnegative production function and `W` the run weight. -/
theorem exists_isProbabilityMeasure_iff {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (s : V) :
    (∃ (ν : Measure (G.Derivation s)) (c : ℝ≥0∞), IsProbabilityMeasure ν ∧
      ∀ τ, ν {τ} = c * ENNReal.ofReal (τ.prob P * M.runWeight τ)) ↔
      M.total P s ≠ 0 ∧ M.total P s ≠ ⊤ := by
  constructor
  · rintro ⟨ν, c, hν, hc⟩
    have h1 : c * M.total P s = 1 := by
      have h2 : ∫⁻ _, 1 ∂ν = 1 := by simp
      rw [lintegral_countable'] at h2
      simp_rw [hc, one_mul] at h2
      rwa [ENNReal.tsum_mul_left, ← M.total_eq_tsum hP] at h2
    refine ⟨fun h0 => by simp [h0] at h1, fun ht => ?_⟩
    rcases eq_or_ne c 0 with rfl | hc0
    · simp at h1
    · rw [ht, ENNReal.mul_top hc0] at h1; exact ENNReal.top_ne_one h1
  · rintro ⟨h0, ht⟩
    refine ⟨Measure.sum fun τ => ((M.total P s)⁻¹ * ENNReal.ofReal (τ.prob P * M.runWeight τ)) •
      Measure.dirac τ, (M.total P s)⁻¹, ⟨?_⟩, fun τ => ?_⟩
    · rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [ENNReal.tsum_mul_left, ← M.total_eq_tsum hP, ENNReal.inv_mul_cancel h0 ht]
    · rw [Measure.sum_apply _ (measurableSet_singleton τ), tsum_eq_single τ]
      · simp
      · intro σ hσ
        simp [hσ]

end FiniteMachineWeighting

end Skeleton

end PricedGrammars

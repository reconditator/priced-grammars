/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.UnionPricing

/-!
# The law of the union is the mixture of the component laws

The model average prices the union of admissible grammars at the components' shares and at the
start shares realising mixture weights `ν`. Its derivation law from the fresh start is the
mixture `Σ_i ν_i · (law of G_i from s_i)`, each component's law carried to the union by putting
the start production `i` above the derivation (`unionEmbed`). The average of the models is thus
the law of one admissible priced grammar, obtained from charges and shares alone.

## Main results

* `Skeleton.prob_addStartEmbed`, `Skeleton.prob_sigmaEmbed`,
  `Skeleton.prob_unionEmbed` — a derivation keeps its probability when read under a fresh
  start or in a disjoint sum, and gains the factor of the start production under the union.
* `Skeleton.addStartEmbed_injective`, `Skeleton.sigmaEmbed_injective`,
  `Skeleton.unionEmbed_injective`, `Skeleton.unionEmbed_ne_of_ne` — these readings are
  injective, and derivations of two components are read apart.
* `Skeleton.measure_eq_of_singleton_le` — on a countable space with measurable singletons,
  a finite measure dominating another on every singleton, with the same total mass, equals it.
* `Skeleton.unionGraph_modelAverage_law` — the law of the model average is the mixture.

## Modeling decisions

* **Mixture weights enter as `ENNReal.ofReal ν_i`**, the laws are the derivation measures
  of the charts, and their properness is part of the statement.
* **The mixture by mass.** Each derivation of the union from the fresh start that reads a
  component's derivation has the probability of the mixture; since both sides are probability
  measures, the remaining derivations carry no mass. No inverse of `unionEmbed` is built.

## Scope

Only the derivation law from the fresh start is identified. Nothing here computes other laws of
the union.
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

/-! ### A fresh start -/

section FreshStart

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) {ι : Type} [Fintype ι]
  [Nonempty ι] (target : ι → V)

/-- A derivation keeps its probability when read under a fresh start, at a production function
agreeing on the old productions. -/
theorem prob_addStartEmbed {Q : G.ProdFun} {Q' : (G.addStart target).ProdFun}
    (hQ : ∀ R (p : G.Production R), Q' (some R) p = Q R p) {R : V} (τ : G.Derivation R) :
    Derivation.prob Q' (G.addStartEmbed target τ) = Derivation.prob Q τ := by
  induction τ with
  | @node R p ch ih =>
    rw [addStartEmbed, Derivation.prob_node (G := G.addStart target) Q' (R := some R) p,
      Derivation.prob_node, Fintype.prod_sigma,
      Fintype.prod_sigma, Fintype.prod_option, hQ]
    congr 1
    have h0 : ∀ g : Fin ((G.addStart target).mult (some R) p none) → ℝ, ∏ y, g y = 1 :=
      fun g => Finset.prod_eq_one fun y _ => Fin.elim0 y
    rw [h0, one_mul]
    exact Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun k _ => ih S k

/-- Reading under a fresh start is injective. -/
theorem addStartEmbed_injective {R : V} :
    Function.Injective (G.addStartEmbed target (R := R)) := by
  intro τ τ' h
  induction τ with
  | @node R p ch ih =>
    cases τ' with
    | node p' ch' =>
      simp only [addStartEmbed] at h
      obtain ⟨hp, hch⟩ := Derivation.node.inj h
      subst hp
      have hch := eq_of_heq hch
      congr 1
      funext S k
      exact ih S k (congrFun (congrFun hch (some S)) k)

end FreshStart

/-! ### Measures determined by mass -/

/-- **A finite measure dominating another on every singleton, with the same total mass, equals
it**, on a countable space with measurable singletons. -/
theorem measure_eq_of_singleton_le {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (hle : ∀ x, ν {x} ≤ μ {x})
    (huniv : ν Set.univ = μ Set.univ) (hfin : μ Set.univ ≠ ∞) : μ = ν := by
  have hsum : ∀ ρ : Measure α, ∑' x, ρ {x} = ρ Set.univ := fun ρ => by
    simpa using Measure.tsum_indicator_apply_singleton ρ Set.univ MeasurableSet.univ
  refine Measure.ext_of_singleton fun x => ?_
  by_contra hne
  have hlt : ν {x} < μ {x} := lt_of_le_of_ne (hle x) (Ne.symm hne)
  have h := ENNReal.tsum_lt_tsum (f := fun y => ν {y}) (g := fun y => μ {y})
    (by rw [hsum, huniv]; exact hfin) hle hlt
  rw [hsum, hsum, huniv] at h
  exact lt_irrefl _ h

/-! ### Relabelling and empty products -/

/-- Relabelling a derivation along an equality of rules keeps its probability. -/
theorem prob_relabel {V : Type*} [Fintype V] {G : Skeleton V} (Q : G.ProdFun) {U S : V}
    (h : U = S) (t : G.Derivation U) :
    Derivation.prob Q (GrammarCoarsening.relabel h t) = Derivation.prob Q t := by
  subst h
  rfl

/-- A product over `Fin n` with `n = 0` is `1`. -/
theorem prod_fin_eq_one_of_eq_zero {n : ℕ} (h : n = 0) (f : Fin n → ℝ) : ∏ k, f k = 1 := by
  subst h
  exact Finset.prod_empty

/-! ### The disjoint sum -/

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  (G : ∀ i, Skeleton (V i))

/-- A derivation of `G i` keeps its probability when read in the disjoint sum, at a production
function agreeing on the productions of `G i`. -/
theorem prob_sigmaEmbed (i : ι) {Q : (G i).ProdFun} {Q' : (sigmaGraph G).ProdFun}
    (hQ : ∀ R (p : (G i).Production R), Q' ⟨i, R⟩ p = Q R p) {R : V i} (τ : (G i).Derivation R) :
    Derivation.prob Q' (sigmaEmbed G i τ) = Derivation.prob Q τ := by
  induction τ with
  | @node R p ch ih =>
    rw [sigmaEmbed, Derivation.prob_node (G := sigmaGraph G) Q' (R := ⟨i, R⟩) p,
      Derivation.prob_node, Fintype.prod_sigma, Fintype.prod_sigma, Fintype.prod_sigma, hQ]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => Finset.prod_eq_one fun S _ =>
      prod_fin_eq_one_of_eq_zero (sigmaGraph_mult_of_ne G hj R p S) _)
      (fun h => absurd (Finset.mem_univ i) h)]
    refine Finset.prod_congr rfl fun S _ => ?_
    refine (Fin.prod_congr' _ (sigmaGraph_mult_self G i R p S).symm).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [dif_pos, prob_relabel]
    exact (ih _ _).trans (congrArg (fun k => Derivation.prob Q (ch S k)) (Fin.ext rfl))

/-- Reading in the disjoint sum is injective. -/
theorem sigmaEmbed_injective (i : ι) {R : V i} :
    Function.Injective (sigmaEmbed G i (R := R)) := by
  intro τ τ' h
  induction τ with
  | @node R p ch ih =>
    cases τ' with
    | node p' ch' =>
      simp only [sigmaEmbed] at h
      obtain ⟨hp, hch⟩ := Derivation.node.inj h
      subst hp
      have hch := eq_of_heq hch
      congr 1
      funext S k
      have hk := congrFun (congrFun hch ⟨i, S⟩)
        (Fin.cast (sigmaGraph_mult_self G i R p S).symm k)
      simp only [dif_pos] at hk
      have := ih _ _ (GrammarCoarsening.relabel_inj _ hk)
      exact (congrArg (fun k => ch S k) (Fin.ext rfl)).trans
        (this.trans (congrArg (fun k => ch' S k) (Fin.ext rfl)))

end Sigma

/-! ### The union -/

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)

/-- **A derivation of `G i` read in the union** has the probability of the start production `i`
times its probability in `G i`, at a production function of the union agreeing with one of `G i`
on the productions of `G i`. -/
theorem prob_unionEmbed (i : ι) {Q : (G i).ProdFun} {Q' : (unionGraph G s).ProdFun}
    (hQ : ∀ R (p : (G i).Production R), Q' (some ⟨i, R⟩) p = Q R p) (τ : (G i).Derivation (s i)) :
    Derivation.prob Q' (unionEmbed G s i τ) = Q' none i * Derivation.prob Q τ := by
  rw [unionEmbed, Derivation.prob_node (G := unionGraph G s) Q' (R := none) i,
    Fintype.prod_sigma, Fintype.prod_option]
  congr 1
  have h1 : ∀ g : Fin ((unionGraph G s).mult none i none) → ℝ, ∏ k, g k = 1 := fun g =>
    prod_fin_eq_one_of_eq_zero ((addStart_mult_none (sigmaGraph G) (unionTarget s) i none).trans
      (if_neg (Option.some_ne_none _).symm)) g
  have h2 : ∀ y : Σ j, V j, y ≠ unionTarget s i →
      ∀ g : Fin ((unionGraph G s).mult none i (some y)) → ℝ, ∏ k, g k = 1 := fun y hy g =>
    prod_fin_eq_one_of_eq_zero ((addStart_mult_none (sigmaGraph G) (unionTarget s) i (some y)).trans
      (if_neg fun h => hy (Option.some_injective _ h))) g
  have hone : (unionGraph G s).mult none i (some (unionTarget s i)) = 1 :=
    (addStart_mult_none (sigmaGraph G) (unionTarget s) i _).trans (if_pos rfl)
  have h3 : ∀ g : Fin ((unionGraph G s).mult none i (some (unionTarget s i))) → ℝ,
      ∏ k, g k = g (Fin.cast hone.symm 0) := fun g =>
    (Fin.prod_congr' g hone.symm).symm.trans (Fin.prod_univ_one _)
  rw [h1, one_mul, Finset.prod_eq_single (unionTarget s i) (fun y _ hy => h2 y hy _)
    (fun h => absurd (Finset.mem_univ _) h), h3]
  simp only [dif_pos]
  exact (prob_addStartEmbed (sigmaGraph G) (unionTarget s) (Q := fun x p => Q' (some x) p)
    (Q' := Q') (fun _ _ => rfl) _).trans (prob_sigmaEmbed G i (Q' := fun x p => Q' (some x) p) hQ τ)

/-- **Reading a component's derivations in the union is injective.** -/
theorem unionEmbed_injective (i : ι) : Function.Injective (unionEmbed G s i) := by
  intro σ τ h
  simp only [unionEmbed] at h
  obtain ⟨-, hch⟩ := Derivation.node.inj h
  have hch := eq_of_heq hch
  have hone : (unionGraph G s).mult none i (some (unionTarget s i)) = 1 :=
    (addStart_mult_none (sigmaGraph G) (unionTarget s) i _).trans (if_pos rfl)
  have hk := congrFun (congrFun hch (some (unionTarget s i))) (Fin.cast hone.symm 0)
  simp only [dif_pos] at hk
  exact sigmaEmbed_injective G i (addStartEmbed_injective _ _ hk)

/-- **Derivations of two components are read apart** in the union: they start with different
start productions. -/
theorem unionEmbed_ne_of_ne {i j : ι} (hij : i ≠ j) (σ : (G i).Derivation (s i))
    (τ : (G j).Derivation (s j)) : unionEmbed G s i σ ≠ unionEmbed G s j τ := by
  intro h
  simp only [unionEmbed] at h
  exact hij (Derivation.node.inj h).1

/-- **The law of the model average is the mixture of the component laws.** At share vectors of
the admissible components, positive start charges and mixture weights `ν` in the open simplex, the
chart of the model average and the charts of the components are proper laws, and the derivation
law of the union from the fresh start is `Σ_i ν_i · (law of G_i from s_i)`, each read in the
union under its start production. -/
theorem unionGraph_modelAverage_law (γ m : ∀ i, (G i).ProdFun)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i))
    (hm : ∀ i, (G i).IsShareVector (m i)) (γ₀ : ι → ℝ) (hγ₀ : ∀ i : ι, 0 < γ₀ i) (ν : ι → ℝ)
    (hν : ∀ i : ι, 0 < ν i) (hν1 : ∑ i, ν i = 1) :
    ∃ (hU : (unionGraph G s).IsProperLaw
        ((unionGraph G s).chart (unionProdFun G s γ γ₀) (modelAverageShares G s γ m γ₀ ν)))
      (hi : ∀ i, (G i).IsProperLaw ((G i).chart (γ i) (m i))),
      (unionGraph G s).derivationMeasure _ hU none =
        ∑ i, ENNReal.ofReal (ν i) •
          Measure.map (unionEmbed G s i) ((G i).derivationMeasure _ (hi i) (s i)) := by
  have hpos := startShares_componentStartChargedLfp_pos G s γ m hadm hm hγ₀ hν
  have hsum := sum_startShares_componentStartChargedLfp G s γ m hadm hm hγ₀ hν
  have hreal := unionGraph_chart_none_startShares G s γ m hadm hm hγ₀ hν hν1
  have hUacc := unionGraph_isAdmissibleGrammar G s hadm hγ₀
  have hγU := unionProdFun_pos G s (fun i => (hadm i).charge_pos) hγ₀
  have hmA : (unionGraph G s).IsShareVector (modelAverageShares G s γ m γ₀ ν) := by
    refine ⟨unionProdFun_pos G s (fun i => (hm i).1) hpos, fun x => ?_⟩
    rcases x with _ | ⟨i, R⟩
    · exact hsum
    · exact (hm i).2 R
  obtain ⟨hU, -, hUsub⟩ :=
    ChargedChartBijection.chart_mem hUacc.productive hγU hmA
  have hi := fun i => ChargedChartBijection.chart_mem (hadm i).productive
    (hadm i).charge_pos (hm i)
  refine ⟨hU, fun i => (hi i).1, ?_⟩
  have hPU := isProbabilityMeasure_derivationMeasure hU hUsub none
  have hPi := fun i => isProbabilityMeasure_derivationMeasure (hi i).1 (hi i).2.2 (s i)
  have happly : ∀ A : Set ((unionGraph G s).Derivation none),
      (∑ i, ENNReal.ofReal (ν i) •
        Measure.map (unionEmbed G s i) ((G i).derivationMeasure _ (hi i).1 (s i))) A =
      ∑ i, ENNReal.ofReal (ν i) *
        (G i).derivationMeasure _ (hi i).1 (s i) (unionEmbed G s i ⁻¹' A) := fun A => by
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  refine measure_eq_of_singleton_le (fun τ => ?_) ?_ (measure_ne_top _ _)
  · rw [happly]
    by_cases hτ : ∃ (i : ι) (σ : (G i).Derivation (s i)), unionEmbed G s i σ = τ
    · obtain ⟨i, σ, rfl⟩ := hτ
      rw [Finset.sum_eq_single i]
      · have hpre : unionEmbed G s i ⁻¹' {unionEmbed G s i σ} = {σ} :=
          Set.ext fun ρ => by simp [(unionEmbed_injective G s i).eq_iff]
        have hQnone : (unionGraph G s).chart (unionProdFun G s γ γ₀)
            (modelAverageShares G s γ m γ₀ ν) none i = ν i := hreal i
        rw [hpre, RootConditioning.derivationMeasure_singleton _ (hi i).1 (hi i).2.2,
          RootConditioning.derivationMeasure_singleton _ hU hUsub,
          prob_unionEmbed G s i (Q := (G i).chart (γ i) (m i))
            (Q' := (unionGraph G s).chart (unionProdFun G s γ γ₀)
              (modelAverageShares G s γ m γ₀ ν))
            (fun R p => unionGraph_chart_some G s γ m γ₀
              (startShares γ₀ (componentStartChargedLfp G s γ m) ν) i R p) σ, hQnone,
          ENNReal.ofReal_mul (hν i).le]
      · intro j _ hji
        have hpre : unionEmbed G s j ⁻¹' {unionEmbed G s i σ} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ρ hρ => unionEmbed_ne_of_ne G s hji ρ σ hρ
        rw [hpre, measure_empty, mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    · simp only [not_exists] at hτ
      rw [Finset.sum_eq_zero fun i _ => by
        have hpre : unionEmbed G s i ⁻¹' {τ} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ρ hρ => hτ i ρ hρ
        rw [hpre, measure_empty, mul_zero]]
      exact zero_le
  · rw [happly, measure_univ]
    simp only [Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hν i).le, hν1, ENNReal.ofReal_one]

end Union

end Skeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
public import PricedGrammars.Diversity.DiversityPricing
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.BranchingComponentSupercritical
import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Diversity.ComponentBlockLeak
import PricedGrammars.Diversity.DiversityCycleDivergence
import PricedGrammars.Diversity.DiversityDecoupling
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Skeleton.LinearCycleChoice

/-!
# No share vector maximises diversity on any cyclic component

Let `C` be a cyclic component of a productive skeleton, reachable from a rule `R`, and
hold the shares at a share vector `m₀` outside `C`. Priced at the charge of the Diversity field, the
diversity `eff(R)` is unbounded above over the share vectors on `C`.

On a linear component this is the once-referencing cycle of `LinearCycleChoice` and
`DiversityCycleDivergence`. On a branching component the route runs through the critical surface of
the component block, from inside the strictly positive laws:

1. `P⁰`, the Diversity rows at `m₀`, is proper, strictly positive and subcritical; a branching
   component carries a proper law `Q¹`, equal to `P⁰` off `C`, whose block on `C` has radius above
   one (`exists_isProperLaw_one_lt_componentRadius`).
2. Along the segment of laws `P_t = (1 − t)·P⁰ + t·Q¹` the radius of the block on `C` is
   continuous, so there is a first `τ ∈ (0, 1)` where it reaches one; for `t < τ` the law `P_t`
   is proper, strictly positive (every probability at least `ε = (1 − τ)·min P⁰`) and subcritical,
   because off `C` it is `P⁰`.
3. Each such `P_t` is the Diversity rows at a share vector equal to `m₀` off `C`: on `C` the
   shares are read off the chart of the cut skeleton, off `C` the pricing is class-local.
4. If the visits from `R` to one rule `i` of `C` stayed bounded on `[0, τ)`, the visits on all of
   `C` would stay bounded and the leak certificate of `ComponentBlockLeak` would hold the block's
   radius below a fixed number under one, contradicting continuity at `τ`.
5. A rule `i` of `C` with two productions has row entropy at least `ε·(−log(1 − ε))` along the
   segment, and the entropy ledger gives `ln eff(R) ≥ visits(R, i)·ε·(−log(1 − ε))`.

## Main results

* `DiversityDivergence.exists_isShareVector_lt_exportMap_of_isBranchingComponent` — on a cyclic
  component with a branching rule, reachable from `R`, `eff(R)` at the Diversity field is unbounded
  over share vectors equal to `m₀` off the component.
* `DiversityDivergence.exists_isShareVector_lt_exportMap_of_mem_cycComponents` — the same on every
  cyclic
  component reachable from `R`, linear or branching.
* `DiversityDivergence.exists_isShareVector_diversityRows_eq` — at a strictly positive pool and a
  share vector `m₀`, a proper, strictly positive, subcritical law agreeing off a cyclic component
  with the Diversity rows at `m₀` is the Diversity rows at a share vector equal to `m₀` off the
  component.
* `DiversityDivergence.isSubcriticalLaw_of_componentRadius_lt_one` — a nonnegative assignment that
  agrees off a cyclic component with a nonnegative subcritical one is subcritical while its block on
  the component has radius below one.
* `DiversityDivergence.exists_first_one_le` — the first crossing of one on `[0, 1]` by a continuous
  function `f` with `f 0 < 1 < f 1`.

## Modeling decisions

* **Pricing coordinates.** The theorem produces share vectors; the laws of the segment are named
  by a formula only to locate them, each is proved proper, strictly positive and subcritical, and
  the share vector installed is the one the chart reads off it. The supercritical law `Q¹` is a
  direction, never priced.
* **The frozen charge.** The pool is the Diversity field, fixed; the charge of the cut skeleton
  does not move with the shares, so the rows outside `C` are the rows at `m₀` throughout.
* **Unboundedness above** is the statement: for every `B` some admissible share vector has
  `B < eff(R)`; a divergent sequence is the same thing.

## Scope

The unboundedness is proved at the Diversity field only (the end statements); the intermediate
lemmas hold at any positive pool. No rate is given and no explicit sequence of share vectors is
named on a branching component: the parameter `t` approaching `τ` is obtained by contradiction. The
hypotheses productive and `C` reachable from `R` are used.

## Tags

diversity, cyclic component, branching component, share vector, divergence, spectral radius, chart
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace DiversityDivergence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **An assignment changed only on a cyclic component stays subcritical while the component block
does.** If a nonnegative assignment `P` agrees off the cyclic component `C` with a subcritical
nonnegative assignment `P₀`, and the block of its mean matrix on `C` has radius below one, then `P`
is subcritical. Neither is asked to be proper. -/
theorem isSubcriticalLaw_of_componentRadius_lt_one {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {P P₀ : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 ≤ P
        R p)
    (hoff : ∀ S ∉ C, ∀ q : G.Production S, P S q = P₀ S q) (hP₀nn : ∀ R (p : G.Production R), 0 ≤ P₀
        R p)
    (hP₀ : G.IsSubcriticalLaw P₀) (hrad : Matrix.componentRadius (G.meanMatrix P) C < 1) :
    G.IsSubcriticalLaw P := by
  classical
  obtain ⟨c₀, -⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC
  have : Nonempty V := ⟨c₀⟩
  refine G.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component hP fun x => ?_
  by_cases hx : x ∈ C
  · rw [CensusShape.component_eq_of_mem_cycComponents hC hx]
    rw [Matrix.componentRadius_eq] at hrad
    exact (Matrix.realRadius_lt_one_iff _).mp hrad
  · have hblock : (G.meanMatrix P).blockOn (Condensation.component G x : Set V) =
        (G.meanMatrix P₀).blockOn (Condensation.component G x : Set V) := by
      ext i j
      simp only [Matrix.blockOn, Matrix.of_apply]
      split_ifs with h
      · have hi : i ∉ C := by
          intro hiC
          apply hx
          have h1 := Condensation.component_eq_of_mem G (Finset.mem_coe.mp h.1)
          rw [CensusShape.component_eq_of_mem_cycComponents hC hiC] at h1
          rw [h1]
          exact Condensation.mem_component_self G x
        simp only [Skeleton.meanMatrix_apply, hoff i hi]
      · rfl
    rw [hblock]
    exact (Matrix.spectralRadius_blockOn_le (G.meanMatrix_nonneg hP₀nn) _).trans_lt hP₀

/-- **The shares that price a law changed only on a cyclic component.** At a positive pool, a
proper, strictly positive, subcritical law `P` that agrees off the cyclic component `C` with the
Diversity rows at a share vector `m₀` is the Diversity rows at a share vector `m` equal to `m₀` off
`C`: on `C` the shares are read off the chart of the cut skeleton. -/
theorem exists_isShareVector_diversityRows_eq {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    {m₀ : G.ProdFun} (hm₀ : G.IsShareVector m₀) {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hoff : ∀ S ∉ C, ∀ q : G.Production S, P S q = G.diversityRows pool m₀ S q) :
    ∃ m : G.ProdFun, G.IsShareVector m ∧ (∀ S ∉ C, ∀ q : G.Production S, m S q = m₀ S q) ∧
      G.diversityRows pool m = P := by
  classical
  have hcut : (Condensation.cutGraph G).IsSubcriticalLaw P :=
    (G.isSubcriticalLaw_cutGraph_iff hP.1).mpr hPsub
  have hγ : (Condensation.cutGraph G).IsPositiveCharge (Condensation.charge G pool) :=
    Condensation.charge_pos G pool hpool
  set m' : G.ProdFun := (Condensation.cutGraph G).chartInv (Condensation.charge G pool) P with hm'
  have hm'sv : (Condensation.cutGraph G).IsShareVector m' :=
    ChargedChartBijection.isShareVector_chartInv hγ hP hPpos hcut
  have hrows' : G.diversityRows pool m' = P := by
    rw [Skeleton.diversityRows_eq, Skeleton.diversityChargedLfp_eq]
    exact ((Condensation.cutGraph G).chart_eq _ _).symm.trans
      (ChargedChartBijection.chart_chartInv hγ hP hPpos hcut)
  set m : G.ProdFun := fun S q => if S ∈ C then m' S q else m₀ S q with hmdef
  have hcompC : ∀ S ∈ C, Condensation.component G S = C := fun S hS =>
    CensusShape.component_eq_of_mem_cycComponents hC hS
  refine ⟨m, ⟨fun S q => ?_, fun S => ?_⟩, fun S hS q => by simp [hmdef, hS], ?_⟩
  · by_cases hSC : S ∈ C
    · simpa [hmdef, hSC] using hm'sv.1 S q
    · simpa [hmdef, hSC] using hm₀.1 S q
  · by_cases hSC : S ∈ C
    · simp only [hmdef, hSC, if_true]
      exact hm'sv.2 S
    · simp only [hmdef, hSC, if_false]
      exact hm₀.2 S
  · funext S q
    by_cases hSC : S ∈ C
    · have h := (G.diversityPricing_congr_on_component (pool := pool) (pool' := pool) (m := m)
        (m' := m') (R := S) (fun _ _ _ => rfl) (fun T hT q' => ?_)).2.1 S
        (Condensation.mem_component_self G S) q
      · rw [h, hrows']
      · rw [hcompC S hSC] at hT
        simp [hmdef, hT]
    · have h := (G.diversityPricing_congr_on_component (pool := pool) (pool' := pool) (m := m)
        (m' := m₀) (R := S) (fun _ _ _ => rfl) (fun T hT q' => ?_)).2.1 S
        (Condensation.mem_component_self G S) q
      · rw [h, hoff S hSC]
      · have hTC : T ∉ C := by
          intro hTC
          apply hSC
          have h1 := Condensation.component_eq_of_mem G hT
          rw [hcompC T hTC] at h1
          rw [h1]
          exact Condensation.mem_component_self G S
        simp [hmdef, hTC]

/-- **The first crossing of one by a continuous function on `[0, 1]`.** If `f` is continuous with
`f 0 < 1 < f 1`, some `t* ∈ (0, 1)` has `1 ≤ f t*` and `f t < 1` for every `t ∈ [0, t*)`. -/
theorem exists_first_one_le {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 < 1) (h1 : 1 < f 1) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ 1 ≤ f τ ∧ ∀ t ∈ Set.Ico (0 : ℝ) τ, f t < 1 := by
  set A : Set ℝ := Set.Icc 0 1 ∩ f ⁻¹' Set.Ici 1 with hA
  have hAcl : IsClosed A := isClosed_Icc.inter (isClosed_Ici.preimage hf)
  have hA1 : (1 : ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, h1.le⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  have hmem : sInf A ∈ A := hAcl.csInf_mem ⟨1, hA1⟩ hAbdd
  obtain ⟨⟨hτ0, hτ1⟩, hfτ⟩ := hmem
  have hτpos : 0 < sInf A := by
    rcases hτ0.eq_or_lt with h | h
    · rw [← h] at hfτ
      exact absurd hfτ (not_le.mpr h0)
    · exact h
  -- a point below one where `f` is already at least one
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 < f t ∧ 0 < t :=
    ((hf.continuousAt.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds).and
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun t ht => ht.1)
  obtain ⟨t₁, ⟨hft₁, ht₁0⟩, ht₁1⟩ := (hev.and self_mem_nhdsWithin).exists
  have hτlt : sInf A < 1 :=
    (csInf_le hAbdd ⟨⟨ht₁0.le, (Set.mem_Iio.mp ht₁1).le⟩, hft₁.le⟩).trans_lt ht₁1
  refine ⟨sInf A, hτpos, hτlt, hfτ, fun t ht => ?_⟩
  by_contra hft
  have htA : t ∈ A := ⟨⟨ht.1, (ht.2.trans hτlt).le⟩, not_lt.mp hft⟩
  exact absurd (csInf_le hAbdd htA) (not_le.mpr ht.2)


/-- **The visits grow without bound as the component radius reaches one.** `C` is a cyclic
component reached from `R`, `i` a rule of `C`, and `P t`, `0 ≤ t < τ`, proper subcritical laws
with every probability at least `ε > 0`. If the radius of the mean matrix of `P t` on `C` tends to
a limit at least `1` as `t` increases to `τ > 0`, then the expected visits to `i` from `R` exceed
every bound. -/
theorem exists_lt_visits_of_one_le_tendsto_componentRadius {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (R : V)
    (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G R) {i : V} (hiC : i ∈ C) {τ ε : ℝ}
    (hτ0 : 0 < τ) (hε : 0 < ε) {P : ℝ → G.ProdFun}
    (hlaw : ∀ t ∈ Set.Ico (0 : ℝ) τ, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t))
    (hrow : ∀ t ∈ Set.Ico (0 : ℝ) τ, ∀ S (q : G.Production S), ε ≤ P t S q)
    {r : ℝ} (hr : 1 ≤ r)
    (hlim : Tendsto (fun t => Matrix.componentRadius (G.meanMatrix (P t)) C) (𝓝[<] τ) (𝓝 r)) :
    ∀ K : ℝ, ∃ t ∈ Set.Ico (0 : ℝ) τ, K < CriticalVisits.visits G (P t) R i := by
  have : Nonempty V := ⟨R⟩
  have hε1 : ε ≤ 1 := by
    have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) τ := ⟨le_rfl, hτ0⟩
    have : Nonempty (G.Production i) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero i))
    exact (hrow 0 h0 i (Classical.arbitrary _)).trans
      (PoweredComponent.apply_le_one (hlaw 0 h0).1 _)
  obtain ⟨N, hN⟩ := exists_pow_mul_visits_le (G := G) hε.le hε1
  have hreachC : ∀ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S := by
    intro S hS
    obtain ⟨T, hT, hTR⟩ := hreach
    have hRT : Relation.ReflTransGen (Condensation.Refs G) R T := by
      rcases (Condensation.mem_downClosure G R T).mp hTR with rfl | h
      · exact Relation.ReflTransGen.refl
      · exact h.to_reflTransGen
    by_cases hTS : T = S
    · exact hTS ▸ hRT
    · exact hRT.trans (PoweredComponent.reach_of_mem_cycComponents hC hT hS).to_reflTransGen
  have hSi : ∀ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) S i := by
    intro S hS
    by_cases hSi : S = i
    · exact hSi ▸ Relation.ReflTransGen.refl
    · exact (PoweredComponent.reach_of_mem_cycComponents hC hS hiC).to_reflTransGen
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := hcon
  set c := ε ^ N
  have hc : 0 < c := pow_pos hε N
  have hc1 : c ≤ 1 := pow_le_one₀ hε.le hε1
  set K' := max (K / c) 1
  have hcK : c ≤ K' := hc1.trans (le_max_right _ _)
  set L := Matrix.leakBound (ε * c / K') (Fintype.card V)
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL1 : L < 1 := Matrix.leakBound_lt_one (by positivity)
    (by rw [div_le_one hK'pos]; nlinarith) Fintype.card_pos
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) τ,
      Matrix.componentRadius (G.meanMatrix (P t)) C ≤ L := by
    intro t ht
    obtain ⟨hp, hs⟩ := hlaw t ht
    refine componentRadius_meanMatrix_le_leakBound hp hs hε hε1 hc hc1 hcK
      (hrow t ht) hreachC (fun U hU => ?_) (fun S hS => ?_)
    · have h1 := hN R U hU (P t) hp hs (hrow t ht) R
      have h2 := one_le_visits_self hp hs R
      nlinarith
    · have h1 := hN S i (hSi S hS) (P t) hp hs (hrow t ht) R
      have h2 := hK t ht
      have h3 : CriticalVisits.visits G (P t) R S ≤ K / c := by
        rw [le_div_iff₀ hc]
        linarith
      exact h3.trans (le_max_left _ _)
  have hev : ∀ᶠ t in 𝓝[<] τ, Matrix.componentRadius (G.meanMatrix (P t)) C ≤ L :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ0) fun t ht => hbound t ⟨ht.1.le, ht.2⟩
  have := le_of_tendsto hlim hev
  linarith

/-- **No share vector maximises diversity on a branching cyclic component.** Let `C` be a cyclic
component of a productive skeleton, with a rule whose component is branching, and
reachable from `R`. At the Diversity field, over share vectors agreeing with a share vector `m₀` off
`C`, the diversity `eff(R)` is unbounded above. -/
theorem exists_isShareVector_lt_exportMap_of_isBranchingComponent (hG : G.Productive)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hbr : ∃ T ∈ C, Condensation.IsBranchingComponent G T) (R : V)
    (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G R) {m₀ : G.ProdFun}
    (hm₀ : G.IsShareVector m₀) :
    ∀ B : ℝ, ∃ m : G.ProdFun, G.IsShareVector m ∧ (∀ S ∉ C, ∀ q : G.Production S, m S q = m₀ S q) ∧
      B < G.exportMap m G.diversityExportVector R := by
  classical
  intro B
  obtain ⟨c₀, hc₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC
  have : Nonempty V := ⟨c₀⟩
  set pool := G.diversityExportVector with hpooldef
  have hpool : ∀ S, 0 < pool S := G.diversityExportVector_pos
  set P₀ := G.diversityRows pool m₀ with hP₀def
  obtain ⟨hP₀, hP₀pos, hP₀sub, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool hm₀
  obtain ⟨Q₁, hQ₁, hQ₁off, hQ₁rad⟩ := exists_isProperLaw_one_lt_componentRadius G hC hbr hP₀
  -- the segment of laws from the Diversity rows toward the supercritical law
  set P : ℝ → G.ProdFun := fun t S q => (1 - t) * P₀ S q + t * Q₁ S q with hPdef
  have hPoff : ∀ t, ∀ S ∉ C, ∀ q : G.Production S, P t S q = P₀ S q := fun t S hS q => by
    simp only [hPdef, hQ₁off S hS q]
    ring
  have hPproper : ∀ t, 0 ≤ t → t ≤ 1 → G.IsProperLaw (P t) := by
    intro t ht0 ht1
    refine ⟨fun S q => add_nonneg (mul_nonneg (by linarith) (hP₀.1 S q))
      (mul_nonneg ht0 (hQ₁.1 S q)), fun S => ?_⟩
    have e1 := hP₀.2 S
    have e2 := hQ₁.2 S
    simp only [hPdef, Finset.sum_add_distrib, ← Finset.mul_sum] at e1 e2 ⊢
    rw [e1, e2]
    ring
  have hP0eq : P 0 = P₀ := by funext S q; simp [hPdef]
  have hP1eq : P 1 = Q₁ := by funext S q; simp [hPdef]
  set f : ℝ → ℝ := fun t => Matrix.componentRadius (G.meanMatrix (P t)) C with hfdef
  have hPc : Continuous P :=
    continuous_pi fun S => continuous_pi fun q => by simp only [hPdef]; fun_prop
  have hfc : Continuous f :=
    (Matrix.continuous_toReal_spectralRadius_real.comp
      (Matrix.continuous_blockOn C)).comp (Skeleton.continuous_meanMatrix.comp hPc)
  have hf0 : f 0 < 1 := by
    simp only [hfdef, hP0eq, Matrix.componentRadius_eq]
    exact (Matrix.realRadius_lt_one_iff _).mpr ((Matrix.spectralRadius_blockOn_le
      (G.meanMatrix_nonneg hP₀.1) _).trans_lt hP₀sub)
  have hf1 : 1 < f 1 := by simpa [hfdef, hP1eq] using hQ₁rad
  obtain ⟨τ, hτ0, hτ1, hfτ, hfbelow⟩ := exists_first_one_le hfc hf0 hf1
  -- a uniform floor on the probabilities along `[0, τ)`
  have hne : Nonempty (Σ S : V, G.Production S) := by
    have : Nonempty (G.Production c₀) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero c₀))
    exact ⟨⟨c₀, Classical.arbitrary _⟩⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min (fun x : Σ S : V, G.Production S => P₀ x.1 x.2)
  set ε₀ := P₀ x₀.1 x₀.2 with hε₀
  have hε₀pos : 0 < ε₀ := hP₀pos _ _
  have hε₀1 : ε₀ ≤ 1 := PoweredComponent.apply_le_one hP₀ _
  set ε := (1 - τ) * ε₀ with hεdef
  have hε : 0 < ε := mul_pos (by linarith) hε₀pos
  have hε1 : ε < 1 := by
    have : ε < ε₀ := by rw [hεdef]; nlinarith
    linarith
  have hrowP : ∀ t ∈ Set.Ico (0 : ℝ) τ, ∀ S (q : G.Production S), ε ≤ P t S q := by
    intro t ht S q
    have h1 : ε₀ ≤ P₀ S q := hx₀ ⟨S, q⟩
    have h2 : ε ≤ (1 - t) * P₀ S q :=
      mul_le_mul (by linarith [ht.2]) h1 hε₀pos.le (by linarith [ht.2])
    have h3 : 0 ≤ t * Q₁ S q := mul_nonneg ht.1 (hQ₁.1 S q)
    simp only [hPdef]
    linarith
  have hlawP : ∀ t ∈ Set.Ico (0 : ℝ) τ, G.IsProperLaw (P t) ∧ G.IsPositiveLaw (P t) ∧
      G.IsSubcriticalLaw (P t) := by
    intro t ht
    have hp := hPproper t ht.1 (by linarith [ht.2])
    exact ⟨hp, fun S q => hε.trans_le (hrowP t ht S q),
      isSubcriticalLaw_of_componentRadius_lt_one hC hp.1 (hPoff t) hP₀.1 hP₀sub
        (hfbelow t ht)⟩
  -- a rule of `C` with two productions, and its entropy floor
  obtain ⟨i, hiC, p, -, -, -, hpi⟩ := PoweredComponent.exists_stay_lt_one hP₀ hP₀pos hP₀sub hC
  obtain ⟨q, hqp⟩ : ∃ q : G.Production i, q ≠ p := by
    by_contra h
    push Not at h
    have hsum := hP₀.2 i
    rw [Fintype.sum_eq_single p (fun q hq => absurd (h q) hq)] at hsum
    linarith
  set h₀ := ε * -Real.log (1 - ε) with hh₀
  have hh₀pos : 0 < h₀ :=
    mul_pos hε (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
  have hfloor : ∀ t ∈ Set.Ico (0 : ℝ) τ, h₀ ≤ DerivationLaw.ruleEntropy G (P t) i := by
    intro t ht
    have hQ := (hlawP t ht).1
    have hpq : P t i p + P t i q ≤ 1 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {p, q})
        (f := fun r => P t i r) fun r _ _ => hQ.1 i r
      rw [Finset.sum_pair hqp.symm, hQ.2 i] at this
      linarith
    have hqε := hrowP t ht i q
    have hpε := hrowP t ht i p
    have hlog : 0 ≤ -Real.log (1 - ε) := neg_nonneg.mpr (Real.log_nonpos (by linarith)
      (by linarith))
    have h1 := one_sub_mul_neg_log_le_ruleEntropy hQ p (s := 1 - ε) (by linarith)
    have h2 : h₀ ≤ (1 - P t i p) * -Real.log (1 - ε) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog
    linarith
  -- the visits to `i` are unbounded along `[0, τ)`
  have hunb : ∀ K : ℝ, ∃ t ∈ Set.Ico (0 : ℝ) τ,
      K < CriticalVisits.visits G (P t) R i := by
    exact exists_lt_visits_of_one_le_tendsto_componentRadius hC R hreach hiC hτ0 hε
      (fun t ht => ⟨(hlawP t ht).1, (hlawP t ht).2.2⟩) hrowP hfτ
      (hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  -- assemble
  obtain ⟨t, ht, hKt⟩ := hunb (Real.log (max B 1) / h₀)
  obtain ⟨hp, hpos, hs⟩ := hlawP t ht
  obtain ⟨m, hm, hmoff, hrows⟩ := exists_isShareVector_diversityRows_eq hpool hC hm₀ hp
    hpos hs (fun S hS q => hPoff t S hS q)
  refine ⟨m, hm, hmoff, ?_⟩
  rw [Skeleton.exportMap_apply, hrows, Skeleton.derivationDiversity_eq]
  have hH : CriticalVisits.visits G (P t) R i * DerivationLaw.ruleEntropy G (P t) i ≤
      G.derivationEntropy (P t) R := by
    rw [EntropyLedger.derivationEntropy_eq_sum_visits_mul G hp hs R]
    exact Finset.single_le_sum (f := fun S => CriticalVisits.visits G (P t) R S *
      DerivationLaw.ruleEntropy G (P t) S)
      (fun S _ => mul_nonneg (CriticalVisits.visits_nonneg G (P t) R S)
        (DerivationLaw.ruleEntropy_nonneg G (P t) hp.1 hp.2 S))
      (Finset.mem_univ _)
  have hx0 := CriticalVisits.visits_nonneg G (P t) R i
  have hlow : Real.log (max B 1) < G.derivationEntropy (P t) R := by
    have h1 : Real.log (max B 1) < CriticalVisits.visits G (P t) R i * h₀ := by
      rwa [div_lt_iff₀ hh₀pos] at hKt
    have h2 := mul_le_mul_of_nonneg_left (hfloor t ht) hx0
    linarith
  calc B ≤ max B 1 := le_max_left _ _
    _ = Real.exp (Real.log (max B 1)) :=
        (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
    _ < _ := Real.exp_lt_exp.mpr hlow

/-- **No share vector maximises diversity on any cyclic component.** Let `C` be a cyclic component
of a productive skeleton, reachable from `R`. At the Diversity field, over share vectors
agreeing with a share vector `m₀` off `C`, the diversity `eff(R)` is unbounded above: on a linear
component along a once-referencing cycle, on a branching component by the approach to the critical
surface of the component block. -/
theorem exists_isShareVector_lt_exportMap_of_mem_cycComponents (hG : G.Productive)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) (R : V)
    (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G R) {m₀ : G.ProdFun}
    (hm₀ : G.IsShareVector m₀) :
    ∀ B : ℝ, ∃ m : G.ProdFun, G.IsShareVector m ∧ (∀ S ∉ C, ∀ q : G.Production S, m S q = m₀ S q) ∧
      B < G.exportMap m G.diversityExportVector R := by
  by_cases hlin : ∀ T ∈ C, Condensation.IsLinearComponent G T
  · obtain ⟨k, hk, Q, z, hper, hQC, hentry, hstep, honce⟩ :=
      exists_linear_cycle G hC hlin R hreach
    exact exists_isShareVector_lt_exportMap hG hC R hm₀ hk hper hQC hentry hstep honce
  · push Not at hlin
    obtain ⟨T, hT, hTlin⟩ := hlin
    have hbr : Condensation.IsBranchingComponent G T := by
      by_contra hnb
      apply hTlin
      refine ⟨CensusShape.not_isAcyclicComponent_of_mem_cycComponents hC hT, fun S hS p
          => ?_⟩
      by_contra hp
      exact hnb ⟨S, hS, p, by omega⟩
    exact exists_isShareVector_lt_exportMap_of_isBranchingComponent hG hC ⟨T, hT, hbr⟩ R
      hreach hm₀

end DiversityDivergence

end PricedGrammars

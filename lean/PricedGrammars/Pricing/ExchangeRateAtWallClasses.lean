/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CyclicBlockRadiusClass
import PricedGrammars.Pricing.ExchangeRateAtWall
import PricedGrammars.Pricing.ExpectedChargeResolvent
import PricedGrammars.Pricing.ReducibleWallHullApproach
import PricedGrammars.Pricing.WallDirections

/-!
# Two critical classes of height one: every exchange rate between their limits occurs

At a critical law the exchange rate between two charges has one limit when exactly one critical
class that the start reaches leads to no other critical class. Let the start reach two such classes,
`C` and `D`, *critical classes of height one*, each with its own left Perron vector and its own
quotient of charges per node. Then every value between the two quotients is the limit of the
exchange rate along some approach by safe laws. The same holds for the entropy per unit of expected
charge.

The approaches move the two classes to the wall at different speeds. Let every critical component
but `C` have a radius slightly below one, and let the rows of `C` tend to their critical values:
the exchange rate tends to the quotient of `C`. With the roles exchanged it tends to that of `D`.
Between two such laws there is a continuous family of laws at which every critical component has a
radius below one. The exchange rate varies continuously along it, so it takes the value wanted.

## Main results

* `Skeleton.exists_safe_approach_tendsto_exchangeRate_of_between` — every value between the
  two quotients of charges per node is a limit of the exchange rate.
* `Skeleton.exists_safe_approach_tendsto_entropyRatePerCharge_of_between` — the same for
  the entropy per unit of expected charge.
* `Skeleton.exists_safe_approach_tendsto_inv_mulVec_div_expectedCharge` — the common form, for the
  reading `(1 − M_P)⁻¹ β(P)` of a vector `β(P)` that varies continuously with the law `P` and whose
  value at a rule depends only on the row of the rule.
* `Skeleton.exists_family_componentRadius_lt_one` — a continuous family of laws with one parameter
  for each critical component.

## Modeling decisions

* The approaching laws serve an existence statement. They are computed from `Q`: at a rule of a
  critical component with a production that references no rule of the component, the row is
  `(1 − a)·Q(·|R)` plus `a` at one such production, `a` the parameter of the component; every other
  row is that of `Q`. They are not given as the pricing output of a charge and a share vector, and
  no operation on a grammar is stated.
* The classes are cyclic components of block radius one (`Condensation.cycComponents`), which at a
  strictly positive law are the classes of the mean matrix
  (`Skeleton.mem_cycComponents_iff_isClass_meanMatrix`).
* The limits are given at two left Perron vectors, one that vanishes off what `C` reaches and one
  that vanishes off what `D` reaches; `Skeleton.exists_isLeftPerronVector_of_critical_class` gives
  such vectors. The two quotients themselves are among the values.

## Scope

* The skeleton is productive and `Q` is proper and strictly positive with radius at most one.
  Further critical components are allowed, those that lead to `C` or `D` and further ones of height
  one.
* Only the existence of an approach is stated for each value; that no value outside the range of the
  critical classes of height one occurs is `Skeleton.setOf_tendsto_exchangeRate_eq_Icc`.

## Tags

exchange rate, wall, critical class, left Perron vector, entropy per unit of charge, safe law
-/

@[expose] public section

open Filter Topology Matrix

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- Two laws with the same rows on a set have the same radius on it. -/
theorem componentRadius_meanMatrix_congr {P Q : G.ProdFun} {K : Finset V}
    (h : ∀ T ∈ K, P T = Q T) :
    (G.meanMatrix P).componentRadius K = (G.meanMatrix Q).componentRadius K := by
  have : (G.meanMatrix P).blockOn (K : Set V) = (G.meanMatrix Q).blockOn (K : Set V) := by
    ext i j
    by_cases hi : i ∈ K
    · rw [blockOn, blockOn, of_apply, of_apply, meanMatrix_apply, meanMatrix_apply, h i hi]
    · rw [blockOn_of_notMem_left (Finset.mem_coe.not.2 hi),
        blockOn_of_notMem_left (Finset.mem_coe.not.2 hi)]
  rw [componentRadius_eq, componentRadius_eq, this]

/-- **A family of laws with one parameter for each critical component.** On a productive skeleton
let `Q` be proper and strictly positive with radius at most one. There is a continuous family `P σ`
of rows through `P 0 = Q`, proper and strictly positive for parameters in `[0, 1)`. The row of a
rule is that of `Q` when the parameter of its component is zero or the component is not critical,
and a critical component with a positive parameter has radius below one. -/
theorem exists_family_componentRadius_lt_one (hprod : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) :
    ∃ P : (Finset V → ℝ) → G.ProdFun, Continuous P ∧ P 0 = Q ∧
      (∀ σ, (∀ K, 0 ≤ σ K ∧ σ K < 1) → G.IsProperLaw (P σ) ∧ G.IsPositiveLaw (P σ)) ∧
      (∀ σ T, (σ (Condensation.component G T) = 0 ∨
        (G.meanMatrix Q).componentRadius (Condensation.component G T) ≠ 1) → P σ T = Q T) ∧
      ∀ σ, (∀ K, 0 ≤ σ K ∧ σ K < 1) → ∀ K ∈ Condensation.cycComponents G,
        (G.meanMatrix Q).componentRadius K = 1 → 0 < σ K →
          (G.meanMatrix (P σ)).componentRadius K < 1 := by
  classical
  set X : V → Prop := fun T => ∃ e : G.Production T,
    ∀ S ∈ Condensation.component G T, G.mult T e S = 0 with hX
  set E : G.ProdFun := fun T => if h : X T then Pi.single h.choose 1 else Q T with hE
  have hE0 : ∀ T q, 0 ≤ E T q := fun T q => by
    simp only [hE]
    split_ifs with h
    · by_cases hq : q = h.choose
      · rw [hq, Pi.single_eq_same]; exact zero_le_one
      · rw [Pi.single_eq_of_ne hq]
    · exact (hQ T q).le
  have hE1 : ∀ T, ∑ q, E T q = 1 := fun T => by
    simp only [hE]
    split_ifs with h
    · simp
    · exact hQp.2 T
  set t : (Finset V → ℝ) → V → ℝ := fun σ T =>
    if (G.meanMatrix Q).componentRadius (Condensation.component G T) = 1 then
      σ (Condensation.component G T) else 0 with ht
  have ht01 : ∀ σ, (∀ K, 0 ≤ σ K ∧ σ K < 1) → ∀ T, 0 ≤ t σ T ∧ t σ T < 1 := fun σ hσ T => by
    simp only [ht]
    split_ifs
    exacts [hσ _, ⟨le_rfl, zero_lt_one⟩]
  refine ⟨fun σ T q => (1 - t σ T) * Q T q + t σ T * E T q, ?_, ?_, fun σ hσ => ⟨⟨?_, ?_⟩, ?_⟩,
    fun σ T h => ?_, fun σ hσ K hK hKr hσK => ?_⟩
  · have h1 : ∀ T, Continuous fun σ => t σ T := fun T => by
      simp only [ht]
      split_ifs
      exacts [continuous_apply _, continuous_const]
    exact continuous_pi fun T => continuous_pi fun q =>
      ((continuous_const.sub (h1 T)).mul continuous_const).add ((h1 T).mul continuous_const)
  · funext T q
    simp [ht]
  · intro T q
    have h := ht01 σ hσ T
    exact add_nonneg (mul_nonneg (by linarith) (hQ T q).le) (mul_nonneg h.1 (hE0 T q))
  · intro T
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQp.2 T, hE1 T]
    ring
  · intro T q
    have h := ht01 σ hσ T
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hQ T q)) (mul_nonneg h.1 (hE0 T q))
  · have h0 : t σ T = 0 := by
      simp only [ht]
      split_ifs with h1
      exacts [h.resolve_right (not_not.2 h1), rfl]
    funext q
    change (1 - t σ T) * Q T q + t σ T * E T q = Q T q
    rw [h0]
    ring
  · have hcomp : ∀ T ∈ K, Condensation.component G T = K := fun T hT =>
      CensusShape.component_eq_of_mem_cycComponents hK hT
    have htK : ∀ T ∈ K, t σ T = σ K := fun T hT => by
      simp only [ht]
      rw [hcomp T hT, if_pos hKr]
    obtain ⟨T₁, hT₁⟩ := PoweredComponent.nonempty_of_mem_cycComponents hK
    obtain ⟨T', hT', e, he⟩ := exists_production_mult_eq_zero_of_isProductive (hprod T₁) hT₁
    have hmean : ∀ T S, G.meanMatrix (fun T q => (1 - t σ T) * Q T q + t σ T * E T q) T S =
        (1 - t σ T) * G.meanMatrix Q T S + t σ T * ∑ q, E T q * (G.mult T q S : ℝ) := fun T S => by
      simp only [meanMatrix_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine componentRadius_lt_one_of_lower_rows hQ (fun T q => ?_) hK hKr hσK (hσ K).2
      (X := K.filter X) (Finset.filter_subset _ _)
      ⟨T', Finset.mem_filter.2 ⟨hT', e, fun S hS => he S (by rwa [hcomp T' hT'] at hS)⟩⟩
      (fun T hT S hS => ?_) fun T hT hTX S hS => ?_
    · have h := ht01 σ hσ T
      exact add_nonneg (mul_nonneg (by linarith) (hQ T q).le) (mul_nonneg h.1 (hE0 T q))
    · obtain ⟨hTK, hTX⟩ := Finset.mem_filter.1 hT
      have h0 : ∑ q, E T q * (G.mult T q S : ℝ) = 0 := by
        simp only [hE, dif_pos hTX]
        rw [Finset.sum_eq_single hTX.choose
          (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h),
          hTX.choose_spec S (by rwa [hcomp T hTK]), Nat.cast_zero, mul_zero]
      rw [hmean, h0, mul_zero, add_zero, htK T hTK]
    · have hTX' : ¬ X T := fun h => hTX (Finset.mem_filter.2 ⟨hT, h⟩)
      have h0 : ∑ q, E T q * (G.mult T q S : ℝ) = G.meanMatrix Q T S := by
        simp only [hE, dif_neg hTX', meanMatrix_apply]
      rw [hmean, h0]
      ring

/-- **Readings are continuous at a subcritical law.** For vectors `β P` that vary continuously with
the law, the quotient of the reading `((1 − M_P)⁻¹ β P)(s)` by the expected charge from `s` at a
positive charge is continuous at every proper subcritical law. -/
theorem continuousAt_inv_mulVec_div_expectedCharge {A : G.ProdFun} (hA : G.IsPositiveCharge A)
    {β : G.ProdFun → V → ℝ} (hβ : Continuous β) (s : V) {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) :
    ContinuousAt (fun P => ((1 - G.meanMatrix P)⁻¹ *ᵥ β P) s / G.expectedCharge A P s) P := by
  refine ContinuousAt.div ?_ ((continuous_apply s).continuousAt.comp
    (continuousAt_expectedCharge A hsub))
    (ChargedChartBijection.expectedCharge_pos hA hP hsub s).ne'
  have hinv := Matrix.tendsto_inv_one_sub (Matrix.isUnit_one_sub_of_summable_pow_entry
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub))
    ((continuous_meanMatrix (G := G)).tendsto P)
  exact (continuous_apply s).continuousAt.tendsto.comp
    ((continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
      (hinv.prodMk_nhds (hβ.tendsto P)))

variable {Q : G.ProdFun} {s : V}

/-- **Only one critical component returns to radius one.** In the setting of
`Skeleton.exists_family_componentRadius_lt_one` let `C` be a critical component that `s` reaches and
that reaches no other critical component, and let `u` be a left Perron vector of `Q` that vanishes
off the rules `C` reaches. If the parameters of the other components stay fixed in `(0, 1)` and that
of `C` tends to zero, the quotient of the reading `((1 − M_P)⁻¹ β P)(s)` by the expected charge
tends to `Σ_R u(R)·β_Q(R) / Σ_R u(R)·d^A(R)`. Here `Q` is a proper law of radius at most one; the
family `P σ` is continuous in `σ`, proper and strictly positive for parameters in `[0, 1)`, has the
row of `Q` at a rule whose component has parameter zero or is not critical, gives a critical
component with a positive parameter a radius below one, and is subcritical when every parameter lies
in `(0, 1)`; `A` is a positive charge; and `β P` varies continuously with `P` and reads at a rule
only the row of that rule. -/
theorem tendsto_family_inv_mulVec_div_expectedCharge (hQp : G.IsProperLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {P : (Finset V → ℝ) → G.ProdFun} (hPc : Continuous P)
    (hPp : ∀ σ, (∀ K, 0 ≤ σ K ∧ σ K < 1) → G.IsProperLaw (P σ) ∧ G.IsPositiveLaw (P σ))
    (hProw : ∀ σ T, (σ (Condensation.component G T) = 0 ∨
      (G.meanMatrix Q).componentRadius (Condensation.component G T) ≠ 1) → P σ T = Q T)
    (hPsub : ∀ σ, (∀ K, 0 < σ K ∧ σ K < 1) → G.IsSubcriticalLaw (P σ))
    (hPrad : ∀ σ, (∀ K, 0 ≤ σ K ∧ σ K < 1) → ∀ K ∈ Condensation.cycComponents G,
      (G.meanMatrix Q).componentRadius K = 1 → 0 < σ K →
        (G.meanMatrix (P σ)).componentRadius K < 1)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hCr : (G.meanMatrix Q).componentRadius C = 1)
    (hlast : ∀ K ∈ Condensation.cycComponents G, (G.meanMatrix Q).componentRadius K = 1 →
      (∃ T ∈ C, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = C)
    (hsC : ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T)
    {u : V → ℝ} (hu : G.IsLeftPerronVector Q u)
    (huC : ∀ R, u R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) {β : G.ProdFun → V → ℝ} (hβ : Continuous β)
    (hloc : ∀ P P' : G.ProdFun, ∀ T, P T = P' T → β P T = β P' T)
    {σ : Finset V → ℝ} (hσ : ∀ K, 0 < σ K ∧ σ K < 1) :
    Tendsto (fun a : ℝ => ((1 - G.meanMatrix (P (Function.update σ C a)))⁻¹ *ᵥ
        β (P (Function.update σ C a))) s / G.expectedCharge A (P (Function.update σ C a)) s)
      (𝓝[>] 0) (𝓝 ((∑ R, u R * β Q R) / ∑ R, u R * G.chargePerNode A Q R)) := by
  classical
  have hQρ : (G.meanMatrix Q).realRadius = 1 := le_antisymm hcrit
    (hCr ▸ componentRadius_le_realRadius (G.meanMatrix_nonneg hQp.1) C)
  set Q' := P (Function.update σ C 0) with hQ'
  have hσ0 : ∀ K, 0 ≤ Function.update σ C 0 K ∧ Function.update σ C 0 K < 1 := fun K => by
    rw [Function.update_apply]
    split_ifs
    exacts [⟨le_rfl, zero_lt_one⟩, ⟨(hσ K).1.le, (hσ K).2⟩]
  obtain ⟨hQ'p, hQ'pos⟩ := hPp _ hσ0
  have hcomp : ∀ {K}, K ∈ Condensation.cycComponents G → ∀ T ∈ K,
      Condensation.component G T = K := fun hK T hT =>
    CensusShape.component_eq_of_mem_cycComponents hK hT
  -- the rows on `C` and below it are those of `Q`
  have hrow : ∀ R, (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R) → Q' R = Q R := by
    rintro R ⟨T, hT, hTR⟩
    refine hProw _ R (or_iff_not_imp_right.2 fun h => ?_)
    rw [not_not] at h
    have hcyc : Condensation.component G R ∈ Condensation.cycComponents G :=
      (Condensation.mem_cycComponents _ _).2 ⟨R, fun hac => by
        rw [componentRadius_component_eq_zero_of_isAcyclicComponent hQp.1 hac] at h
        exact zero_ne_one h, rfl⟩
    rw [hlast _ hcyc h ⟨T, hT, R, Condensation.mem_component_self G R, hTR⟩,
      Function.update_self]
  have hCr' : (G.meanMatrix Q').componentRadius C = 1 := by
    rw [componentRadius_meanMatrix_congr fun T hT => hrow T ⟨T, hT, .refl⟩, hCr]
  have hev : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ K, 0 < Function.update σ C a K ∧
      Function.update σ C a K < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with a ha K
    rw [Function.update_apply]
    split_ifs
    exacts [ha, hσ K]
  have hlim : Tendsto (fun a : ℝ => P (Function.update σ C a)) (𝓝[>] 0) (𝓝 Q') :=
    ((hPc.comp (continuous_const.update C continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hprop := hev.mono fun a ha => (hPp _ fun K => ⟨(ha K).1.le, (ha K).2⟩).1
  have hsub := hev.mono fun a ha => hPsub _ ha
  have hρ := realRadius_eq_one_of_tendsto hsub hQ'p.1 hlim hCr'
  have hCl := (mem_cycComponents_iff_isClass_meanMatrix hQ'pos).1 hC
  have huQ' : ∀ (f g : V → ℝ), (∀ R, u R ≠ 0 → f R = g R) →
      ∑ R, u R * f R = ∑ R, u R * g R := fun f g h => Finset.sum_congr rfl fun R _ => by
    by_cases h0 : u R = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h R h0]
  have hu' : G.IsLeftPerronVector Q' u := by
    refine ⟨hu.1, hu.2.1, ?_⟩
    rw [hρ, one_smul]
    funext S
    have h1 := congrFun hu.2.2 S
    rw [hQρ, one_smul] at h1
    refine Eq.trans ?_ h1
    exact huQ' (fun R => G.meanMatrix Q' R S) (fun R => G.meanMatrix Q R S) fun R hR => by
      rw [meanMatrix_apply, meanMatrix_apply, hrow R (huC R hR)]
  have hmain := tendsto_inv_mulVec_div_expectedCharge_of_critical_class_heightOne hprop hsub hlim
    hCl
    hCr' (hsC.imp fun T h => ⟨h.1, usedReaches_of_reflTransGen hQ'pos h.2⟩)
    (fun K hK hKr hsK => ?_) hu' (fun R hR => by_contra fun h => hR ?_) hA
    ((hβ.tendsto Q').comp hlim)
  · rwa [huQ' (β Q') (β Q) fun R hR => hloc _ _ R (hrow R (huC R hR)),
      huQ' (G.chargePerNode A Q') (G.chargePerNode A Q) fun R hR => by
        rw [chargePerNode_apply, chargePerNode_apply, hrow R (huC R hR)]] at hmain
  · have hKc := (mem_cycComponents_iff_isClass_meanMatrix hQ'pos).2 hK
    have hKC : K = C := by
      by_contra hne
      by_cases hKQ : (G.meanMatrix Q).componentRadius K = 1
      · refine absurd (hPrad _ hσ0 K hKc hKQ ?_) (not_lt.2 hKr.ge)
        rw [Function.update_of_ne hne]
        exact (hσ K).1
      · refine hKQ ?_
        rw [← hKr]
        exact (componentRadius_meanMatrix_congr fun T hT =>
          hProw _ T (Or.inr (by rwa [hcomp hKc T hT]))).symm
    obtain ⟨T, hT, -⟩ := hsK
    exact ⟨T, hT, T, hKC ▸ hT, hK.connected T hT T hT⟩
  · obtain ⟨T, hT, hTR⟩ := huC R h
    obtain ⟨T₀, hT₀, h0⟩ := hsC
    have hT₀T : Relation.ReflTransGen (Condensation.Refs G) T₀ T := by
      obtain ⟨k, -, hk⟩ := hCl.connected T₀ hT₀ T hT
      exact (forwardClosed_meanMatrix_reach hQ'p.1 T₀).mem_of_pow_pos
        (G.meanMatrix_nonneg hQ'p.1) k Relation.ReflTransGen.refl hk
    exact (h0.trans hT₀T).trans hTR

/-- **With two critical classes of height one every value between the two limits occurs.** The
common form of the two theorems below, for the readings of vectors `β P` that vary continuously with
the law and read at a rule only the row of the rule. Here the skeleton is productive, `Q` is proper
and strictly positive with radius at most one, `C` and `D` are critical components that `s` reaches
and that reach no other critical component, `u` and `v` are left Perron vectors vanishing off what
`C` and `D` reach, the charge `A` is positive, and `x` lies between
`Σ_R u(R)·β_Q(R) / Σ_R u(R)·d^A(R)` and `Σ_R v(R)·β_Q(R) / Σ_R v(R)·d^A(R)`, both included; then
some sequence of safe laws tends to `Q` along which the quotient of the reading by the expected
charge tends to `x`. -/
theorem exists_safe_approach_tendsto_inv_mulVec_div_expectedCharge (hprod : G.Productive)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {C D : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hCr : (G.meanMatrix Q).componentRadius C = 1) (hD : D ∈ Condensation.cycComponents G)
    (hDr : (G.meanMatrix Q).componentRadius D = 1)
    (hClast : ∀ K ∈ Condensation.cycComponents G, (G.meanMatrix Q).componentRadius K = 1 →
      (∃ T ∈ C, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = C)
    (hDlast : ∀ K ∈ Condensation.cycComponents G, (G.meanMatrix Q).componentRadius K = 1 →
      (∃ T ∈ D, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = D)
    (hsC : ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T)
    (hsD : ∃ T ∈ D, Relation.ReflTransGen (Condensation.Refs G) s T)
    {u v : V → ℝ} (hu : G.IsLeftPerronVector Q u)
    (huC : ∀ R, u R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    (hv : G.IsLeftPerronVector Q v)
    (hvD : ∀ R, v R ≠ 0 → ∃ T ∈ D, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) {β : G.ProdFun → V → ℝ} (hβ : Continuous β)
    (hloc : ∀ P P' : G.ProdFun, ∀ T, P T = P' T → β P T = β P' T) {x : ℝ}
    (hx : x ∈ Set.uIcc ((∑ R, u R * β Q R) / ∑ R, u R * G.chargePerNode A Q R)
      ((∑ R, v R * β Q R) / ∑ R, v R * G.chargePerNode A Q R)) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsSafeLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => ((1 - G.meanMatrix (P n))⁻¹ *ᵥ β (P n)) s / G.expectedCharge A (P n) s)
        atTop (𝓝 x) := by
  classical
  obtain ⟨P, hPc, hP0, hPp, hProw, hPrad⟩ := exists_family_componentRadius_lt_one hprod hQp hQ
  have : Nonempty V := ⟨hsC.choose⟩
  have hPsub : ∀ σ, (∀ K, 0 < σ K ∧ σ K < 1) → G.IsSubcriticalLaw (P σ) := fun σ hσ => by
    have hσ' : ∀ K, 0 ≤ σ K ∧ σ K < 1 := fun K => ⟨(hσ K).1.le, (hσ K).2⟩
    refine G.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component (hPp σ hσ').1.1
      fun y => ?_
    rw [← Matrix.realRadius_lt_one_iff, ← Matrix.componentRadius_eq]
    by_cases hac : Condensation.IsAcyclicComponent G y
    · rw [componentRadius_component_eq_zero_of_isAcyclicComponent (hPp σ hσ').1.1 hac]
      exact one_pos
    · by_cases h1 : (G.meanMatrix Q).componentRadius (Condensation.component G y) = 1
      · exact hPrad σ hσ' _ ((Condensation.mem_cycComponents _ _).2 ⟨y, hac, rfl⟩) h1 (hσ _).1
      · rw [componentRadius_meanMatrix_congr (Q := Q) fun T hT =>
          hProw σ T (Or.inr (by rwa [Condensation.component_eq_of_mem G hT]))]
        exact lt_of_le_of_ne ((Matrix.componentRadius_le_realRadius
          (G.meanMatrix_nonneg hQp.1) _).trans hcrit) h1
  set f : G.ProdFun → ℝ := fun P =>
    ((1 - G.meanMatrix P)⁻¹ *ᵥ β P) s / G.expectedCharge A P s with hf
  set b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hb
  have hb0 : ∀ n, 0 < b n := fun n => by simp only [hb]; positivity
  have hb1 : ∀ n, b n < 1 := fun n => by
    simp only [hb]
    rw [div_lt_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hblim : Tendsto b atTop (𝓝 0) := by
    simp only [hb, one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  -- at every stage a law whose reading is close to `x`
  have hstage : ∀ n, ∃ σ : Finset V → ℝ, (∀ K, 0 < σ K ∧ σ K ≤ b n) ∧ |f (P σ) - x| ≤ b n := by
    intro n
    have hnear : ∀ {K : Finset V} {y : ℝ},
        Tendsto (fun a : ℝ => f (P (Function.update (fun _ => b n) K a))) (𝓝[>] 0) (𝓝 y) →
        ∃ σ : Finset V → ℝ, (∀ K, 0 < σ K ∧ σ K ≤ b n) ∧ |f (P σ) - y| ≤ b n := by
      intro K y hy
      obtain ⟨a, ha, ha'⟩ := ((hy.eventually (Metric.closedBall_mem_nhds y (hb0 n))).and
        (Ioc_mem_nhdsGT (hb0 n))).exists
      refine ⟨_, fun K' => ?_, by simpa [Real.dist_eq] using ha⟩
      rw [Function.update_apply]
      split_ifs
      exacts [ha', ⟨hb0 n, le_rfl⟩]
    obtain ⟨σ₁, hσ₁, h1⟩ := hnear (tendsto_family_inv_mulVec_div_expectedCharge hQp hcrit hPc
      hPp hProw hPsub hPrad hC hCr hClast hsC hu huC hA hβ hloc fun _ => ⟨hb0 n, hb1 n⟩)
    obtain ⟨σ₂, hσ₂, h2⟩ := hnear (tendsto_family_inv_mulVec_div_expectedCharge hQp hcrit hPc
      hPp hProw hPsub hPrad hD hDr hDlast hsD hv hvD hA hβ hloc fun _ => ⟨hb0 n, hb1 n⟩)
    -- the straight path between the two parameters
    set path : ℝ → Finset V → ℝ := fun c K => (1 - c) * σ₁ K + c * σ₂ K with hpath
    have hpathr : ∀ c ∈ Set.uIcc (0 : ℝ) 1, ∀ K, 0 < path c K ∧ path c K ≤ b n := by
      intro c hc K
      rw [Set.uIcc_of_le zero_le_one] at hc
      have h3 := hσ₁ K
      have h4 := hσ₂ K
      have h5 : 0 ≤ 1 - c := by linarith [hc.2]
      constructor
      · rcases hc.1.eq_or_lt with h0 | h0
        · simp only [hpath, ← h0]; linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg h5 h3.1.le) (mul_pos h0 h4.1)
      · calc path c K ≤ (1 - c) * b n + c * b n :=
              add_le_add (mul_le_mul_of_nonneg_left h3.2 h5) (mul_le_mul_of_nonneg_left h4.2 hc.1)
          _ = b n := by ring
    have hpathc : Continuous path := continuous_pi fun K => by
      simp only [hpath]; fun_prop
    have hcont : ContinuousOn (fun c => f (P (path c))) (Set.uIcc 0 1) := fun c hc => by
      have h3 : ∀ K, 0 < path c K ∧ path c K < 1 := fun K =>
        ⟨(hpathr c hc K).1, (hpathr c hc K).2.trans_lt (hb1 n)⟩
      exact (ContinuousAt.comp (f := fun c => P (path c)) (g := f)
        (continuousAt_inv_mulVec_div_expectedCharge hA hβ s
          (hPp _ fun K => ⟨(h3 K).1.le, (h3 K).2⟩).1 (hPsub _ h3))
        (hPc.comp hpathc).continuousAt).continuousWithinAt
    have hp0 : path 0 = σ₁ := by funext K; simp [hpath]
    have hp1 : path 1 = σ₂ := by funext K; simp [hpath]
    rw [← segment_eq_uIcc] at hx
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx
    have hmem : p • f (P σ₁) + q • f (P σ₂) ∈ Set.uIcc (f (P (path 0))) (f (P (path 1))) := by
      rw [hp0, hp1, ← segment_eq_uIcc]
      exact ⟨p, q, hp, hq, hpq, rfl⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc hcont hmem
    refine ⟨path c, hpathr c hc, ?_⟩
    have hfc' : f (P (path c)) = p • f (P σ₁) + q • f (P σ₂) := hfc
    rw [hfc']
    simp only [smul_eq_mul]
    rw [abs_le] at h1 h2 ⊢
    have h5 : q = 1 - p := by linarith
    subst h5
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hp, mul_le_mul_of_nonneg_left h1.2 hp,
      mul_le_mul_of_nonneg_left h2.1 hq, mul_le_mul_of_nonneg_left h2.2 hq]
  choose σ hσ hfσ using hstage
  have hσ1 : ∀ n K, 0 < σ n K ∧ σ n K < 1 := fun n K =>
    ⟨(hσ n K).1, (hσ n K).2.trans_lt (hb1 n)⟩
  refine ⟨fun n => P (σ n), fun n => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hPp (σ n) fun K => ⟨(hσ1 n K).1.le, (hσ1 n K).2⟩
    exact ⟨h1, h2, hPsub _ (hσ1 n)⟩
  · have h1 : Tendsto σ atTop (𝓝 0) := tendsto_pi_nhds.2 fun K =>
      squeeze_zero (fun n => (hσ n K).1.le) (fun n => (hσ n K).2) hblim
    have h2 := (hPc.tendsto 0).comp h1
    rwa [hP0] at h2
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact hfσ n) hblim)

/-- **With two critical classes of height one every exchange rate between the two limits occurs.**
On a productive skeleton let `Q` be proper and strictly positive with radius at most one, and let
`C` and `D` be critical components that `s` reaches and that reach no other critical component. Let
`u` and `v` be left Perron vectors, `u` vanishing off what `C` reaches and `v` off what `D` reaches.
For a positive charge `A`, a charge `B` and every `x` between `Σ_R u(R)·d^B(R) / Σ_R u(R)·d^A(R)`
and `Σ_R v(R)·d^B(R) / Σ_R v(R)·d^A(R)`, both included, some sequence of safe laws tends to `Q`
along which the exchange rate from `s` tends to `x`. -/
theorem exists_safe_approach_tendsto_exchangeRate_of_between (hprod : G.Productive)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {C D : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hCr : (G.meanMatrix Q).componentRadius C = 1) (hD : D ∈ Condensation.cycComponents G)
    (hDr : (G.meanMatrix Q).componentRadius D = 1)
    (hClast : ∀ K ∈ Condensation.cycComponents G, (G.meanMatrix Q).componentRadius K = 1 →
      (∃ T ∈ C, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = C)
    (hDlast : ∀ K ∈ Condensation.cycComponents G, (G.meanMatrix Q).componentRadius K = 1 →
      (∃ T ∈ D, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = D)
    (hsC : ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T)
    (hsD : ∃ T ∈ D, Relation.ReflTransGen (Condensation.Refs G) s T)
    {u v : V → ℝ} (hu : G.IsLeftPerronVector Q u)
    (huC : ∀ R, u R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    (hv : G.IsLeftPerronVector Q v)
    (hvD : ∀ R, v R ≠ 0 → ∃ T ∈ D, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun) {x : ℝ}
    (hx : x ∈ Set.uIcc
      ((∑ R, u R * G.chargePerNode B Q R) / ∑ R, u R * G.chargePerNode A Q R)
      ((∑ R, v R * G.chargePerNode B Q R) / ∑ R, v R * G.chargePerNode A Q R)) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsSafeLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => G.exchangeRate (P n) A B s) atTop (𝓝 x) := by
  obtain ⟨P, hP, hPQ, hlim⟩ := exists_safe_approach_tendsto_inv_mulVec_div_expectedCharge hprod hQp
    hQ hcrit hC hCr hD hDr hClast hDlast hsC hsD hu huC hv hvD hA
    (β := fun P => G.chargePerNode B P)
    (continuous_iff_continuousAt.2 fun P => tendsto_chargePerNode tendsto_const_nhds tendsto_id)
    (fun P P' T h => by rw [chargePerNode_apply, chargePerNode_apply, h]) hx
  refine ⟨P, hP, hPQ, hlim.congr fun n => ?_⟩
  rw [exchangeRate_eq, CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec (hP n).2.2 B]

/-- **With two critical classes of height one every entropy per unit of charge between the two
limits occurs**: in the setting of `Skeleton.exists_safe_approach_tendsto_exchangeRate_of_between`,
for every `x` between `Σ_R u(R)·H(R) / Σ_R u(R)·d^A(R)` and `Σ_R v(R)·H(R) / Σ_R v(R)·d^A(R)`, both
included, with `H(R)` the entropy of the row of `R` under `Q`, some sequence of safe laws tends to
`Q` along which the entropy per unit of expected charge from `s` tends to `x`. Here the skeleton is
productive, `Q` is proper and strictly positive with radius at most one, `C` and `D` are critical
components that `s` reaches and that reach no other critical component, `u` and `v` are left Perron
vectors vanishing off what `C` and `D` reach, and the charge `A` is positive. -/
theorem exists_safe_approach_tendsto_entropyRatePerCharge_of_between
    (hprod : G.Productive)
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {C D : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hCr : (G.meanMatrix Q).componentRadius C = 1) (hD : D ∈ Condensation.cycComponents G)
    (hDr : (G.meanMatrix Q).componentRadius D = 1)
    (hClast : ∀ K ∈ Condensation.cycComponents G, (G.meanMatrix Q).componentRadius K = 1 →
      (∃ T ∈ C, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = C)
    (hDlast : ∀ K ∈ Condensation.cycComponents G, (G.meanMatrix Q).componentRadius K = 1 →
      (∃ T ∈ D, ∃ T' ∈ K, Relation.ReflTransGen (Condensation.Refs G) T T') → K = D)
    (hsC : ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) s T)
    (hsD : ∃ T ∈ D, Relation.ReflTransGen (Condensation.Refs G) s T)
    {u v : V → ℝ} (hu : G.IsLeftPerronVector Q u)
    (huC : ∀ R, u R ≠ 0 → ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs G) T R)
    (hv : G.IsLeftPerronVector Q v)
    (hvD : ∀ R, v R ≠ 0 → ∃ T ∈ D, Relation.ReflTransGen (Condensation.Refs G) T R)
    {A : G.ProdFun} (hA : G.IsPositiveCharge A) {x : ℝ}
    (hx : x ∈ Set.uIcc
      ((∑ R, u R * DerivationLaw.ruleEntropy G Q R) / ∑ R, u R * G.chargePerNode A Q R)
      ((∑ R, v R * DerivationLaw.ruleEntropy G Q R) / ∑ R, v R * G.chargePerNode A Q R)) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsSafeLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => G.entropyRatePerCharge (P n) A s) atTop (𝓝 x) := by
  obtain ⟨P, hP, hPQ, hlim⟩ := exists_safe_approach_tendsto_inv_mulVec_div_expectedCharge hprod hQp
    hQ hcrit hC hCr hD hDr hClast hDlast hsC hsD hu huC hv hvD hA
    (β := fun P => DerivationLaw.ruleEntropy G P) continuous_ruleEntropy
    (fun P P' T h => by simp only [DerivationLaw.ruleEntropy, h]) hx
  refine ⟨P, hP, hPQ, hlim.congr fun n => ?_⟩
  rw [entropyRatePerCharge_eq, derivationEntropy_eq_inv_mulVec (hP n).1 (hP n).2.2]

end Skeleton

end PricedGrammars

end

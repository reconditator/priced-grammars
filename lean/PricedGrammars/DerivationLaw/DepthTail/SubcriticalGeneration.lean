/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalLimitVectors
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.UnionBound
import PricedGrammars.Classical.Probability.CountLawLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.DepthTail.DepthTailOrderAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalNearRoot

/-!
# A deep generation given a node at depth `n`, at critical height zero

Let `Q` be a proper law and `R` a rule of critical height zero whose own rate `σ` given finishing is
positive. Given that the derivation from `R` finishes and has a node at depth `n`, generation `n`
stays bounded in law: along each residue class of `n` modulo a common multiple `H` of the periods of
the classes of radius `σ` below `R`, its law converges, at every vector of counts and in total
variation, to a probability law on the vectors of counts that are not zero. The generating function
of the limit at a point `s` of the unit cube is `1 - g^r_R / κ^r_R`, with `g^r` the limit vectors at
the start `s` and `κ^r` those at the start `0`.

## Main results

* `PricedGrammars.Skeleton.exists_tendsto_cond_generation_of_criticalHeight_eq_zero` — the limit
  law, its generating function and its finite mean.
* `PricedGrammars.Skeleton.hasSum_cond_generation_mul_prod_pow` — the generating function of
  generation `n` given a node at depth `n`.

## Modeling decisions

* The hypotheses are those of `exists_isResidueTailFamily_of_criticalHeight_eq_zero`. The limit
  vectors at a start `s` are `IsResidueTailFamily` on the system of the law of the finite
  derivations, `finishingSystem`.
* Generation `n` is the census `derivCensus τ n`; it is zero exactly when the derivation has no node
  at depth `n`.
* "Finite mean" is that the total count is summable against the limit law.
* Convergence in total variation is that the sum of the absolute differences tends to zero; that
  this sum converges at every `n` is stated with it.

## Scope

* Finite skeletons, every proper law, every rule of critical height zero with a positive own rate.
* The limit laws may differ from one residue to the next. The value of their mean is not given, and
  neither is a rate of convergence.

## Tags

subcritical branching, conditioned generation, limit law, generating function, total variation
-/

@[expose] public section

open Filter MonotonePolySystem PricedGrammars.DepthTail Matrix
open scoped Topology Matrix ENNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V] {R : V} {H : ℕ}
  {κ : ℕ → V → ℝ}

/-- **The generating function of generation `n` over the finite derivations** is
`q_R 𝔉_{Q_fin}^n(s)_R`, `𝔉_{Q_fin}` the system of the law of the finite derivations. Here `Q` is a
proper law, `s ≥ 0`, and `q_R`, the probability that a derivation from `R` finishes, is positive. -/
theorem tsum_derivMass_mul_prod_pow_derivCensus_eq (hQ : G.IsProperLaw Q)
    (hR : 0 < G.extinctionVector Q R) {s : V → ℝ} (hs : ∀ S, 0 ≤ s S) (n : ℕ) :
    ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
        ∏ S, ENNReal.ofReal (s S) ^ DerivationLaw.derivCensus τ n S =
      ENNReal.ofReal (G.extinctionVector Q R * (G.finishingSystem Q hQ).evalReal^[n] s R) := by
  have h := tsum_derivMass_rowsLaw_mul_prod_pow_derivCensus (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) hs n R
  rw [tsum_derivMass_finishingLaw_mul hQ hR, eq_comm,
    ENNReal.eq_div_iff (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hR.le] at h
  simpa only [Derivation.derivCensus_withStop] using h.symm

/-- A sum over the values of generation `n` is a sum over the finite derivations with a node at
depth `n`. Here `Q` is a proper law. -/
theorem tsum_tsum_ite_derivCensus_mul (hQ : G.IsProperLaw Q) (n : ℕ) (f : (V → ℕ) → ℝ≥0∞) :
    ∑' j : V → ℕ, (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
        DerivationLaw.derivCensus τ n = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) *
          f j =
      ∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ * f (DerivationLaw.derivCensus τ n) else 0 := by
  simp only [← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (DerivationLaw.derivCensus τ n) fun j hj => if_neg fun h => hj h.2.symm]
  simp only [and_true]

/-- **The generating function of generation `n`, given that the derivation finishes and has a node
at depth `n`**, at a point `s` of the unit cube:
`1 - (1 - 𝔉_{Q_fin}^n(s)_R) / (1 - 𝔉_{Q_fin}^n(0)_R)`, wherever the derivation finishes and has a
node at depth `n` with positive probability. Here `Q` is a proper law and `𝔉_{Q_fin}` the system of
the finite derivations. -/
theorem hasSum_cond_generation_mul_prod_pow (hQ : G.IsProperLaw Q)
    (hR : 0 < G.extinctionVector Q R) {n : ℕ}
    (hn : 0 < 1 - (G.finishingSystem Q hQ).evalReal^[n] 0 R) {s : V → ℝ}
    (hs : ∀ S, s S ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : V → ℕ =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ n = j
          then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal * ∏ S, s S ^ j S)
      (1 - (1 - (G.finishingSystem Q hQ).evalReal^[n] s R) /
        (1 - (G.finishingSystem Q hQ).evalReal^[n] 0 R)) := by
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have h0 := (G.finishingSystem Q hQ).iterate_evalReal_nonneg n R
  have hs0 := (iterate_mem_Icc hF (fun S => (hs S).1) (fun S => (hs S).2) n).1 R
  -- the derivations with no node at depth `n` count in both generating functions alike
  have hsplit : (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
        ∏ S, ENNReal.ofReal (s S) ^ DerivationLaw.derivCensus τ n S else 0) +
      ENNReal.ofReal (G.extinctionVector Q R * (G.finishingSystem Q hQ).evalReal^[n] 0 R) =
        ENNReal.ofReal (G.extinctionVector Q R * (G.finishingSystem Q hQ).evalReal^[n] s R) := by
    rw [← tsum_derivMass_mul_prod_pow_derivCensus_eq hQ hR (fun S => (hs S).1) n,
      ← tsum_derivMass_mul_prod_pow_derivCensus_eq hQ hR (s := 0) (fun _ => le_rfl) n,
      ← ENNReal.tsum_add]
    refine tsum_congr fun τ => ?_
    simp only [Pi.zero_apply, ENNReal.ofReal_zero, DerivationLaw.prod_zero_pow_derivCensus]
    by_cases hτ : n < DerivationLaw.height τ
    · rw [if_pos hτ, if_neg (not_le.2 hτ), mul_zero, add_zero]
    · rw [if_neg hτ, if_pos (not_lt.1 hτ),
        (DerivationLaw.derivCensus_eq_zero_iff_height_le τ n).2 (not_lt.1 hτ)]
      simp
  rw [← tsum_tsum_ite_derivCensus_mul hQ n fun j => ∏ S, ENNReal.ofReal (s S) ^ j S] at hsplit
  have htop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsplit.le)
  have h1 := ENNReal.hasSum_toReal htop
  rw [← ENNReal.tsum_toReal_eq fun j => ENNReal.ne_top_of_tsum_ne_top htop j] at h1
  have h2 := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add htop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg hR.le h0),
    ENNReal.toReal_ofReal (mul_nonneg hR.le hs0)] at h2
  have h3 := h1.div_const (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
    DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
  rw [eq_sub_of_add_eq h2, toReal_tsum_lt_height_eq_mul_one_sub hQ, ← mul_sub,
    mul_div_mul_left _ _ hR.ne'] at h3
  have hval : ((G.finishingSystem Q hQ).evalReal^[n] s R -
      (G.finishingSystem Q hQ).evalReal^[n] 0 R) /
        (1 - (G.finishingSystem Q hQ).evalReal^[n] 0 R) =
      1 - (1 - (G.finishingSystem Q hQ).evalReal^[n] s R) /
        (1 - (G.finishingSystem Q hQ).evalReal^[n] 0 R) := by
    rw [eq_sub_iff_add_eq, ← add_div, sub_add_sub_comm, add_comm, add_sub_add_right_eq_sub,
      div_self hn.ne']
  rw [hval] at h3
  refine h3.congr_fun fun j => ?_
  rw [ENNReal.toReal_mul, toReal_tsum_lt_height_eq_mul_one_sub hQ, div_mul_eq_mul_div,
    ENNReal.toReal_prod]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (hs _).1]

variable (hQ : G.IsProperLaw Q) (hR : G.criticalHeight Q R = 0)
  (hσ : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R) (hH : 0 < H)
  (hP : IsPeriodMultiple ((ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)⁻¹ •
    reachedMatrix (G.meanMatrix (G.extinctionDualRows Q)) R) H)
  (hκ : IsResidueTailFamily (G.finishingSystem Q hQ) R H 0 κ)

include hR hσ hH hP hκ

/-- At the rule `R` a node at every depth has positive probability, given that the derivation
finishes. Here `Q` is a proper law, `R` has critical height zero and positive own rate `σ` given
finishing, `H ≥ 1` is a common multiple of the periods of the classes of radius `σ` that `R`
reaches, and `κ^r` is the family of limit vectors at the start `0` of the system of the finite
derivations. -/
theorem one_sub_iterate_finishingSystem_pos (n : ℕ) :
    0 < 1 - (G.finishingSystem Q hQ).evalReal^[n] 0 R := by
  have hσ1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  rw [← meanMatrix_finishingSystem hQ] at hσ hσ1 hP
  obtain ⟨t, ht, hnt⟩ := (((hκ.tendsto 0 R (Matrix.self_mem_reachFinset _ R)).eventually
    (lt_mem_nhds (hκ.pos_self hF hσ hσ1 hH hP 0))).and
      ((tendsto_mul_add_const_atTop hH 0).eventually (eventually_gt_atTop n))).exists
  have h1 := (div_pos_iff_of_pos_right (ownScale_pos hσ (Nat.zero_lt_of_lt hnt))).1 ht
  have h2 := (G.finishingSystem Q hQ).antitone_one_sub_iterate_evalReal R hnt.le
  simp only [Pi.sub_apply, Pi.one_apply] at h2
  exact h1.trans_le h2

/-- **The limit law of a deep generation, given that the derivation finishes and has a node at depth
`n`**, at a rule `R` of critical height zero, at every proper law. Let `σ > 0` be the own rate of
`R` given finishing, `H ≥ 1` a common multiple of the periods of the classes of radius `σ` that `R`
reaches, `κ^r` the limit vectors at the start `0` of the system of the finite derivations, and `r` a
residue. Along `n = H t + r` the law of generation `n` itself converges, at every vector of counts
and in total variation, to a probability law `ν` with `ν(0) = 0` and a finite mean. At every point
`s` of the unit cube the limit vectors `g^r` at the start `s` exist, and the generating function of
`ν` at `s` is `1 - g^r_R / κ^r_R`. -/
theorem exists_tendsto_cond_generation_of_criticalHeight_eq_zero (r : ℕ) :
    let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ n = j
          then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    ∃ ν : (V → ℕ) → ℝ, (∀ j, 0 ≤ ν j) ∧ HasSum ν 1 ∧ ν 0 = 0 ∧
      (∀ j, Tendsto (fun t => condMass (H * t + r) j) atTop (𝓝 (ν j))) ∧
      (∀ n, Summable fun j => |condMass n j - ν j|) ∧
      Tendsto (fun t => ∑' j, |condMass (H * t + r) j - ν j|) atTop (𝓝 0) ∧
      (∀ s : V → ℝ, (∀ S, s S ∈ Set.Icc (0 : ℝ) 1) →
        ∃ g, IsResidueTailFamily (G.finishingSystem Q hQ) R H s g ∧
          HasSum (fun j => ν j * ∏ S, s S ^ j S) (1 - g r R / κ r R)) ∧
      Summable fun j => ν j * ∑ S, (j S : ℝ) := by
  intro condMass
  have hσ1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have hq := extinctionVector_pos_of_ownRate_pos hQ hσ
  have hD := one_sub_iterate_finishingSystem_pos hQ hR hσ hH hP hκ
  rw [← meanMatrix_finishingSystem hQ] at hσ hσ1 hP
  have hself := Matrix.self_mem_reachFinset (G.finishingSystem Q hQ).meanMatrix R
  have hκR := hκ.pos_self hF hσ hσ1 hH hP r
  have hcm0 : ∀ n j, 0 ≤ condMass n j := fun n j =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hone : ∀ n, HasSum (condMass n) 1 := fun n => by
    have h := hasSum_cond_generation_mul_prod_pow hQ hq (hD n) (s := fun _ => 1) fun _ =>
      ⟨zero_le_one, le_rfl⟩
    have h1 : (G.finishingSystem Q hQ).evalReal^[n] (fun _ => 1) R = 1 :=
      congrFun (Function.iterate_fixed hF n) R
    simpa only [one_pow, Finset.prod_const_one, mul_one, h1, sub_self, zero_div, sub_zero] using h
  -- the generating functions converge, and the limits tend to one at the corner of the cube
  have hex : ∀ s : V → ℝ, ∃ g, (∀ S, s S ∈ Set.Icc (0 : ℝ) 1) →
      IsResidueTailFamily (G.finishingSystem Q hQ) R H s g := fun s => by
    by_cases hs : ∀ S, s S ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨g, hg⟩ := exists_isResidueTailFamily hF hσ hσ1 hH hP (fun S => (hs S).1)
        fun S => (hs S).2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose g hg using hex
  obtain ⟨c, hc, hcle⟩ := exists_tendsto_pow_mulVec_one_div_ownScale hF hσ hH hP
  have hscale : ∀ᶠ t in atTop, 0 < ownScale (G.finishingSystem Q hQ).meanMatrix R (H * t + r) :=
    ((tendsto_mul_add_const_atTop hH r).eventually (eventually_gt_atTop 0)).mono fun t ht =>
      ownScale_pos hσ ht
  obtain ⟨ν, hν0, hν1, hν, htv, hgen⟩ := exists_hasSum_one_of_tendsto_tsum_mul_prod_pow
    (p := fun t => condMass (H * t + r)) (L := fun s => 1 - g s r R / κ r R)
    (fun t => hcm0 _) (fun t => hone _) (fun s hs => by
      refine ((((hg s hs).tendsto r R hself).div (hκ.tendsto r R hself) hκR.ne').const_sub
        1).congr' (hscale.mono fun t ht => ?_)
      refine Eq.trans ?_ (hasSum_cond_generation_mul_prod_pow hQ hq (hD _) hs).tsum_eq.symm
      rw [Pi.div_apply, div_div_div_cancel_right₀ ht.ne']) (by
      have h1 : Tendsto (fun x : ℝ => (1 - x) * c r / κ r R) (𝓝[<] 1) (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ => (1 - x) * c r / κ r R) (𝓝 1)
            (𝓝 ((1 - 1) * c r / κ r R)) := Continuous.tendsto (by fun_prop) 1
        rw [sub_self, zero_mul, zero_div] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have h3 : Tendsto (fun x : ℝ => g (fun _ => x) r R / κ r R) (𝓝[<] 1) (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ h1
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
          exact div_nonneg ((hg (fun _ => x) fun _ => ⟨hx.1.le, hx.2.le⟩).nonneg hF
            (fun _ => hx.1.le) (fun _ => hx.2.le) r R) hκR.le
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
          exact div_le_div_of_nonneg_right (hcle (fun _ => x) _ _ (fun _ => hx.1.le)
            (fun _ => hx.2.le) (fun _ => le_rfl) (hg _ fun _ => ⟨hx.1.le, hx.2.le⟩) r) hκR.le
      simpa using h3.const_sub 1)
  refine ⟨ν, hν0, hν1, tendsto_nhds_unique (hν 0) (tendsto_const_nhds.congr fun t => ?_), hν,
    fun n => ((hone n).summable.sub hν1.summable).abs, htv,
    fun s hs => ⟨g s, hg s hs, hgen s hs⟩, ?_⟩
  · have h : ∀ τ : G.Derivation R, ¬ (H * t + r < DerivationLaw.height τ ∧
        DerivationLaw.derivCensus τ (H * t + r) = 0) := fun τ h =>
      (DerivationLaw.derivCensus_ne_zero_iff_lt_height τ _).2 h.1 h.2
    simp only [condMass, h, if_false, tsum_zero, ENNReal.toReal_zero, zero_div]
  · -- the means of generation `n` given a node at depth `n` converge
    have hlen : ∀ j : V → ℕ, 0 ≤ ∑ S, (j S : ℝ) := fun j =>
      Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
    refine summable_of_sum_le (c := c r / κ r R) (fun j => mul_nonneg (hν0 j) (hlen j)) fun A => ?_
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum A fun j _ => (hν j).mul_const _)
      ((hc r).div (hκ.tendsto r R hself) hκR.ne') (hscale.mono fun t ht => ?_)
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ ht.ne', le_div_iff₀ (hD _), Finset.sum_mul]
    have hmean := tsum_derivMass_mul_derivCensus_dotProduct_eq hQ hq (H * t + r)
      (v := fun _ => 1) fun _ => zero_le_one
    have hM0 : 0 ≤ ((G.meanMatrix (G.extinctionDualRows Q) ^ (H * t + r)) *ᵥ fun _ => 1) R :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Matrix.pow_apply_nonneg
        (meanMatrix_extinctionDualRows_nonneg hQ) _ R S) zero_le_one
    have hle : ∑ j ∈ A, (∑' τ : G.Derivation R, if H * t + r < DerivationLaw.height τ ∧
        DerivationLaw.derivCensus τ (H * t + r) = j then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) * ENNReal.ofReal (∑ S, (j S : ℝ)) ≤
        ENNReal.ofReal (G.extinctionVector Q R *
          ((G.meanMatrix (G.extinctionDualRows Q) ^ (H * t + r)) *ᵥ fun _ => 1) R) := by
      refine (ENNReal.sum_le_tsum A).trans ?_
      rw [tsum_tsum_ite_derivCensus_mul hQ _ fun j => ENNReal.ofReal (∑ S, (j S : ℝ)), ← hmean]
      refine ENNReal.tsum_le_tsum fun τ => ?_
      split_ifs
      · simp only [dotProduct, mul_one]
        exact le_rfl
      · exact zero_le
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (mul_nonneg hq.le hM0), ENNReal.toReal_sum fun j _ =>
      ENNReal.mul_ne_top (tsum_ite_derivMass_ne_top hQ _) ENNReal.ofReal_ne_top] at hle'
    rw [meanMatrix_finishingSystem hQ]
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) hle') hq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hlen j)]
    simp only [condMass]
    rw [toReal_tsum_lt_height_eq_mul_one_sub hQ]
    have h1 := (hD (H * t + r)).ne'
    have h2 := hq.ne'
    field_simp

end PricedGrammars.Skeleton

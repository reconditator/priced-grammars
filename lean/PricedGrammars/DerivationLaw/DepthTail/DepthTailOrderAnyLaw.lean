/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
public import PricedGrammars.DerivationLaw.Growth.OwnOrder
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.ReachedSystem
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues
import PricedGrammars.DerivationLaw.Growth.GrowthPeriodMultiple
import PricedGrammars.DerivationLaw.Growth.LeadingClasses
import PricedGrammars.Pricing.ConditionedSupportRestriction

/-!
# The exact order of the depth tail where no critical class lies below

At a rule `R` of critical height zero the mass of the finite derivations with a node at depth `n` is
geometrically small. This module gives its exact order. Let `M_{Q_fin}` be the mean matrix of the
rows conditioned on finishing, `σ` the spectral radius of `M_{Q_fin}` cut down to `R` and the rules
it reaches, and `d` the number of classes of radius `σ` on the longest chain of such classes below
`R`. Then `σ < 1`, and the mass is of the exact order `n ^ (d - 1) σ ^ n`; if `σ = 0` it vanishes
from some depth on. This holds at every proper law, supercritical laws included, where the
derivations that finish are deep with a geometric probability only. Where the matrix `M_Q` itself,
cut down to `R` and the rules it reaches, has radius below one, the same holds with `M_Q` in place
of `M_{Q_fin}`, at the rule's own rate and not at the rate of the whole grammar.

## Main results

* `depthMass_order_of_criticalHeight_eq_zero` — every proper law, every rule of critical height
  zero.
* `depthMass_order_of_ownRate_lt_one` — a rule whose own rate under `Q` is below one.
* `depthMass_order_of_realRadius_lt_one` — every rule, at a law of radius below one.
* `ownRate_extinctionDualRows_lt_one_iff` — the own rate given finishing is below one
  exactly at the rules of critical height zero.
* `depthTail_order_of_ownRate_lt_one` — the same order on a polynomial system.
* `toReal_tsum_lt_height_eq_sub` — the mass as `q_R - 𝔉^n(0)_R`, at every proper law.

## Modeling decisions

* `σ` is `ownRate` and `d` is `ownHeight`. The exact order is stated as two bounds with
  positive constants from some depth on, and as positive limits along the residue classes of the
  depth modulo any common multiple of the periods of the classes of radius `σ` below the rule.
* The mass is that of the finite derivations: a run that does not finish is not counted.

## Scope

* Finite skeletons. No hypothesis of irreducibility, on periods or on the shape of the chains of
  classes.
* The constants are not computed, and at classes of period above one the limits may differ from one
  residue class to the next.

## Tags

depth tail, subcritical, supercritical, finishing probability, spectral radius, geometric decay
-/

@[expose] public section

open Filter MonotonePolySystem PricedGrammars.DepthTail Matrix
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The exact order of the depth tail at a rule whose own rate is below one.** `F` is
probabilistic and `σ < 1` is the own rate of `R`: the radius of the mean matrix cut down to `R` and
the rules it reaches; nothing is assumed on the other rules. If `σ = 0` the depth tail at `R`
vanishes from depth `|V|` on. If `σ > 0`, let `k + 1` be the own height of `R`: the depth tail is of
the exact order `n ^ k σ ^ n`, and along every residue class of the depth modulo a common multiple
of the periods of the classes of radius `σ` below `R` its quotient by `n ^ k σ ^ n` has a positive
limit. -/
theorem depthTail_order_of_ownRate_lt_one (hF : F.IsProbabilistic) {R : V}
    (hσ : ownRate F.meanMatrix R < 1) :
    (ownRate F.meanMatrix R = 0 → ∀ n, Fintype.card V ≤ n → 1 - F.evalReal^[n] 0 R = 0) ∧
    (0 < ownRate F.meanMatrix R → ∃ k, ownHeight F.meanMatrix R = k + 1 ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
        c₁ * ((n : ℝ) ^ k * ownRate F.meanMatrix R ^ n) ≤ 1 - F.evalReal^[n] 0 R ∧
        1 - F.evalReal^[n] 0 R ≤ c₂ * ((n : ℝ) ^ k * ownRate F.meanMatrix R ^ n)) ∧
      ∀ H : ℕ, 0 < H → IsPeriodMultiple ((ownRate F.meanMatrix R)⁻¹ • reachedMatrix F.meanMatrix R)
        H → ∀ r, ∃ c : ℝ, 0 < c ∧ Tendsto (fun m : ℕ => (1 - F.evalReal^[H * m + r] 0 R) /
          (((H * m + r : ℕ) : ℝ) ^ k * ownRate F.meanMatrix R ^ (H * m + r))) atTop (𝓝 c)) := by
  have hE : (reachedSystem F R).IsProbabilistic := isProbabilistic_stopOutside F _ hF
  have hM := meanMatrix_reachedSystem F R
  have hit : ∀ n, (reachedSystem F R).evalReal^[n] 0 R = F.evalReal^[n] 0 R := fun n =>
    iterate_evalReal_reachedSystem 0 n R
  have hr : (reachedSystem F R).meanMatrix.realRadius = ownRate F.meanMatrix R := by
    rw [hM, ownRate]
  refine ⟨fun h0 n hn => ?_, fun hpos => ?_⟩
  · have hpow : (reachedSystem F R).meanMatrix ^ Fintype.card V = 0 := by
      have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
        (Matrix.isNilpotent_of_realRadius_eq_zero (hr.trans h0))
      have hc := Matrix.aeval_self_charpoly (reachedSystem F R).meanMatrix
      rw [sub_eq_zero.1 h.eq_zero] at hc
      simpa using hc
    have hn0 : (reachedSystem F R).meanMatrix ^ n = 0 := by
      rw [← Nat.sub_add_cancel hn, pow_add, hpow, mul_zero]
    have h := one_sub_iterate_le_pow_mulVec hE (s := 0) (fun _ => le_rfl) (fun _ => zero_le_one) n R
    rw [hn0, Matrix.zero_mulVec, hit] at h
    exact le_antisymm h (sub_nonneg.2 (F.iterate_evalReal_le_one hF n R))
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (one_le_ownHeight F.meanMatrix_nonneg hpos)
    have hh : ruleHeight ((ownRate F.meanMatrix R)⁻¹ • (reachedSystem F R).meanMatrix) R =
        k + 1 := by
      rw [hM, ruleHeight_smul_reachedMatrix_self F.meanMatrix_nonneg, hk]
    refine ⟨k, hk, ?_, fun H hH hP r => ?_⟩
    · have h := subcritical_depthTail_bounds hE hpos hσ hr.le R k hh
      simpa only [hit] using h
    · have h := (subcritical_depthTail_of_periodMultiple hE hpos hσ hr.le hH (by rw [hM]; exact hP)
        R).2 k hh r
      simpa only [hit] using h

/-- In a probabilistic system the depth tail of a rule whose own rate is below one tends to zero. -/
theorem tendsto_one_sub_iterate_of_ownRate_lt_one (hF : F.IsProbabilistic) {R : V}
    (hσ : ownRate F.meanMatrix R < 1) :
    Tendsto (fun n => 1 - F.evalReal^[n] 0 R) atTop (𝓝 0) := by
  have h := depthTail_order_of_ownRate_lt_one hF hσ
  rcases (ownRate_nonneg F.meanMatrix R).eq_or_lt with h0 | h0
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (Fintype.card V)).mono fun n hn =>
      (h.1 h0.symm n hn).symm)
  · obtain ⟨k, -, ⟨c₁, c₂, -, N, hb⟩, -⟩ := h.2 h0
    have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k h0.le hσ).const_mul c₂
    rw [mul_zero] at ht
    exact squeeze_zero' (Eventually.of_forall fun n =>
      sub_nonneg.2 (F.iterate_evalReal_le_one hF n R))
      ((eventually_ge_atTop N).mono fun n hn => (hb n hn).2) ht

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The mass of the finite derivations with a node at depth `n`**, at every proper law, is
`q_R - 𝔉_Q^n(0)_R`. -/
theorem toReal_tsum_lt_height_eq_sub (hQ : G.IsProperLaw Q) (n : ℕ) (R : V) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      G.extinctionVector Q R - (G.offspringSystem Q hQ.1).evalReal^[n] 0 R := by
  have h := DerivationLaw.tsum_lt_height_add_massAt (G.rowsLaw Q hQ) n R
  rw [← DerivationLaw.truncMass_eq_massAt, truncMass_rowsLaw_eq_ofReal hQ] at h
  have ht : (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (DerivationLaw.mass_le_one _ R))
      (le_self_add.trans h.le)
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ht ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
    ((G.offspringSystem Q hQ.1).iterate_evalReal_nonneg n R),
    ← extinctionVector_eq_toReal_mass hQ] at h'
  linarith

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V]

/-- A rule whose own rate under `Q` is below one finishes with probability one. Here `Q` is a proper
law. -/
theorem extinctionVector_eq_one_of_ownRate_lt_one (hQ : G.IsProperLaw Q) {R : V}
    (hσ : ownRate (G.meanMatrix Q) R < 1) : G.extinctionVector Q R = 1 := by
  refine le_antisymm (extinctionVector_mem_Icc hQ R).2 ?_
  have ht := tendsto_one_sub_iterate_of_ownRate_lt_one (F := G.offspringSystem Q hQ.1)
    (isProbabilistic_offspringSystem hQ) hσ
  refine sub_nonpos.1 (le_of_tendsto_of_tendsto (tendsto_const_nhds (x := 1 -
    G.extinctionVector Q R)) ht (Eventually.of_forall fun n => ?_))
  have h0 : 0 ≤ G.extinctionVector Q R - (G.offspringSystem Q hQ.1).evalReal^[n] 0 R := by
    rw [← toReal_tsum_lt_height_eq_sub hQ]
    exact ENNReal.toReal_nonneg
  simp only
  linarith

/-- The own rate of a rule given finishing is below one exactly at the rules of critical height
zero. Here `Q` is a proper law. -/
theorem ownRate_extinctionDualRows_lt_one_iff (hQ : G.IsProperLaw Q) (R : V) :
    ownRate (G.meanMatrix (G.extinctionDualRows Q)) R < 1 ↔ G.criticalHeight Q R = 0 := by
  have hM0 := meanMatrix_extinctionDualRows_nonneg hQ
  have hrad : (G.meanMatrix (G.extinctionDualRows Q)).realRadius ≤ 1 := by
    rw [Matrix.realRadius_le_one_iff, ← meanMatrix_finishingLaw]
    exact (radius_le_one_and_branching_of_finish _ (isProperLaw_finishingLaw hQ)
      (mass_finishingLaw hQ)).1
  have hle : ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ≤ 1 := by
    refine le_trans ?_ hrad
    rw [ownRate, reachedMatrix_eq_blockOn hM0]
    refine (realRadius_blockOn_mono hM0 (Set.subset_univ _)).trans (le_of_eq ?_)
    rw [Matrix.blockOn_univ]
  have h := one_le_ruleHeight_iff_ownRate hM0 one_pos hle
  rw [inv_one, one_smul, ruleHeight_extinctionDualRows hQ] at h
  rw [lt_iff_le_and_ne, and_iff_right hle, Ne, ← h]
  omega

/-- **The exact order of the depth tail at critical height zero, at every proper law.** `R` is a
rule from which no finite derivation of positive probability passes through a critical class whose
rules finish with probability one. Let `M_{Q_fin}` be the mean matrix of the rows conditioned on
finishing and `σ` the own rate of `R` in it: the radius of `M_{Q_fin}` cut down to `R` and the rules
it reaches. Then `σ < 1`. If `σ = 0` no finite derivation of positive probability from `R` has
height above `|V|`. If `σ > 0`, let `k + 1` be the number of classes of radius `σ` on the longest
chain of such classes below `R`: the mass of the finite derivations with a node at depth `n` is of
the exact order `n ^ k σ ^ n`, and along every residue class of the depth modulo a common multiple
of the periods of these classes its quotient by `n ^ k σ ^ n` has a positive limit. The law may be
supercritical. -/
theorem depthMass_order_of_criticalHeight_eq_zero (hQ : G.IsProperLaw Q) {R : V}
    (hR : G.criticalHeight Q R = 0) :
    let σ := ownRate (G.meanMatrix (G.extinctionDualRows Q)) R
    let mass : ℕ → ℝ := fun n => (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    σ < 1 ∧ (σ = 0 → ∀ n, Fintype.card V ≤ n → mass n = 0) ∧
    (0 < σ → ∃ k, ownHeight (G.meanMatrix (G.extinctionDualRows Q)) R = k + 1 ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
        c₁ * ((n : ℝ) ^ k * σ ^ n) ≤ mass n ∧ mass n ≤ c₂ * ((n : ℝ) ^ k * σ ^ n)) ∧
      ∀ H : ℕ, 0 < H →
        IsPeriodMultiple (σ⁻¹ • reachedMatrix (G.meanMatrix (G.extinctionDualRows Q)) R) H →
        ∀ r, ∃ c : ℝ, 0 < c ∧ Tendsto (fun m : ℕ => mass (H * m + r) /
          (((H * m + r : ℕ) : ℝ) ^ k * σ ^ (H * m + r))) atTop (𝓝 c)) := by
  intro σ mass
  have hσ : σ < 1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hM : (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) :=
    meanMatrix_finishingLaw Q
  have hm : ∀ n, mass n =
      G.extinctionVector Q R * (1 - (G.finishingSystem Q hQ).evalReal^[n] 0 R) := fun n => by
    simp only [mass]
    rw [toReal_tsum_lt_height_eq_mul hQ, toReal_tsum_lt_height_rowsLaw_of_mass_eq_one
      (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) n R]
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have key := depthTail_order_of_ownRate_lt_one (F := G.finishingSystem Q hQ) hF (R := R)
    (by rw [hM]; exact hσ)
  rw [hM] at key
  refine ⟨hσ, fun h0 n hn => by rw [hm, key.1 h0 n hn, mul_zero], fun hpos => ?_⟩
  obtain ⟨k, hk, ⟨c₁, c₂, hc₁, N, hb⟩, hlim⟩ := key.2 hpos
  have hq : 0 < G.extinctionVector Q R := by
    refine (extinctionVector_nonneg_of_isProperLaw hQ R).lt_of_ne' fun hq0 => ?_
    have h1 : (G.finishingSystem Q hQ).evalReal^[N + 1] 0 R = 1 := by
      rw [Function.iterate_succ_apply']
      refine (Fintype.sum_option (α := G.Production R) _).trans ?_
      have h2 : (G.finishingLaw Q R none : ℝ) = 1 := by simp only [finishingLaw, hq0, if_true]
      have h3 : ∀ p, G.finishingLaw Q R (some p) = 0 := fun p => by
        simp only [finishingLaw, extinctionDualRows_apply, hq0, div_zero]
      refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) h2 (Finset.prod_eq_one fun S _ => pow_zero _))
        (Finset.sum_eq_zero fun p _ => mul_eq_zero_of_left (h3 p) _)).trans ?_
      norm_num
    have h2 := (hb (N + 1) (Nat.le_succ N)).1
    rw [h1, sub_self] at h2
    exact absurd h2 (not_le.2 (mul_pos hc₁ (mul_pos (pow_pos (by positivity) k)
      (pow_pos hpos _))))
  refine ⟨k, hk, ⟨G.extinctionVector Q R * c₁, G.extinctionVector Q R * c₂, mul_pos hq hc₁, N,
    fun n hn => ?_⟩, fun H hH hP r => ?_⟩
  · rw [hm, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (hb n hn).1 hq.le,
      mul_le_mul_of_nonneg_left (hb n hn).2 hq.le⟩
  · obtain ⟨c, hc, ht⟩ := hlim H hH hP r
    refine ⟨G.extinctionVector Q R * c, mul_pos hq hc, (ht.const_mul _).congr fun m => ?_⟩
    rw [hm, mul_div_assoc]

/-- **The exact order of the depth tail at a rule's own rate.** Let `σ` be the own rate of `R` under
the proper law `Q`: the radius of `M_Q` cut down to `R` and the rules it reaches, and suppose
`σ < 1`; the other rules may finish or not. Then `R` finishes with probability one. If `σ = 0` no
finite derivation of positive probability from `R` has height above `|V|`. If `σ > 0`, let `k + 1`
be the number of classes of radius `σ` on the longest chain of such classes below `R`: the mass of
the derivations with a node at depth `n` is of the exact order `n ^ k σ ^ n`, and along every
residue class of the depth modulo a common multiple of the periods of these classes its quotient by
`n ^ k σ ^ n` has a positive limit. -/
theorem depthMass_order_of_ownRate_lt_one (hQ : G.IsProperLaw Q) {R : V}
    (hR : ownRate (G.meanMatrix Q) R < 1) :
    let σ := ownRate (G.meanMatrix Q) R
    let mass : ℕ → ℝ := fun n => (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    G.extinctionVector Q R = 1 ∧ (σ = 0 → ∀ n, Fintype.card V ≤ n → mass n = 0) ∧
    (0 < σ → ∃ k, ownHeight (G.meanMatrix Q) R = k + 1 ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
        c₁ * ((n : ℝ) ^ k * σ ^ n) ≤ mass n ∧ mass n ≤ c₂ * ((n : ℝ) ^ k * σ ^ n)) ∧
      ∀ H : ℕ, 0 < H → IsPeriodMultiple (σ⁻¹ • reachedMatrix (G.meanMatrix Q) R) H →
        ∀ r, ∃ c : ℝ, 0 < c ∧ Tendsto (fun m : ℕ => mass (H * m + r) /
          (((H * m + r : ℕ) : ℝ) ^ k * σ ^ (H * m + r))) atTop (𝓝 c)) := by
  intro σ mass
  have hq := extinctionVector_eq_one_of_ownRate_lt_one hQ hR
  have hm : ∀ n, mass n = 1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0 R := fun n => by
    simp only [mass]
    rw [toReal_tsum_lt_height_eq_sub hQ, hq]
  simp only [hm]
  exact ⟨hq, depthTail_order_of_ownRate_lt_one (F := G.offspringSystem Q hQ.1)
    (isProbabilistic_offspringSystem hQ) hR⟩

/-- **The exact order of the depth tail at every rule of a proper law of radius below one**, each at
its own rate: the cases `σ = 0` and `σ > 0` of `depthMass_order_of_ownRate_lt_one`, `σ` the own
rate. That rate is at most `ρ(M_Q)`. -/
theorem depthMass_order_of_realRadius_lt_one (hQ : G.IsProperLaw Q)
    (hrad : (G.meanMatrix Q).realRadius < 1) (R : V) :
    let σ := ownRate (G.meanMatrix Q) R
    let mass : ℕ → ℝ := fun n => (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    σ ≤ (G.meanMatrix Q).realRadius ∧ (σ = 0 → ∀ n, Fintype.card V ≤ n → mass n = 0) ∧
    (0 < σ → ∃ k, ownHeight (G.meanMatrix Q) R = k + 1 ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
        c₁ * ((n : ℝ) ^ k * σ ^ n) ≤ mass n ∧ mass n ≤ c₂ * ((n : ℝ) ^ k * σ ^ n)) ∧
      ∀ H : ℕ, 0 < H → IsPeriodMultiple (σ⁻¹ • reachedMatrix (G.meanMatrix Q) R) H →
        ∀ r, ∃ c : ℝ, 0 < c ∧ Tendsto (fun m : ℕ => mass (H * m + r) /
          (((H * m + r : ℕ) : ℝ) ^ k * σ ^ (H * m + r))) atTop (𝓝 c)) := by
  intro σ mass
  have hM0 := meanMatrix_nonneg_of_isProperLaw hQ
  have hle : σ ≤ (G.meanMatrix Q).realRadius := by
    simp only [σ]
    rw [ownRate, reachedMatrix_eq_blockOn hM0]
    refine (realRadius_blockOn_mono hM0 (Set.subset_univ _)).trans (le_of_eq ?_)
    rw [Matrix.blockOn_univ]
  exact ⟨hle, (depthMass_order_of_ownRate_lt_one hQ (hle.trans_lt hrad)).2⟩

end

end PricedGrammars.Skeleton

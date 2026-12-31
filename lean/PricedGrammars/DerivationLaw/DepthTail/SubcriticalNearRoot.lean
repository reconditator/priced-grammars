/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalLimitVectors
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.DepthTailOrderAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootAnyLaw
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# The start of a derivation given a node at depth `n`, at critical height zero

Let `Q` be a proper law and `R` a rule of critical height zero, `q` the finishing probabilities and
`M_{Q_fin}` the mean matrix of the rows conditioned on finishing. Let `σ` be the radius of
`M_{Q_fin}` cut down to `R` and the rules it reaches and suppose `σ > 0`; then `σ < 1`. Let `d` be
the own height of `R` and `H ≥ 1` a common multiple of the periods of the classes of radius `σ`
below `R`. Condition on the event that the derivation from `R` finishes and has a node at depth `n`.
Along each residue class of `n` modulo `H` the derivation cut at a fixed height `m`, generation `m`
and the production of the root converge in law as `n → ∞`. The limits are read with the vectors
`κ^r`, one for each residue: `Q_S(the derivation finishes and has a node at depth n) / (n ^ (d - 1)
σ ^ n) → q_S κ^r_S`.

## Main results

* `PricedGrammars.Skeleton.exists_isResidueTailFamily_of_criticalHeight_eq_zero` — the vectors
  `κ^r`, their positivity and `M_{Q_fin} κ^r = σ κ^{r + 1}`.
* `PricedGrammars.Skeleton.tendsto_cond_cutAtHeight_of_criticalHeight_eq_zero` — the derivation cut
  at height `m`, at every cut derivation and in total variation.
* `PricedGrammars.Skeleton.tendsto_cond_derivCensus_of_criticalHeight_eq_zero` — generation `m`,
  likewise.
* `PricedGrammars.Skeleton.tendsto_root_cond_of_criticalHeight_eq_zero` — the production of the
  root.

## Modeling decisions

* The hypotheses are those of `depthMass_order_of_criticalHeight_eq_zero`: the critical height is
  `criticalHeight`, the own rate `ownRate`, the own height `ownHeight`. Critical height zero is the
  same as `σ < 1` (`ownRate_extinctionDualRows_lt_one_iff`).
* The vectors are the hypothesis `IsResidueTailFamily` on the system of the law of the finite
  derivations, `finishingSystem`, at the start `0`. They exist, and are determined by the law.
* The depth `n` runs through `H t + (r + m)`: the limit at the residue of `r + m` is read with the
  vector `κ^r` at the cut and `κ^{r + m}` at the root.
* Conditioning on a derivation that finishes and has a node at depth `n` is the ratio of two masses
  over the finite derivations, those of height above `n`.

## Scope

* Finite skeletons, every proper law, supercritical laws included, every rule of critical height
  zero with `σ > 0`. At `σ = 0` no finite derivation of positive probability has a node at depth
  `|V|` (`depthMass_order_of_criticalHeight_eq_zero`), and there is nothing to condition on.
* The convergence is at a fixed height `m`, without a rate.

## Tags

subcritical branching, conditioned derivation, local limit, finishing probability, total variation
-/

@[expose] public section

open Filter MonotonePolySystem PricedGrammars.DepthTail Matrix
open scoped Topology Matrix ENNReal

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- **An expectation under the law of the finite derivations** is the sum over the finite
derivations under `Q`, over the finishing probability of the root. Here `Q` is a proper law and that
probability is positive. -/
theorem tsum_derivMass_finishingLaw_mul (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) (f : G.withStop.Derivation R → ℝ≥0∞) :
    ∑' τ : G.withStop.Derivation R,
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ * f τ =
      (∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ * f τ.withStop) /
        ENNReal.ofReal (G.extinctionVector Q R) := by
  rw [← Derivation.withStop_injective.tsum_eq (f := fun τ : G.withStop.Derivation R =>
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ * f τ)
      (fun τ hτ => by
        by_contra h
        exact hτ (by simp only [derivMass_eq_zero_of_notMem_range_withStop hQ hR h, zero_mul])),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  rw [derivMass_withStop hQ hR, div_eq_mul_inv, mul_right_comm]

/-- **The mass of the finite derivations with a node at depth `n`** is `q_R (1 - 𝔉_{Q_fin}^n(0)_R)`,
`𝔉_{Q_fin}` the system of the law of the finite derivations. Here `Q` is a proper law. -/
theorem toReal_tsum_lt_height_eq_mul_one_sub (hQ : G.IsProperLaw Q) (n : ℕ) (R : V) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      G.extinctionVector Q R * (1 - (G.finishingSystem Q hQ).evalReal^[n] 0 R) := by
  rw [toReal_tsum_lt_height_eq_mul hQ, toReal_tsum_lt_height_rowsLaw_of_mass_eq_one
    (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) n R]

/-- The mean matrix of the system of the finite derivations is that of the rows conditioned on
finishing. Here `Q` is a proper law. -/
theorem meanMatrix_finishingSystem (hQ : G.IsProperLaw Q) :
    (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) :=
  meanMatrix_finishingLaw Q

/-- An event on the finite derivations has finite mass. Here the mass is taken under a proper law
`Q`. -/
theorem tsum_ite_derivMass_ne_top (hQ : G.IsProperLaw Q) {R : V} (P : G.Derivation R → Prop)
    [DecidablePred P] :
    (∑' τ : G.Derivation R, if P τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun τ => ?_).trans
    (DerivationLaw.mass_le_one (G.rowsLaw Q hQ) R))
  split_ifs
  exacts [le_rfl, zero_le]

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V]

/-- **The mean of a generation over the finite derivations**: for `v ≥ 0` the sum of `⟨gen_m, v⟩`
over the finite derivations from `R` under `Q` is `q_R (M_{Q_fin} ^ m v)_R`, `M_{Q_fin}` the mean
matrix of the rows conditioned on finishing. Here `Q` is a proper law and `q_R`, the finishing
probability of `R`, is positive. -/
theorem tsum_derivMass_mul_derivCensus_dotProduct_eq (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) (m : ℕ) {v : V → ℝ} (hv : ∀ S, 0 ≤ v S) :
    ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
        ENNReal.ofReal ((fun S => (DerivationLaw.derivCensus τ m S : ℝ)) ⬝ᵥ v) =
      ENNReal.ofReal (G.extinctionVector Q R *
        ((G.meanMatrix (G.extinctionDualRows Q) ^ m) *ᵥ v) R) := by
  have h := tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ R) m hv
  rw [tsum_derivMass_finishingLaw_mul hQ hR, meanMatrix_finishingLaw, eq_comm,
    ENNReal.eq_div_iff (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hR.le] at h
  simpa only [Derivation.derivCensus_withStop] using h.symm

variable {R : V} {H : ℕ} {κ : ℕ → V → ℝ}

/-- A rule of positive own rate given finishing finishes with positive probability. Here `Q` is a
proper law. -/
theorem extinctionVector_pos_of_ownRate_pos (hQ : G.IsProperLaw Q)
    (hσ : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R) :
    0 < G.extinctionVector Q R := by
  refine (extinctionVector_nonneg_of_isProperLaw hQ R).lt_of_ne' fun h0 => hσ.ne' ?_
  have hM0 := meanMatrix_extinctionDualRows_nonneg hQ
  have hrow : ∀ S, G.meanMatrix (G.extinctionDualRows Q) R S = 0 := fun S => by
    rw [meanMatrix_apply]
    exact Finset.sum_eq_zero fun p _ => by rw [extinctionDualRows_apply, h0, div_zero, zero_mul]
  -- a rule with a zero row reaches nothing
  have hpow : ∀ n T, 0 < n → (G.meanMatrix (G.extinctionDualRows Q) ^ n) R T = 0 := fun n T hn => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun S _ => by rw [hrow, zero_mul]
  by_contra hne
  obtain ⟨C, hC, c, hc, k, hk, hp⟩ := (one_le_ruleHeight_iff (inv_smul_apply_nonneg hM0 hσ)).1
    (one_le_ownHeight hM0 hσ)
  obtain ⟨k', hk', hp'⟩ := (reachable_smul_iff (inv_pos.2 hσ)).1 ⟨k, hk, hp⟩
  exact hp'.ne' (hpow k' c hk')

/-- **The limit vectors at a rule of critical height zero, at every proper law.** Let `M_{Q_fin}` be
the mean matrix of the rows conditioned on finishing, `σ > 0` the own rate of `R` in it and `H ≥ 1`
a common multiple of the periods of the classes of radius `σ` that `R` reaches. There are vectors
`κ^r ≥ 0`, one for each residue modulo `H`, with these properties. At `R` and every rule `S` it
reaches, the mass of the finite derivations from `S` with a node at depth `n`, over
`n ^ (d - 1) σ ^ n`, tends to `q_S κ^r_S` along `n = H t + r`, `q` the finishing probabilities;
`κ^r` is positive exactly at those of these rules with the own rate and the own height `d` of `R`;
and `M_{Q_fin} κ^r = σ κ^{r + 1}` there. -/
theorem exists_isResidueTailFamily_of_criticalHeight_eq_zero (hQ : G.IsProperLaw Q)
    (hR : G.criticalHeight Q R = 0) (hσ : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)
    (hH : 0 < H) (hP : IsPeriodMultiple ((ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)⁻¹ •
      reachedMatrix (G.meanMatrix (G.extinctionDualRows Q)) R) H) :
    let M := G.meanMatrix (G.extinctionDualRows Q)
    ∃ κ : ℕ → V → ℝ, IsResidueTailFamily (G.finishingSystem Q hQ) R H 0 κ ∧
      (∀ r S, 0 ≤ κ r S) ∧ (∀ r, κ (r + H) = κ r) ∧
      (∀ r, ∀ S ∈ M.reachFinset R, Tendsto (fun t : ℕ =>
        (∑' τ : G.Derivation S, if H * t + r < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (((H * t + r : ℕ) : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ (H * t + r))) atTop
          (𝓝 (G.extinctionVector Q S * κ r S))) ∧
      (∀ r S, 0 < κ r S ↔ S ∈ M.reachFinset R ∧ ownRate M S = ownRate M R ∧
        ownHeight M S = ownHeight M R) ∧
      ∀ r, ∀ S ∈ M.reachFinset R, (M *ᵥ κ r) S = ownRate M R * κ (r + 1) S := by
  intro M
  have hσ1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have hM : (G.finishingSystem Q hQ).meanMatrix = M := meanMatrix_finishingLaw Q
  rw [← meanMatrix_finishingSystem hQ] at hσ hσ1 hP
  obtain ⟨κ, hκ⟩ := exists_isResidueTailFamily (F := G.finishingSystem Q hQ) (s := 0) hF hσ hσ1 hH
    hP (fun _ => le_rfl) fun _ => zero_le_one
  refine ⟨κ, hκ, hκ.nonneg hF (fun _ => le_rfl) fun _ => zero_le_one, hκ.add_period,
    fun r S hS => ?_, fun r S => hM ▸ hκ.pos_iff hF hσ hσ1 hH hP r S, fun r S hS =>
      hM ▸ hκ.mulVec_apply hF hσ hσ1 hH r (hM.symm ▸ hS)⟩
  refine ((hκ.tendsto r S (hM.symm ▸ hS)).const_mul (G.extinctionVector Q S)).congr fun t => ?_
  rw [toReal_tsum_lt_height_eq_mul_one_sub hQ, ownScale, hM, mul_div_assoc]

omit [DecidableEq V] in
/-- The survival factor of a vector of counts, read in the real numbers. Here the system is that of
the finite derivations under a proper law `Q`. -/
theorem toReal_one_sub_prod_ofReal_iterate (hQ : G.IsProperLaw Q) (n : ℕ) (j : V → ℕ) :
    (1 - ∏ S, ENNReal.ofReal ((G.finishingSystem Q hQ).evalReal^[n] 0 S) ^ j S).toReal =
      1 - ∏ S, (G.finishingSystem Q hQ).evalReal^[n] 0 S ^ j S := by
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have h0 := (G.finishingSystem Q hQ).iterate_evalReal_nonneg n
  have h1 := (G.finishingSystem Q hQ).iterate_evalReal_le_one hF n
  have hprod : ∏ S, ENNReal.ofReal ((G.finishingSystem Q hQ).evalReal^[n] 0 S) ^ j S =
      ENNReal.ofReal (∏ S, (G.finishingSystem Q hQ).evalReal^[n] 0 S ^ j S) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (h0 S) _]
    exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (h0 S) _).symm
  rw [hprod, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 (Finset.prod_le_one
    (fun S _ => pow_nonneg (h0 S) _) fun S _ => pow_le_one₀ (h0 S) (h1 S))) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (Finset.prod_nonneg fun S _ => pow_nonneg (h0 S) _)]

section

variable (hQ : G.IsProperLaw Q) (hR : G.criticalHeight Q R = 0)
  (hσ : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R) (hH : 0 < H)
  (hP : IsPeriodMultiple ((ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)⁻¹ •
    reachedMatrix (G.meanMatrix (G.extinctionDualRows Q)) R) H)
  (hκ : IsResidueTailFamily (G.finishingSystem Q hQ) R H 0 κ)

include hR hσ hH hP hκ

/-- **The ratio of the survival of a vector of counts and of the root.** Let the vector `j` count
only `R` and rules it reaches by the rows conditioned on finishing. Along `n = H t + r` the quotient
of `1 - Π_S (𝔉_{Q_fin}^n(0)_S) ^ j_S` by `1 - 𝔉_{Q_fin}^{n + m}(0)_R` tends to
`⟨j, κ^r⟩ / (σ ^ m κ^{r + m}_R)`. Here `Q` is a proper law, `R` has critical height zero and
positive own rate `σ` given finishing, `H ≥ 1` is a common multiple of the periods of the classes of
radius `σ` that `R` reaches, and `κ^r` is the family of limit vectors at the start `0` of the system
`𝔉_{Q_fin}` of the finite derivations. -/
theorem tendsto_one_sub_prod_pow_div_one_sub_iterate (r m : ℕ) {j : V → ℕ}
    (hj : ∀ S, j S ≠ 0 → S ∈ (G.meanMatrix (G.extinctionDualRows Q)).reachFinset R) :
    Tendsto (fun t : ℕ =>
      (1 - ∏ S, (G.finishingSystem Q hQ).evalReal^[H * t + r] 0 S ^ j S) /
        (1 - (G.finishingSystem Q hQ).evalReal^[H * t + (r + m)] 0 R)) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ κ r) /
        (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R))) := by
  have hσ1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  rw [← meanMatrix_finishingSystem hQ] at hσ hσ1 hP hj ⊢
  have h1 := hκ.tendsto_one_sub_prod_pow hσ hσ1 hH r hj
  have h2 := ((tendsto_ownScale_add_div hσ m).comp (tendsto_mul_add_const_atTop hH r)).mul
    (hκ.tendsto (r + m) R (Matrix.self_mem_reachFinset _ R))
  have hpos := mul_pos (pow_pos hσ m) (hκ.pos_self hF hσ hσ1 hH hP (r + m))
  refine (h1.div h2 hpos.ne').congr' ?_
  filter_upwards [(tendsto_mul_add_const_atTop hH r).eventually (eventually_gt_atTop 0)]
    with t ht
  have e1 := (ownScale_pos (M := (G.finishingSystem Q hQ).meanMatrix) hσ ht).ne'
  have e2 := (ownScale_pos (M := (G.finishingSystem Q hQ).meanMatrix) hσ
    (n := H * t + (r + m)) (by omega)).ne'
  simp only [Pi.div_apply, Function.comp_apply, Nat.add_assoc] at e1 e2 ⊢
  rw [div_mul_div_comm, mul_comm (ownScale _ R (H * t + (r + m))), mul_div_mul_right _ _ e2,
    div_div_div_cancel_right₀ e1]

/-- **The limit law of a reading of the first `m` generations, given a node at depth `n`.** The map
`X` reads a derivation from `R`; its value `a` determines the census `J a` of generation `m`, and
given `X = a` a node at depth `n ≥ m` has the probability
`1 - Π_S (𝔉_{Q_fin}^{n - m}(0)_S) ^ (J a)_S`. Along `n = H t + (r + m)` the law of `X` given that
the derivation finishes and has a node at depth `n` converges, at every value and in total
variation, to the law that gives `a` the mass of `X = a` over the finite derivations, over `q_R`,
times `⟨J a, κ^r⟩ / (σ ^ m κ^{r + m}_R)`. Here `q_R` is the finishing probability of `R`, `Q` is a
proper law, `R` has critical height zero and positive own rate `σ` given finishing, `H ≥ 1` is a
common multiple of the periods of the classes of radius `σ` that `R` reaches, and `κ^r` is the
family of limit vectors at the start `0` of the system `𝔉_{Q_fin}` of the finite derivations. -/
theorem tendsto_cond_of_reading {α : Type*} [DecidableEq α] (X : G.Derivation R → α)
    (J : α → V → ℕ) {m : ℕ}
    (hJ : ∀ τ, J (X τ) = DerivationLaw.derivCensus τ m)
    (hX : ∀ n, m ≤ n → ∀ a, (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ X τ = a then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) =
      (∑' τ : G.Derivation R, if X τ = a then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) *
        (1 - ∏ S, ENNReal.ofReal ((G.finishingSystem Q hQ).evalReal^[n - m] 0 S) ^ J a S))
    (r : ℕ) :
    let condMass : ℕ → α → ℝ := fun n a =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ X τ = a then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : α → ℝ := fun a =>
      (∑' τ : G.Derivation R, if X τ = a then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / G.extinctionVector Q R *
        (((fun S => (J a S : ℝ)) ⬝ᵥ κ r) /
          (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R))
    HasSum lim 1 ∧
    (∀ a, Tendsto (fun t => condMass (H * t + (r + m)) a) atTop (𝓝 (lim a))) ∧
    (∀ n, Summable fun a => |condMass n a - lim a|) ∧
    Tendsto (fun t => ∑' a, |condMass (H * t + (r + m)) a - lim a|) atTop (𝓝 0) := by
  intro condMass lim
  have hσ1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have hq := extinctionVector_pos_of_ownRate_pos hQ hσ
  have hM0 := meanMatrix_extinctionDualRows_nonneg hQ
  have hMF := meanMatrix_finishingSystem hQ
  have hκ0 : ∀ r S, 0 ≤ κ r S := hκ.nonneg hF (fun _ => le_rfl) fun _ => zero_le_one
  have hden : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R := by
    refine mul_pos (pow_pos hσ m) (hκ.pos_self hF ?_ ?_ hH ?_ (r + m)) <;>
      rw [hMF] <;> assumption
  set B : α → ℝ≥0∞ := fun a => ∑' τ : G.Derivation R, if X τ = a then
    DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0 with hB
  have hBtop : ∀ a, B a ≠ ⊤ := fun a => tsum_ite_derivMass_ne_top hQ _
  -- a sum over the values of the reading is a sum over the derivations
  have hswap : ∀ f : α → ℝ≥0∞, ∑' a, B a * f a =
      ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ * f (X τ) := fun f => by
    simp only [hB, ← ENNReal.tsum_mul_right, ite_mul, zero_mul]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun τ => ?_
    rw [tsum_eq_single (X τ) fun a ha => if_neg (Ne.symm ha), if_pos rfl]
  have hx0 : ∀ a, 0 ≤ (fun S => (J a S : ℝ)) ⬝ᵥ κ r := fun a =>
    dotProduct_nonneg_of_nonneg (fun S => Nat.cast_nonneg _) (hκ0 r)
  -- a value of positive mass counts only rules reached from `R`
  have hsupp : ∀ a, B a ≠ 0 → ∀ S, J a S ≠ 0 →
      S ∈ (G.meanMatrix (G.extinctionDualRows Q)).reachFinset R := fun a ha S hS => by
    refine mem_reachFinset_of_pow_pos hM0 (Matrix.self_mem_reachFinset _ R) (n := m) ?_
    refine (Matrix.pow_apply_nonneg hM0 m R S).lt_of_ne' fun h0 => ?_
    have h := tsum_derivMass_mul_derivCensus_dotProduct_eq hQ hq m
      (v := Pi.single S 1) (fun T => by
        by_cases hT : T = S
        · subst hT; simp
        · simp [hT])
    rw [Matrix.mulVec_single_one, Matrix.col_apply, h0, mul_zero, ENNReal.ofReal_zero] at h
    simp only [← hJ, dotProduct_single_one] at h
    rw [← hswap fun a => ENNReal.ofReal (J a S : ℝ), ENNReal.tsum_eq_zero] at h
    exact (mul_ne_zero ha (ENNReal.ofReal_pos.2 (Nat.cast_pos.2
      (Nat.pos_of_ne_zero hS))).ne') (h a)
  have hone : HasSum lim 1 := by
    have h1 : ∑' a, ENNReal.ofReal ((B a).toReal * ((fun S => (J a S : ℝ)) ⬝ᵥ κ r)) =
        ENNReal.ofReal (G.extinctionVector Q R *
          (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R)) := by
      have hpow : ((G.meanMatrix (G.extinctionDualRows Q) ^ m) *ᵥ κ r) R =
          ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R := by
        have h := hκ.pow_mulVec_apply hF (by rwa [hMF]) (by rwa [hMF]) hH r m
          (Matrix.self_mem_reachFinset _ R)
        rwa [hMF] at h
      rw [← hpow, ← tsum_derivMass_mul_derivCensus_dotProduct_eq hQ hq m (hκ0 r)]
      simp only [← hJ]
      rw [← hswap fun a => ENNReal.ofReal ((fun S => (J a S : ℝ)) ⬝ᵥ κ r)]
      exact tsum_congr fun a => by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hBtop a)]
    have h := ENNReal.hasSum_toReal (h1 ▸ ENNReal.ofReal_ne_top)
    rw [← ENNReal.tsum_toReal_eq (fun a => ENNReal.ofReal_ne_top), h1,
      ENNReal.toReal_ofReal (mul_pos hq hden).le] at h
    have h' := h.div_const (G.extinctionVector Q R *
      (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R))
    rw [div_self (mul_pos hq hden).ne'] at h'
    exact h'.congr_fun fun a => by
      rw [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hx0 a)), mul_div_mul_comm]
  have hpt : ∀ a, Tendsto (fun t => condMass (H * t + (r + m)) a) atTop (𝓝 (lim a)) := fun a => by
    have e : ∀ t, condMass (H * t + (r + m)) a = (B a).toReal / G.extinctionVector Q R *
        ((1 - ∏ S, (G.finishingSystem Q hQ).evalReal^[H * t + r] 0 S ^ J a S) /
          (1 - (G.finishingSystem Q hQ).evalReal^[H * t + (r + m)] 0 R)) := fun t => by
      simp only [condMass]
      rw [hX _ (by omega) a, toReal_tsum_lt_height_eq_mul_one_sub hQ, ENNReal.toReal_mul,
        toReal_one_sub_prod_ofReal_iterate hQ, mul_div_mul_comm,
        show H * t + (r + m) - m = H * t + r by omega]
    simp only [e, lim]
    by_cases ha : B a = 0
    · simp only [hB] at ha
      simp only [hB, ha, ENNReal.toReal_zero, zero_div, zero_mul]
      exact tendsto_const_nhds
    · exact (tendsto_one_sub_prod_pow_div_one_sub_iterate hQ hR hσ hH hP hκ r m
        (hsupp a ha)).const_mul _
  -- the masses with a node at depth `n`, over the values, add up to the condition's mass
  have hsum : ∀ n, HasSum (fun a => condMass n a)
      ((∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) := fun n => by
    have hs : (∑' a, ∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ X τ = a then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) =
        ∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0 := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun τ => ?_
      rw [tsum_eq_single (X τ) fun a ha => if_neg fun h => ha h.2.symm]
      simp only [and_true]
    have hftop := hs ▸ tsum_ite_derivMass_ne_top hQ (R := R) fun τ => n < DerivationLaw.height τ
    have h := ENNReal.hasSum_toReal hftop
    rw [← ENNReal.tsum_toReal_eq (fun a => ENNReal.ne_top_of_tsum_ne_top hftop a), hs] at h
    exact h.div_const _
  refine ⟨hone, hpt, fun n => summable_abs_iff.2 ((hsum n).summable.sub hone.summable),
    tendsto_tsum_abs_sub_of_hasSum_one (fun a => ?_) hone
      (fun n a => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hpt⟩
  · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg hq.le) (div_nonneg (hx0 a) hden.le)
  · obtain ⟨a₀, ha₀⟩ : ∃ a, lim a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact zero_ne_one (hasSum_zero.unique (hone.congr_fun fun a => (hall a).symm))
    filter_upwards [(hpt a₀).eventually_ne ha₀] with t ht
    have h := hsum (H * t + (r + m))
    rwa [div_self fun h0 => ht (by simp only [condMass, h0, div_zero])] at h

open scoped Classical in
/-- **The derivation near its root, given that it finishes and has a node at depth `n`**, at a rule
`R` of critical height zero, at every proper law `Q`. Along `n = H t + (r + m)` the law of the
derivation cut at height `m` converges, at every cut derivation and in total variation, to
`c ↦ (c.prob Q · Π_S q_S ^ j_S / q_R) ⟨j, κ^r⟩ / (σ ^ m κ^{r + m}_R)`, with `j` the number of labels
of `c` at the cut by rule and `q` the finishing probabilities; the limit sums to one. Here `σ > 0`
is the own rate of `R` given finishing, `H ≥ 1` is a common multiple of the periods of the classes
of radius `σ` that `R` reaches, and `κ^r` is the family of limit vectors at the start `0` of the
system of the finite derivations. -/
theorem tendsto_cond_cutAtHeight_of_criticalHeight_eq_zero (m r : ℕ) :
    let condMass : ℕ → G.CutDerivation m R → ℝ := fun n c =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : G.CutDerivation m R → ℝ := fun c =>
      c.prob Q * (∏ S, G.extinctionVector Q S ^ c.bottomCensus S) / G.extinctionVector Q R *
        (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ r) /
          (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R))
    HasSum lim 1 ∧
    (∀ c, Tendsto (fun t => condMass (H * t + (r + m)) c) atTop (𝓝 (lim c))) ∧
    (∀ n, Summable fun c => |condMass n c - lim c|) ∧
    Tendsto (fun t => ∑' c, |condMass (H * t + (r + m)) c - lim c|) atTop (𝓝 0) := by
  intro condMass lim
  have hq := extinctionVector_pos_of_ownRate_pos hQ hσ
  have hq' := (ENNReal.ofReal_pos.2 hq).ne'
  -- the mass of a cut derivation over the finite derivations
  have hcut : ∀ c : G.CutDerivation m R, (∑' τ : G.Derivation R, if τ.cutAtHeight m = c then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) =
        ENNReal.ofReal (c.withStop.prob (G.finishingLaw Q)) *
          ENNReal.ofReal (G.extinctionVector Q R) := fun c => by
    have h := tsum_ite_finishingLaw hQ hq fun τ => τ.cutAtHeight m = c.withStop
    rw [tsum_ite_cutAtHeight_eq_prob (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)] at h
    rw [h, ENNReal.div_mul_cancel hq' ENNReal.ofReal_ne_top]
    simp only [Derivation.cutAtHeight_withStop, CutDerivation.withStop_injective.eq_iff]
  have key := tendsto_cond_of_reading hQ hR hσ hH hP hκ (fun τ => τ.cutAtHeight m)
    (fun c => c.bottomCensus) (fun τ => bottomCensus_cutAtHeight m τ) (fun n hn c => by
      have h := tsum_ite_finishingLaw hQ hq fun τ => n < DerivationLaw.height τ ∧
        τ.cutAtHeight m = c.withStop
      rw [tsum_lt_height_cutAtHeight (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) hn,
        ENNReal.eq_div_iff hq' ENNReal.ofReal_ne_top] at h
      simp only [Derivation.cutAtHeight_withStop, CutDerivation.withStop_injective.eq_iff,
        Derivation.height_withStop, CutDerivation.bottomCensus_withStop] at h
      rw [← h, hcut, mul_right_comm, mul_comm]) r
  have hl : ∀ c : G.CutDerivation m R, (∑' τ : G.Derivation R, if τ.cutAtHeight m = c then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
        c.prob Q * ∏ S, G.extinctionVector Q S ^ c.bottomCensus S := fun c => by
    rw [hcut, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal
      (CutDerivation.prob_nonneg (isProperLaw_finishingLaw hQ).1 _), CutDerivation.prob_withStop,
      CutDerivation.prob_extinctionDualRows_mul hQ]
  simp only [hl] at key
  exact key

/-- **Generation `m`, given that the derivation finishes and has a node at depth `n`**, at a rule
`R` of critical height zero, at every proper law `Q`: along `n = H t + (r + m)` its law converges,
at every vector of counts and in total variation, to
`j ↦ Q_R(the derivation finishes, gen_m = j) / q_R` times `⟨j, κ^r⟩ / (σ ^ m κ^{r + m}_R)`; the
limit sums to one. Here `σ > 0` is the own rate of `R` given finishing, `q_R` the finishing
probability of `R`, `H ≥ 1` is a common multiple of the periods of the classes of radius `σ` that
`R` reaches, and `κ^r` is the family of limit vectors at the start `0` of the system of the finite
derivations. -/
theorem tendsto_cond_derivCensus_of_criticalHeight_eq_zero (m r : ℕ) :
    let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ m = j
          then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : (V → ℕ) → ℝ := fun j =>
      (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ m = j then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / G.extinctionVector Q R *
        (((fun S => (j S : ℝ)) ⬝ᵥ κ r) /
          (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R))
    HasSum lim 1 ∧
    (∀ j, Tendsto (fun t => condMass (H * t + (r + m)) j) atTop (𝓝 (lim j))) ∧
    (∀ n, Summable fun j => |condMass n j - lim j|) ∧
    Tendsto (fun t => ∑' j, |condMass (H * t + (r + m)) j - lim j|) atTop (𝓝 0) := by
  have hq := extinctionVector_pos_of_ownRate_pos hQ hσ
  have hq' := (ENNReal.ofReal_pos.2 hq).ne'
  exact tendsto_cond_of_reading hQ hR hσ hH hP hκ (fun τ => DerivationLaw.derivCensus τ m)
    (fun j => j) (fun _ => rfl) (fun n hn j => by
      have h := tsum_ite_finishingLaw hQ hq fun τ => n < DerivationLaw.height τ ∧
        DerivationLaw.derivCensus τ m = j
      have h' := tsum_ite_finishingLaw hQ hq fun τ => DerivationLaw.derivCensus τ m = j
      rw [tsum_lt_height_derivCensus_rowsLaw (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
        hn, h', ENNReal.eq_div_iff hq' ENNReal.ofReal_ne_top, ← mul_assoc,
        ENNReal.mul_div_cancel hq' ENNReal.ofReal_ne_top] at h
      simpa only [Derivation.height_withStop, Derivation.derivCensus_withStop] using h.symm) r

open scoped Classical in
/-- **The production of the root, given that the derivation finishes and has a node at depth `n`**,
at a rule `R` of critical height zero, at every proper law `Q`: along `n = H t + (r + 1)` the
probability that the root applies the production `p` tends to
`(Q(p|R) Π_S q_S ^ c_p(S) / q_R) Σ_S c_p(S) κ^r_S / (σ κ^{r + 1}_R)`. Here `σ > 0` is the own rate
of `R` given finishing, `q` are the finishing probabilities, `c_p(S)` is the number of references of
`p` to `S`, `H ≥ 1` is a common multiple of the periods of the classes of radius `σ` that `R`
reaches, and `κ^r` is the family of limit vectors at the start `0` of the system of the finite
derivations. -/
theorem tendsto_root_cond_of_criticalHeight_eq_zero (r : ℕ) (p : G.Production R) :
    Tendsto (fun t : ℕ =>
        (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧
            H * t + (r + 1) < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if H * t + (r + 1) < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 (Q R p * (∏ S, G.extinctionVector Q S ^ G.mult R p S) / G.extinctionVector Q R *
        ((∑ S, (G.mult R p S : ℝ) * κ r S) /
          (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R * κ (r + 1) R)))) := by
  have hq := extinctionVector_pos_of_ownRate_pos hQ hσ
  have hq' := (ENNReal.ofReal_pos.2 hq).ne'
  have hroot : ∀ τ : G.Derivation R, (∃ ch, τ.withStop = .node (G := G.withStop) (some p) ch) ↔
      ∃ ch, τ = .node p ch := by
    rintro ⟨p', ch'⟩
    constructor
    · rintro ⟨ch, h⟩
      simp only [Derivation.withStop, Derivation.node.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨ch', rfl⟩
    · rintro ⟨ch, h⟩
      rw [h]
      exact ⟨_, rfl⟩
  have hrow : 0 ≤ G.extinctionDualRows Q R p := extinctionDualRows_nonneg hQ R p
  have e : ∀ t : ℕ, (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧
      H * t + (r + 1) < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal = G.extinctionDualRows Q R p *
      (1 - ∏ S, (G.finishingSystem Q hQ).evalReal^[H * t + r] 0 S ^ G.mult R p S) *
        G.extinctionVector Q R := fun t => by
    have h := tsum_ite_finishingLaw hQ hq fun τ => (∃ ch, τ = .node (G := G.withStop) (some p) ch) ∧
      H * t + r + 1 < DerivationLaw.height τ
    rw [tsum_root_lt_height_rowsLaw (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ),
      ENNReal.eq_div_iff hq' ENNReal.ofReal_ne_top, mul_comm] at h
    simp only [Derivation.height_withStop, hroot] at h
    rw [← Nat.add_assoc, ← h, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le]
    exact congrArg₂ (fun a b => a * b * G.extinctionVector Q R) (ENNReal.toReal_ofReal hrow)
      (toReal_one_sub_prod_ofReal_iterate hQ _ _)
  have hval : G.extinctionDualRows Q R p =
      Q R p * (∏ S, G.extinctionVector Q S ^ G.mult R p S) / G.extinctionVector Q R :=
    extinctionDualRows_apply ..
  simp only [e, toReal_tsum_lt_height_eq_mul_one_sub hQ, mul_comm (G.extinctionVector Q R),
    mul_div_mul_right _ _ hq.ne', mul_div_assoc (G.extinctionDualRows Q R p)]
  rw [← hval]
  rcases hrow.eq_or_lt with h0 | h0
  · simp only [← h0, zero_mul]
    exact tendsto_const_nhds
  · have h := (tendsto_one_sub_prod_pow_div_one_sub_iterate hQ hR hσ hH hP hκ r 1
      (j := G.mult R p) fun S hS => ?_).const_mul (G.extinctionDualRows Q R p)
    · rw [pow_one] at h
      exact h
    · exact mem_reachFinset_of_pow_pos (meanMatrix_extinctionDualRows_nonneg hQ)
        (Matrix.self_mem_reachFinset _ R) (n := 1) (by
          rw [pow_one]
          exact MonotonePolySystem.meanMatrix_pos_of_exponent_ne_zero
            (F := G.offspringSystem _ (extinctionDualRows_nonneg hQ)) (i := p) h0 hS)

end

end

end PricedGrammars.Skeleton

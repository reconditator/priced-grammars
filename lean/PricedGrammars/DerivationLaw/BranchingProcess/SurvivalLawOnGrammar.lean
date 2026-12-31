/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.EntrySumGelfand
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.GenerationCensusMean
import PricedGrammars.Pricing.CyclicBlockRadius
import PricedGrammars.Pricing.SizeBiasedShares

/-!
# The subcritical survival law on the derivations of a grammar

Let `G` be a skeleton and `Q` a proper law on it whose mean matrix `M_Q` has spectral radius `0 < ρ
< 1`. A derivation from `R` drawn under `Q` has a node at depth `n` (the root at depth `0`) exactly
when its height exceeds `n`, and its probability `Q_R(height > n)` is the probability that the
multitype branching process of `Q` (types the rules, an `R`-individual's children the references of
a production drawn from `Q(·|R)`) started from one `R`-individual reaches generation `n`. This
module reads the subcritical survival law of Joffe and Spitzer on these depth tails: the Perron
projection decreases like `c ρ ^ n`, every rule's tail is of the exact order `ρ ^ n` at an
irreducible mean matrix, and `Q_R(height > n) ~ c v_R ρ ^ n` at a primitive one. With no
irreducibility each rule has its own rate: the `n`-th root of `Q_R(height > n)` tends to the
spectral radius of `M_Q` on the rules that `R` reaches. The law for a multitype Galton–Watson
process with a general offspring law, and its finite-support form on the offspring system, are in
`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/SubcriticalSurvival.lean`.

## Main results

* `Skeleton.mass_rowsLaw_eq_one_of_realRadius_lt_one`, `Skeleton.toReal_tsum_lt_height_rowsLaw` —
  on a skeleton, at a proper law with `ρ(M_Q) < 1`, every rule finishes with mass
  one and `Q_R(height > n) = (𝟙 − 𝔉_Q^n(0))_R` (the case `ρ(M_Q) < 1` of
  `Skeleton.toReal_tsum_lt_height_rowsLaw_of_mass_eq_one`).
* `Skeleton.height_le_card_and_realRadius_eq_zero_iff` — at `ρ(M_Q) = 0` every derivation of
  positive mass has at most `|V|` levels; at a strictly positive law `ρ(M_Q) = 0` exactly when no
  rule lies in a cyclic component.
* `Skeleton.tendsto_sum_mul_tsum_lt_height_rowsLaw_div_pow` — at `0 < ρ(M_Q) < 1` and a nonnegative
  left eigenvector `u`, `Σ_R u_R Q_R(height > n) / ρ ^ n` decreases to `c ≥ 0`; `c > 0` and
  `Σ_R u_R Q_R(height > n) ~ c ρ ^ n` when `u` is strictly positive.
* `Skeleton.tsum_lt_height_rowsLaw_le_and_isTheta` — at `0 < ρ(M_Q) < 1` and a strictly positive
  left eigenvector `u`, `Q_R(height > n) ≤ (Σ_T u_T / u_R) ρ ^ n`; at an irreducible `M_Q`,
  two-sided bounds `c₁ ρ ^ n ≤ Q_R(height > n) ≤ c₂ ρ ^ n` for large `n`, uniform over the rules.
* `Skeleton.tendsto_tsum_lt_height_rowsLaw_div_pow` — at a primitive `M_Q` with `0 < ρ(M_Q) < 1`
  and strictly positive Perron vectors `u`, `v` (`u ⬝ᵥ v = 1`), `Q_R(height > n) / ρ ^ n → c v_R`.
* `Skeleton.exists_pos_mul_sum_pow_le_tsum_lt_height` — at `ρ(M_Q) < 1` and every mean matrix, some
  `c > 0`, the same for all rules, has
  `c Σ_S (M_Q ^ n)(R, S) ≤ Q_R(height > n) ≤ Σ_S (M_Q ^ n)(R, S)` at every `n`.
* `Skeleton.tendsto_tsum_lt_height_rpow` — hence `Q_R(height > n) ^ (1/n) → r`, with `r` the
  spectral radius of the block of `M_Q` on the rules that `R` reaches (`R` included), and
  `Q_R(height > n) ≥ c r ^ n` for some `c > 0`; if `r = 0`, every derivation from `R` of positive
  mass has at most `|V|` levels; `Skeleton.tendsto_tsum_lt_height_rpow_of_isPositiveLaw` — at a
  strictly positive law, where the rules reached are those of `Skeleton.reachSet`
  (`Skeleton.reachFinset_meanMatrix_eq_reachSet`).

## Modeling decisions

* **The law is read, not formed.** `Q` is the caller's proper law; its masses are those of the rows
  law `Skeleton.rowsLaw Q hQ`, read in `ℝ` through `ENNReal.toReal`. Nothing here forms, edits or
  installs a law.
* **The spectral radius** is `Matrix.realRadius` of `M_Q`; the eigen-data `u`, `v` are hypotheses,
  as in the finite-support section of
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/SubcriticalSurvival.lean`, whose
  statements on the offspring system `Skeleton.offspringSystem Q` are read here through the
  depth-tail identity. A nonnegative `u = 0` is allowed in the monotonicity statement (then the
  projection vanishes).
* **The limiting constant** is not given a name: it is the infimum `⨅ n, aₙ / ρ ^ n`, which the
  statements quantify existentially or carry through a hypothesis `Tendsto … (𝓝 c)`.

## Scope

* Strictly subcritical laws only (`ρ(M_Q) < 1`) for the depth-tail statements; the critical depth
  tail is `PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail`.
* The two-sided bound by multiples of `ρ ^ n` per rule needs an irreducible mean matrix, and the
  convergence of the ratio per rule a primitive one;
  at a periodic irreducible mean matrix the ratio `Q_R(height > n) / ρ ^ n` need not
  converge (`PricedGrammars.Witness.SurvivalLawWitness`). At a reducible subcritical law the tail
  need not be of order `ρ ^ n` from either side
  (`PricedGrammars.ReducibleSurvivalRateWitness.not_twoSided`): there the rate of each rule is its
  `n`-th root limit, and no factor beyond the power is given. Limits along residue classes are not
  treated.
* The value of the constant `c` is not computed, and no conditional limit law of the generation
  sizes given survival is stated here.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967).
* C. R. Heathcote, E. Seneta and D. Vere-Jones, *A refinement of two theorems in the theory of
  branching processes*, Teor. Veroyatnost. i Primenen. 12 (1967).
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, Chapter V, Section 4.

## Tags

subcritical branching, survival probability, derivation height, Perron vector, `L log L`
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Asymptotics
open scoped Matrix

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A law of spectral radius below one finishes.** On a skeleton, at a proper law
`Q` with `ρ(M_Q) < 1`, the derivations from every rule carry total mass one. No productivity,
positivity or irreducibility is assumed. -/
theorem mass_rowsLaw_eq_one_of_realRadius_lt_one {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hρ : (G.meanMatrix Q).realRadius < 1) (R : V) :
    DerivationLaw.mass (G.rowsLaw Q hQ) R = 1 := by
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have hdef : Tendsto (fun n => ((F.meanMatrix ^ n) *ᵥ 1) R) atTop (𝓝 0) :=
    Matrix.tendsto_pow_mulVec_zero_of_summable
      (Matrix.summable_pow_apply_of_realRadius_lt_one hρ) 1 R
  have hlim : Tendsto (fun n => F.evalReal^[n] 0 R) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n => 1 - ((F.meanMatrix ^ n) *ᵥ 1) R) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdef
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      (fun n => F.iterate_evalReal_le_one hF n R)
    have := F.one_sub_iterate_evalReal_le hF n R
    linarith
  refine le_antisymm (DerivationLaw.mass_le_one _ R) ?_
  have hle : ∀ n, ENNReal.ofReal (F.evalReal^[n] 0 R) ≤ DerivationLaw.mass (G.rowsLaw Q hQ) R :=
    fun n => by
      rw [← truncMass_rowsLaw_eq_ofReal hQ, DerivationLaw.truncMass_eq_massAt,
        ← DerivationLaw.tsum_lt_height_add_massAt _ n]
      exact le_add_self
  have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp hlim
  rw [ENNReal.ofReal_one] at h1
  exact le_of_tendsto h1 (Eventually.of_forall hle)

/-- **Radius zero is the acyclic case.** At a proper law `Q` with `ρ(M_Q) = 0`, every derivation of
positive mass has at most `|V|` levels of nodes. At a strictly positive law `ρ(M_Q) = 0` holds
exactly when no rule lies in a cyclic component. No productivity is assumed. -/
theorem height_le_card_and_realRadius_eq_zero_iff {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    ((G.meanMatrix Q).realRadius = 0 → ∀ (R : V) (τ : G.Derivation R),
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ ≠ 0 → DerivationLaw.height τ ≤ Fintype.card V) ∧
    (G.IsPositiveLaw Q →
      ((G.meanMatrix Q).realRadius = 0 ↔ ∀ S, Condensation.IsAcyclicComponent G S)) := by
  refine ⟨fun h0 R τ hτ => ?_, fun hpos => ⟨fun h0 S => ?_, fun h => ?_⟩⟩
  · by_contra hlt
    have hsub : G.IsSubcriticalLaw Q :=
      (Matrix.realRadius_lt_one_iff _).1 (by rw [h0]; exact one_pos)
    have hsc : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) :=
      DerivationLaw.isSubcritical_ofAssignment hQ.1 hQ.2 hsub
    have hpow : G.meanMatrix Q ^ Fintype.card V = 0 := by
      have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
        (Matrix.isNilpotent_of_realRadius_eq_zero h0)
      have hc := Matrix.aeval_self_charpoly (G.meanMatrix Q)
      rw [sub_eq_zero.1 h.eq_zero] at hc
      simpa using hc
    obtain ⟨S, hS⟩ : ∃ S, DerivationLaw.derivCensus τ (Fintype.card V) S ≠ 0 := by
      by_contra hne
      push Not at hne
      exact (DerivationLaw.derivCensus_ne_zero_iff_lt_height τ _).2 (not_le.1 hlt) (funext hne)
    have hint := Skeleton.lintegral_derivCensus_eq_ofReal hQ hsub (Fintype.card V) R S
    rw [hpow, Matrix.zero_apply, ENNReal.ofReal_zero,
      G.derivationMeasure_of_isSubcritical Q hQ R hsc, PMF.lintegral_toMeasure, PMF.expect_def,
      ENNReal.tsum_eq_zero] at hint
    have h := hint τ
    rw [DerivationLaw.derivPMF_apply, mul_eq_zero, Nat.cast_eq_zero] at h
    exact h.elim hτ hS
  · by_contra hS
    have hC := (Condensation.mem_cycComponents G _).2 ⟨S, hS, rfl⟩
    exact absurd ((componentRadius_meanMatrix_pos hpos hC).trans_le
      (Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hQ.1) _))
      (by rw [h0]; exact lt_irrefl 0)
  · refine realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty hQ.1 ?_
    refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
    obtain ⟨S, hS, -⟩ := (Condensation.mem_cycComponents G C).1 hC
    exact hS (h S)

/-- **The depth tail is the survival vector.** On a skeleton, at a proper law `Q`
with `ρ(M_Q) < 1`, the mass of the derivations from `R` with a node at depth `n` (height above
`n`) is `(𝟙 − 𝔉_Q^n(0))_R`, the probability that the branching process of `Q` started from one
`R`-individual reaches generation `n`. -/
theorem toReal_tsum_lt_height_rowsLaw {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hρ : (G.meanMatrix Q).realRadius < 1) (n : ℕ) (R : V) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      (1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0) R :=
  toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ
    (mass_rowsLaw_eq_one_of_realRadius_lt_one hQ hρ) n R

/-- **The Perron projection of the depth tail decays monotonically.** On a skeleton,
at a proper law `Q` with `0 < ρ := ρ(M_Q) < 1` and a nonnegative left eigenvector
`u ᵥ* M_Q = ρ • u`, the projection `aₙ = Σ_R u_R Q_R(height > n)` has `aₙ / ρ ^ n` non-increasing
with a limit `c ≥ 0`; when `u` is strictly positive, `c > 0` and `aₙ ~ c ρ ^ n`. -/
theorem tendsto_sum_mul_tsum_lt_height_rowsLaw_div_pow (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hρ0 : 0 < (G.meanMatrix Q).realRadius)
    (hρ1 : (G.meanMatrix Q).realRadius < 1) (u : V → ℝ) (hu : ∀ R, 0 ≤ u R)
    (hum : u ᵥ* G.meanMatrix Q = (G.meanMatrix Q).realRadius • u) :
    let ρ := (G.meanMatrix Q).realRadius
    let a : ℕ → ℝ := fun n => ∑ R, u R * (∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    Antitone (fun n => a n / ρ ^ n) ∧
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun n => a n / ρ ^ n) atTop (𝓝 c) ∧
      ((∀ R, 0 < u R) → 0 < c ∧ Asymptotics.IsEquivalent atTop a (fun n => c * ρ ^ n)) := by
  intro ρ a
  have := Matrix.nonempty_of_realRadius_pos hρ0
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have ha : a = fun n => u ⬝ᵥ (1 - F.evalReal^[n] 0) := by
    funext n
    simp only [a, dotProduct, toReal_tsum_lt_height_rowsLaw hQ hρ1, F]
  rw [ha]
  exact ⟨F.antitone_dotProduct_one_sub_iterate_evalReal_div_pow hF hu hum hρ0, _,
    (F.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_mem_Icc hF hu hρ0).1,
    F.tendsto_dotProduct_one_sub_iterate_evalReal_div_pow hF hu hum hρ0, fun hpos =>
      ⟨F.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos hF hpos hum hρ0 hρ1,
        F.isEquivalent_dotProduct_one_sub_iterate_evalReal hF hpos hum hρ0 hρ1⟩⟩

/-- **The depth tail at every rule decays at the rate `ρ(M_Q)`.** On a skeleton, at a
proper law `Q` with `0 < ρ := ρ(M_Q) < 1` and a strictly positive left eigenvector
`u ᵥ* M_Q = ρ • u`: `Q_R(height > n) ≤ (Σ_T u_T / u_R) ρ ^ n` for every rule and every `n`; and
when `M_Q` is irreducible there are constants `0 < c₁ ≤ c₂`, uniform over the rules, with
`c₁ ρ ^ n ≤ Q_R(height > n) ≤ c₂ ρ ^ n` for all large `n`. -/
theorem tsum_lt_height_rowsLaw_le_and_isTheta (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hρ0 : 0 < (G.meanMatrix Q).realRadius)
    (hρ1 : (G.meanMatrix Q).realRadius < 1) (u : V → ℝ) (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* G.meanMatrix Q = (G.meanMatrix Q).realRadius • u) :
    let ρ := (G.meanMatrix Q).realRadius
    let surv : V → ℕ → ℝ := fun R n => (∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    (∀ (R : V) (n : ℕ), surv R n ≤ (∑ T, u T) / u R * ρ ^ n) ∧
    ((G.meanMatrix Q).IsIrreducible → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ n in atTop, ∀ R, c₁ * ρ ^ n ≤ surv R n ∧ surv R n ≤ c₂ * ρ ^ n) := by
  intro ρ surv
  have := Matrix.nonempty_of_realRadius_pos hρ0
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have hs : ∀ R n, surv R n = (1 - F.evalReal^[n] 0) R := fun R n =>
    toReal_tsum_lt_height_rowsLaw hQ hρ1 n R
  have hup : ∀ R n, surv R n ≤ (∑ T, u T) / u R * ρ ^ n := fun R n => by
    rw [hs, ← dotProduct_one]
    exact F.one_sub_iterate_evalReal_apply_le_mul_pow hF hu hum hρ0 n R
  refine ⟨hup, fun hM => ?_⟩
  obtain ⟨η, hη, N, hN⟩ := F.exists_pos_mul_one_sub_iterate_evalReal_apply_le hF hM
  set c := ⨅ n, u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n
  have hc : 0 < c := F.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos hF hu hum hρ0 hρ1
  have hbdd : BddBelow (Set.range fun n => u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (F.dotProduct_one_sub_iterate_evalReal_nonneg hF (fun S => (hu S).le) n)
        (pow_pos hρ0 n).le⟩
  set L := ∑ T, u T
  have hL : 0 < L := Finset.sum_pos (fun T _ => hu T) Finset.univ_nonempty
  set C := ∑ R, L / u R
  have hC : ∀ R, L / u R ≤ C := fun R =>
    Finset.single_le_sum (f := fun R => L / u R) (fun R _ => (div_pos hL (hu R)).le)
      (Finset.mem_univ R)
  refine ⟨η * c / L, max (η * c / L) C, by positivity, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn R
  have hpow := pow_pos hρ0 n
  refine ⟨?_, (hup R n).trans (mul_le_mul_of_nonneg_right ((hC R).trans (le_max_right _ _))
    hpow.le)⟩
  rw [hs]
  have hca : c * ρ ^ n ≤ u ⬝ᵥ (1 - F.evalReal^[n] 0) :=
    (le_div_iff₀ hpow).1 (ciInf_le hbdd n)
  have hau : η * u ⬝ᵥ (1 - F.evalReal^[n] 0) ≤ L * (1 - F.evalReal^[n] 0) R := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun S _ => by nlinarith [hN n hn R S, hu S]
  rw [div_mul_eq_mul_div, div_le_iff₀ hL]
  nlinarith

/-- **The depth tail at a primitive mean matrix.** On a skeleton, at a proper law `Q`
with primitive `M_Q`, `0 < ρ := ρ(M_Q) < 1`, and strictly positive Perron vectors
`u ᵥ* M_Q = ρ • u`, `M_Q *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1`: the Perron projection of the depth tail over
`ρ ^ n` tends to some `c > 0`, and at every rule `Q_R(height > n) / ρ ^ n → c v_R`, so that
`Q_R(height > n) ~ c v_R ρ ^ n`. -/
theorem tendsto_tsum_lt_height_rowsLaw_div_pow (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hprim : (G.meanMatrix Q).IsPrimitive)
    (hρ0 : 0 < (G.meanMatrix Q).realRadius) (hρ1 : (G.meanMatrix Q).realRadius < 1)
    (u v : V → ℝ) (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* G.meanMatrix Q = (G.meanMatrix Q).realRadius • u)
    (hvm : G.meanMatrix Q *ᵥ v = (G.meanMatrix Q).realRadius • v) (huv : u ⬝ᵥ v = 1) :
    let ρ := (G.meanMatrix Q).realRadius
    let surv : V → ℕ → ℝ := fun R n => (∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (∑ R, u R * surv R n) / ρ ^ n) atTop (𝓝 c) ∧
      ∀ R, Tendsto (fun n => surv R n / ρ ^ n) atTop (𝓝 (c * v R)) ∧
        Asymptotics.IsEquivalent atTop (surv R) (fun n => c * v R * ρ ^ n) := by
  intro ρ surv
  have := Matrix.nonempty_of_realRadius_pos hρ0
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have hs : surv = fun R n => (1 - F.evalReal^[n] 0) R := by
    funext R n
    exact toReal_tsum_lt_height_rowsLaw hQ hρ1 n R
  rw [hs]
  refine ⟨_, F.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos hF hu hum hρ0 hρ1,
    F.tendsto_dotProduct_one_sub_iterate_evalReal_div_pow hF (fun R => (hu R).le) hum hρ0,
    fun R => ⟨?_, F.isEquivalent_one_sub_iterate_evalReal_apply hF hprim hu hv hum hvm huv hρ0
      hρ1 R⟩⟩
  refine ((tendsto_pi_nhds.1 (F.tendsto_inv_pow_smul_one_sub_iterate_evalReal hF hprim hu hv
    hum hvm huv hρ0) R)).congr fun n => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_eq_inv_mul]

end PricedGrammars.Skeleton

namespace PricedGrammars.Skeleton

/-! ### The rate of the depth tail, at a reducible mean matrix too -/

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- At a strictly positive law the coordinates the mean matrix reaches from `R` are the rules `R`
reaches through references, `R` included. -/
theorem reachFinset_meanMatrix_eq_reachSet {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q) (R : V) :
    reachFinset (G.meanMatrix Q) R = G.reachSet R := by
  have hM := G.meanMatrix_nonneg fun R p => (hpos R p).le
  have hentry : ∀ T (p : G.Production T) S, G.mult T p S ≠ 0 → 0 < G.meanMatrix Q T S :=
    fun T p _ h => meanMatrix_pos_of_refs_of_forall_pos (hpos T) ⟨p, h⟩
  ext S
  rw [mem_reachSet]
  constructor
  · intro h
    by_contra hS
    have key : ∀ n T, G.Reach R T → (G.meanMatrix Q ^ n) T S = 0 := by
      intro n
      induction n with
      | zero =>
        intro T hT
        rw [pow_zero, Matrix.one_apply_ne (by rintro rfl; exact hS hT)]
      | succ n ih =>
        intro T hT
        rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun U _ => ?_
        by_cases hU : ∃ p : G.Production T, G.mult T p U ≠ 0
        · obtain ⟨p, hp⟩ := hU
          rw [ih U (G.reach_of_reach_of_mult_ne_zero hT p hp), mul_zero]
        · push Not at hU
          rw [meanMatrix_apply, Finset.sum_eq_zero fun p _ => by rw [hU p]; simp, zero_mul]
    rcases mem_reachFinset.1 h with rfl | ⟨n, -, hn⟩
    · exact hS CountFlow.UsedReaches.refl
    · exact hn.ne' (key n R CountFlow.UsedReaches.refl)
  · intro h
    induction h with
    | refl => exact self_mem_reachFinset _ R
    | step _ q _ hm ih =>
      by_contra hS
      exact hS (Finset.mem_coe.1 (forwardClosed_reachFinset hM R _ (Finset.mem_coe.2 ih) _
        (hentry _ q _ hm)))

/-- **The depth tail of a law is of the exact order of the expected generation.** On a skeleton, at
a proper law `Q` with `ρ(M_Q) < 1`, there is a constant `c > 0`, the same for all rules, with
`c Σ_S (M_Q ^ n)(R, S) ≤ Q_R(height > n) ≤ Σ_S (M_Q ^ n)(R, S)` at every rule `R` and every `n`: the
probability that a derivation from `R` has a node at depth `n`, against the expected number of its
nodes at depth `n`. Neither irreducibility nor positivity of the law is assumed. -/
theorem exists_pos_mul_sum_pow_le_tsum_lt_height {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hρ : (G.meanMatrix Q).realRadius < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : V) (n : ℕ),
      c * ∑ S, (G.meanMatrix Q ^ n) R S ≤ (∑' τ : G.Derivation R,
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal ∧
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal ≤
        ∑ S, (G.meanMatrix Q ^ n) R S := by
  obtain ⟨c, hc, h⟩ :=
    (G.offspringSystem Q hQ.1).exists_pos_mul_pow_mulVec_one_le_one_sub_iterate_evalReal
    (isProbabilistic_offspringSystem hQ) hρ
  refine ⟨c, hc, fun R n => ?_⟩
  rw [toReal_tsum_lt_height_rowsLaw hQ hρ]
  have h1 : ((G.offspringSystem Q hQ.1).meanMatrix ^ n *ᵥ 1) R =
      ∑ S, (G.meanMatrix Q ^ n) R S := by
    rw [meanMatrix_offspringSystem]
    simp [Matrix.mulVec, dotProduct]
  rw [← h1]
  exact h n R

/-- **The rate of the depth tail at every rule.** On a skeleton, at a proper law `Q` with
`ρ(M_Q) < 1`, for every rule `R`, let `r` be the spectral radius of the block of `M_Q` on the rules
that `R` reaches under `Q`, `R` included. The `n`-th root of `Q_R(height > n)`, the probability that
a derivation from `R` has a node at depth `n`, tends to `r`; and for some `c > 0`,
`c r ^ n ≤ Q_R(height > n)` at every `n`. If `r = 0`, every derivation from `R` of positive
probability has at most `|V|` levels of nodes. Neither irreducibility nor positivity of the law is
assumed. -/
theorem tendsto_tsum_lt_height_rpow {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hρ : (G.meanMatrix Q).realRadius < 1) (R : V) :
    let r := (G.meanMatrix Q).componentRadius (reachFinset (G.meanMatrix Q) R)
    let surv : ℕ → ℝ := fun n => (∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    Tendsto (fun n : ℕ => surv n ^ ((1 : ℝ) / n)) atTop (𝓝 r) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n, c * r ^ n ≤ surv n) ∧
    (r = 0 → ∀ τ : G.Derivation R,
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ ≠ 0 →
        DerivationLaw.height τ ≤ Fintype.card V) := by
  intro r surv
  have hM := G.meanMatrix_nonneg hQ.1
  obtain ⟨c, hc, h⟩ := exists_pos_mul_sum_pow_le_tsum_lt_height hQ hρ
  have hrow0 : ∀ n, 0 ≤ ∑ S, (G.meanMatrix Q ^ n) R S := fun n =>
    Finset.sum_nonneg fun S _ => pow_apply_nonneg hM n R S
  have hrow := tendsto_sum_pow_apply_rpow hM R
  refine ⟨?_, ?_, fun hr τ hτ => ?_⟩
  · have hroot : Tendsto (fun k : ℕ => c ^ ((1 : ℝ) / k)) atTop (𝓝 1) := by
      have h := ((Real.continuousAt_const_rpow (a := c) (b := 0) hc.ne').tendsto).comp
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.rpow_zero] at h
      exact h
    have hlow := hroot.mul hrow
    rw [one_mul] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hrow (fun n => ?_) fun n =>
      Real.rpow_le_rpow ENNReal.toReal_nonneg (h R n).2 (by positivity)
    beta_reduce
    rw [← Real.mul_rpow hc.le (hrow0 n)]
    exact Real.rpow_le_rpow (mul_nonneg hc.le (hrow0 n)) (h R n).1 (by positivity)
  · obtain ⟨c', hc', h'⟩ := exists_mul_componentRadius_reachFinset_pow_le hM R
    refine ⟨c * c', mul_pos hc hc', fun n => le_trans ?_ (h R n).1⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h' n) hc.le
  · by_contra hlt
    set B := (G.meanMatrix Q).blockOn (reachFinset (G.meanMatrix Q) R : Set V)
    have hpow : B ^ Fintype.card V = 0 := by
      have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
        (Matrix.isNilpotent_of_realRadius_eq_zero (A := B) hr)
      have hc := Matrix.aeval_self_charpoly B
      rw [sub_eq_zero.1 h.eq_zero] at hc
      simpa using hc
    have hzero : surv (Fintype.card V) = 0 := by
      refine le_antisymm ((h R _).2.trans (Finset.sum_nonpos fun S _ => ?_)) ENNReal.toReal_nonneg
      rw [← pow_blockOn_apply_of_forwardClosed hM (forwardClosed_reachFinset hM R) _
        (Finset.mem_coe.2 (self_mem_reachFinset _ R)) S, hpow]
      exact le_rfl
    have hfin : (∑' τ : G.Derivation R, if Fintype.card V < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_trans (ENNReal.tsum_le_tsum fun τ => ?_) (DerivationLaw.mass_le_one (G.rowsLaw Q hQ) R))
      split_ifs
      · exact le_rfl
      · exact bot_le
    have h0 := ENNReal.tsum_eq_zero.1 ((ENNReal.toReal_eq_zero_iff _).1 hzero |>.resolve_right hfin)
      τ
    rw [if_pos (not_le.1 hlt)] at h0
    exact hτ h0

/-- **The rate of the depth tail at a safe law.** On a skeleton, at a proper, strictly positive,
subcritical law `Q`, for every rule `R`: the `n`-th root of the probability that a derivation from
`R` has a node at depth `n` tends to the spectral radius `r` of the mean matrix restricted to the
rules `R` reaches (`R` included); for some `c > 0` that probability is at least `c r ^ n` at every
`n`; and if `r = 0`, every derivation from `R` has at most `|V|` levels of nodes. No irreducibility
is assumed. -/
theorem tendsto_tsum_lt_height_rpow_of_isPositiveLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) (R : V) :
    let r := (G.meanMatrix Q).componentRadius (G.reachSet R)
    let surv : ℕ → ℝ := fun n => (∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    Tendsto (fun n : ℕ => surv n ^ ((1 : ℝ) / n)) atTop (𝓝 r) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n, c * r ^ n ≤ surv n) ∧
    (r = 0 → ∀ τ : G.Derivation R, DerivationLaw.height τ ≤ Fintype.card V) := by
  have h := tendsto_tsum_lt_height_rpow hQ ((Matrix.realRadius_lt_one_iff _).2 hsub) R
  rw [reachFinset_meanMatrix_eq_reachSet hpos R] at h
  refine ⟨h.1, h.2.1, fun hr τ => h.2.2 hr τ ?_⟩
  rw [Skeleton.weight_rowsLaw Q hQ]
  exact (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hpos τ)).ne'

end PricedGrammars.Skeleton

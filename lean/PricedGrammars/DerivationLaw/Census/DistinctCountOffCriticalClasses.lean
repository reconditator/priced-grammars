/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.DistinctCountPowerBounds
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.DerivationLaw.BranchingProcess.PointFloor
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.DerivationLaw.Moments.SizeMomentOffCriticalClasses

/-!
# The number of distinct derivations from a rule that reaches no critical class

Let `Q` be a proper law at which every derivation finishes, and draw `N` derivations from a rule
that reaches no critical class. The size of a derivation then has an exponential moment, and the
probability of a derivation is at least geometric in its size, so a powered sum of the derivation
law of some order below one is finite. The number of distinct derivations is at most `N^ρ` from some
`N` on, for one `ρ < 1`. The critical classes elsewhere in the grammar play no part: they may reach
each other, and there may be none.

## Main results

* `PricedGrammars.Skeleton.exists_tsum_rpow_ne_top_of_forall_not_reachable` — a finite powered sum
  of the derivation law of some order in `(0, 1)`.
* `PricedGrammars.Skeleton.exists_distinctCount_le_rpow_of_forall_not_reachable` — at most `N^ρ`
  distinct derivations, `ρ < 1`, in mean and almost surely, from some `N` on.
* `PricedGrammars.Skeleton.isLittleO_distinctCount_of_forall_not_reachable` — so
  `o(N / √(ln N))`, in mean and almost surely.

## Modeling decisions

* The law may give a production the probability zero; neither strict positivity nor a productive
  skeleton is assumed.
* The derivation law is `PricedGrammars.CriticalSize.derivPMFOfConsistent` at a proof that every
  rule finishes.
* A class of the mean matrix is critical when the block of the matrix on it has spectral radius one;
  "reaches" is by a path of positive length, so a rule of a critical class reaches that class.

## Scope

The exponent `ρ` is not computed. At a rule that reaches a critical class the order can be
`N / √(ln N)` (`PricedGrammars.Skeleton.exists_distinctCount_between_div_sqrt_log`).

## Tags

distinct count, powered sum, critical class, derivation law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Occupancy Filter Topology
open PricedGrammars.DepthTail
open scoped ENNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}
variable (hQ : G.IsProperLaw Q) (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)

/-- **A powered sum of order below one is finite below the critical classes.** Let `Q` be a proper
law at which every derivation finishes, and `R` a rule that reaches no critical class. There is
`β ∈ (0, 1)` with `Σ_τ P(τ)^β` finite, the sum over the derivations from `R`. -/
theorem exists_tsum_rpow_ne_top_of_forall_not_reachable {R : V}
    (hR : ¬ ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∑' τ, (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure {τ} ^ β ≠ ⊤ := by
  have hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1 :=
    ((forall_mass_rowsLaw_eq_one_iff_forall_branching hQ).1 hfin).1
  obtain ⟨z, hz, hfinite⟩ := exists_mgf_rowsLaw_ne_top_of_forall_not_reachable hQ hrad
  obtain ⟨δ, hδ, -, hδlo⟩ := exists_pow_nodeCount_le_prob hQ.1
  set q : ℝ := min δ (1 / 2)
  have hq : 0 < q := lt_min hδ (by norm_num)
  have hq1 : q < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlo : ∀ τ : G.Derivation R, τ.prob Q ≠ 0 → q ^ DerivationLaw.nodeCount τ ≤ τ.prob Q :=
    fun τ h => (pow_le_pow_left₀ hq.le (min_le_left _ _) _).trans (hδlo τ h)
  have hlq : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq hq1)
  have hlz : 0 < Real.log z := Real.log_pos hz
  set s : ℝ := min (Real.log z / -Real.log q) (1 / 2) with hs
  have hs0 : 0 < s := lt_min (div_pos hlz hlq) (by norm_num)
  have hs1 : s ≤ 1 / 2 := min_le_right _ _
  have hsz : s * -Real.log q ≤ Real.log z := by
    have := mul_le_mul_of_nonneg_right (min_le_left (Real.log z / -Real.log q) (1 / 2)) hlq.le
    rwa [div_mul_cancel₀ _ hlq.ne'] at this
  refine ⟨1 - s, by linarith, by linarith, ne_top_of_le_ne_top (hfinite R hR)
    (ENNReal.tsum_le_tsum fun τ => ?_)⟩
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
    CriticalSize.derivPMFOfConsistent_apply, weight_rowsLaw Q hQ]
  set n := DerivationLaw.nodeCount τ
  rcases eq_or_ne (τ.prob Q) 0 with h0 | h0
  · rw [h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by linarith)]
    exact zero_le
  have hp : 0 < τ.prob Q := (Derivation.prob_nonneg hQ.1 τ).lt_of_ne' h0
  rw [ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul hp.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_sub hp, Real.rpow_one, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  rw [← Real.rpow_neg hp.le]
  calc τ.prob Q ^ (-s) ≤ (q ^ n) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hq n) (hlo τ h0) (by linarith)
    _ = Real.exp (n * (s * -Real.log q)) := by
        rw [← Real.exp_log (Real.rpow_pos_of_pos (pow_pos hq n) (-s)),
          Real.log_rpow (pow_pos hq n), Real.log_pow]
        congr 1; ring
    _ ≤ Real.exp (n * Real.log z) := by gcongr
    _ = z ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

/-- **The number of distinct derivations below the critical classes.** Let `Q` be a proper law at
which every derivation finishes, and `R` a rule that reaches no critical class. There is `ρ < 1`
such that from some `N` on the number of distinct derivations among `N` independent draws from `R`
is at most `N^ρ`: in mean, and almost surely along one infinite sequence of draws. -/
theorem exists_distinctCount_le_rpow_of_forall_not_reachable {R : V}
    (hR : ¬ ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    ∃ ρ : ℝ, ρ < 1 ∧
      (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure) ≤ (N : ℝ) ^ ρ) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
        ∀ᶠ N : ℕ in atTop, distinctCountUpto N ω ≤ (N : ℝ) ^ ρ := by
  obtain ⟨β, h0, h1, hsum⟩ := exists_tsum_rpow_ne_top_of_forall_not_reachable hQ hfin hR
  exact ⟨(β + 1) / 2, by linarith,
    eventually_distinctCount_le_rpow_of_tsum_ne_top h0 h1.le hsum (by linarith)⟩

/-- **From a rule that reaches no critical class the order is smaller.** At a proper law at which
every derivation finishes, the number of distinct derivations among `N` independent draws from a
rule that reaches no critical class is `o(N / √(ln N))`, in mean and almost surely. -/
theorem isLittleO_distinctCount_of_forall_not_reachable {R : V}
    (hR : ¬ ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    (fun N : ℕ => ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure))
      =o[atTop] (fun N : ℕ => (N : ℝ) / √(Real.log N)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
      (fun N : ℕ => distinctCountUpto N ω) =o[atTop] (fun N : ℕ => (N : ℝ) / √(Real.log N)) := by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_distinctCount_le_rpow_of_forall_not_reachable hQ hfin hR
  have hpow : (fun N : ℕ => (N : ℝ) ^ ρ) =o[atTop] fun N : ℕ => (N : ℝ) / √(Real.log N) := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN h
      have hN' : (1 : ℝ) < N := by exact_mod_cast hN
      exact absurd h (div_pos (by linarith) (Real.sqrt_pos.2 (Real.log_pos hN'))).ne'
    · refine (tendsto_natCast_rpow_mul_log_rpow_div hρ (1 / 2)).congr fun N => ?_
      rw [← Real.sqrt_eq_rpow, div_div_eq_mul_div, mul_div_assoc]
  have hle : ∀ {g : ℕ → ℝ}, (∀ N, 0 ≤ g N) → (∀ᶠ N : ℕ in atTop, g N ≤ (N : ℝ) ^ ρ) →
      g =O[atTop] fun N : ℕ => (N : ℝ) ^ ρ := fun hg h =>
    Asymptotics.IsBigO.of_bound 1 (h.mono fun N hN => by
      rw [Real.norm_of_nonneg (hg N), Real.norm_of_nonneg (by positivity), one_mul]; exact hN)
  refine ⟨(hle (fun N => integral_nonneg fun ω => Nat.cast_nonneg _) h1).trans_isLittleO hpow, ?_⟩
  filter_upwards [h2] with ω hω
  exact (hle (fun N => distinctCountUpto_nonneg N ω) hω).trans_isLittleO hpow

end PricedGrammars.Skeleton

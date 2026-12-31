/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.KilledStripWalk
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.CoreRuleSetLocalRates
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.OneCounterStripKernel
import PricedGrammars.Countable.SuperharmonicFinishing

/-!
# Finishing of one-counter laws whose interior rows converge

The rows of a law on a one-counter pattern need not be the same at every interior level. If they
converge as the level grows, with no rate asked, and the limiting row has an exponential whose mean
is strictly below its value, `Σ_p q(p) Σ_{(j, ψ)} c_p(j, ψ) 𝔷^j v(ψ) < v(φ)` for some `𝔷 ≥ 1` and
`v > 0`, then the same exponential, at a slightly larger `𝔷`, is superharmonic at all high levels,
and, for a strictly positive law on a productive pattern with finitely many indices, the law
finishes iff every local rate is at most one. Productions may have any number of references, and
several rules may share a level.

## Main results

* `OneCounterPattern.isFinishing_iff_localRate_of_eventually_le` — the criterion at interior rows
  that depend on the level and whose exponential at some `𝔷 > 1` is superharmonic at high levels.
* `OneCounterPattern.isFinishing_iff_localRate_of_tendsto` — the criterion at interior rows that
  converge, from the strict inequality for the limiting row.

## Modeling decisions

* The law is any strictly positive law on the pattern; the interior list of productions is still
  the same at every interior level, and the limit is taken production by production.
* The limiting row `q` is a family of real numbers; that it is a probability row follows from the
  convergence and is not asked.

## Scope

* Where the inequality for the limiting row is an equality, only the first criterion applies, and it
  asks the inequality at the rows themselves.
* One `𝔷` serves all the indices.
* Failure to finish is not derived from the limiting row.

## Tags

one-counter pattern, finishing, asymptotically homogeneous, Lyapunov function, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology KilledStripWalk

namespace PricedGrammars

universe u v

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **The finishing criterion for interior rows with a superharmonic exponential at high levels**:
finite index set, productive pattern, strictly positive law, whose interior rows may depend on the
level. If some `𝔷 > 1` and `v > 0` have `Σ_p Q_n(p) Σ_{(j, ψ)} c_p(j, ψ) 𝔷^j v(ψ) ≤ v(φ)` at every
index and every high level `n`, the law finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_eventually_le [Finite Φ] (hG : (oneCounter O).Productive)
    {Q : (oneCounter O).ProperLaw} (hpos : IsPositiveLaw Q)
    {z : ℝ} (hz : 1 < z) {v : Φ → ℝ} (hv : ∀ φ, 0 < v φ)
    (h : ∀ᶠ i : ℕ in atTop, ∀ φ, expMean (fun φ p => (Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal) O.interiorMult Set.univ z v φ ≤ v φ) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  classical
  refine ⟨fun hfin R => localRate_le_one_of_extinctionVector_eq_one hG hpos (congrFun hfin R),
    fun hloc => ?_⟩
  have hz0 : 0 < z := zero_lt_one.trans hz
  -- the levels from which the exponential is superharmonic
  set row : ℕ → ∀ φ, O.InteriorProduction φ → ℝ := fun i φ p =>
    (Q.rows (i + O.nBd, φ) (O.interiorProd (Nat.le_add_left _ _) p)).toReal with hrow
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, N ≤ i → ∀ φ,
      expMean (row i) O.interiorMult Set.univ z v φ ≤ v φ := eventually_atTop.1 h
  have : Finite {R : ℕ × Φ | R.1 < N + O.nBd} := finite_setOf_fst_lt _
  refine (isFinishing_iff_localRate_of_superharmonic (fun _ => inferInstance) hG hpos
    {R : ℕ × Φ | R.1 < N + O.nBd} (W := fun R => ENNReal.ofReal (z ^ R.1 * v R.2))
    (fun R _ => (ENNReal.ofReal_pos.2 (mul_pos (pow_pos hz0 _) (hv _))).ne')
    (fun R _ => ENNReal.ofReal_ne_top) (fun r hr => ?_) fun R hR => ?_).2 fun R _ => hloc R
  · -- finite sublevel sets
    rcases isEmpty_or_nonempty Φ with hΦ | hΦ
    · exact Set.toFinite _
    obtain ⟨φ₀, h0⟩ := Finite.exists_min v
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (r.toReal / v φ₀) hz
    refine (finite_setOf_fst_lt (Φ := Φ) M).subset ?_
    rintro ⟨m, ψ⟩ ⟨-, hle⟩
    rw [ENNReal.ofReal_le_iff_le_toReal hr] at hle
    by_contra hm
    rw [div_lt_iff₀ (hv φ₀)] at hM
    exact absurd (hM.trans_le (mul_le_mul (pow_le_pow_right₀ hz.le (not_lt.1 hm)) (h0 ψ)
      (hv φ₀).le (pow_pos hz0 _).le)) (not_lt.2 hle)
  · -- one step at a high level
    obtain ⟨n, φ⟩ := R
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hR)
    refine (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le _ _) _ _).trans ?_
    have hn : O.nBd ≤ i + (N + O.nBd) := by omega
    have hwT : ∀ p, Q.rows (i + (N + O.nBd), φ) (O.interiorProd hn p) ≠ ⊤ := fun p =>
      (Q.productionLaw _).apply_ne_top _
    have hterm : ∀ (p : O.InteriorProduction φ), ∀ y ∈ (O.interiorMult φ p).support,
        (0 : ℝ) ≤ (O.interiorMult φ p y : ℝ) * (z ^ ((i + (N + O.nBd) : ℕ) + y.1 : ℤ) * v y.2) :=
      fun p y _ => mul_nonneg (Nat.cast_nonneg _) (mul_pos (zpow_pos hz0 _) (hv _)).le
    have h1 : ((oneCounter O).meanMatrix Q.rows • fun R : ℕ × Φ =>
        ENNReal.ofReal (z ^ R.1 * v R.2)) (i + (N + O.nBd), φ) =
        ENNReal.ofReal (∑ p, (Q.rows (i + (N + O.nBd), φ) (O.interiorProd hn p)).toReal *
          ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) *
            (z ^ ((i + (N + O.nBd) : ℕ) + y.1 : ℤ) * v y.2)) := by
      rw [meanMatrix_smul_apply, ← (O.interiorEquiv hn φ).tsum_eq, tsum_fintype,
        ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg (hterm p))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [interiorEquiv_apply, mult_interiorProd, O.sum_interiorMultAt hn,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hwT p),
        ENNReal.ofReal_sum_of_nonneg (hterm p)]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      have h4 : z ^ (((i + (N + O.nBd) : ℕ) : ℤ) + y.1).toNat =
          z ^ ((i + (N + O.nBd) : ℕ) + y.1 : ℤ) := by
        rw [← zpow_natCast, O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← h4]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := mul_le_mul_of_nonneg_left (hN (i + N) (Nat.le_add_left _ _) φ)
      (pow_pos hz0 (i + (N + O.nBd))).le
    refine le_trans (le_of_eq ?_) h2
    rw [expMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h3 : row (i + N) φ p =
        (Q.rows (i + (N + O.nBd), φ) (O.interiorProd hn p)).toReal := by
      have h4 : ∀ (m m' : ℕ) (hm : O.nBd ≤ m) (hm' : O.nBd ≤ m'), m = m' →
          Q.rows (m, φ) (O.interiorProd hm p) = Q.rows (m', φ) (O.interiorProd hm' p) := by
        rintro m _ hm hm' rfl
        rfl
      exact congrArg ENNReal.toReal (h4 _ _ _ _ (Nat.add_assoc _ _ _))
    rw [h3, mul_left_comm]
    simp only [Set.mem_univ, Finset.filter_true]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [zpow_add₀ hz0.ne', zpow_natCast]
    ring

/-- **The finishing criterion for interior rows that converge**: finite index set, productive
pattern, strictly positive law whose row at the interior level `i + n_∂` converges to `q` as
`i → ∞`. If some `𝔷 ≥ 1` and `v > 0` have `Σ_p q(p) Σ_{(j, ψ)} c_p(j, ψ) 𝔷^j v(ψ) < v(φ)` at every
index, the law finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_tendsto [Finite Φ] (hG : (oneCounter O).Productive)
    {Q : (oneCounter O).ProperLaw} (hpos : IsPositiveLaw Q)
    {q : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ φ p, Tendsto (fun i : ℕ => (Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal) atTop (𝓝 (q φ p)))
    {z : ℝ} (hz : 1 ≤ z) {v : Φ → ℝ} (hv : ∀ φ, 0 < v φ)
    (h : ∀ φ, expMean q O.interiorMult Set.univ z v φ < v φ) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  obtain ⟨z', hz', hz'q⟩ : ∃ z' : ℝ, 1 < z' ∧
      ∀ φ, expMean q O.interiorMult Set.univ z' v φ < v φ := by
    have hz0 : 0 < z := zero_lt_one.trans_le hz
    have h1 : ∀ φ, ∀ᶠ y in 𝓝 z, expMean q O.interiorMult Set.univ y v φ < v φ := fun φ => by
      have hc : ContinuousAt (fun y => expMean q O.interiorMult Set.univ y v φ) z := by
        unfold expMean
        refine tendsto_finsetSum _ fun p _ =>
          Tendsto.const_mul _ (tendsto_finsetSum _ fun y _ => ?_)
        exact ((continuousAt_zpow₀ z y.1 (Or.inl hz0.ne')).tendsto.mul_const _).const_mul _
      exact hc.eventually_lt_const (h φ)
    have h2 : ∀ᶠ y in 𝓝[>] z, ∀ φ, expMean q O.interiorMult Set.univ y v φ < v φ :=
      nhdsWithin_le_nhds (eventually_all.2 h1)
    obtain ⟨y, hy, hyz⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨y, hz.trans_lt hyz, hy⟩
  refine isFinishing_iff_localRate_of_eventually_le hG hpos hz' hv (eventually_all.2 fun φ => ?_)
  have h1 : Tendsto (fun i : ℕ => expMean (fun φ p => (Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal) O.interiorMult Set.univ z' v φ) atTop
      (𝓝 (expMean q O.interiorMult Set.univ z' v φ)) :=
    tendsto_finsetSum _ fun p _ => (hlim φ p).mul_const _
  exact (h1.eventually_lt_const (hz'q φ)).mono fun _ => le_of_lt

end OneCounterPattern

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.Subinvariant

/-!
# A return and a climb: (Dn) and boundedly many references per production without T1

The kernel `K(n, 0) = r`, `K(n, n+1) = c(n+1)/(n+3)` on `ℕ` (`r, c > 0`). From `0` the climb
`0 → 1 → ⋯ → k` has mean `a_k = c^k·2/((k+1)(k+2))`, so the first-return series at `0` is
`F(z) = Σ_k r a_k z^{k+1}`: finite and equal to `2r/c` at `z = 1/c`, infinite beyond, so its radius
is `1/c`. When `2r < c`, `F` stays below one at its radius: the convergence norm is `c` and `0` is
R-transient. Then no bounded eigenvector bounded below exists: unrolling the eigen-equation along
the climb gives `v(0) ≤ (2r/c)v(0) + 2 sup v/(N+1)` at every `N`.

The grammar `R_n → ⟨R_0⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ε` at `(1/5, (n+1)/(2(n+3)), rest)` has this
kernel at `r = 1/5`, `c = 1` as its mean matrix. It is strictly positive and irreducible, its
productions have at most two references, `ε` has probability at least `3/10`, and `R_0` is a hub at
one step (`M(R_n, R_0) = 1/5`, the Doeblin condition at the point mass at `R_0`); `F(1) = 2/5` at
the radius one, R-transient with local rate one, and T1 fails.

## Main definitions

* `CountableSkeleton.ReturnClimbWitness.returnClimbKernel` — the kernel.
* `CountableSkeleton.ReturnClimbWitness.climbMass` — the climb means `a_k`.
* `CountableSkeleton.ReturnClimbWitness.returnClimb`,
  `CountableSkeleton.ReturnClimbWitness.returnClimbRow`,
  `CountableSkeleton.ReturnClimbWitness.returnClimbLaw` — the grammar, its real rows, its law.

## Main results

* `CountableSkeleton.ReturnClimbWitness.coeff_succ_firstReturnSeries` — `f_{k+1} = r a_k`.
* `CountableSkeleton.ReturnClimbWitness.evalENNReal_firstReturnSeries_inv`,
  `CountableSkeleton.ReturnClimbWitness.radiusENNReal_firstReturnSeries` — `F(1/c) = 2r/c`, radius
  `1/c`.
* `CountableSkeleton.ReturnClimbWitness.convergenceNorm_eq_and_isRTransient` — at `2r < c`, the
  convergence norm is `c` and `0` is R-transient.
* `CountableSkeleton.ReturnClimbWitness.isEmpty_boundedPerronVector` — at `2r < c`, no bounded
  Perron vector.
* `CountableSkeleton.ReturnClimbWitness.meanMatrix_eq` — the grammar's mean matrix is the kernel at
  `(1/5, 1)`.
* `CountableSkeleton.ReturnClimbWitness.isHub`,
  `CountableSkeleton.ReturnClimbWitness.refsBoundedBy_two`,
  `CountableSkeleton.ReturnClimbWitness.hasFinishingFloor`,
  `CountableSkeleton.ReturnClimbWitness.isIrreducible_meanMatrix` — a hub at one step, at most
  two references per production, a finishing floor, irreducible.
* `CountableSkeleton.ReturnClimbWitness.firstReturnMass_eq`,
  `CountableSkeleton.ReturnClimbWitness.localRate_eq_one_and_isRTransient` — `F(1) = 2/5` at the
  radius one; `ρ_loc = 1`, R-transient, at every rule.
* `CountableSkeleton.ReturnClimbWitness.isEmpty_boundedPerronVector_returnClimbLaw`,
  `CountableSkeleton.ReturnClimbWitness.doeblin_boundedRefs_not_classT` — T1 fails; the
  conjunction.

## Modeling decisions

* The kernel is stated for real `r`, `c`, its entries read in `[0, ∞]` through `ENNReal.ofReal`,
  so that the grammar's mean matrix and other kernels of this shape are instances.

## Scope

The first-return series is evaluated at `1/c` and shown infinite beyond; it is not computed in
closed form elsewhere.

## Tags

witness, countable skeleton, first return, R-transient, Doeblin, Perron vector, class T
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReturnClimbWitness

/-! ### The kernel -/

/-- **The return-and-climb kernel** on `ℕ`: `K(n, 0) = r`, `K(n, n+1) = c(n+1)/(n+3)`. The entries
are read in `[0, ∞]`, `0` where the real number is negative. -/
def returnClimbKernel (r c : ℝ) : NonnegKernel ℕ := fun n j =>
  ENNReal.ofReal ((if j = 0 then r else 0) + (if j = n + 1 then c * (n + 1) / (n + 3) else 0))

/-- The mean of the climb `0 → 1 → ⋯ → k`: `c^k·2/((k+1)(k+2))`. -/
def climbMass (c : ℝ) (k : ℕ) : ℝ := c ^ k * (2 / ((k + 1) * (k + 2)))

theorem climbMass_zero (c : ℝ) : climbMass c 0 = 1 := by simp [climbMass]

theorem climbMass_succ (c : ℝ) (k : ℕ) :
    climbMass c (k + 1) = climbMass c k * (c * (k + 1) / (k + 3)) := by
  unfold climbMass
  push_cast
  field_simp
  ring

theorem climbMass_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ climbMass c k := by
  unfold climbMass; positivity

variable {r c : ℝ}

theorem returnClimbKernel_zero (n : ℕ) :
    returnClimbKernel r c n 0 = ENNReal.ofReal r := by
  simp [returnClimbKernel]

theorem returnClimbKernel_succ (n j : ℕ) :
    returnClimbKernel r c n (j + 1) =
      if j = n then ENNReal.ofReal (c * (n + 1) / (n + 3)) else 0 := by
  unfold returnClimbKernel
  by_cases h : j = n
  · subst h; simp
  · simp [h]

/-- The paths from `0` of length `k` avoiding `0` after the start: the climb to `k`. Here the kernel
is the return-and-climb kernel and `c ≥ 0`. -/
theorem taboo_pow_apply (hc : 0 ≤ c) (k j : ℕ) :
    ((returnClimbKernel r c).taboo {0} ^ k) 0 j =
      if j = k then ENNReal.ofReal (climbMass c k) else 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, climbMass_zero, ENNReal.ofReal_one]
    by_cases h : j = 0
    · subst h; simp
    · simp [NonnegKernel.one_apply, Ne.symm h, h]
  | succ k ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single k fun i hi => by
      rw [ih, if_neg hi, zero_mul], ih, if_pos rfl]
    rcases j with _ | j
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), mul_zero, if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (by simp), returnClimbKernel_succ]
    by_cases h : j = k
    · subst h
      rw [if_pos rfl, if_pos rfl, ← ENNReal.ofReal_mul (climbMass_nonneg hc _), climbMass_succ]
    · rw [if_neg h, if_neg (by omega), mul_zero]

/-- **The first-return coefficients at `0`**: `r·c^k·2/((k+1)(k+2))` at `k + 1`. Here the kernel is
the return-and-climb kernel and `c ≥ 0`. -/
theorem coeff_succ_firstReturnSeries (hc : 0 ≤ c) (k : ℕ) :
    coeff (k + 1) ((returnClimbKernel r c).firstReturnSeries 0) =
      ENNReal.ofReal (r * climbMass c k) := by
  rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
    NonnegKernel.mul_apply, tsum_eq_single k fun i hi => by
      rw [taboo_pow_apply hc, if_neg hi, zero_mul], taboo_pow_apply hc, if_pos rfl,
    returnClimbKernel_zero, ← ENNReal.ofReal_mul (climbMass_nonneg hc _), mul_comm]

/-! ### The telescoping sum -/

theorem sum_range_two_div (N : ℕ) :
    ∑ k ∈ Finset.range N, (2 / (((k : ℝ) + 1) * (k + 2))) = 2 - 2 / (N + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem hasSum_two_div : HasSum (fun k : ℕ => 2 / (((k : ℝ) + 1) * (k + 2))) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  simp_rw [sum_range_two_div]
  have : Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  simpa using tendsto_const_nhds.sub this

/-! ### The first-return series -/

/-- **The first-return series at `1/c`** is `2r/c`. Here the kernel is the return-and-climb kernel,
`r ≥ 0` and `c > 0`. -/
theorem evalENNReal_firstReturnSeries_inv (hr : 0 ≤ r) (hc : 0 < c) :
    evalENNReal ((returnClimbKernel r c).firstReturnSeries 0) (ENNReal.ofReal c⁻¹) =
      ENNReal.ofReal (2 * r / c) := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable,
    show coeff 0 ((returnClimbKernel r c).firstReturnSeries 0) = 0 from
      NonnegKernel.coeff_zero_firstPassageSeries _ _ _, zero_mul, zero_add]
  have hterm : ∀ k : ℕ, coeff (k + 1) ((returnClimbKernel r c).firstReturnSeries 0) *
      ENNReal.ofReal c⁻¹ ^ (k + 1) =
      ENNReal.ofReal (r / c * (2 / (((k : ℝ) + 1) * (k + 2)))) := fun k => by
    rw [coeff_succ_firstReturnSeries hc.le, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hr (climbMass_nonneg hc.le k))]
    congr 1
    unfold climbMass
    rw [pow_succ, inv_pow]
    field_simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (hasSum_two_div.summable.mul_left _), tsum_mul_left, hasSum_two_div.tsum_eq]
  congr 1
  ring

theorem coeff_firstReturnSeries_ne_top (hc : 0 ≤ c) (n : ℕ) :
    coeff n ((returnClimbKernel r c).firstReturnSeries 0) ≠ ⊤ := by
  rcases n with _ | k
  · rw [show coeff 0 ((returnClimbKernel r c).firstReturnSeries 0) = 0 from
      NonnegKernel.coeff_zero_firstPassageSeries _ _ _]
    exact ENNReal.zero_ne_top
  · rw [coeff_succ_firstReturnSeries hc]; exact ENNReal.ofReal_ne_top

/-- **Beyond `1/c` the first-return series is infinite.** Here the kernel is the return-and-climb
kernel and `r, c > 0`. -/
theorem evalENNReal_firstReturnSeries_eq_top (hr : 0 < r) (hc : 0 < c) {t : ℝ}
    (ht : c⁻¹ < t) :
    evalENNReal ((returnClimbKernel r c).firstReturnSeries 0) (ENNReal.ofReal t) = ⊤ := by
  have ht0 : 0 < t := (inv_pos.2 hc).trans ht
  have hct : 1 < c * t := by
    have h := ht
    rw [inv_lt_iff_one_lt_mul₀ hc] at h
    rwa [mul_comm] at h
  by_contra hne
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (by rwa [evalENNReal_apply] at hne)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 hct
  have hev : ∀ᶠ k : ℕ in atTop, ((k : ℝ) ^ 2 / (c * t) ^ k) ≤ r * t / 12 :=
    hlim.eventually (ge_mem_nhds (by positivity))
  have hge : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal 1 ≤
      coeff (k + 1) ((returnClimbKernel r c).firstReturnSeries 0) * ENNReal.ofReal t ^ (k + 1) := by
    filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    rw [coeff_succ_firstReturnSeries hc.le, ← ENNReal.ofReal_pow ht0.le,
      ← ENNReal.ofReal_mul (mul_nonneg hr.le (climbMass_nonneg hc.le k))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hpos : 0 < (c * t) ^ k := by positivity
    rw [div_le_iff₀ hpos] at hk
    unfold climbMass
    rw [pow_succ, mul_pow] at *
    have hden : ((k : ℝ) + 1) * (k + 2) ≤ 6 * k ^ 2 := by nlinarith
    rw [show r * (c ^ k * (2 / (((k : ℝ) + 1) * (k + 2)))) * (t ^ k * t) =
      r * t * 2 * (c ^ k * t ^ k) / ((k + 1) * (k + 2)) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h0' := (tendsto_add_atTop_iff_nat 1).2 h0
  obtain ⟨k, hk⟩ := (hge.and (h0'.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) <
    ENNReal.ofReal 1)))).exists
  exact absurd (hk.1.trans_lt hk.2) (lt_irrefl _)

/-- **The radius of the first-return series is `1/c`.** -/
theorem radiusENNReal_firstReturnSeries (hr : 0 < r) (hc : 0 < c) :
    ((returnClimbKernel r c).firstReturnSeries 0).radiusENNReal = ENNReal.ofReal c⁻¹ := by
  refine le_antisymm ?_ (PowerSeries.le_radiusENNReal_of_evalENNReal_ne_top
    (by rw [evalENNReal_firstReturnSeries_inv hr.le hc]; exact ENNReal.ofReal_ne_top))
  by_contra h
  push Not at h
  obtain ⟨z, hz1, hz2⟩ := exists_between h
  have hzt : z ≠ ⊤ := ne_top_of_lt hz2
  have ht : c⁻¹ < z.toReal := by
    rw [← ENNReal.ofReal_toReal hzt] at hz1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hz1
  have := PowerSeries.evalENNReal_ne_top_of_lt_radiusENNReal
    (coeff_firstReturnSeries_ne_top hc.le) hz2
  rw [← ENNReal.ofReal_toReal hzt, evalENNReal_firstReturnSeries_eq_top hr hc ht] at this
  exact this rfl

/-- **The convergence norm at `0` is `c`, and `0` is R-transient**, when `2r < c`: the first-return
series is `2r/c < 1` at its radius `1/c`. Here the kernel is the return-and-climb kernel and
`r, c > 0`. -/
theorem convergenceNorm_eq_and_isRTransient (hr : 0 < r) (hc : 0 < c) (h2 : 2 * r < c) :
    (returnClimbKernel r c).convergenceNorm 0 = ENNReal.ofReal c ∧
      (returnClimbKernel r c).IsRTransient 0 := by
  have hlt : evalENNReal ((returnClimbKernel r c).firstReturnSeries 0)
      ((returnClimbKernel r c).firstReturnSeries 0).radiusENNReal < 1 := by
    rw [radiusENNReal_firstReturnSeries hr hc, evalENNReal_firstReturnSeries_inv hr.le hc,
      ENNReal.ofReal_lt_one, div_lt_one hc]
    exact h2
  refine ⟨?_, NonnegKernel.isRTransient_of_evalENNReal_lt_one hlt⟩
  rw [NonnegKernel.convergenceNorm_eq_inv_radiusENNReal_of_evalENNReal_lt_one hlt,
    radiusENNReal_firstReturnSeries hr hc, ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hc), inv_inv]

/-! ### No bounded Perron vector -/

theorem returnClimbKernel_smul_apply (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (returnClimbKernel r c • y) n =
      ENNReal.ofReal r * y 0 + ENNReal.ofReal (c * (n + 1) / (n + 3)) * y (n + 1) := by
  rw [NonnegKernel.smul_apply]
  have h : ∀ j, returnClimbKernel r c n j * y j =
      (if j = 0 then ENNReal.ofReal r * y 0 else 0) +
        (if j = n + 1 then ENNReal.ofReal (c * (n + 1) / (n + 3)) * y (n + 1) else 0) := by
    intro j
    rcases j with _ | j
    · rw [returnClimbKernel_zero]; simp
    · rw [returnClimbKernel_succ]
      by_cases h : j = n
      · subst h; simp
      · simp [h]
  simp_rw [h]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

theorem climbMass_div_pow_le {ρ : ℝ} (hc : 0 < c) (hρ : c ≤ ρ) (k : ℕ) :
    climbMass c k / ρ ^ (k + 1) ≤ 2 / (((k : ℝ) + 1) * (k + 2)) / c := by
  have hρ0 : 0 < ρ := hc.trans_le hρ
  rw [div_le_div_iff₀ (by positivity) hc]
  unfold climbMass
  calc c ^ k * (2 / (((k : ℝ) + 1) * (k + 2))) * c = 2 / ((k + 1) * (k + 2)) * c ^ (k + 1) := by
        rw [pow_succ]; ring
    _ ≤ 2 / ((k + 1) * (k + 2)) * ρ ^ (k + 1) := by gcongr

theorem climbMass_div_pow_le' {ρ : ℝ} (hc : 0 < c) (hρ : c ≤ ρ) (N : ℕ) :
    climbMass c N / ρ ^ N ≤ 2 / ((N : ℝ) + 1) := by
  have hρ0 : 0 < ρ := hc.trans_le hρ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold climbMass
  have h1 : c ^ N ≤ ρ ^ N := pow_le_pow_left₀ hc.le hρ N
  have h2 : 2 / (((N : ℝ) + 1) * (N + 2)) * (N + 1) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc c ^ N * (2 / (((N : ℝ) + 1) * (N + 2))) * (N + 1)
      = 2 / ((N + 1) * (N + 2)) * (N + 1) * c ^ N := by ring
    _ ≤ 2 * ρ ^ N := by gcongr

/-- **T1 fails**: when `2r < c` the kernel has no bounded eigenvector bounded below. Unrolling the
eigen-equation from `0` along the climb, `v(0) = Σ_{k<N} r a_k ρ^{−(k+1)} v(0) + a_N ρ^{−N} v(N)`
with `a_k = c^k·2/((k+1)(k+2))`; the eigenvalue is at least the convergence norm `c`, so the sum is
at most `(2r/c)v(0)` and the remainder at most `2 sup v/(N+1)`. Here the kernel is the
return-and-climb kernel and `r, c > 0`. -/
theorem isEmpty_boundedPerronVector (hr : 0 < r) (hc : 0 < c) (h2 : 2 * r < c) :
    IsEmpty (returnClimbKernel r c).BoundedPerronVector := by
  refine ⟨fun P => ?_⟩
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  have heq : ∀ i, (returnClimbKernel r c • P.vec) i = P.radius * P.vec i :=
    fun i => congrFun P.eq i
  have hfin : ∀ i, P.vec i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.coe_ne_top (hb i)
  have hpos : ∀ i, P.vec i ≠ 0 := fun i => (lt_of_lt_of_le (ENNReal.coe_pos.2 ha0) (ha i)).ne'
  have hρc : ENNReal.ofReal c ≤ P.radius := by
    rw [← (convergenceNorm_eq_and_isRTransient hr hc h2).1]
    exact NonnegKernel.convergenceNorm_le_of_smul_le (le_of_eq P.eq) (hpos 0) (hfin 0)
  have hρ : P.radius ≠ ⊤ := by
    intro h
    have h1 := heq 0
    rw [h, ENNReal.top_mul (hpos 0), returnClimbKernel_smul_apply] at h1
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)⟩ h1
  set ρ := P.radius.toReal with hρdef
  set w : ℕ → ℝ := fun i => (P.vec i).toReal with hw
  have hcρ : c ≤ ρ := by
    have := ENNReal.toReal_mono hρ hρc
    rwa [ENNReal.toReal_ofReal hc.le] at this
  have hρ0 : 0 < ρ := hc.trans_le hcρ
  have es : ∀ n : ℕ, ρ * w n = r * w 0 + c * (n + 1) / (n + 3) * w (n + 1) := by
    intro n
    have h := congrArg ENNReal.toReal (heq n)
    rw [returnClimbKernel_smul_apply, ENNReal.toReal_add (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (hfin _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal (by positivity)] at h
    rw [hρdef, hw]
    linarith
  have wa : ∀ i, (a : ℝ) ≤ w i := fun i => by
    simpa using ENNReal.toReal_mono (hfin i) (ha i)
  have wb : ∀ i, w i ≤ b := fun i => by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hb i)
  have ha' : (0 : ℝ) < a := ha0
  have unroll : ∀ N : ℕ, w 0 = ∑ k ∈ Finset.range N, r * (climbMass c k / ρ ^ (k + 1)) * w 0 +
      climbMass c N / ρ ^ N * w N := by
    intro N
    induction N with
    | zero => simp [climbMass_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hN := es N
      have hwN : w N = (r * w 0 + c * (N + 1) / (N + 3) * w (N + 1)) / ρ := by
        rw [eq_div_iff hρ0.ne', mul_comm]; exact hN
      have key : climbMass c N / ρ ^ N * w N = r * (climbMass c N / ρ ^ (N + 1)) * w 0 +
          climbMass c (N + 1) / ρ ^ (N + 1) * w (N + 1) := by
        rw [hwN, climbMass_succ]
        field_simp
        ring
      linarith [ih, key]
  have hw0 : ∀ N : ℕ, w 0 ≤ 2 * r / c * w 0 + 2 * b / (N + 1) := by
    intro N
    have hsum : ∑ k ∈ Finset.range N, r * (climbMass c k / ρ ^ (k + 1)) * w 0 ≤
        r / c * w 0 * 2 := by
      calc ∑ k ∈ Finset.range N, r * (climbMass c k / ρ ^ (k + 1)) * w 0
          ≤ ∑ k ∈ Finset.range N, r / c * w 0 * (2 / (((k : ℝ) + 1) * (k + 2))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have := climbMass_div_pow_le hc hcρ k
            have hw0' : 0 ≤ w 0 := ha'.le.trans (wa 0)
            calc r * (climbMass c k / ρ ^ (k + 1)) * w 0
                ≤ r * (2 / (((k : ℝ) + 1) * (k + 2)) / c) * w 0 := by gcongr
              _ = r / c * w 0 * (2 / (((k : ℝ) + 1) * (k + 2))) := by ring
        _ = r / c * w 0 * (2 - 2 / (N + 1)) := by rw [← Finset.mul_sum, sum_range_two_div]
        _ ≤ r / c * w 0 * 2 := by
            have : 0 ≤ r / c * w 0 := by have := ha'.le.trans (wa 0); positivity
            have : (0 : ℝ) ≤ 2 / (N + 1) := by positivity
            nlinarith
    have hrem : climbMass c N / ρ ^ N * w N ≤ 2 / ((N : ℝ) + 1) * b :=
      mul_le_mul (climbMass_div_pow_le' hc hcρ N) (wb N) (ha'.le.trans (wa N)) (by positivity)
    have := unroll N
    calc w 0 = _ := this
      _ ≤ r / c * w 0 * 2 + 2 / ((N : ℝ) + 1) * b := add_le_add hsum hrem
      _ = 2 * r / c * w 0 + 2 * b / (N + 1) := by ring
  have hgap : 0 < (1 - 2 * r / c) * a := by
    have : 2 * r / c < 1 := by rw [div_lt_one hc]; exact h2
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * b / ((1 - 2 * r / c) * a))
  have hN' : 2 * (b : ℝ) / (N + 1) < (1 - 2 * r / c) * a := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hgap] at hN
    nlinarith
  have := hw0 N
  have h1 : 2 * r / c < 1 := by rw [div_lt_one hc]; exact h2
  nlinarith [wa 0]

/-! ### The grammar -/

/-- **The return and the climb**: rule `n` is `R_n`, with the productions `⟨R_0⟩`,
`⟨R_{n+1}⟩⟨R_{n+1}⟩` and `ε`. -/
abbrev returnClimb : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := ![Finsupp.single 0 1, Finsupp.single (n + 1) 2, 0]

/-- The real rows `(1/5, (n+1)/(2(n+3)), 4/5 − (n+1)/(2(n+3)))`. -/
def returnClimbRow (n : ℕ) : Fin 3 → ℝ :=
  ![1 / 5, (n + 1) / (2 * (n + 3)), 4 / 5 - (n + 1) / (2 * (n + 3))]

theorem half_climb_le (n : ℕ) : ((n : ℝ) + 1) / (2 * (n + 3)) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]; linarith

theorem returnClimbRow_pos (n : ℕ) (p : Fin 3) : 0 < returnClimbRow n p := by
  have h := half_climb_le n
  fin_cases p
  · change (0 : ℝ) < 1 / 5; norm_num
  · change (0 : ℝ) < (n + 1) / (2 * (n + 3)); positivity
  · change (0 : ℝ) < 4 / 5 - (n + 1) / (2 * (n + 3)); linarith

/-- **The law of the return-and-climb grammar**, with the rows `returnClimbRow`. -/
def returnClimbLaw : returnClimb.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (returnClimbRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (returnClimbRow_pos n p).le, Fin.sum_univ_three]
    change ENNReal.ofReal (1 / 5 + (n + 1) / (2 * (n + 3)) +
      (4 / 5 - (n + 1) / (2 * (n + 3)))) = 1
    norm_num)

theorem returnClimbLaw_rows (n : ℕ) (p : Fin 3) :
    returnClimbLaw.rows n p = ENNReal.ofReal (returnClimbRow n p) := rfl

/-- **Every production has positive probability.** Here the grammar is the return-and-climb grammar
with its law. -/
theorem isPositiveLaw_returnClimbLaw : IsPositiveLaw returnClimbLaw := fun n p =>
  ENNReal.ofReal_pos.2 (returnClimbRow_pos n p)

/-- **At most two references per production.** Here the grammar is the return-and-climb grammar. -/
theorem refsBoundedBy_two : returnClimb.RefsBoundedBy 2 := by
  intro n p
  change ((![Finsupp.single 0 1, Finsupp.single (n + 1) 2, 0] : Fin 3 → ℕ →₀ ℕ) p).degree ≤ 2
  fin_cases p <;> simp

/-- **The mean matrix is the return-and-climb kernel** at `r = 1/5`, `c = 1`. Here the grammar is
the return-and-climb grammar with its law. -/
theorem meanMatrix_eq :
    returnClimb.meanMatrix returnClimbLaw.rows = returnClimbKernel (1 / 5) 1 := by
  refine NonnegKernel.ext fun n j => ?_
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three, returnClimbLaw_rows,
    returnClimbLaw_rows, returnClimbLaw_rows]
  change ENNReal.ofReal (1 / 5) * ((Finsupp.single 0 1 j : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal ((n + 1) / (2 * (n + 3))) * ((Finsupp.single (n + 1) 2 j : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (4 / 5 - (n + 1) / (2 * (n + 3))) * (((0 : ℕ →₀ ℕ) j : ℕ) : ℝ≥0∞) = _
  rcases j with _ | j
  · rw [returnClimbKernel_zero]
    simp
  · rw [returnClimbKernel_succ]
    by_cases h : j = n
    · subst h
      rw [Finsupp.single_apply, if_neg (show (0 : ℕ) ≠ j + 1 by omega), Finsupp.single_eq_same,
        Finsupp.coe_zero, Pi.zero_apply]
      simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, Nat.cast_ofNat]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · simp [h]

/-- **A hub at one step** (the Doeblin condition at the point mass at `R_0`): `M(R_n, R_0) = 1/5` at
every rule. Here the grammar is the return-and-climb grammar with its law. -/
theorem isHub : returnClimb.IsHub returnClimbLaw.rows 1 0 (ENNReal.ofReal (1 / 5)) := by
  rw [IsHub, NonnegKernel.isDoeblin_pure_iff]
  refine ⟨le_rfl, by simp, fun i => ?_⟩
  rw [pow_one, meanMatrix_eq, returnClimbKernel_zero]

/-- **A finishing floor**: `ε` has probability at least `3/10` at every rule. Here the grammar is
the return-and-climb grammar with its law. -/
theorem hasFinishingFloor : returnClimb.HasFinishingFloor returnClimbLaw.rows := by
  refine ⟨1, ENNReal.ofReal (3 / 10), by simp, fun n => ?_⟩
  rw [heightMass_eq_iterate, Function.iterate_one, generatingMap_apply]
  refine le_trans ?_ (ENNReal.le_tsum (2 : Fin 3))
  change ENNReal.ofReal (3 / 10) ≤ ENNReal.ofReal (returnClimbRow n 2) *
    (0 : ℕ →₀ ℕ).prod (fun S k => (0 : ℕ → ℝ≥0∞) S ^ k)
  rw [Finsupp.prod_zero_index, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  change (3 / 10 : ℝ) ≤ 4 / 5 - (n + 1) / (2 * (n + 3))
  linarith [half_climb_le n]

theorem refs_zero (n : ℕ) : returnClimb.Refs n 0 := ⟨(0 : Fin 3), by simp⟩

theorem reach_zero (S : ℕ) : returnClimb.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact ih.tail ⟨(1 : Fin 3), by simp⟩

/-- **The mean matrix is irreducible.** Here the grammar is the return-and-climb grammar with its
law. -/
theorem isIrreducible_meanMatrix : (returnClimb.meanMatrix returnClimbLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_returnClimbLaw).2 fun R S =>
    Relation.TransGen.head' (refs_zero R) (reach_zero S)

/-- **The first-return mass at `R_0` is `2/5` at the radius `1` of the first-return series.** Here
the grammar is the return-and-climb grammar with its law. -/
theorem firstReturnMass_eq :
    ((returnClimb.meanMatrix returnClimbLaw.rows).firstReturnSeries 0).radiusENNReal = 1 ∧
      evalENNReal ((returnClimb.meanMatrix returnClimbLaw.rows).firstReturnSeries 0) 1 =
        ENNReal.ofReal (2 / 5) := by
  rw [meanMatrix_eq, radiusENNReal_firstReturnSeries (by norm_num) one_pos, inv_one,
    ENNReal.ofReal_one]
  refine ⟨rfl, ?_⟩
  have := evalENNReal_firstReturnSeries_inv (r := 1 / 5) (by norm_num) one_pos
  rw [inv_one, ENNReal.ofReal_one] at this
  rw [this]
  norm_num

/-- **R-transient, with local rate one**, at every rule. Here the grammar is the return-and-climb
grammar with its law. -/
theorem localRate_eq_one_and_isRTransient (R : ℕ) :
    returnClimb.localRate returnClimbLaw.rows R = 1 ∧
      (returnClimb.meanMatrix returnClimbLaw.rows).IsRTransient R := by
  have h := convergenceNorm_eq_and_isRTransient (r := 1 / 5) (c := 1) (by norm_num) one_pos
    (by norm_num)
  rw [← meanMatrix_eq, ENNReal.ofReal_one] at h
  refine ⟨?_, (NonnegKernel.IsIrreducible.isRTransient_iff isIrreducible_meanMatrix R 0).2 h.2⟩
  rw [localRate_eq, isIrreducible_meanMatrix.convergenceNorm_eq R 0, h.1]

/-- **T1 fails**: no bounded Perron vector. Here the grammar is the return-and-climb grammar with
its law. -/
theorem isEmpty_boundedPerronVector_returnClimbLaw :
    IsEmpty (returnClimb.meanMatrix returnClimbLaw.rows).BoundedPerronVector := by
  rw [meanMatrix_eq]
  exact isEmpty_boundedPerronVector (by norm_num) one_pos (by norm_num)

/-- **The Doeblin condition (Dn) and boundedly many references per production without T1**:
irreducible, a hub at one step (hence (Dn)), at most two references per production and a finishing
floor, but no bounded Perron vector. Here the grammar is the return-and-climb grammar with its law.
-/
theorem doeblin_boundedRefs_not_classT :
    (returnClimb.meanMatrix returnClimbLaw.rows).IsIrreducible ∧
      (returnClimb.meanMatrix returnClimbLaw.rows).IsDoeblin 1 (ENNReal.ofReal (1 / 5))
        (PMF.pure 0) ∧
      returnClimb.HasBoundedRefs ∧ returnClimb.HasFinishingFloor returnClimbLaw.rows ∧
      IsEmpty (returnClimb.meanMatrix returnClimbLaw.rows).BoundedPerronVector :=
  ⟨isIrreducible_meanMatrix, isHub, ⟨2, refsBoundedBy_two⟩, hasFinishingFloor,
    isEmpty_boundedPerronVector_returnClimbLaw⟩

/-- **The kernel is irreducible**: every state steps to `0`, and `0` climbs to every state. Here the
kernel is the return-and-climb kernel and `r, c > 0`. -/
theorem isIrreducible_returnClimbKernel (hr : 0 < r) (hc : 0 < c) :
    (returnClimbKernel r c).IsIrreducible := by
  have h0 : ∀ i, returnClimbKernel r c i 0 ≠ 0 := fun i => by
    rw [returnClimbKernel_zero]; exact (ENNReal.ofReal_pos.2 hr).ne'
  have hs : ∀ i, returnClimbKernel r c i (i + 1) ≠ 0 := fun i => by
    rw [returnClimbKernel_succ, if_pos rfl]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hreach : ∀ j, Relation.ReflTransGen (fun a b => returnClimbKernel r c a b ≠ 0) 0 j := by
    intro j
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih => exact ih.tail (hs j)
  exact fun i j => Relation.TransGen.head' (h0 i) (hreach j)

end ReturnClimbWitness

end CountableSkeleton

end PricedGrammars

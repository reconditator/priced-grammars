/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.ThirdDifferenceSeries
public import PricedGrammars.Countable.SolvedChargeAnalytic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.Constructions
import PricedGrammars.Countable.FinitelyManyRulesAboveOne
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.SolvedChargeComparison
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# A solved charge that is not analytic in the shares

A rule with infinitely many productions, each referencing the middle of a walk of its own. The walk
with parameter `N` has the rules `0, …, 2N`; a rule inside it references its two neighbours at the
unit charge with shares `(1 + t)/2` up and `(1 - t)/2` down; the two ends stop, at the charges `8N²`
and `4N²`. At `t = 0` the shares are a share profile, and so they are at every `t` in `(-1, 1)`. One
walk's solved charge is analytic in `t`, but it changes by a constant factor when `t` moves by a
multiple of `1/N`, and for walks whose lengths grow fast enough the solved charge of the first rule
is not analytic in `t` at zero.

## Main definitions

* `CountableSkeleton.LongWalksWitness.walk`, `CountableSkeleton.LongWalksWitness.walkCharge`,
  `CountableSkeleton.LongWalksWitness.walkShares` — one walk.
* `CountableSkeleton.LongWalksWitness.walks`, `CountableSkeleton.LongWalksWitness.walksCharge`,
  `CountableSkeleton.LongWalksWitness.walksShares` — the rule over the walks of lengths `2N_j`.
* `CountableSkeleton.LongWalksWitness.shareChange` — the relative change of the shares, `1` up, `-1`
  down.

## Main results

* `CountableSkeleton.LongWalksWitness.exists_not_analyticAt_chargedLfp` — the solved charge that is
  not analytic along a bounded change of the shares through share profiles, at a charge at least
  one, with at most one reference per production.
* `CountableSkeleton.LongWalksWitness.analyticAt_walkVoltage` — one walk is analytic.

## Modeling decisions

* The rules of a walk are all natural numbers, those from `2N` on stopping at the charge `4N²`.
* The quantity followed is the reciprocal `1/(1 + x)` of the solved charge through a production that
  references the rule, `x` its solved charge.

## Scope

The lengths are shown to exist and are not computed. The first rule has infinitely many productions;
`PricedGrammars.CountableSkeleton.WalkChainWitness` has the case of two productions at every rule.
The share profile here is not a bounded-charge one: at such a profile, under a charge floor, the
least fixed point at every rule is analytic in the shares
(`CountableSkeleton.analyticAt_chargedLfp_apply_of_mem_boundedChargeProfiles`).

## Tags

witness, countable skeleton, solved charge, share profile, real-analytic, walk
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LongWalksWitness

/-! ### One walk -/

/-- **The walk** with parameter `N`: a rule `i` strictly between `0` and `2N` references `i + 1` or
`i - 1`; every other rule stops. -/
abbrev walk (N : ℕ) : CountableSkeleton ℕ where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult i (b : Bool) :=
    if 0 < i ∧ i < 2 * N then Finsupp.single (if b then i + 1 else i - 1) 1 else 0

/-- The charge of the walk: one inside, `8N²` at the rule `0`, `4N²` from the rule `2N` on. -/
def walkCharge (N : ℕ) : ∀ i, (walk N).Production i → ℝ≥0 := fun i _ =>
  if 0 < i ∧ i < 2 * N then 1 else if i = 0 then 8 * (N : ℝ≥0) ^ 2 else 4 * (N : ℝ≥0) ^ 2

/-- The shares of the walk: `(1 + t)/2` up and `(1 - t)/2` down. A negative value is read as `0`. -/
def walkShares (N : ℕ) (t : ℝ) : ∀ i, (walk N).Production i → ℝ≥0∞ := fun _ (b : Bool) =>
  ENNReal.ofReal (if b then (1 + t) / 2 else (1 - t) / 2)

theorem tsum_production (N i : ℕ) (f : (walk N).Production i → ℝ≥0∞) :
    ∑' p, f p = f true + f false := by
  exact tsum_bool f |>.trans (add_comm _ _)

theorem ofReal_add_ofReal_eq_one {t : ℝ} (ht : |t| < 1) :
    ENNReal.ofReal ((1 + t) / 2) + ENNReal.ofReal ((1 - t) / 2) = 1 := by
  have := abs_lt.1 ht
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  congr 1
  ring

theorem isShareProfile_walkShares (N : ℕ) {t : ℝ} (ht : |t| < 1) :
    (walk N).IsShareProfile (walkShares N t) := by
  have := abs_lt.1 ht
  refine ⟨fun i b => ⟨ENNReal.ofReal_pos.2 ?_, ENNReal.ofReal_ne_top⟩, fun i => ?_⟩
  · split_ifs <;> linarith
  · rw [shareScale, tsum_production]
    simpa [walkShares] using ofReal_add_ofReal_eq_one ht

theorem one_le_walkCharge {N : ℕ} (hN : 1 ≤ N) (i : ℕ) (b : (walk N).Production i) :
    1 ≤ walkCharge N i b := by
  have h : (1 : ℝ≥0) ≤ (N : ℝ≥0) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  unfold walkCharge
  split_ifs
  · exact le_rfl
  · exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem hasChargeFloor_walkCharge {N : ℕ} (hN : 1 ≤ N) :
    (walk N).HasChargeFloor (walkCharge N) := ⟨1, one_pos, one_le_walkCharge hN⟩

theorem phi_inside {N i : ℕ} (hi : 0 < i ∧ i < 2 * N) (t : ℝ) (y : ℕ → ℝ≥0∞) :
    (walk N).chargedPhiAtShares (walkCharge N) (walkShares N t) y i =
      (ENNReal.ofReal ((1 + t) / 2) * (1 + y (i + 1))⁻¹ +
        ENNReal.ofReal ((1 - t) / 2) * (1 + y (i - 1))⁻¹)⁻¹ := by
  have h : ∀ b : Bool, (walk N).prodCharge (walkCharge N) y (R := i) b =
      1 + y (if b then i + 1 else i - 1) := fun b => by
    have hm : (walk N).mult i b = Finsupp.single (if b then i + 1 else i - 1) 1 := if_pos hi
    rw [prodCharge_eq_tsum, hm, tsum_eq_single (if b then i + 1 else i - 1) fun S hS => by
      rw [Finsupp.single_eq_of_ne hS, Nat.cast_zero, zero_mul]]
    simp [walkCharge, hi]
  rw [chargedPhiAtShares_apply, tsum_production, h, h]
  simp [walkShares, div_eq_mul_inv]

theorem phi_outside {N i : ℕ} (hi : ¬ (0 < i ∧ i < 2 * N)) {t : ℝ} (ht : |t| < 1)
    (y : ℕ → ℝ≥0∞) :
    (walk N).chargedPhiAtShares (walkCharge N) (walkShares N t) y i =
      if i = 0 then 8 * (N : ℝ≥0∞) ^ 2 else 4 * (N : ℝ≥0∞) ^ 2 := by
  set c : ℝ≥0∞ := if i = 0 then 8 * (N : ℝ≥0∞) ^ 2 else 4 * (N : ℝ≥0∞) ^ 2 with hc
  have h : ∀ b : Bool, (walk N).prodCharge (walkCharge N) y (R := i) b = c := fun b => by
    have hm : (walk N).mult i b = 0 := if_neg hi
    rw [prodCharge_eq_tsum, hm]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, tsum_zero, add_zero]
    rw [walkCharge, if_neg hi, hc]
    split_ifs <;> push_cast <;> rfl
  rw [chargedPhiAtShares_apply, tsum_production, h, h, ← ENNReal.add_div]
  have hs : walkShares N t i true + walkShares N t i false = 1 := by
    simpa [walkShares] using ofReal_add_ofReal_eq_one ht
  rw [hs, one_div, inv_inv]

/-- The solved charge of the walk. -/
def walkSolved (N : ℕ) (t : ℝ) : ℕ → ℝ≥0∞ :=
  (walk N).chargedLfp (walkCharge N) (walkShares N t)

theorem phi_walkSolved (N : ℕ) (t : ℝ) :
    (walk N).chargedPhiAtShares (walkCharge N) (walkShares N t) (walkSolved N t) =
      walkSolved N t := chargedPhiAtShares_chargedLfp _ _

theorem one_le_walkSolved {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : |t| < 1) (i : ℕ) :
    1 ≤ walkSolved N t i := by
  rw [← phi_walkSolved]
  refine le_chargedPhiAtShares_of_forall_le _ ((isShareProfile_walkShares N ht).2 i).le fun p => ?_
  exact le_trans (by exact_mod_cast one_le_walkCharge hN i p) (le_prodCharge _ _ p)

theorem productive_walk (N : ℕ) : (walk N).Productive := by
  intro i
  induction i with
  | zero => exact .step (G := walk N) false fun S hS => by simp at hS
  | succ i ih =>
    refine .step (G := walk N) false fun S hS => ?_
    by_cases hi : 0 < i + 1 ∧ i + 1 < 2 * N
    · have hm : (walk N).mult (i + 1) false = Finsupp.single i 1 := if_pos hi
      rw [hm, Finsupp.single_apply_ne_zero] at hS
      exact hS.1 ▸ ih
    · have hm : (walk N).mult (i + 1) false = 0 := if_neg hi
      rw [hm] at hS
      exact absurd rfl hS

theorem isSolvedCharge_walkSolved {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : |t| < 1) :
    (walk N).IsSolvedCharge (walkCharge N) (walkShares N t) (walkSolved N t) :=
  isSolvedCharge_chargedLfp (productive_walk N) (isShareProfile_walkShares N ht).1
    ((hasChargeFloor_walkCharge hN).hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile
      (isShareProfile_walkShares N ht))

theorem walkSolved_ne_top {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : |t| < 1) (i : ℕ) :
    walkSolved N t i ≠ ⊤ := (isSolvedCharge_walkSolved hN ht).ne_top i

theorem inv_one_add_ofReal_inv {a : ℝ} (ha : 0 < a) :
    (1 + ENNReal.ofReal a⁻¹)⁻¹ = ENNReal.ofReal (a / (1 + a)) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (inv_pos.2 ha).le,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp
  ring

theorem inv_one_add_mul_sq (c : ℕ) (N : ℕ) :
    (1 + (c : ℝ≥0∞) * (N : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (1 / (1 + c * (N : ℝ) ^ 2)) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add zero_le_one
    (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The mean of a function on the walk over the two neighbours. -/
def neighbourMean (t : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 + t) / 2 * w (i + 1) + (1 - t) / 2 * w (i - 1)

theorem neighbourMean_pos {t : ℝ} (ht : |t| < 1) {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i : ℕ) :
    0 < neighbourMean t w i := by
  have := abs_lt.1 ht
  exact add_pos (mul_pos (by linarith) (hw _)) (mul_pos (by linarith) (hw _))

theorem ofReal_neighbourMean {t : ℝ} (ht : |t| < 1) {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i : ℕ) :
    ENNReal.ofReal ((1 + t) / 2) * ENNReal.ofReal (w (i + 1)) +
      ENNReal.ofReal ((1 - t) / 2) * ENNReal.ofReal (w (i - 1)) =
        ENNReal.ofReal (neighbourMean t w i) := by
  have := abs_lt.1 ht
  rw [neighbourMean, ENNReal.ofReal_add (mul_nonneg (by linarith) (hw _).le)
    (mul_nonneg (by linarith) (hw _).le), ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_mul (by linarith)]

/-- The vector on the walk whose value inside is the reciprocal of the mean of `w` over the
neighbours, `0` where that mean is not positive; outside it is `8N²` at `0` and `4N²` from `2N` on.
-/
def reciprocalMean (N : ℕ) (t : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ≥0∞ :=
  if 0 < i ∧ i < 2 * N then ENNReal.ofReal (neighbourMean t w i)⁻¹
  else if i = 0 then 8 * (N : ℝ≥0∞) ^ 2 else 4 * (N : ℝ≥0∞) ^ 2

theorem reciprocalMean_inside {N i : ℕ} (hi : 0 < i ∧ i < 2 * N) (t : ℝ) (w : ℕ → ℝ) :
    reciprocalMean N t w i = ENNReal.ofReal (neighbourMean t w i)⁻¹ := if_pos hi

theorem reciprocalMean_outside {N i : ℕ} (hi : ¬ (0 < i ∧ i < 2 * N)) (t : ℝ) (w : ℕ → ℝ) :
    reciprocalMean N t w i = if i = 0 then 8 * (N : ℝ≥0∞) ^ 2 else 4 * (N : ℝ≥0∞) ^ 2 := if_neg hi

/-- **Comparison from below**: a positive function `w` at most the reciprocals at the ends and with
`w ≤ a/(1 + a)` inside, `a` its mean over the neighbours, lies below the reciprocal `1/(1 + x)`, `x`
the walk's solved charge. Here `|t| < 1`. -/
theorem ofReal_le_inv_one_add_walkSolved {N : ℕ} {t : ℝ} (ht : |t| < 1) {w : ℕ → ℝ}
    (hw : ∀ i, 0 < w i) (h0 : w 0 ≤ 1 / (1 + 8 * (N : ℝ) ^ 2))
    (h1 : ∀ i, 2 * N ≤ i → w i ≤ 1 / (1 + 4 * (N : ℝ) ^ 2))
    (h2 : ∀ i, 0 < i → i < 2 * N → w i ≤ neighbourMean t w i / (1 + neighbourMean t w i)) (i : ℕ) :
    ENNReal.ofReal (w i) ≤ (1 + walkSolved N t i)⁻¹ := by
  have hy : ∀ j, ENNReal.ofReal (w j) ≤ (1 + reciprocalMean N t w j)⁻¹ := fun j => by
    unfold reciprocalMean
    split_ifs with hj hj0
    · rw [inv_one_add_ofReal_inv (neighbourMean_pos ht hw j)]
      exact ENNReal.ofReal_le_ofReal (h2 j hj.1 hj.2)
    · subst hj0
      exact (ENNReal.ofReal_le_ofReal h0).trans_eq (inv_one_add_mul_sq 8 N).symm
    · exact (ENNReal.ofReal_le_ofReal (h1 j (by omega))).trans_eq (inv_one_add_mul_sq 4 N).symm
  have hs : (walk N).IsSupersolution (walkCharge N) (walkShares N t) (reciprocalMean N t w) := by
    intro j
    by_cases hj : 0 < j ∧ j < 2 * N
    · rw [phi_inside hj, reciprocalMean_inside hj,
        ENNReal.ofReal_inv_of_pos (neighbourMean_pos ht hw j), ENNReal.inv_le_inv,
        ← ofReal_neighbourMean ht hw]
      exact add_le_add (mul_le_mul' le_rfl (hy _)) (mul_le_mul' le_rfl (hy _))
    · rw [phi_outside hj ht, reciprocalMean_outside hj]
  refine (hy i).trans (ENNReal.inv_le_inv.2 (add_le_add le_rfl ?_))
  exact chargedLfp_le_of_isSupersolution hs i

/-- **Comparison from above**: a function `u` bounded away from zero, at least the reciprocals at
the ends and at least its mean over the neighbours inside, lies above the reciprocal `1/(1 + x)`,
`x` the walk's solved charge. Here `1 ≤ N` and `|t| < 1`. -/
theorem inv_one_add_walkSolved_le_ofReal {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : |t| < 1) {u : ℕ → ℝ}
    {l : ℝ} (hl : 0 < l) (hu : ∀ i, l ≤ u i) (h0 : 1 / (1 + 8 * (N : ℝ) ^ 2) ≤ u 0)
    (h1 : ∀ i, 2 * N ≤ i → 1 / (1 + 4 * (N : ℝ) ^ 2) ≤ u i)
    (h2 : ∀ i, 0 < i → i < 2 * N → neighbourMean t u i ≤ u i) (i : ℕ) :
    (1 + walkSolved N t i)⁻¹ ≤ ENNReal.ofReal (u i) := by
  have hu0 : ∀ i, 0 < u i := fun i => hl.trans_le (hu i)
  have ht' := abs_lt.1 ht
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : ∀ j, (1 + reciprocalMean N t u j)⁻¹ ≤ ENNReal.ofReal (u j) := fun j => by
    unfold reciprocalMean
    split_ifs with hj hj0
    · have hp := neighbourMean_pos ht hu0 j
      rw [inv_one_add_ofReal_inv hp]
      refine ENNReal.ofReal_le_ofReal ((div_le_self hp.le (by linarith)).trans (h2 j hj.1 hj.2))
    · subst hj0
      exact (inv_one_add_mul_sq 8 N).trans_le (ENNReal.ofReal_le_ofReal h0)
    · exact (inv_one_add_mul_sq 4 N).trans_le (ENNReal.ofReal_le_ofReal (h1 j (by omega)))
  have hsub : (walk N).IsSubsolution (walkCharge N) (walkShares N t) (reciprocalMean N t u) := by
    intro j
    by_cases hj : 0 < j ∧ j < 2 * N
    · rw [phi_inside hj, reciprocalMean_inside hj,
        ENNReal.ofReal_inv_of_pos (neighbourMean_pos ht hu0 j), ENNReal.inv_le_inv,
        ← ofReal_neighbourMean ht hu0]
      exact add_le_add (mul_le_mul' le_rfl (hz _)) (mul_le_mul' le_rfl (hz _))
    · rw [phi_outside hj ht, reciprocalMean_outside hj]
  -- a finite supersolution above it
  set M : ℝ≥0 := Real.toNNReal l⁻¹ + 8 * (N : ℝ≥0) ^ 2 with hM
  have hM1 : 1 ≤ M := by
    have h : (1 : ℝ≥0) ≤ (N : ℝ≥0) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
    calc (1 : ℝ≥0) ≤ (N : ℝ≥0) ^ 2 := h
      _ ≤ 8 * (N : ℝ≥0) ^ 2 := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ M := le_add_self
  have hzM : ∀ j, reciprocalMean N t u j ≤ M := fun j => by
    rw [hM]
    push_cast
    unfold reciprocalMean
    split_ifs with hj hj0
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      refine inv_anti₀ hl ?_
      calc l = (1 + t) / 2 * l + (1 - t) / 2 * l := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hu _) (by linarith))
          (mul_le_mul_of_nonneg_left (hu _) (by linarith))
    · exact le_add_self
    · refine le_trans (mul_le_mul' ?_ le_rfl) le_add_self
      norm_num
  have hsolved := walkSolved_ne_top hN ht
  have hsup : (walk N).IsSupersolution (walkCharge N) (walkShares N t)
      fun j => (M : ℝ≥0∞) * walkSolved N t j := fun j =>
    (chargedPhiAtShares_mul_le hM1 (walkSolved N t) j).trans_eq (by rw [phi_walkSolved])
  have hle := le_chargedLfp_of_isSubsolution (hasChargeFloor_walkCharge hN)
    (fun j => ((isShareProfile_walkShares N ht).2 j).le) hsub (fun j => ?_) hsup
    (fun j => (hzM j).trans (le_mul_of_one_le_right zero_le (one_le_walkSolved hN ht j)))
    (fun j => ENNReal.mul_ne_top ENNReal.coe_ne_top (hsolved j))
  · exact (ENNReal.inv_le_inv.2 (add_le_add le_rfl (hle i))).trans (hz i)
  · unfold reciprocalMean
    split_ifs
    · exact ENNReal.ofReal_pos.2 (inv_pos.2 (neighbourMean_pos ht hu0 j))
    · have : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      positivity
    · have : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      positivity

/-! ### The middle of the walk -/

/-- **The voltage at the middle of the walk**: `1/(1 + x)`, `x` the solved charge of the rule `N`;
zero for `N = 0`. -/
def walkVoltage (N : ℕ) (t : ℝ) : ℝ :=
  if 1 ≤ N then ((1 + walkSolved N t N)⁻¹).toReal else 0

theorem walkVoltage_nonneg (N : ℕ) (t : ℝ) : 0 ≤ walkVoltage N t := by
  unfold walkVoltage
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem walkVoltage_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : |t| < 1) :
    walkVoltage N t ≤ gapValue N := by
  have hv := gapValue_pos N
  have h := inv_one_add_walkSolved_le_ofReal hN ht (u := fun _ => gapValue N) hv
    (fun _ => le_rfl) (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (N : ℝ)]))
    (fun _ _ => le_rfl) (fun i _ _ => by unfold neighbourMean; linarith) N
  rw [walkVoltage, if_pos hN]
  exact ENNReal.toReal_le_of_le_ofReal hv.le h

theorem walkVoltage_zero_le {N : ℕ} (hN : 1 ≤ N) : walkVoltage N 0 ≤ 4 / 5 * gapValue N := by
  have hv := gapValue_pos N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set u : ℕ → ℝ := fun i => gapValue N * (3 / 5 + ((min i (2 * N) : ℕ) : ℝ) / (5 * N)) with hu
  have h := inv_one_add_walkSolved_le_ofReal hN (t := 0) (by simp) (u := u)
    (l := gapValue N * (3 / 5)) (by positivity) (fun i => by
      rw [hu]
      dsimp only
      gcongr
      exact le_add_of_nonneg_right (by positivity)) (by
      have e : u 0 = 3 / 5 * (1 / (1 + 4 * (N : ℝ) ^ 2)) := by simp [hu, gapValue, mul_comm]
      rw [e, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith) (fun i hi => by
      have e : u i = gapValue N := by
        rw [hu]
        dsimp only
        rw [min_eq_right hi]
        push_cast
        field_simp
        norm_num
      rw [e]
      exact le_rfl) (fun i h0 h1 => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [neighbourMean, hu]
      dsimp only
      rw [Nat.add_sub_cancel, min_eq_left (by omega : k + 1 + 1 ≤ 2 * N),
        min_eq_left (by omega : k ≤ 2 * N), min_eq_left (by omega : k + 1 ≤ 2 * N)]
      push_cast
      refine le_of_eq ?_
      field_simp
      ring) N
  have e : u N = 4 / 5 * gapValue N := by
    rw [hu]
    dsimp only
    rw [min_eq_left (by omega : N ≤ 2 * N)]
    field_simp
    norm_num
  rw [e] at h
  rw [walkVoltage, if_pos hN]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- **A tilted walk reaches its upper end**: at `31/N ≤ t < 1`, with `1 ≤ N`, the voltage at the
middle is at least `31/32` of `1/(1 + 4N²)`, the reciprocal at the far end. -/
theorem le_walkVoltage {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (h31 : 31 / (N : ℝ) ≤ t) (ht : t < 1) :
    31 / 32 * gapValue N ≤ walkVoltage N t := by
  have hv := gapValue_pos N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) h31
  have hNt : 31 ≤ t * N := (div_le_iff₀ hN0).1 h31
  have habs : |t| < 1 := by rwa [abs_of_pos ht0]
  set f : ℕ → ℝ := fun i => 1 - 1 / 2 * (1 - t) ^ i - 1 / 32 + (i : ℝ) / (64 * N) with hf
  have hρ0 : 0 ≤ 1 - t := by linarith
  have hρ1 : 1 - t ≤ 1 := by linarith
  have hpow0 : ∀ i, 0 ≤ (1 - t) ^ i := fun i => pow_nonneg hρ0 i
  have hpow1 : ∀ i, (1 - t) ^ i ≤ 1 := fun i => pow_le_one₀ hρ0 hρ1
  have hlin : ∀ i, i ≤ 2 * N → (i : ℝ) / (64 * N) ≤ 1 / 32 := fun i hi => by
    have : (i : ℝ) ≤ 2 * N := by exact_mod_cast hi
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlin0 : ∀ i : ℕ, 0 ≤ (i : ℝ) / (64 * N) := fun i => by positivity
  have hfle : ∀ i, i ≤ 2 * N → f i ≤ 1 := fun i hi => by
    have := hlin i hi
    have := hpow0 i
    rw [hf]
    dsimp only
    linarith
  have hfpos : ∀ i, 0 < f i := fun i => by
    have := hlin0 i
    have := hpow1 i
    rw [hf]
    dsimp only
    linarith
  set w : ℕ → ℝ := fun i => gapValue N * f (min i (2 * N)) with hw
  have h := ofReal_le_inv_one_add_walkSolved habs (w := w) (fun i => mul_pos hv (hfpos _)) (by
      have e : w 0 = 15 / 32 * (1 / (1 + 4 * (N : ℝ) ^ 2)) := by
        rw [hw]
        dsimp only
        rw [Nat.zero_min, hf, gapValue]
        norm_num
        ring
      rw [e, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith) (fun i _ => mul_le_of_le_one_right hv.le (hfle _ (min_le_right _ _)))
    (fun i h0 h1 => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have e1 : w (k + 1) = gapValue N * f (k + 1) := by
        rw [hw]; dsimp only; rw [min_eq_left (by omega : k + 1 ≤ 2 * N)]
      have e2 : w (k + 1 + 1) = gapValue N * f (k + 1 + 1) := by
        rw [hw]; dsimp only; rw [min_eq_left (by omega : k + 1 + 1 ≤ 2 * N)]
      have e0 : w k = gapValue N * f k := by
        rw [hw]; dsimp only; rw [min_eq_left (by omega : k ≤ 2 * N)]
      have ha : neighbourMean t w (k + 1) = gapValue N *
          (f (k + 1) + t ^ 2 / 4 * (1 - t) ^ (k + 1) + t / (64 * N)) := by
        rw [neighbourMean, Nat.add_sub_cancel, e2, e0, hf]
        dsimp only
        rw [pow_succ (1 - t) (k + 1), pow_succ (1 - t) k]
        push_cast
        field_simp
        ring
      have hale : neighbourMean t w (k + 1) ≤ gapValue N := by
        rw [neighbourMean, Nat.add_sub_cancel, e2, e0]
        have k1 := mul_le_of_le_one_right hv.le (hfle (k + 1 + 1) (by omega))
        have k0 := mul_le_of_le_one_right hv.le (hfle k (by omega))
        calc _ ≤ (1 + t) / 2 * gapValue N + (1 - t) / 2 * gapValue N :=
              add_le_add (mul_le_mul_of_nonneg_left k1 (by linarith))
                (mul_le_mul_of_nonneg_left k0 (by linarith))
          _ = _ := by ring
      have hwle : w (k + 1) ≤ gapValue N := by
        rw [e1]
        exact mul_le_of_le_one_right hv.le (hfle _ (by omega))
      have hw0 : 0 < w (k + 1) := by rw [e1]; exact mul_pos hv (hfpos _)
      have hgap : gapValue N ≤ t / (64 * N) := by
        rw [gapValue, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 31 * (N : ℝ) ≤ t * N ^ 2 := by nlinarith
        nlinarith
      have hinc : w (k + 1) + gapValue N * (t / (64 * N)) ≤ neighbourMean t w (k + 1) := by
        rw [ha, e1, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hv.le
        have : 0 ≤ t ^ 2 / 4 * (1 - t) ^ (k + 1) := mul_nonneg (by positivity) (hpow0 _)
        linarith
      have hapos : 0 < neighbourMean t w (k + 1) := lt_of_lt_of_le (by positivity) hinc
      rw [le_div_iff₀ (by linarith), mul_add, mul_one]
      have k3 : w (k + 1) * neighbourMean t w (k + 1) ≤ gapValue N * gapValue N :=
        mul_le_mul hwle hale hapos.le hv.le
      have k4 : gapValue N * gapValue N ≤ gapValue N * (t / (64 * N)) :=
        mul_le_mul_of_nonneg_left hgap hv.le
      linarith) N
  have hρN : (1 - t) ^ N ≤ 1 / 32 := by
    have k1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ t by linarith) N
    have k2 : (1 - t) ^ N * (1 + t) ^ N ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hρ0 (by linarith)) (by nlinarith)
    have k3 : 32 ≤ (1 + t) ^ N := by nlinarith
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [hpow0 N]
  have hfin : 31 / 32 * gapValue N ≤ w N := by
    rw [hw]
    dsimp only
    rw [min_eq_left (by omega : N ≤ 2 * N), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hv.le
    have : (N : ℝ) / (64 * N) = 1 / 64 := by field_simp
    rw [hf]
    dsimp only
    linarith
  rw [walkVoltage, if_pos hN]
  refine hfin.trans ((ENNReal.ofReal_le_iff_le_toReal ?_).1 h)
  exact ENNReal.inv_ne_top.2 (by simp)

/-! ### One walk is analytic -/

/-- **The relative change of the shares of a walk**: `1` up and `-1` down. -/
def walkShareChange (N : ℕ) : lp (fun _ : Σ i, (walk N).Production i => ℝ) ∞ :=
  ⟨fun q => if (q.2 : Bool) then 1 else -1, memℓp_infty ⟨1, by
    rintro _ ⟨q, rfl⟩
    dsimp only
    split_ifs <;> simp⟩⟩

theorem walkShares_eq_scaledShares (N : ℕ) (t : ℝ) :
    walkShares N t = scaledShares (walkShares N 0) (t • walkShareChange N) := by
  funext i b
  change ENNReal.ofReal _ = ENNReal.ofReal _ *
    ENNReal.ofReal (1 + t * (if (b : Bool) then (1 : ℝ) else -1))
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · simp only [if_true]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

theorem walkShares_mem_boundedChargeProfiles {N : ℕ} (hN : 1 ≤ N) :
    walkShares N 0 ∈ (walk N).boundedChargeProfiles (walkCharge N) := by
  refine ⟨isShareProfile_walkShares N (by simp), ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set v : ℝ := 1 / (1 + 8 * (N : ℝ) ^ 2) with hv
  have hv0 : 0 < v := by positivity
  have hvN : v * (N : ℝ) ^ 2 ≤ 1 / 8 := by
    rw [hv, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  set w : ℕ → ℝ := fun i =>
    v * (1 - v * ((N : ℝ) ^ 2 - (((min i (2 * N) : ℕ) : ℝ) - N) ^ 2)) with hw
  have hsq : ∀ i, (((min i (2 * N) : ℕ) : ℝ) - N) ^ 2 ≤ (N : ℝ) ^ 2 := fun i => by
    have h1 : ((min i (2 * N) : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast min_le_right i (2 * N)
    have h2 : (0 : ℝ) ≤ ((min i (2 * N) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hwlow : ∀ i, 7 / 8 * v ≤ w i := fun i => by
    rw [hw]
    dsimp only
    rw [mul_comm (7 / 8 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hv0.le
    nlinarith [mul_nonneg hv0.le (sq_nonneg (((min i (2 * N) : ℕ) : ℝ) - N))]
  have hwle : ∀ i, w i ≤ v := fun i =>
    mul_le_of_le_one_right hv0.le (by nlinarith [mul_nonneg hv0.le (sub_nonneg.2 (hsq i))])
  have h := ofReal_le_inv_one_add_walkSolved (t := 0) (by simp) (w := w)
    (fun i => lt_of_lt_of_le (by positivity) (hwlow i)) (hwle 0)
    (fun i _ => (hwle i).trans (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [sq_nonneg (N : ℝ)]))) (fun i h0 h1 => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have ha : neighbourMean 0 w (k + 1) = w (k + 1) + v ^ 2 := by
        rw [neighbourMean, Nat.add_sub_cancel, hw]
        dsimp only
        rw [min_eq_left (by omega : k + 1 + 1 ≤ 2 * N), min_eq_left (by omega : k ≤ 2 * N),
          min_eq_left (by omega : k + 1 ≤ 2 * N)]
        push_cast
        ring
      have hale : neighbourMean 0 w (k + 1) ≤ v := by
        rw [neighbourMean]
        linarith [hwle (k + 1 + 1), hwle (k + 1 - 1)]
      have hw0 : 0 < w (k + 1) := lt_of_lt_of_le (by positivity) (hwlow _)
      have hap : 0 < neighbourMean 0 w (k + 1) := by rw [ha]; positivity
      rw [le_div_iff₀ (by linarith), mul_add, mul_one]
      have := mul_le_mul (hwle (k + 1)) hale hap.le hv0.le
      nlinarith)
  refine lt_of_le_of_lt (iSup_le fun i => ?_)
    (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (show 0 < 7 / 8 * v by positivity)))
  have h1 := (ENNReal.ofReal_le_ofReal (hwlow i)).trans (h i)
  exact le_add_self.trans (ENNReal.le_inv_iff_le_inv.1 h1)

/-- **One walk is analytic**: the voltage at its middle is a real-analytic function of the change
`t` of the shares, at zero. -/
theorem analyticAt_walkVoltage (N : ℕ) : AnalyticAt ℝ (walkVoltage N) 0 := by
  by_cases hN : 1 ≤ N
  · have h1 := (analyticAt_chargedLfp_apply_of_mem_boundedChargeProfiles
      (hasChargeFloor_walkCharge hN) (walkShares_mem_boundedChargeProfiles hN) N).1
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((0 : lp (fun _ : Σ i, (walk N).Production i => ℝ) ∞),
        t • walkShareChange N)) 0 := analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
    have h3 := AnalyticAt.comp_of_eq h1 h2 (by rw [zero_smul]; rfl)
    have h4 : AnalyticAt ℝ (fun t : ℝ => (1 + (walkSolved N t N).toReal)⁻¹) 0 := by
      refine AnalyticAt.inv (analyticAt_const.add (h3.congr ?_)) (by positivity)
      refine Eventually.of_forall fun t => ?_
      have hc : scaledCharge (walkCharge N)
          (0 : lp (fun _ : Σ i, (walk N).Production i => ℝ) ∞) = walkCharge N := by
        funext i b
        simp [scaledCharge]
      change ((walk N).chargedLfp (scaledCharge (walkCharge N) _)
        (scaledShares (walkShares N 0) (t • walkShareChange N)) N).toReal = _
      rw [hc, ← walkShares_eq_scaledShares]
      rfl
    refine h4.congr ?_
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (gt_mem_nhds one_pos)] with t ht
    rw [walkVoltage, if_pos hN, ENNReal.toReal_inv,
      ENNReal.toReal_add ENNReal.one_ne_top (walkSolved_ne_top hN ht N), ENNReal.toReal_one]
  · have : walkVoltage N = fun _ => 0 := funext fun t => if_neg hN
    rw [this]
    exact analyticAt_const

/-! ### The rule over the walks -/

/-- **The rule over the walks**: the rule `none` has the productions `j = 0, 1, …`, the `j`-th
referencing the middle `N_j` of the `j`-th walk; the rule `some (j, i)` is the rule `i` of the walk
with parameter `N_j`. -/
abbrev walks (N : ℕ → ℕ) : CountableSkeleton (Option (ℕ × ℕ)) where
  Production R := match R with
    | none => ℕ
    | some _ => Bool
  countable R := match R with
    | none => inferInstanceAs (Countable ℕ)
    | some _ => inferInstanceAs (Countable Bool)
  nonempty R := match R with
    | none => inferInstanceAs (Nonempty ℕ)
    | some _ => inferInstanceAs (Nonempty Bool)
  mult R := match R with
    | none => fun j : ℕ => Finsupp.single (some (j, N j)) 1
    | some (j, i) => fun b : Bool => if 0 < i ∧ i < 2 * N j then
        Finsupp.single (some (j, if b then i + 1 else i - 1)) 1 else 0

/-- The charge over the walks: one at `none`, and each walk's own. -/
def walksCharge (N : ℕ → ℕ) : ∀ R, (walks N).Production R → ℝ≥0
  | none, _ => 1
  | some (j, i), b => walkCharge (N j) i b

/-- The shares over the walks: `2^{-(j+1)}` at `none`, and each walk's own. -/
def walksShares (N : ℕ → ℕ) (t : ℝ) : ∀ R, (walks N).Production R → ℝ≥0∞
  | none, j => ENNReal.ofReal ((1 / 2) ^ ((j : ℕ) + 1))
  | some (j, i), b => walkShares (N j) t i b

theorem hasSum_half_pow_succ : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) 1 := by
  have := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  simpa [pow_succ, mul_comm] using this

theorem isShareProfile_walksShares (N : ℕ → ℕ) {t : ℝ} (ht : |t| < 1) :
    (walks N).IsShareProfile (walksShares N t) := by
  constructor
  · rintro (_ | ⟨j, i⟩) p
    · exact ⟨ENNReal.ofReal_pos.2 (by positivity), ENNReal.ofReal_ne_top⟩
    · exact (isShareProfile_walkShares (N j) ht).1 i p
  · rintro (_ | ⟨j, i⟩)
    · change ∑' j : ℕ, ENNReal.ofReal ((1 / 2) ^ (j + 1)) = 1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hasSum_half_pow_succ.summable,
        hasSum_half_pow_succ.tsum_eq, ENNReal.ofReal_one]
    · exact (isShareProfile_walkShares (N j) ht).2 i

theorem one_le_walksCharge {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j) :
    ∀ R (p : (walks N).Production R), 1 ≤ walksCharge N R p := by
  rintro (_ | ⟨j, i⟩) p
  · exact le_rfl
  · exact one_le_walkCharge (hN j) i p

theorem phi_none (N : ℕ → ℕ) (t : ℝ) (y : Option (ℕ × ℕ) → ℝ≥0∞) :
    (walks N).chargedPhiAtShares (walksCharge N) (walksShares N t) y none =
      (∑' j : ℕ, ENNReal.ofReal ((1 / 2) ^ (j + 1)) * (1 + y (some (j, N j)))⁻¹)⁻¹ := by
  rw [chargedPhiAtShares_apply]
  refine congrArg _ (tsum_congr fun j : ℕ => ?_)
  have h : (walks N).prodCharge (walksCharge N) y (R := none) j = 1 + y (some (j, N j)) := by
    rw [prodCharge_eq_tsum, tsum_eq_single (some (j, N j)) fun S hS => by
      rw [show (walks N).mult none j S = 0 from Finsupp.single_eq_of_ne hS, Nat.cast_zero,
        zero_mul]]
    have h1 : (walks N).mult none j (some (j, N j)) = 1 := Finsupp.single_eq_same
    rw [h1, Nat.cast_one, one_mul]
    simp [walksCharge]
  rw [h, div_eq_mul_inv]
  rfl

theorem phi_some (N : ℕ → ℕ) (t : ℝ) (y : Option (ℕ × ℕ) → ℝ≥0∞) (j i : ℕ) :
    (walks N).chargedPhiAtShares (walksCharge N) (walksShares N t) y (some (j, i)) =
      (walk (N j)).chargedPhiAtShares (walkCharge (N j)) (walkShares (N j) t)
        (fun k => y (some (j, k))) i := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine congrArg _ (tsum_congr fun b : Bool => ?_)
  have h : (walks N).prodCharge (walksCharge N) y (R := some (j, i)) b =
      (walk (N j)).prodCharge (walkCharge (N j)) (fun k => y (some (j, k))) (R := i) b := by
    rw [prodCharge_eq_tsum, prodCharge_eq_tsum]
    refine congrArg₂ (· + ·) rfl ?_
    by_cases hi : 0 < i ∧ i < 2 * N j
    · have h1 : (walks N).mult (some (j, i)) b =
          Finsupp.single (some (j, if b then i + 1 else i - 1)) 1 := if_pos hi
      have h2 : (walk (N j)).mult i b = Finsupp.single (if b then i + 1 else i - 1) 1 := if_pos hi
      rw [h1, h2, tsum_eq_single (some (j, if b then i + 1 else i - 1)) fun S hS => by
          rw [Finsupp.single_eq_of_ne hS, Nat.cast_zero, zero_mul],
        tsum_eq_single (if b then i + 1 else i - 1) fun S hS => by
          rw [Finsupp.single_eq_of_ne hS, Nat.cast_zero, zero_mul],
        Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have h1 : (walks N).mult (some (j, i)) b = 0 := if_neg hi
      have h2 : (walk (N j)).mult i b = 0 := if_neg hi
      rw [h1, h2]
      simp
  rw [h]
  rfl

/-- **The solved charge over the walks**: the least fixed point is a solved charge, and at `none` it
is the reciprocal of the mean of the voltages at the middles, weighted by `2^{-(j+1)}`. Here every
walk has parameter `N_j ≥ 1`, and the tilt `t` satisfies `|t| < 1`. -/
theorem chargedLfp_walks {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j) {t : ℝ} (ht : |t| < 1) :
    (walks N).IsSolvedCharge (walksCharge N) (walksShares N t)
        ((walks N).chargedLfp (walksCharge N) (walksShares N t)) ∧
      ((walks N).chargedLfp (walksCharge N) (walksShares N t) none).toReal =
        (∑' j, (1 / 2 : ℝ) ^ (j + 1) * walkVoltage (N j) t)⁻¹ := by
  set T : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ (j + 1) * walkVoltage (N j) t with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => mul_nonneg (by positivity) (walkVoltage_nonneg _ _)
  have hTs : Summable T := Summable.of_nonneg_of_le hT0
    (fun j => mul_le_of_le_one_right (by positivity)
      ((walkVoltage_le (hN j) ht).trans (gapValue_le_one _))) hasSum_half_pow_succ.summable
  have hvpos : ∀ j, 0 < walkVoltage (N j) t := fun j => by
    rw [walkVoltage, if_pos (hN j)]
    exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.2
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, walkSolved_ne_top (hN j) ht _⟩))
      (ENNReal.inv_ne_top.2 (by simp))
  have hTpos : 0 < ∑' j, T j :=
    hTs.tsum_pos hT0 0 (mul_pos (by positivity) (hvpos 0))
  have hterm : ∀ j, ENNReal.ofReal ((1 / 2) ^ (j + 1)) * (1 + walkSolved (N j) t (N j))⁻¹ =
      ENNReal.ofReal (T j) := fun j => by
    rw [hT]
    dsimp only
    rw [ENNReal.ofReal_mul (by positivity), walkVoltage, if_pos (hN j),
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (by simp))]
  set z : Option (ℕ × ℕ) → ℝ≥0∞ := fun R => match R with
    | none => ENNReal.ofReal (∑' j, T j)⁻¹
    | some (j, i) => walkSolved (N j) t i with hz
  have hzs : (walks N).IsSolvedCharge (walksCharge N) (walksShares N t) z := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | ⟨j, i⟩)
      · exact ENNReal.ofReal_pos.2 (inv_pos.2 hTpos)
      · exact (isSolvedCharge_walkSolved (hN j) ht).pos i
    · rintro (_ | ⟨j, i⟩)
      · exact ENNReal.ofReal_ne_top
      · exact walkSolved_ne_top (hN j) ht i
    · funext R
      rcases R with _ | ⟨j, i⟩
      · rw [phi_none]
        change (∑' j, ENNReal.ofReal ((1 / 2) ^ (j + 1)) * (1 + walkSolved (N j) t (N j))⁻¹)⁻¹ =
          ENNReal.ofReal (∑' j, T j)⁻¹
        rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg hT0 hTs,
          ENNReal.ofReal_inv_of_pos hTpos]
      · rw [phi_some]
        exact congrFun (phi_walkSolved (N j) t) i
  have he := eq_chargedLfp_of_hasChargeFloor ⟨1, one_pos, one_le_walksCharge hN⟩
    (fun R => ((isShareProfile_walksShares N ht).2 R).le) hzs
  rw [← he]
  exact ⟨hzs, ENNReal.toReal_ofReal (inv_pos.2 hTpos).le⟩

/-- **The relative change of the shares over all walks**: zero at `none`, `1` up and `-1` down. -/
def shareChange (N : ℕ → ℕ) : lp (fun _ : Σ R, (walks N).Production R => ℝ) ∞ :=
  ⟨fun q => match q with
    | ⟨none, _⟩ => 0
    | ⟨some _, b⟩ => if (b : Bool) then 1 else -1, memℓp_infty ⟨1, by
    rintro _ ⟨⟨_ | _, b⟩, rfl⟩
    · simp
    · dsimp only
      split_ifs <;> simp⟩⟩

theorem walksShares_eq_scaledShares (N : ℕ → ℕ) (t : ℝ) :
    walksShares N t = scaledShares (walksShares N 0) (t • shareChange N) := by
  funext R p
  rcases R with _ | ⟨j, i⟩
  · change ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal (1 + t * 0)
    rw [mul_zero, add_zero, ENNReal.ofReal_one, mul_one]
  · exact congrFun (congrFun (walkShares_eq_scaledShares (N j) t) i) p

theorem refsBoundedBy_walks (N : ℕ → ℕ) : (walks N).RefsBoundedBy 1 := by
  rintro (_ | ⟨j, i⟩) p
  · change (Finsupp.single _ 1).degree ≤ 1
    simp
  · change (if _ then Finsupp.single _ 1 else 0 : Option (ℕ × ℕ) →₀ ℕ).degree ≤ 1
    split_ifs <;> simp

/-- **A solved charge that is not analytic in the shares.** There are a productive skeleton on
countably many rules with at most one reference per production, a charge at least one, a share
profile `m` whose least fixed point is a solved charge, a table `η` bounded over the productions,
and a rule, such that the shares `m·(1 + t·η)` are a share profile with a solved least fixed point
at every `t` in `(-1, 1)`, and the least fixed point at the rule is not a real-analytic function of
`t` at zero; so neither is it one of the relative change of the shares, a bounded family on the
productions. -/
theorem exists_not_analyticAt_chargedLfp :
    ∃ (G : CountableSkeleton.{0, 0} (Option (ℕ × ℕ))) (γ : ∀ R, G.Production R → ℝ≥0)
      (m : ∀ R, G.Production R → ℝ≥0∞) (η : lp (fun _ : Σ R, G.Production R => ℝ) ∞)
      (R₀ : Option (ℕ × ℕ)), G.Productive ∧ G.RefsBoundedBy 1 ∧ (∀ R p, 1 ≤ γ R p) ∧
      G.IsShareProfile m ∧
      (∀ t : ℝ, |t| < 1 → G.IsShareProfile (scaledShares m (t • η)) ∧
        G.IsSolvedCharge γ (scaledShares m (t • η)) (G.chargedLfp γ (scaledShares m (t • η)))) ∧
      ¬ AnalyticAt ℝ (fun t : ℝ => (G.chargedLfp γ (scaledShares m (t • η)) R₀).toReal) 0 ∧
      ¬ AnalyticAt ℝ (fun k : lp (fun _ : Σ R, G.Production R => ℝ) ∞ =>
        (G.chargedLfp γ (scaledShares m k) R₀).toReal) 0 := by
  obtain ⟨N, hN100, hN⟩ := exists_not_analyticAt_tsum analyticAt_walkVoltage
    (fun N _ t _ => walkVoltage_nonneg N t)
    (fun N h t ht => walkVoltage_le (by omega) ht)
    (fun N h => by
      have : (100 : ℝ) ≤ N := by exact_mod_cast h
      exact le_walkVoltage (by omega) le_rfl (by rw [div_lt_one (by linarith)]; linarith))
    (fun N h => by
      have h' : (100 : ℝ) ≤ N := by exact_mod_cast h
      have h0 : 0 < 31 / (N : ℝ) := by positivity
      exact le_walkVoltage (by omega) (by linarith)
        (by rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith))
    (fun N h => walkVoltage_zero_le (by omega))
  have hN1 : ∀ j, 1 ≤ N j := fun j => le_trans (by norm_num) (hN100 j)
  have hline : ¬ AnalyticAt ℝ (fun t : ℝ => ((walks N).chargedLfp (walksCharge N)
      (scaledShares (walksShares N 0) (t • shareChange N)) none).toReal) 0 := by
    intro h
    have hev : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (gt_mem_nhds one_pos)
    have hval : ∀ t : ℝ, |t| < 1 → ((walks N).chargedLfp (walksCharge N)
        (scaledShares (walksShares N 0) (t • shareChange N)) none).toReal =
        (∑' j, (1 / 2 : ℝ) ^ (j + 1) * walkVoltage (N j) t)⁻¹ := fun t ht => by
      rw [← walksShares_eq_scaledShares]
      exact (chargedLfp_walks hN1 ht).2
    have hne : ((walks N).chargedLfp (walksCharge N)
        (scaledShares (walksShares N 0) ((0 : ℝ) • shareChange N)) none).toReal ≠ 0 := by
      rw [← walksShares_eq_scaledShares]
      have h1 := (chargedLfp_walks hN1 (t := 0) (by simp)).1
      exact (ENNReal.toReal_pos (h1.pos none).ne' (h1.ne_top none)).ne'
    refine hN ((h.inv hne).congr ?_)
    filter_upwards [hev] with t ht
    rw [Pi.inv_apply, hval t ht, inv_inv]
  refine ⟨walks N, walksCharge N, walksShares N 0, shareChange N, none,
    (chargedLfp_walks hN1 (t := 0) (by simp)).1.productive_of_hasChargeFloor
      ⟨1, one_pos, one_le_walksCharge hN1⟩
      (fun R => ((isShareProfile_walksShares N (by simp)).2 R).le), refsBoundedBy_walks N,
    one_le_walksCharge hN1, isShareProfile_walksShares N (by simp), fun t ht => ?_, hline,
    fun h => hline ?_⟩
  · rw [← walksShares_eq_scaledShares]
    exact ⟨isShareProfile_walksShares N ht, (chargedLfp_walks hN1 ht).1⟩
  · have h2 : AnalyticAt ℝ (fun t : ℝ => t • shareChange N) 0 := analyticAt_id.smul analyticAt_const
    have h3 := AnalyticAt.comp_of_eq
      (g := fun k : lp (fun _ : Σ R, (walks N).Production R => ℝ) ∞ =>
        ((walks N).chargedLfp (walksCharge N) (scaledShares (walksShares N 0) k) none).toReal)
      h h2 (zero_smul _ _)
    exact h3

end LongWalksWitness

end CountableSkeleton

end PricedGrammars

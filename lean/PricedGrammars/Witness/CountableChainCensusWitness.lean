/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Order.Floor
import PricedGrammars.Classical.Analysis.ExpGrowthSubexponential
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Countable.ChainCensus

/-!
# Census and pressure on acyclic chains

Four chains with no cyclic component, whose census and pressure are not the degenerate ones of a
finite acyclic skeleton.

* On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the law `(1/2, 1/2)`
  (`CountableSkeleton.InexactChainWitness.halfLaw`), the strata are `S_n(β) = 2^{−nβ}` (`n ≥ 1`),
  the pressure is `𝒫(β) = −β ln 2` and the critical order and the discovery exponent are `0`.
* On the same chain at the exact law passing with probability `(n+1)/(n+3)`
  (`CountableSkeleton.PassStopChainsWitness.exactLaw`), the size law is
  `P(size n + 1) = 4/((n+1)(n+2)(n+3))`, the pressure is identically `0` and the critical order is
  `1/3`.
* On `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩′` (two distinct passing productions) the census is
  `|Der_{n+1}(R_0)| = 2^n` and the census growth is `b = ln 2 > 0`.
* On `R_n → a | ⟨R_{n+1}⟩_i` (`i = 1, …, n + 1`, distinct productions) the census is
  `|Der_{n+1}(R_0)| = n!` and the census growth is `+∞`.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.ChainCensusWitness`.

* `strataSum_halfLaw`, `pressure_halfLaw`, `criticalOrder_halfLaw`, `discoveryExponent_halfLaw`.
* `strataSum_passLaw` — the strata of every pass law; `strataSum_exactLaw`, `pressure_exactLaw`,
  `poweredSum_exactLaw_ne_top_iff`, `criticalOrder_exactLaw`, `discoveryExponent_exactLaw`.
* `census_doubleChain`, `censusGrowth_doubleChain`.
* `census_fanChain`, `censusGrowth_fanChain`.
* `not_transGen_refs_self` — no rule of a chain lies on a cycle.
* `acyclic_not_degenerate` — the clause whole.

## Modeling decisions

* The two new chains are `CountableSkeleton.chain` skeletons: `doubleChain` with productions
  `Fin 3` (`0` the terminal `a`), `fanChain` with productions `Option (Fin (n + 1))` at `R_n`
  (`none` the terminal `a`). Their census does not depend on the rows
  (`CountableSkeleton.census_eq_encard`), so it is stated for every row function.

## Scope

Witnesses: four chains at the stated laws. Nothing here is a statement about every admissible
grammar.

## Tags

witness, countable skeleton, chain grammar, census, pressure, critical order, acyclic
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ChainCensusWitness

open InexactChainWitness (halfLaw halfLaw_rows)

/-- **No rule of a chain lies on a cycle**: every reference goes one level up. -/
theorem not_transGen_refs_self {P : ℕ → Type*} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)]
    (k : ∀ n, P n → ℕ) (n : ℕ) : ¬ Relation.TransGen (chain P k).Refs n n := by
  have hlt : ∀ a b, Relation.TransGen (chain P k).Refs a b → a < b := by
    intro a b h
    induction h with
    | single h =>
      obtain ⟨_, hp⟩ := h
      rw [chain_mult_apply] at hp
      split_ifs at hp with h'
      · omega
      · exact absurd rfl hp
    | tail _ h ih =>
      obtain ⟨_, hp⟩ := h
      rw [chain_mult_apply] at hp
      split_ifs at hp with h'
      · omega
      · exact absurd rfl hp
  exact fun h => lt_irrefl n (hlt n n h)

/-! ### The pass/stop chain at `(1/2, 1/2)` -/

/-- **The strata of the half law**: `S^{R_n}_{j+1}(β) = (2^{−β})^{j+1}` from every level. -/
theorem strataSum_halfLaw (β : ℝ) (j n : ℕ) :
    passStop.strataSum halfLaw.rows n (j + 1) β = (2⁻¹ ^ β) ^ (j + 1) := by
  induction j generalizing n with
  | zero =>
    rw [chain_strataSum_one (fun _ b => Bool.toNat_le b), tsum_bool]
    simp only [Bool.toNat_true, Bool.toNat_false, one_ne_zero, if_false, if_true, zero_add,
      add_zero, pow_one]
    rfl
  | succ j ih =>
    rw [chain_strataSum_succ_succ (fun _ b => Bool.toNat_le b)
      (fun _ _ => by rw [halfLaw_rows]; simp), ih, tsum_bool, pow_succ' _ (j + 1)]
    simp only [Bool.toNat_true, Bool.toNat_false, zero_ne_one, if_false, if_true, zero_add]
    rfl

/-- **The pressure of the half law** is `𝒫(β) = −β ln 2`. -/
theorem pressure_halfLaw (β : ℝ) :
    passStop.pressure halfLaw.rows 0 β = ((-(β * Real.log 2) : ℝ) : EReal) := by
  have hcongr : (fun n => passStop.strataSum halfLaw.rows 0 n β) =ᶠ[atTop]
      fun n => (2⁻¹ ^ β : ℝ≥0∞) ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact strataSum_halfLaw β j 0
  rw [pressure, ExpGrowth.expGrowthSup_congr hcongr, ExpGrowth.expGrowthSup_pow,
    ENNReal.log_rpow, ENNReal.log_inv]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.log_ofReal_of_pos two_pos]
  rw [EReal.coe_neg, EReal.coe_mul, mul_neg]

/-- The powered sums of the half law from `R_0`: `Y_k = Σ_{j ≥ 0} (2^{−k})^{j+1}`. -/
theorem poweredSum_halfLaw (k : ℝ) :
    passStop.poweredSum halfLaw.rows k 0 = ∑' j : ℕ, (2⁻¹ ^ k : ℝ≥0∞) ^ (j + 1) := by
  rw [← tsum_strataSum, tsum_eq_zero_add' ENNReal.summable, strataSum_zero, zero_add]
  exact tsum_congr fun j => strataSum_halfLaw k j 0

/-- The powered sums of the half law are finite exactly at the positive orders. -/
theorem poweredSum_halfLaw_ne_top_iff {k : ℝ} :
    passStop.poweredSum halfLaw.rows k 0 ≠ ⊤ ↔ 0 < k := by
  rw [poweredSum_halfLaw]
  constructor
  · intro h
    by_contra hk
    have h1 : (1 : ℝ≥0∞) ≤ 2⁻¹ ^ k := by
      rcases (not_lt.1 hk).lt_or_eq with hk | rfl
      · exact (ENNReal.one_lt_rpow_of_pos_of_lt_one_of_neg (by simp)
          (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1) hk).le
      · simp
    refine h (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
      (ENNReal.tsum_le_tsum fun j => one_le_pow₀ h1)))
  · intro hk
    have hr : (2⁻¹ ^ k : ℝ≥0∞) < 1 := ENNReal.rpow_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1) hk
    refine ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne')
      ((ENNReal.tsum_le_tsum fun j => pow_le_pow_of_le_one zero_le hr.le j.le_succ).trans
        (ENNReal.tsum_geometric _).le)

/-- **The critical order of the half law is zero**, on a skeleton with no cyclic component. -/
theorem criticalOrder_halfLaw : passStop.criticalOrder halfLaw.rows 0 = 0 := by
  refine le_antisymm ?_ (le_criticalOrder halfLaw.rows fun k hk => ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    induction c using EReal.rec with
    | bot => exact absurd hc (not_lt.2 bot_le)
    | top => exact le_top
    | coe c =>
      exact criticalOrder_le halfLaw.rows (poweredSum_halfLaw_ne_top_iff.2 (by exact_mod_cast hc))
  · by_contra hne
    exact absurd (poweredSum_halfLaw_ne_top_iff.1 hne) (not_lt.2 (by exact_mod_cast hk.le))

/-- **The discovery exponent of the half law is zero.** -/
theorem discoveryExponent_halfLaw : passStop.discoveryExponent halfLaw.rows 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (discoveryExponent_nonneg _ _)
  rw [zero_add]
  exact discoveryExponent_le _ hε.le (poweredSum_halfLaw_ne_top_iff.2 hε)

/-! ### The pass/stop chain at the exact law -/

open PassStopChainsWitness (passLaw passLaw_rows exactLaw)

/-- The mass of the derivation of size `j + 1` from `R_n` under the pass law `p`: pass `j` times,
then stop. -/
def passMass (p : ℕ → ℝ) (n j : ℕ) : ℝ≥0∞ :=
  (∏ i ∈ Finset.range j, ENNReal.ofReal (p (n + i))) * ENNReal.ofReal (1 - p (n + j))

/-- **The strata of a pass law**: the one derivation of size `j + 1` from `R_n` passes `j` times and
stops, so the stratum at `β` is its mass to the power `β`. -/
theorem strataSum_passLaw (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) (β : ℝ)
    (j n : ℕ) :
    passStop.strataSum (passLaw p hp0 hp1).rows n (j + 1) β = passMass p n j ^ β := by
  induction j generalizing n with
  | zero =>
    rw [chain_strataSum_one (fun _ b => Bool.toNat_le b), tsum_bool]
    simp [passMass]
    rfl
  | succ j ih =>
    rw [chain_strataSum_succ_succ (fun _ b => Bool.toNat_le b)
      (fun _ b => by rw [passLaw_rows]; split_ifs <;> simp), ih, tsum_bool]
    simp only [Bool.toNat_true, Bool.toNat_false, zero_ne_one, if_false, if_true, zero_add,
      passLaw_rows]
    rw [← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      simp [passMass, ENNReal.mul_ne_top, ENNReal.prod_ne_top])]
    congr 1
    rw [passMass, passMass, Finset.prod_range_succ', add_zero]
    have hp : ∏ i ∈ Finset.range j, ENNReal.ofReal (p (n + (i + 1))) =
        ∏ i ∈ Finset.range j, ENNReal.ofReal (p (n + 1 + i)) :=
      Finset.prod_congr rfl fun i _ => by rw [show n + (i + 1) = n + 1 + i by omega]
    rw [hp, show n + (j + 1) = n + 1 + j by omega]
    ring

/-- The product `Π_{i<j} (i+1)/(i+3) = 2/((j+1)(j+2))`. -/
theorem prod_div_add_three (j : ℕ) :
    ∏ i ∈ Finset.range j, (((i : ℝ) + 1) / ((i : ℝ) + 3)) =
      2 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

/-- The size law of the exact law: `c_j = 4/((j+1)(j+2)(j+3))`. -/
def exactSizeMass (j : ℕ) : ℝ := 4 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3))

theorem exactSizeMass_pos (j : ℕ) : 0 < exactSizeMass j := by
  unfold exactSizeMass; positivity

theorem exactSizeMass_le_one (j : ℕ) : exactSizeMass j ≤ 1 := by
  unfold exactSizeMass
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  have h : (1 : ℝ) * 2 * 3 ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) := by
    gcongr <;> linarith
  linarith

/-- **The size law of the exact law**: `P(size j + 1) = 4/((j+1)(j+2)(j+3))` from `R_0`. -/
theorem passMass_exactLaw (j : ℕ) :
    passMass (fun n => ((n : ℝ) + 1) / ((n : ℝ) + 3)) 0 j = ENNReal.ofReal (exactSizeMass j) := by
  rw [passMass, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by positivity)]
  congr 1
  simp only [zero_add]
  rw [prod_div_add_three, exactSizeMass]
  field_simp
  ring

/-- **The strata of the exact law** from `R_0`: `S_{j+1}(β) = c_j^β`, `c_j = 4/((j+1)(j+2)(j+3))`;
at `β = 1` the size law. -/
theorem strataSum_exactLaw (β : ℝ) (j : ℕ) :
    passStop.strataSum exactLaw.rows 0 (j + 1) β = ENNReal.ofReal (exactSizeMass j) ^ β := by
  rw [exactLaw, strataSum_passLaw, passMass_exactLaw]

/-- **The pressure of the exact law is identically zero.** -/
theorem pressure_exactLaw (β : ℝ) : passStop.pressure exactLaw.rows 0 β = 0 := by
  refine ExpGrowth.expGrowthSup_eq_zero_of_tendsto_log_div
    (v := fun n => exactSizeMass (n - 1) ^ β) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨Real.rpow_pos_of_pos (exactSizeMass_pos _) _, ?_⟩
    rw [strataSum_exactLaw, Nat.add_sub_cancel,
      ENNReal.ofReal_rpow_of_pos (exactSizeMass_pos j)]
  · have hlim : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / n) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      refine this.congr fun n => ?_
      simp only [Function.comp, pow_one, one_mul]
      ring_nf
    refine squeeze_zero_norm' ?_ (by simpa using hlim.const_mul (3 * |β|))
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, Real.log_rpow (exactSizeMass_pos m), Real.norm_eq_abs, abs_div,
      abs_mul, Nat.abs_cast]
    have hm3 : (1 : ℝ) ≤ (m : ℝ) + 3 := by have := m.cast_nonneg (α := ℝ); linarith
    have hc := exactSizeMass_pos m
    have hle : Real.log (exactSizeMass m) ≤ 0 := Real.log_nonpos hc.le (exactSizeMass_le_one m)
    have hge : -(3 * Real.log ((m : ℝ) + 3)) ≤ Real.log (exactSizeMass m) := by
      have h1 : ((m : ℝ) + 3) ^ 3 ≠ 0 := by positivity
      have hlow : 1 / ((m : ℝ) + 3) ^ 3 ≤ exactSizeMass m := by
        unfold exactSizeMass
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        have h2 : ((m : ℝ) + 3) ^ 3 - ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) =
            ((m : ℝ) + 3) * (3 * m + 7) := by ring
        have h3 : 0 ≤ ((m : ℝ) + 3) * (3 * m + 7) := by positivity
        have h4 : 0 ≤ ((m : ℝ) + 3) ^ 3 := by positivity
        linarith
      have := Real.log_le_log (by positivity) hlow
      rwa [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat] at this
    have habs : |Real.log (exactSizeMass m)| ≤ 3 * Real.log ((m : ℝ) + 3) := by
      rw [abs_of_nonpos hle]; linarith
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    push_cast
    have e : (m : ℝ) + 1 + 2 = (m : ℝ) + 3 := by ring
    rw [e, show 3 * |β| * (Real.log ((m : ℝ) + 3) / ((m : ℝ) + 1)) * ((m : ℝ) + 1) =
      |β| * (3 * Real.log ((m : ℝ) + 3)) by field_simp]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg β)

/-- The two polynomial bounds `1/(j+3)³ ≤ c_j ≤ 4/(j+1)³` on the size law of the exact law. -/
theorem exactSizeMass_bounds (j : ℕ) :
    1 / ((j : ℝ) + 3) ^ 3 ≤ exactSizeMass j ∧ exactSizeMass j ≤ 4 / ((j : ℝ) + 1) ^ 3 := by
  have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
  unfold exactSizeMass
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ((j : ℝ) + 3) ^ 3 - ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) =
        ((j : ℝ) + 3) * (3 * j + 7) := by ring
    have h3 : 0 ≤ ((j : ℝ) + 3) * (3 * j + 7) := by positivity
    have h4 : 0 ≤ ((j : ℝ) + 3) ^ 3 := by positivity
    linarith
  · refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [pow_three, ← mul_assoc]
    gcongr <;> linarith

/-- **The powered series of the exact size law converges exactly beyond order one third**. Here the
order `k` is positive. -/
theorem summable_exactSizeMass_rpow_iff {k : ℝ} (hk : 0 < k) :
    Summable (fun j => exactSizeMass j ^ k) ↔ 1 / 3 < k := by
  constructor
  · intro hs
    by_contra hle
    have hle : 3 * k ≤ 1 := by linarith [not_lt.1 hle]
    refine Real.not_summable_natCast_inv ((summable_nat_add_iff 3).1 ?_)
    refine hs.of_nonneg_of_le (fun j => by positivity) fun j => ?_
    have hj : (1 : ℝ) ≤ (j : ℝ) + 3 := by have := j.cast_nonneg (α := ℝ); linarith
    calc (((j + 3 : ℕ) : ℝ))⁻¹ = ((((j : ℝ) + 3) ^ (1 : ℝ)))⁻¹ := by push_cast; rw [Real.rpow_one]
      _ ≤ (((j : ℝ) + 3) ^ (3 * k))⁻¹ :=
          inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hj hle)
      _ = (1 / ((j : ℝ) + 3) ^ 3) ^ k := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ exactSizeMass j ^ k :=
          Real.rpow_le_rpow (by positivity) (exactSizeMass_bounds j).1 hk.le
  · intro h3
    have hs : Summable (fun j : ℕ => 4 ^ k * ((((j + 1 : ℕ) : ℝ)) ^ (3 * k))⁻¹) :=
      ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by linarith))).mul_left _
    refine hs.of_nonneg_of_le (fun j => by have := exactSizeMass_pos j; positivity) fun j => ?_
    calc exactSizeMass j ^ k ≤ (4 / ((j : ℝ) + 1) ^ 3) ^ k :=
          Real.rpow_le_rpow (exactSizeMass_pos j).le (exactSizeMass_bounds j).2 hk.le
      _ = 4 ^ k * ((((j + 1 : ℕ) : ℝ)) ^ (3 * k))⁻¹ := by
          rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), div_eq_mul_inv]
          push_cast
          norm_num

/-- The powered sums of the exact law from `R_0`. -/
theorem poweredSum_exactLaw (k : ℝ) :
    passStop.poweredSum exactLaw.rows k 0 = ∑' j : ℕ, ENNReal.ofReal (exactSizeMass j) ^ k := by
  rw [← tsum_strataSum, tsum_eq_zero_add' ENNReal.summable, strataSum_zero, zero_add]
  exact tsum_congr fun j => strataSum_exactLaw k j

/-- **The powered sums of the exact law are finite exactly beyond order one third.** -/
theorem poweredSum_exactLaw_ne_top_iff {k : ℝ} :
    passStop.poweredSum exactLaw.rows k 0 ≠ ⊤ ↔ 1 / 3 < k := by
  rw [poweredSum_exactLaw]
  rcases lt_or_ge 0 k with hk | hk
  · simp_rw [ENNReal.ofReal_rpow_of_pos (exactSizeMass_pos _)]
    rw [← summable_exactSizeMass_rpow_iff hk]
    constructor
    · intro h
      have := ENNReal.summable_toReal h
      simpa [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (exactSizeMass_pos _) k).le] using this
    · intro h
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (Real.rpow_pos_of_pos
        (exactSizeMass_pos j) k).le) h]
      exact ENNReal.ofReal_ne_top
  · refine iff_of_false (fun h => h (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero
      one_ne_zero).symm.le.trans (ENNReal.tsum_le_tsum fun j => ?_)))) (by linarith)
    exact ENNReal.one_le_rpow_of_le_one (ENNReal.ofReal_le_one.2 (exactSizeMass_le_one j)) hk
/-- **The critical order of the exact law is one third**, at a law of finite expected charge on a
skeleton with no cyclic component. -/
theorem criticalOrder_exactLaw :
    passStop.criticalOrder exactLaw.rows 0 = ((1 / 3 : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_criticalOrder exactLaw.rows fun k hk => ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    induction c using EReal.rec with
    | bot => exact absurd hc (not_lt.2 bot_le)
    | top => exact le_top
    | coe c =>
      exact criticalOrder_le exactLaw.rows (poweredSum_exactLaw_ne_top_iff.2 (by exact_mod_cast hc))
  · by_contra hne
    exact absurd (poweredSum_exactLaw_ne_top_iff.1 hne) (not_lt.2 (by exact_mod_cast hk.le))

/-- **The discovery exponent of the exact law is one third.** -/
theorem discoveryExponent_exactLaw : passStop.discoveryExponent exactLaw.rows 0 = 1 / 3 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε =>
    discoveryExponent_le _ (by positivity) (poweredSum_exactLaw_ne_top_iff.2 (by linarith)))
    (le_discoveryExponent exactLaw fun γ _ hγ => ?_)
  by_contra hne
  exact absurd (poweredSum_exactLaw_ne_top_iff.1 hne) (not_lt.2 hγ.le)

/-! ### Two acyclic chains with a growing census -/

/-- **The doubling chain** `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩′`: production `0` is the terminal `a`,
productions `1` and `2` are two distinct single references to `R_{n+1}`. -/
abbrev doubleChain : CountableSkeleton ℕ :=
  chain (fun _ => Fin 3) fun _ i => if i = 0 then 0 else 1

/-- **The fan chain** `R_n → a | ⟨R_{n+1}⟩_i` (`i = 1, …, n + 1`): `none` is the terminal `a`,
`some i` the `i`-th of `n + 1` distinct single references to `R_{n+1}`. -/
abbrev fanChain : CountableSkeleton ℕ :=
  chain (fun n => Option (Fin (n + 1))) fun _ o => if o.isSome then 1 else 0

theorem doubleChain_le_one : ∀ (_ : ℕ) (i : Fin 3), (if i = 0 then 0 else 1) ≤ 1 :=
  fun _ i => by split_ifs <;> omega

theorem fanChain_le_one : ∀ (n : ℕ) (o : Option (Fin (n + 1))), (if o.isSome then 1 else 0) ≤ 1 :=
  fun _ o => by split_ifs <;> omega

/-- **The census of the doubling chain**: `|Der_{j+1}(R_n)| = 2^j` from every level, whatever the
rows. -/
theorem census_doubleChain (Q : ∀ n, doubleChain.Production n → ℝ≥0∞) (j n : ℕ) :
    doubleChain.census Q n (j + 1) = 2 ^ j := by
  rw [census_eq_encard, ← census_eq_encard (fun _ _ => 1)]
  induction j generalizing n with
  | zero =>
    rw [census, chain_strataSum_one doubleChain_le_one, tsum_fintype, Fin.sum_univ_three]
    simp
  | succ j ih =>
    rw [census, chain_strataSum_succ_succ doubleChain_le_one (fun _ _ => ENNReal.one_ne_top),
      ← census, ih, tsum_fintype, Fin.sum_univ_three, pow_succ']
    simp only [Fin.isValue, if_true, ENNReal.rpow_zero]
    norm_num
    rw [if_neg (show (2 : Fin 3) ≠ 0 by decide), one_add_one_eq_two]

/-- **The census growth of the doubling chain is `ln 2 > 0`**, with no cyclic component. -/
theorem censusGrowth_doubleChain (Q : ∀ n, doubleChain.Production n → ℝ≥0∞) :
    doubleChain.censusGrowth Q 0 = ((Real.log 2 : ℝ) : EReal) := by
  have hlog : ENNReal.log 2 = ((Real.log 2 : ℝ) : EReal) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.log_ofReal_of_pos two_pos]
  rw [← hlog, ← ExpGrowth.expGrowthSup_pow (b := 2)]
  refine le_antisymm (ExpGrowth.expGrowthSup_le_of_eventually_le (b := 1) ENNReal.one_ne_top ?_)
    (ExpGrowth.expGrowthSup_of_eventually_ge (b := 2⁻¹) (by simp) ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change doubleChain.census Q 0 (j + 1) ≤ _
    rw [census_doubleChain, one_mul, pow_succ]
    exact le_mul_of_one_le_right' (by norm_num)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change _ ≤ doubleChain.census Q 0 (j + 1)
    rw [census_doubleChain, pow_succ, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-- **The census of the fan chain**: `|Der_{j+1}(R_n)| = (n+1)(n+2)⋯(n+j)` from `R_n`, at the
constant row function `1`; the census does not depend on the rows
(`CountableSkeleton.census_eq_encard`). -/
theorem census_fanChain_aux (j n : ℕ) :
    fanChain.census (fun _ _ => 1) n (j + 1) = ∏ i ∈ Finset.range j, ((n + 1 + i : ℕ) : ℝ≥0∞) := by
  induction j generalizing n with
  | zero =>
    rw [census, chain_strataSum_one fanChain_le_one, tsum_fintype, Fintype.sum_option]
    simp
  | succ j ih =>
    rw [census, chain_strataSum_succ_succ fanChain_le_one (fun _ _ => ENNReal.one_ne_top),
      ← census, ih, tsum_fintype, Fintype.sum_option, Finset.prod_range_succ']
    simp only [Option.isSome_none, Option.isSome_some, if_true, ENNReal.rpow_zero,
      Bool.false_eq_true, if_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero]
    rw [mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by congr 1; omega
    · push_cast; ring

/-- **The census of the fan chain from `R_0`** is `|Der_{j+1}(R_0)| = j!`, whatever the rows. -/
theorem census_fanChain (Q : ∀ n, fanChain.Production n → ℝ≥0∞) (j : ℕ) :
    fanChain.census Q 0 (j + 1) = (j.factorial : ℝ≥0∞) := by
  rw [census_eq_encard, ← census_eq_encard (fun _ _ => 1), census_fanChain_aux,
    ← Finset.prod_range_add_one_eq_factorial]
  push_cast
  exact Finset.prod_congr rfl fun i _ => by ring

/-- **The census growth of the fan chain is `+∞`**, with no cyclic component. -/
theorem censusGrowth_fanChain (Q : ∀ n, fanChain.Production n → ℝ≥0∞) :
    fanChain.censusGrowth Q 0 = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).2 fun a => ?_
  refine (EReal.coe_lt_coe_iff.2 (lt_add_one a)).trans_le ?_
  rw [censusGrowth, pressure]
  set c := Real.exp (a + 1)
  have hlog : ENNReal.log (ENNReal.ofReal c) = ((a + 1 : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  rw [← hlog, ← ExpGrowth.expGrowthSup_pow]
  refine ExpGrowth.expGrowthSup_of_eventually_ge (b := 1) one_ne_zero ?_
  have ht := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop (1 : ℝ) c 1
  filter_upwards [ht.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with n hn h1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  change _ ≤ fanChain.census Q 0 (j + 1)
  rw [census_fanChain, one_mul, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_mul, Nat.add_sub_cancel, div_lt_one (by positivity)] at hn
  exact hn.le

/-! ### The clause whole -/

/-- **Acyclic is not degenerate.** On chains with no cyclic component, read from `R_0`: on the
pass/stop chain `R_n → a | ⟨R_{n+1}⟩` the half law has strata `S_n(β) = (2^{−β})^n` (`n ≥ 1`),
pressure `−β ln 2` and critical order `0`; the exact law, of finite expected charge at the unit
charge, has size law `4/((n+1)(n+2)(n+3))` at size `n + 1`, pressure identically `0` and critical
order `1/3`; the doubling chain has census `2^n` at size `n + 1` and census growth `ln 2`; the fan
chain has census `n!` at size `n + 1` and census growth `+∞`. -/
theorem acyclic_not_degenerate :
    (∀ n, ¬ Relation.TransGen passStop.Refs n n) ∧
    (∀ (β : ℝ) (j : ℕ), passStop.strataSum halfLaw.rows 0 (j + 1) β = (2⁻¹ ^ β) ^ (j + 1)) ∧
    (∀ β : ℝ, passStop.pressure halfLaw.rows 0 β = ((-(β * Real.log 2) : ℝ) : EReal)) ∧
    passStop.criticalOrder halfLaw.rows 0 = 0 ∧
    exactLaw ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge ∧
    (∀ j : ℕ, passStop.strataSum exactLaw.rows 0 (j + 1) 1 =
      ENNReal.ofReal (4 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)))) ∧
    (∀ β : ℝ, passStop.pressure exactLaw.rows 0 β = 0) ∧
    passStop.criticalOrder exactLaw.rows 0 = ((1 / 3 : ℝ) : EReal) ∧
    (∀ n, ¬ Relation.TransGen doubleChain.Refs n n) ∧
    (∀ (Q : ∀ n, doubleChain.Production n → ℝ≥0∞) (j : ℕ), doubleChain.census Q 0 (j + 1) = 2 ^ j) ∧
    (∀ Q : ∀ n, doubleChain.Production n → ℝ≥0∞,
      doubleChain.censusGrowth Q 0 = ((Real.log 2 : ℝ) : EReal)) ∧
    (∀ n, ¬ Relation.TransGen fanChain.Refs n n) ∧
    (∀ (Q : ∀ n, fanChain.Production n → ℝ≥0∞) (j : ℕ),
      fanChain.census Q 0 (j + 1) = (j.factorial : ℝ≥0∞)) ∧
    (∀ Q : ∀ n, fanChain.Production n → ℝ≥0∞, fanChain.censusGrowth Q 0 = ⊤) :=
  ⟨not_transGen_refs_self _, fun β j => strataSum_halfLaw β j 0, pressure_halfLaw,
    criticalOrder_halfLaw, PassStopChainsWitness.exactLaw_mem_lawsOfFiniteExpectedCharge,
    fun j => by rw [strataSum_exactLaw, ENNReal.rpow_one]; rfl, pressure_exactLaw,
    criticalOrder_exactLaw, not_transGen_refs_self _, fun Q j => census_doubleChain Q j 0,
    censusGrowth_doubleChain, not_transGen_refs_self _, census_fanChain, censusGrowth_fanChain⟩

end ChainCensusWitness

end CountableSkeleton

end PricedGrammars

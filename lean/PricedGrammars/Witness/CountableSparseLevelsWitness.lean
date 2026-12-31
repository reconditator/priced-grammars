/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.KarlinOccupancy
public import PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.DiscoveryCeiling
import PricedGrammars.Classical.Probability.DiscoveryDraws
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.Classical.Probability.DiscoveryLowerExponent

/-!
# Sparse levels: counting regularity fails

One rule `R → a_p` whose terminal productions come in levels: level `j` has `2^{m_j}`
productions, each of probability `c·4^{−m_j}`, with `m_j = (j+1)!` and `c` the normaliser. In the
terms of the levels `x_j = 4^{m_j}`: `⌊√x_j⌋` productions of probability `c/x_j`, with
`ln x_{j+1} = (j + 2) ln x_j ≥ j ln x_j` and `Σ_j x_j^{−1/2} < ∞`. At the unit charge the law is its
own pricing output, with zero mean matrix.

* The powered sum `Y_β` is finite exactly for `β > 1/2`, so the discovery exponent and the critical
  order are `1/2`, and `Y_{1/2} = ∞`.
* Independent draws discover almost surely at the oscillating rate
  `liminf_N ln U(N)/ln N = 0 < 1/2 = limsup_N ln U(N)/ln N`.
* The counting function `ν(x)` (the number of derivations of probability at least `1/x`) has
  `limsup_x ln ν(x)/ln x = 1/2` and `liminf_x ln ν(x)/ln x = 0`: counting regularity
  (`liminf ≥` the discovery exponent) fails.

## Main definitions

* `CountableSkeleton.SparseLevelsWitness.levelExp` — `m_j = (j+1)!`.
* `CountableSkeleton.SparseLevelsWitness.levelSkeleton` — the one-rule skeleton with productions
  `Σ j, Fin (2^{m_j})`, all terminal.
* `CountableSkeleton.SparseLevelsWitness.levelMass`, `CountableSkeleton.SparseLevelsWitness.lawD`
  — the mass `c·4^{−m_j}` of a production of level `j`, and the law.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.SparseLevelsWitness`.

* `poweredSum_lawD_ne_top_iff`, `discoveryExponent_lawD`, `criticalOrder_lawD`.
* `limsup_log_countingFunction_div_log`, `liminf_log_countingFunction_div_log` — the two
  exponents of the counting function.
* `ae_liminf_limsup_lawD` — for independent draws of derivations from the law (under the discrete
  σ-algebra on the derivations), almost surely `liminf_N ln U(N)/ln N = 0` and
  `limsup_N ln U(N)/ln N = 1/2`; the mean distinct count is frequently small between two levels
  (`lintegral_distinctCount_between`) and frequently large at a level (by
  `ProbabilityTheory.Occupancy.mul_nu_le_lintegral_distinctCount` and `two_pow_le_levelCount`).
* `countingRegularity_fails` — the clause whole.

## Modeling decisions

* The productions of level `j` are `Fin (2^{m_j})`; the law is built from the real masses
  `levelMass j = 4^{−m_j}/S`, `S = Σ_j 2^{−m_j}`.
* The counting function is read on derivations (`CountableSkeleton.countingFunction`) and computed
  on the productions through `HeavyTerminalProductionsWitness.derivationEquivOfIsTerminal`; the
  ratios are real `Filter.limsup`/`Filter.liminf` along real `x → ∞`, honest values since the ratio
  lies in `[0, 1]` for large `x`.

## Scope

A witness: one rule with infinitely many terminal productions, at one law of one family of levels.
With at most two productions at every rule the same is proved in
`PricedGrammars.Witness.CountableFiniteRowsCountingWitness`.

## Tags

witness, countable skeleton, infinitely many productions, counting function, discovery exponent,
counting regularity
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SparseLevelsWitness

open HeavyTerminalProductionsWitness

/-! ### The levels -/

/-- **The level exponents** `m_j = (j+1)!`: level `j` has `2^{m_j}` productions. -/
def levelExp (j : ℕ) : ℕ := (j + 1).factorial

theorem le_levelExp (j : ℕ) : j + 1 ≤ levelExp j := Nat.self_le_factorial _

theorem levelExp_succ (j : ℕ) : levelExp (j + 1) = (j + 2) * levelExp j := by
  simp [levelExp, Nat.factorial_succ]

theorem levelExp_pos (j : ℕ) : 0 < levelExp j := Nat.factorial_pos _

theorem levelExp_strictMono : StrictMono levelExp := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [levelExp_succ]
  have := levelExp_pos j
  nlinarith

theorem levelExp_add_le {i j : ℕ} (hij : j ≤ i) : levelExp j + (i - j) ≤ levelExp i := by
  induction i, hij using Nat.le_induction with
  | base => simp
  | succ i hji ih =>
    have := levelExp_strictMono (show i < i + 1 by omega)
    omega

/-- **The one-rule skeleton of sparse levels**: the productions of level `j` are
`Fin (2^{m_j})`, every production terminal. -/
abbrev levelSkeleton : CountableSkeleton Unit where
  Production _ := Σ j : ℕ, Fin (2 ^ levelExp j)
  countable _ := inferInstance
  nonempty _ := ⟨⟨0, 0, by positivity⟩⟩
  mult _ _ := 0

theorem levelSkeleton_isTerminal : ∀ p : levelSkeleton.Production (), levelSkeleton.mult () p = 0 :=
  fun _ => rfl

/-- **The normaliser** `S = Σ_j 2^{−m_j}`. -/
def levelNorm : ℝ := ∑' j : ℕ, (2⁻¹ : ℝ) ^ levelExp j

theorem summable_levelNorm : Summable fun j : ℕ => (2⁻¹ : ℝ) ^ levelExp j :=
  (summable_geometric_two).of_nonneg_of_le (fun j => by positivity) fun j => by
    rw [← one_div, one_div_pow, ← one_div_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_levelExp j).trans' (by omega))

theorem half_le_levelNorm : 1 / 2 ≤ levelNorm := by
  have := summable_levelNorm.le_tsum 0 fun j _ => by positivity
  simpa [levelNorm, levelExp] using this

theorem levelNorm_le_one : levelNorm ≤ 1 := by
  rw [levelNorm, ← tsum_geometric_two' 1]
  refine Summable.tsum_le_tsum (fun j => ?_) summable_levelNorm (summable_geometric_two' 1)
  have e : (1 : ℝ) / 2 / 2 ^ j = 2⁻¹ ^ (j + 1) := by
    rw [inv_pow, pow_succ]; field_simp
  rw [e]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_levelExp j)

theorem levelNorm_pos : 0 < levelNorm := by linarith [half_le_levelNorm]

/-- **The mass of a production of level `j`**: `c·4^{−m_j}`, `c = 1/S`. -/
def levelMass (j : ℕ) : ℝ := (4⁻¹ : ℝ) ^ levelExp j / levelNorm

theorem levelMass_pos (j : ℕ) : 0 < levelMass j := by
  unfold levelMass; have := levelNorm_pos; positivity

/-- In the sparse levels, a series over the productions of a function of the level counts each level
`2^{m_j}` times. -/
theorem tsum_level (g : ℕ → ℝ≥0∞) :
    ∑' p : levelSkeleton.Production (), g p.1 = ∑' j, (2 ^ levelExp j : ℝ≥0∞) * g j := by
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun j => ?_
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

theorem two_pow_mul_levelMass (j : ℕ) :
    (2 : ℝ) ^ levelExp j * levelMass j = (2⁻¹ : ℝ) ^ levelExp j / levelNorm := by
  rw [levelMass, ← mul_div_assoc, ← mul_pow]
  norm_num

/-- **The law of sparse levels**, each production of level `j` at probability `c·4^{−m_j}`. -/
def lawD : levelSkeleton.ProperLaw :=
  ⟨fun _ => ⟨fun p => ENNReal.ofReal (levelMass p.1), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [tsum_level (fun j => ENNReal.ofReal (levelMass j))]
    have h : ∀ j, (2 ^ levelExp j : ℝ≥0∞) * ENNReal.ofReal (levelMass j) =
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ levelExp j / levelNorm) := fun j => by
      rw [← two_pow_mul_levelMass, ENNReal.ofReal_mul (by positivity)]
      simp
    simp_rw [h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := levelNorm_pos; positivity)
      (summable_levelNorm.div_const _), tsum_div_const, ← levelNorm,
      div_self levelNorm_pos.ne', ENNReal.ofReal_one]⟩⟩

theorem lawD_rows (p : levelSkeleton.Production ()) :
    lawD.rows () p = ENNReal.ofReal (levelMass p.1) := rfl

/-! ### Powered sums -/

/-- **The ratio of a level at order `β`**: `2^{1−2β}`, the factor by which a level's powered mass
`2^{m}·(4^{−m})^β` changes per unit of `m`. -/
def levelRatio (β : ℝ) : ℝ := (2 : ℝ) ^ (1 - 2 * β)

theorem levelRatio_pos (β : ℝ) : 0 < levelRatio β := Real.rpow_pos_of_pos two_pos _

theorem levelRatio_lt_one_iff {β : ℝ} : levelRatio β < 1 ↔ 1 / 2 < β := by
  rw [levelRatio, ← Real.rpow_zero 2, Real.rpow_lt_rpow_left_iff one_lt_two]
  constructor <;> intro h <;> linarith

/-- **The powered mass of a level** of sparse levels, `S` the normaliser:
`2^{m_j}·levelMass_j^β = S^{−β}·(2^{1−2β})^{m_j}`. -/
theorem two_pow_mul_levelMass_rpow (β : ℝ) (j : ℕ) :
    (2 : ℝ) ^ levelExp j * levelMass j ^ β = levelNorm ^ (-β) * levelRatio β ^ levelExp j := by
  have hS := levelNorm_pos
  have h4 : (4⁻¹ : ℝ) ^ levelExp j = (2 : ℝ) ^ (-(2 * (levelExp j : ℝ))) := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_mul two_pos.le, Real.rpow_natCast, inv_pow]
    norm_num
  rw [levelMass, h4, Real.div_rpow (by positivity) hS.le, ← Real.rpow_mul two_pos.le,
    Real.rpow_neg hS.le, levelRatio, ← Real.rpow_natCast (2 : ℝ) (levelExp j),
    ← Real.rpow_natCast ((2 : ℝ) ^ (1 - 2 * β)), ← Real.rpow_mul two_pos.le, div_eq_mul_inv,
    ← mul_assoc, ← Real.rpow_add two_pos, mul_comm]
  ring_nf

/-- The powered sum of the law of sparse levels at order `β` is `Σ_j S^{−β}·(2^{1−2β})^{m_j}`, `S`
the normaliser. -/
theorem poweredSum_lawD (β : ℝ) :
    levelSkeleton.poweredSum lawD.rows β () =
      ∑' j, ENNReal.ofReal (levelNorm ^ (-β) * levelRatio β ^ levelExp j) := by
  rw [poweredSum_of_isTerminal levelSkeleton_isTerminal]
  simp_rw [lawD_rows]
  rw [tsum_level (fun j => ENNReal.ofReal (levelMass j) ^ β)]
  refine tsum_congr fun j => ?_
  rw [← two_pow_mul_levelMass_rpow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_pos (levelMass_pos j)]
  simp

/-- **The powered sums of sparse levels are finite exactly beyond order one half.** -/
theorem poweredSum_lawD_ne_top_iff {β : ℝ} :
    levelSkeleton.poweredSum lawD.rows β () ≠ ⊤ ↔ 1 / 2 < β := by
  have hS := levelNorm_pos
  rw [poweredSum_lawD, tsum_ofReal_ne_top_iff fun j => by
    have := levelRatio_pos β; positivity]
  constructor
  · intro hs
    by_contra hβ
    have hr : 1 ≤ levelRatio β := not_lt.1 (mt levelRatio_lt_one_iff.1 hβ)
    have h0 := hs.tendsto_atTop_zero
    have hlow : ∀ j, levelNorm ^ (-β) ≤ levelNorm ^ (-β) * levelRatio β ^ levelExp j :=
      fun j => le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
    have hpos : 0 < levelNorm ^ (-β) := Real.rpow_pos_of_pos hS _
    obtain ⟨j, hj⟩ := (h0.eventually (gt_mem_nhds hpos)).exists
    linarith [hlow j]
  · intro hβ
    have hr := levelRatio_lt_one_iff.2 hβ
    refine ((summable_geometric_of_lt_one (levelRatio_pos β).le hr).mul_left
      (levelNorm ^ (-β))).of_nonneg_of_le (fun j => by have := levelRatio_pos β; positivity)
      fun j => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (levelRatio_pos β).le hr.le
        ((le_levelExp j).trans' (by omega))) (by positivity)

/-- **The discovery exponent of sparse levels is one half**. The powered sum at one half is infinite
by `poweredSum_lawD_ne_top_iff`. -/
theorem discoveryExponent_lawD : levelSkeleton.discoveryExponent lawD.rows () = 1 / 2 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε =>
    discoveryExponent_le _ (by positivity) (poweredSum_lawD_ne_top_iff.2 (by linarith)))
    (le_discoveryExponent lawD fun γ _ hγ => ?_)
  by_contra hne
  exact absurd (poweredSum_lawD_ne_top_iff.1 hne) (not_lt.2 hγ.le)

/-- **The critical order of sparse levels is one half.** -/
theorem criticalOrder_lawD :
    levelSkeleton.criticalOrder lawD.rows () = ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_criticalOrder lawD.rows fun k hk => ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    induction c using EReal.rec with
    | bot => exact absurd hc (not_lt.2 bot_le)
    | top => exact le_top
    | coe c =>
      exact criticalOrder_le lawD.rows (poweredSum_lawD_ne_top_iff.2 (by exact_mod_cast hc))
  · by_contra hne
    exact absurd (poweredSum_lawD_ne_top_iff.1 hne) (not_lt.2 (by exact_mod_cast hk.le))

/-! ### The counting function -/

/-- The masses of the productions of the sparse levels, as reals. -/
def altMass (p : levelSkeleton.Production ()) : ℝ := levelMass p.1

theorem altMass_nonneg (p : levelSkeleton.Production ()) : 0 ≤ altMass p := (levelMass_pos _).le

theorem hasSum_altMass : HasSum altMass 1 := by
  have h1 : ∑' p, lawD.rows () p = 1 := lawD.tsum_rows ()
  have hrows : ∀ p, (lawD.rows () p).toReal = altMass p := fun p =>
    ENNReal.toReal_ofReal (levelMass_pos _).le
  have hne : ∑' p, lawD.rows () p ≠ ⊤ := by rw [h1]; exact ENNReal.one_ne_top
  have hs : Summable altMass := (ENNReal.summable_toReal hne).congr hrows
  refine hs.hasSum_iff.2 ?_
  rw [← tsum_congr hrows, ← ENNReal.tsum_toReal_eq (f := fun p => lawD.rows () p)
    fun p => ENNReal.ofReal_ne_top, h1, ENNReal.toReal_one]

/-- **The counting function on the productions**: the number of productions of the sparse levels of
mass at least `1/x`; it is `0` at `x ≤ 0`, where infinitely many qualify. -/
def levelCount (x : ℝ) : ℕ := ProbabilityTheory.Occupancy.nu altMass x

/-- **The counting function of sparse levels** is read on the productions. -/
theorem countingFunction_lawD (x : ℝ) :
    levelSkeleton.countingFunction lawD.rows () x = levelCount x := by
  set e := derivationEquivOfIsTerminal levelSkeleton_isTerminal
  have hset : ProbabilityTheory.Occupancy.heavySet
      (fun τ : levelSkeleton.Derivation () => (levelSkeleton.derivMass lawD.rows τ).toReal) x =
      e ⁻¹' ProbabilityTheory.Occupancy.heavySet altMass x := by
    ext τ
    simp only [ProbabilityTheory.Occupancy.mem_heavySet_iff, Set.mem_preimage,
      derivMass_of_isTerminal levelSkeleton_isTerminal, lawD_rows,
      ENNReal.toReal_ofReal (levelMass_pos _).le, altMass, e]
  rw [countingFunction, levelCount, ProbabilityTheory.Occupancy.nu, hset,
    Set.ncard_preimage_of_injective_subset_range e.injective (by simp),
    ProbabilityTheory.Occupancy.nu]

theorem levelMass_anti : Antitone levelMass := by
  intro i j hij
  unfold levelMass
  refine div_le_div_of_nonneg_right ?_ levelNorm_pos.le
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (levelExp_strictMono.monotone hij)

/-- **A level above the threshold is counted whole**: in the sparse levels, if `x > 0` and
`1/x ≤ levelMass j`, then the counting function has `ν(x) ≥ 2^{m_j}`. -/
theorem two_pow_le_levelCount {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 1 / x ≤ levelMass j) :
    2 ^ levelExp j ≤ levelCount x := by
  have hfin := ProbabilityTheory.Occupancy.finite_heavySet hasSum_altMass.summable hx
  have hsub : Set.range (fun i : Fin (2 ^ levelExp j) => (⟨j, i⟩ : levelSkeleton.Production ())) ⊆
      ProbabilityTheory.Occupancy.heavySet altMass x := by
    rintro _ ⟨i, rfl⟩
    exact h
  have hinj : Function.Injective
      (fun i : Fin (2 ^ levelExp j) => (⟨j, i⟩ : levelSkeleton.Production ())) :=
    fun a b hab => eq_of_heq (Sigma.mk.inj hab).2
  have := Set.ncard_le_ncard hsub hfin
  rwa [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at this

/-- **Only the levels above the threshold are counted**: in the sparse levels, if
`levelMass (j+1) < 1/x`, then the counting function has `ν(x) ≤ (j+1)·2^{m_j}`. -/
theorem levelCount_le {x : ℝ} {j : ℕ} (h : levelMass (j + 1) < 1 / x) :
    levelCount x ≤ (j + 1) * 2 ^ levelExp j := by
  classical
  set F : Finset (levelSkeleton.Production ()) :=
    (Finset.range (j + 1)).sigma fun i => (Finset.univ : Finset (Fin (2 ^ levelExp i)))
  have hsub : ProbabilityTheory.Occupancy.heavySet altMass x ⊆ ↑F := by
    intro p hp
    have hle : p.1 ≤ j := by
      by_contra hlt
      have := levelMass_anti (show j + 1 ≤ p.1 by omega)
      have hp' : 1 / x ≤ levelMass p.1 := hp
      linarith
    simp [F]
    omega
  calc levelCount x ≤ (↑F : Set (levelSkeleton.Production ())).ncard :=
        Set.ncard_le_ncard hsub F.finite_toSet
    _ = ∑ i ∈ Finset.range (j + 1), 2 ^ levelExp i := by
        rw [Set.ncard_coe_finset, Finset.card_sigma]
        simp
    _ ≤ ∑ _i ∈ Finset.range (j + 1), 2 ^ levelExp j :=
        Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right two_pos
          (levelExp_strictMono.monotone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    _ = (j + 1) * 2 ^ levelExp j := by simp

/-! ### The two exponents of the counting function -/

theorem levelCount_le_self {x : ℝ} (hx : 0 < x) : (levelCount x : ℝ) ≤ x :=
  ProbabilityTheory.Occupancy.nu_le_self altMass_nonneg hasSum_altMass.summable
    hasSum_altMass.tsum_eq.le hx

theorem summable_altMass_rpow {β : ℝ} (hβ : 1 / 2 < β) :
    Summable fun p => altMass p ^ β := by
  have h := poweredSum_lawD_ne_top_iff.2 hβ
  rw [poweredSum_of_isTerminal levelSkeleton_isTerminal] at h
  have hs := ENNReal.summable_toReal h
  refine hs.congr fun p => ?_
  rw [lawD_rows, ENNReal.ofReal_rpow_of_pos (levelMass_pos _),
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (levelMass_pos _) _).le]
  rfl

/-- **The counting ceiling** of sparse levels: above order one half and at `x > 0`,
`ν(x) ≤ x^β·Σ_p q_p^β`, `ν` the counting function and `q_p` the mass of the production `p`. -/
theorem levelCount_le_rpow_mul {β : ℝ} (hβ : 1 / 2 < β) {x : ℝ} (hx : 0 < x) :
    (levelCount x : ℝ) ≤ x ^ β * ∑' p, altMass p ^ β := by
  have hfin := ProbabilityTheory.Occupancy.finite_heavySet hasSum_altMass.summable hx
  rw [levelCount, ProbabilityTheory.Occupancy.nu, Set.ncard_eq_toFinset_card _ hfin]
  calc (hfin.toFinset.card : ℝ) = ∑ _p ∈ hfin.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ hfin.toFinset, x ^ β * altMass p ^ β := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' : 1 / x ≤ altMass p := hfin.mem_toFinset.1 hp
        have h1 : 1 ≤ x * altMass p := by rwa [div_le_iff₀ hx, mul_comm] at hp'
        rw [← Real.mul_rpow hx.le (altMass_nonneg p)]
        exact Real.one_le_rpow h1 (by linarith)
    _ = x ^ β * ∑ p ∈ hfin.toFinset, altMass p ^ β := by rw [Finset.mul_sum]
    _ ≤ x ^ β * ∑' p, altMass p ^ β :=
        mul_le_mul_of_nonneg_left ((summable_altMass_rpow hβ).sum_le_tsum _
          fun p _ => Real.rpow_nonneg (altMass_nonneg p) _) (Real.rpow_nonneg hx.le _)

/-- The ratio `ln ν(x) / ln x` of the counting function of sparse levels; it is `0` at `x = 1`,
where `ln x = 0`. -/
def countRatio (x : ℝ) : ℝ := Real.log (levelCount x) / Real.log x

theorem one_le_levelCount {x : ℝ} (hx : 1 / levelMass 0 ≤ x) : 1 ≤ levelCount x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by have := levelMass_pos 0; positivity) hx
  have h := two_pow_le_levelCount hx0 (j := 0) (by
    rw [one_div_le hx0 (levelMass_pos 0)]; exact hx)
  exact le_trans (Nat.one_le_two_pow) h

/-- **The ratio `ln ν(x)/ln x` of sparse levels lies in `[0, 1]`** for large `x`. -/
theorem eventually_countRatio_mem :
    ∀ᶠ x : ℝ in atTop, 0 ≤ countRatio x ∧ countRatio x ≤ 1 := by
  filter_upwards [eventually_ge_atTop (max 2 (1 / levelMass 0))] with x hx
  have hx2 : 2 ≤ x := le_of_max_le_left hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hN : (1 : ℝ) ≤ levelCount x := by exact_mod_cast one_le_levelCount (le_of_max_le_right hx)
  have hlogN : 0 ≤ Real.log (levelCount x) := Real.log_nonneg hN
  refine ⟨div_nonneg hlogN hlog.le, (div_le_one hlog).2 ?_⟩
  exact Real.log_le_log (by linarith) (levelCount_le_self (by linarith))

/-- **The upper exponent of the counting function of sparse levels is one half**:
`limsup_{x → ∞} ln ν(x)/ln x = 1/2`. -/
theorem limsup_countRatio : limsup countRatio atTop = 1 / 2 := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop countRatio :=
    isCoboundedUnder_le_of_eventually_le atTop (eventually_countRatio_mem.mono fun _ h => h.1)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop countRatio :=
    isBoundedUnder_of_eventually_le (eventually_countRatio_mem.mono fun _ h => h.2)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => limsup_le_of_le hcob ?_) ?_
  · set β := 1 / 2 + ε / 2
    have hβ : 1 / 2 < β := by simp only [β]; linarith
    set C := ∑' p, altMass p ^ β
    have hC : 0 < C := (summable_altMass_rpow hβ).tsum_pos
      (fun p => Real.rpow_nonneg (altMass_nonneg p) _) ⟨0, 0, by positivity⟩
      (Real.rpow_pos_of_pos (levelMass_pos 0) _)
    have ht : Tendsto (fun x : ℝ => Real.log C / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    filter_upwards [ht.eventually (ge_mem_nhds (half_pos hε)),
      eventually_ge_atTop (max 2 (1 / levelMass 0))] with x hsmall hx
    have hx2 : 2 ≤ x := le_of_max_le_left hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hN : (1 : ℝ) ≤ levelCount x := by
      exact_mod_cast one_le_levelCount (le_of_max_le_right hx)
    have hle : Real.log (levelCount x) ≤ β * Real.log x + Real.log C := by
      calc Real.log (levelCount x) ≤ Real.log (x ^ β * C) :=
            Real.log_le_log (by linarith) (levelCount_le_rpow_mul hβ hx0)
        _ = β * Real.log x + Real.log C := by
            rw [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne' hC.ne', Real.log_rpow hx0]
    rw [countRatio, div_le_iff₀ hlog]
    have : Real.log C ≤ ε / 2 * Real.log x := by rwa [div_le_iff₀ hlog] at hsmall
    simp only [β] at hle
    nlinarith
  · refine le_limsup_of_frequently_le ?_ hbdd
    have hS := levelNorm_pos
    have hpt : ∀ j, 1 / levelMass j = levelNorm * 4 ^ levelExp j := fun j => by
      rw [levelMass, one_div_div, div_eq_mul_inv, inv_pow, inv_inv]
    have hge : ∀ j, (1 / 2 : ℝ) * 4 ^ levelExp j ≤ 1 / levelMass j := fun j => by
      rw [hpt]; exact mul_le_mul_of_nonneg_right half_le_levelNorm (by positivity)
    have htend : Tendsto (fun j : ℕ => 1 / levelMass j) atTop atTop := by
      refine tendsto_atTop_mono hge (Tendsto.const_mul_atTop (by norm_num) ?_)
      refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
      have h1 : (j : ℝ) ≤ levelExp j := by exact_mod_cast (le_levelExp j).trans' (by omega)
      have h2 : (levelExp j : ℝ) ≤ 4 ^ levelExp j := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      linarith
    refine htend.frequently (Eventually.frequently (Eventually.of_forall fun j => ?_))
    have hm : (1 : ℝ) ≤ levelExp j := by exact_mod_cast levelExp_pos j
    have hx2 : (2 : ℝ) ≤ 1 / levelMass j := by
      refine le_trans ?_ (hge j)
      have : (4 : ℝ) ≤ 4 ^ levelExp j := by
        calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ levelExp j := pow_le_pow_right₀ (by norm_num) (levelExp_pos j)
      linarith
    have hlogx : 0 < Real.log (1 / levelMass j) := Real.log_pos (by linarith)
    have hN : (2 : ℝ) ^ levelExp j ≤ levelCount (1 / levelMass j) := by
      exact_mod_cast two_pow_le_levelCount (by linarith) (by rw [one_div_one_div])
    have hlogN : (levelExp j : ℝ) * Real.log 2 ≤ Real.log (levelCount (1 / levelMass j)) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hN
    have hlogx' : Real.log (1 / levelMass j) ≤ 2 * ((levelExp j : ℝ) * Real.log 2) := by
      rw [hpt, Real.log_mul hS.ne' (by positivity), Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have : Real.log levelNorm ≤ 0 := Real.log_nonpos hS.le levelNorm_le_one
      push_cast
      linarith
    rw [countRatio, le_div_iff₀ hlogx]
    linarith

/-- **Between two levels the count stays at the lower one**: at `y_j = 2^{m_{j+1}}`,
`ν(y_j) ≤ (j+1)·2^{m_j}`. -/
theorem levelCount_between (j : ℕ) :
    levelCount ((2 : ℝ) ^ levelExp (j + 1)) ≤ (j + 1) * 2 ^ levelExp j := by
  refine levelCount_le ?_
  set M := levelExp (j + 1)
  have hM : 2 ≤ M := (le_levelExp (j + 1)).trans' (by omega)
  have hS := half_le_levelNorm
  have hq : (2⁻¹ : ℝ) ^ M ≤ 1 / 4 := by
    calc (2⁻¹ : ℝ) ^ M ≤ 2⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
      _ = 1 / 4 := by norm_num
  have hpos : (0 : ℝ) < 2⁻¹ ^ M := by positivity
  rw [levelMass, one_div, ← inv_pow, show (4⁻¹ : ℝ) = 2⁻¹ * 2⁻¹ by norm_num, mul_pow,
    div_lt_iff₀ (by linarith)]
  nlinarith

/-- **The lower exponent of the counting function of sparse levels is zero**:
`liminf_{x → ∞} ln ν(x)/ln x = 0`. -/
theorem liminf_countRatio : liminf countRatio atTop = 0 := by
  have hcob : IsCoboundedUnder (· ≥ ·) atTop countRatio :=
    isCoboundedUnder_ge_of_eventually_le atTop (eventually_countRatio_mem.mono fun _ h => h.2)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop countRatio :=
    isBoundedUnder_of_eventually_ge (eventually_countRatio_mem.mono fun _ h => h.1)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε =>
    liminf_le_of_frequently_le ?_ hbdd) (le_liminf_of_le hcob
      (eventually_countRatio_mem.mono fun _ h => h.1))
  have htend : Tendsto (fun j : ℕ => (2 : ℝ) ^ levelExp (j + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    have h1 : (j : ℝ) ≤ levelExp (j + 1) := by
      exact_mod_cast (le_levelExp (j + 1)).trans' (by omega)
    have h2 : (levelExp (j + 1) : ℝ) ≤ 2 ^ levelExp (j + 1) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    linarith
  have hsmall : Tendsto (fun j : ℕ => (1 + Real.log 2) / (((j : ℝ) + 2) * Real.log 2)) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const (Real.log_pos one_lt_two) ?_)
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  refine htend.frequently ((hsmall.eventually (ge_mem_nhds hε)).frequently.mono fun j hj => ?_)
  rw [zero_add]
  have hl2 := Real.log_pos one_lt_two
  have hm : (1 : ℝ) ≤ levelExp j := by exact_mod_cast levelExp_pos j
  have hjm : (j : ℝ) + 1 ≤ levelExp j := by exact_mod_cast le_levelExp j
  set y := (2 : ℝ) ^ levelExp (j + 1)
  have hy : Real.log y = ((j : ℝ) + 2) * (levelExp j * Real.log 2) := by
    simp only [y, Real.log_pow, levelExp_succ]
    push_cast
    ring
  have hlogy : 0 < Real.log y := by rw [hy]; positivity
  have hN := levelCount_between j
  have hlogN : Real.log (levelCount y) ≤ (levelExp j : ℝ) * (1 + Real.log 2) := by
    rcases (Nat.zero_le (levelCount y)).eq_or_lt with h0 | h0
    · rw [← h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (levelCount y : ℝ) ≤ ((j : ℝ) + 1) * 2 ^ levelExp j := by
        have := (Nat.cast_le (α := ℝ)).2 hN
        push_cast at this
        exact this
      calc Real.log (levelCount y) ≤ Real.log (((j : ℝ) + 1) * 2 ^ levelExp j) :=
            Real.log_le_log (by exact_mod_cast h0) h1
        _ = Real.log ((j : ℝ) + 1) + levelExp j * Real.log 2 := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        _ ≤ ((j : ℝ) + 1) + levelExp j * Real.log 2 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (j : ℝ) + 1 by positivity)
            linarith
        _ ≤ (levelExp j : ℝ) * (1 + Real.log 2) := by nlinarith
  rw [countRatio, div_le_iff₀ hlogy, hy]
  rw [div_le_iff₀ (by positivity)] at hj
  have hmpos : (0 : ℝ) < levelExp j := by linarith
  nlinarith

/-- In the sparse levels, the levels `0, …, j`, level `i` counted `2^{m_i}` times with weight
`min 1 (c·q_i)`, `q_i` the mass of a production of level `i`, sum to at most `(j+1)·2^{m_j}`. -/
theorem sum_range_levels_le (j : ℕ) (c : ℝ≥0∞) :
    ∑ i ∈ Finset.range (j + 1), (2 : ℝ≥0∞) ^ levelExp i * min 1 (c * ENNReal.ofReal (levelMass i))
      ≤ (j + 1) * 2 ^ levelExp j := by
  calc ∑ i ∈ Finset.range (j + 1),
        (2 : ℝ≥0∞) ^ levelExp i * min 1 (c * ENNReal.ofReal (levelMass i))
      ≤ ∑ _i ∈ Finset.range (j + 1), (2 : ℝ≥0∞) ^ levelExp j := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine (mul_le_of_le_one_right' (min_le_left _ _)).trans ?_
        exact pow_le_pow_right₀ one_le_two
          (levelExp_strictMono.monotone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    _ = (j + 1) * 2 ^ levelExp j := by simp

/-- In the sparse levels, one level above `j` at `2^{m_{j+1}}` draws: at most `2·2^{−i}` expected
new productions at the level `j + 1 + i`. -/
theorem level_term_le (j i : ℕ) :
    (2 : ℝ≥0∞) ^ levelExp (i + (j + 1)) *
        min 1 ((2 : ℝ≥0∞) ^ levelExp (j + 1) * ENNReal.ofReal (levelMass (i + (j + 1)))) ≤
      ENNReal.ofReal (2 * 2⁻¹ ^ i) := by
  set M := levelExp (j + 1)
  set K := levelExp (i + (j + 1))
  have hreal : (2 : ℝ) ^ M * ((2 : ℝ) ^ K * levelMass (i + (j + 1))) ≤ 2 * 2⁻¹ ^ i := by
    rw [two_pow_mul_levelMass]
    have hS := half_le_levelNorm
    have hk : M + i ≤ K := by
      have := levelExp_add_le (show j + 1 ≤ i + (j + 1) by omega)
      simp only [M, K]; omega
    have h1 : (2⁻¹ : ℝ) ^ K ≤ 2⁻¹ ^ M * 2⁻¹ ^ i := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h2 : (2 : ℝ) ^ M * 2⁻¹ ^ M = 1 := by rw [← mul_pow]; norm_num
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    calc (2 : ℝ) ^ M * 2⁻¹ ^ K ≤ 2 ^ M * (2⁻¹ ^ M * 2⁻¹ ^ i) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2⁻¹ ^ i := by rw [← mul_assoc, h2, one_mul]
      _ ≤ 2 * 2⁻¹ ^ i * levelNorm := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) i]
  have heq : (2 : ℝ≥0∞) ^ K * ((2 : ℝ≥0∞) ^ M * ENNReal.ofReal (levelMass (i + (j + 1)))) =
      ENNReal.ofReal ((2 : ℝ) ^ M * ((2 : ℝ) ^ K * levelMass (i + (j + 1)))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat,
      mul_left_comm]
  calc (2 : ℝ≥0∞) ^ K * min 1 ((2 : ℝ≥0∞) ^ M * ENNReal.ofReal (levelMass (i + (j + 1))))
      ≤ (2 : ℝ≥0∞) ^ K * ((2 : ℝ≥0∞) ^ M * ENNReal.ofReal (levelMass (i + (j + 1)))) :=
        by gcongr; exact min_le_right _ _
    _ ≤ ENNReal.ofReal (2 * 2⁻¹ ^ i) := heq.le.trans (ENNReal.ofReal_le_ofReal hreal)

/-- In the sparse levels, the levels past `j` contribute at most `4` expected productions at
`2^{m_{j+1}}` draws. -/
theorem tsum_levels_gt_le (j : ℕ) :
    ∑' i, (2 : ℝ≥0∞) ^ levelExp (i + (j + 1)) *
        min 1 ((2 : ℝ≥0∞) ^ levelExp (j + 1) * ENNReal.ofReal (levelMass (i + (j + 1)))) ≤ 4 := by
  refine (ENNReal.tsum_le_tsum (level_term_le j)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left 2),
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-! ### Independent draws of derivations -/

/-- **The law of sparse levels finishes**: its derivation masses sum to one. -/
theorem extinctionVector_lawD : levelSkeleton.extinctionVector lawD.rows () = 1 := by
  rw [← tsum_derivMass, tsum_derivation_of_isTerminal levelSkeleton_isTerminal]
  simp_rw [derivMass_leaf levelSkeleton_isTerminal]
  exact lawD.tsum_rows ()

section Draws

/-- **The derivation law of sparse levels**, as a probability measure. -/
def derivLaw : Measure (levelSkeleton.Derivation ()) :=
  (levelSkeleton.derivPMF lawD.rows extinctionVector_lawD).toMeasure

/-- The derivation law is a probability measure. -/
instance isProbabilityMeasure_derivLaw : IsProbabilityMeasure
    (derivLaw : Measure (levelSkeleton.Derivation ())) := by
  unfold derivLaw; infer_instance

theorem derivLaw_singleton (τ : levelSkeleton.Derivation ()) :
    derivLaw {τ} = levelSkeleton.derivMass lawD.rows τ := by
  rw [derivLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton τ), derivPMF_apply]

theorem atomMass_derivLaw (τ : levelSkeleton.Derivation ()) :
    ProbabilityTheory.Occupancy.atomMass derivLaw τ =
      altMass (derivationEquivOfIsTerminal levelSkeleton_isTerminal τ) := by
  rw [ProbabilityTheory.Occupancy.atomMass, derivLaw_singleton,
    derivMass_of_isTerminal levelSkeleton_isTerminal, lawD_rows,
    ENNReal.toReal_ofReal (levelMass_pos _).le]
  rfl

theorem nu_derivLaw (x : ℝ) :
    ProbabilityTheory.Occupancy.nu (ProbabilityTheory.Occupancy.atomMass derivLaw) x =
      levelCount x := by
  rw [← countingFunction_lawD, countingFunction]
  congr 1
  funext τ
  rw [ProbabilityTheory.Occupancy.atomMass, derivLaw_singleton]

/-- **The mean distinct count between two levels**: at `N = 2^{m_{j+1}}` independent draws from the
law of sparse levels, at most `(j+1)·2^{m_j} + 4` distinct derivations are expected. -/
theorem lintegral_distinctCount_between (j : ℕ) :
    ∫⁻ ω, (ProbabilityTheory.Occupancy.distinctCount ω : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin (2 ^ levelExp (j + 1)) => derivLaw) ≤
      ((j + 1) * 2 ^ levelExp j + 4 : ℝ≥0∞) := by
  set M := levelExp (j + 1)
  have h0 := ProbabilityTheory.lintegral_ncard_range_le_tsum_min
    (fun _ : Fin (2 ^ M) => (derivLaw : Measure (levelSkeleton.Derivation ())))
  change ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂_ ≤ _
  refine h0.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [tsum_derivation_of_isTerminal levelSkeleton_isTerminal]
  simp_rw [derivLaw_singleton, derivMass_leaf levelSkeleton_isTerminal, lawD_rows]
  rw [tsum_level (fun k => min 1 ((2 : ℝ≥0∞) ^ M * ENNReal.ofReal (levelMass k)))]
  set g : ℕ → ℝ≥0∞ := fun k => (2 : ℝ≥0∞) ^ levelExp k *
    min 1 ((2 : ℝ≥0∞) ^ M * ENNReal.ofReal (levelMass k)) with hg
  have hsplit : ∑' i, g i = ∑ i ∈ Finset.range (j + 1), g i + ∑' i, g (i + (j + 1)) :=
    (ENNReal.summable.sum_add_tsum_nat_add').symm
  rw [hsplit]
  exact add_le_add (sum_range_levels_le j _) (tsum_levels_gt_le j)

/-- The thresholds `1/levelMass j = S·4^{m_j}` of the sparse levels, `S` the normaliser, tend to
infinity. -/
theorem tendsto_one_div_levelMass : Tendsto (fun j : ℕ => 1 / levelMass j) atTop atTop := by
  have hge : ∀ j, (1 / 2 : ℝ) * 4 ^ levelExp j ≤ 1 / levelMass j := fun j => by
    rw [levelMass, one_div_div, inv_pow, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right half_le_levelNorm (by positivity)
  refine tendsto_atTop_mono hge (Tendsto.const_mul_atTop (by norm_num) ?_)
  refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
  have h1 : (j : ℝ) ≤ levelExp j := by exact_mod_cast (le_levelExp j).trans' (by omega)
  have h2 : (levelExp j : ℝ) ≤ 4 ^ levelExp j := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  linarith

/-- **Discovery oscillates**: drawing derivations independently from the law of sparse levels,
almost surely `liminf_N ln U(N)/ln N = 0` and `limsup_N ln U(N)/ln N = 1/2`. -/
theorem ae_liminf_limsup_lawD :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (derivLaw : Measure (levelSkeleton.Derivation ()))),
      liminf (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) /
        Real.log N) atTop = 0 ∧
      limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) /
        Real.log N) atTop = 1 / 2 := by
  set P : Measure (levelSkeleton.Derivation ()) := derivLaw
  have hY : ∀ β : ℝ, 1 / 2 < β → β < 1 → ∑' τ : levelSkeleton.Derivation (), P {τ} ^ β ≠ ⊤ := by
    intro β hβ _
    simp_rw [P, derivLaw_singleton]
    exact poweredSum_lawD_ne_top_iff.2 hβ
  have hup := ProbabilityTheory.Occupancy.ae_limsup_log_distinctCountUpto_le P (γ := 1 / 2)
    (by norm_num) (by norm_num) hY
  -- the frequently large mean at the thresholds
  have hc : (0 : ℝ) < (1 - Real.exp (-1)) / 2 := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  have hfreq : ∃ᶠ N : ℕ in atTop, (1 - Real.exp (-1)) / 2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω ∂(Measure.infinitePi fun _ => P) := by
    refine (tendsto_nat_ceil_atTop.comp tendsto_one_div_levelMass).frequently
      (Eventually.frequently (Eventually.of_forall fun j => ?_))
    simp only [Function.comp]
    set x := 1 / levelMass j
    set N := ⌈x⌉₊
    have hS := levelNorm_pos
    have hxeq : x = levelNorm * 4 ^ levelExp j := by
      simp only [x]; rw [levelMass, one_div_div, inv_pow, div_inv_eq_mul]
    have h4 : (4 : ℝ) ≤ 4 ^ levelExp j := by
      calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ levelExp j := pow_le_pow_right₀ (by norm_num) (levelExp_pos j)
    have hx2 : 2 ≤ x := by
      rw [hxeq]; nlinarith [half_le_levelNorm]
    have hx0 : 0 < x := by linarith
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by
      simp only [N, ne_eq, Nat.ceil_eq_zero, not_le]; linarith)
    rw [ProbabilityTheory.Occupancy.integral_distinctCountUpto]
    have hmean : (1 - Real.exp (-1)) * (levelCount N : ℝ) ≤
        ∫ x, ((ProbabilityTheory.Occupancy.distinctCount x : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => P) := by
      have h := ProbabilityTheory.Occupancy.mul_nu_le_lintegral_distinctCount P hN1
      rw [ProbabilityTheory.Occupancy.lintegral_distinctCount_eq_ofReal, nu_derivLaw,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
          have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith)] at h
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => Nat.cast_nonneg _)).1 h
    have hcount : (2 : ℝ) ^ levelExp j ≤ levelCount N := by
      have h1 := two_pow_le_levelCount hx0 (j := j) (by simp only [x, one_div_one_div]; rfl)
      have h2 := ProbabilityTheory.Occupancy.nu_mono hasSum_altMass.summable hx0 (Nat.le_ceil x)
      have : 2 ^ levelExp j ≤ levelCount N := h1.trans h2
      exact_mod_cast this
    have hNle : (N : ℝ) ≤ (2 * 2 ^ levelExp j) ^ 2 := by
      have h1 : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
      have h2 : x ≤ 4 ^ levelExp j := by
        rw [hxeq]; nlinarith [levelNorm_le_one, (show (0 : ℝ) ≤ 4 ^ levelExp j by positivity)]
      have h3 : (2 * (2 : ℝ) ^ levelExp j) ^ 2 = 4 * 4 ^ levelExp j := by
        rw [mul_pow, ← pow_mul, mul_comm (levelExp j) 2, pow_mul]; norm_num
      rw [h3]; linarith
    have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * 2 ^ levelExp j := by
      calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 * 2 ^ levelExp j) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hNle (by norm_num)
        _ = 2 * 2 ^ levelExp j := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc (1 - Real.exp (-1)) / 2 * (N : ℝ) ^ (1 / 2 : ℝ)
        ≤ (1 - Real.exp (-1)) / 2 * (2 * 2 ^ levelExp j) :=
          mul_le_mul_of_nonneg_left hsq hc.le
      _ = (1 - Real.exp (-1)) * 2 ^ levelExp j := by ring
      _ ≤ (1 - Real.exp (-1)) * (levelCount N : ℝ) :=
          mul_le_mul_of_nonneg_left hcount (by linarith)
      _ ≤ _ := hmean
  have hlow := ProbabilityTheory.Occupancy.ae_le_limsup_log_div_log
    (X := fun N => ProbabilityTheory.Occupancy.distinctCountUpto (T := levelSkeleton.Derivation ())
        N)
    (fun N => ProbabilityTheory.Occupancy.memLp_distinctCountUpto (fun _ => P) N)
    (fun N => ProbabilityTheory.Occupancy.variance_distinctCountUpto_le (fun _ => P) N)
    ProbabilityTheory.Occupancy.distinctCountUpto_nonneg
    ProbabilityTheory.Occupancy.distinctCountUpto_le hc (by norm_num : (0 : ℝ) < 1 / 2) hfreq
  -- the frequently small mean between the levels
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      ∫ x, ((ProbabilityTheory.Occupancy.distinctCount x : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => P) ≤ (N : ℝ) ^ (0 + ε) := by
    intro ε hε
    have htend : Tendsto (fun j : ℕ => 2 ^ levelExp (j + 1)) atTop atTop := by
      refine tendsto_atTop_mono (fun j => ?_) tendsto_id
      exact ((le_levelExp (j + 1)).trans (Nat.lt_two_pow_self).le).trans' (by simp; omega)
    refine htend.frequently ((eventually_ge_atTop ⌈7 / ε⌉₊).mono fun j hj => ?_).frequently
    set m := levelExp j
    have hm1 : j + 1 ≤ m := le_levelExp j
    have hbound := lintegral_distinctCount_between j
    rw [ProbabilityTheory.Occupancy.lintegral_distinctCount_eq_ofReal] at hbound
    have hreal : ∫ x, ((ProbabilityTheory.Occupancy.distinctCount x : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin (2 ^ levelExp (j + 1)) => P) ≤ ((j : ℝ) + 1) * 2 ^ m + 4 := by
      have : ((j + 1) * 2 ^ m + 4 : ℝ≥0∞) = ENNReal.ofReal (((j : ℝ) + 1) * 2 ^ m + 4) := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow zero_le_two]
        norm_num
      rw [this] at hbound
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
    refine hreal.trans ?_
    have hj7 : 7 ≤ ε * ((j : ℝ) + 2) := by
      have h1 : 7 / ε ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
      rw [div_le_iff₀ hε] at h1; nlinarith
    have hpow : ((j : ℝ) + 1) * 2 ^ m + 4 ≤ (2 : ℝ) ^ (7 * m) := by
      have h1 : ((j : ℝ) + 1) * 2 ^ m + 4 ≤ ((j : ℝ) + 5) * 2 ^ m := by
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
        nlinarith
      have h2 : ((j : ℝ) + 5) ≤ 2 ^ (j + 5) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := j + 5)).le
      have h3 : (2 : ℝ) ^ (j + 5) * 2 ^ m ≤ 2 ^ (7 * m) := by
        rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
      nlinarith [(show (0 : ℝ) ≤ 2 ^ m by positivity)]
    refine hpow.trans ?_
    rw [zero_add, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (levelExp (j + 1)),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [levelExp_succ]
    push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hlim := ProbabilityTheory.Occupancy.ae_liminf_log_distinctCountUpto_le P le_rfl hsmall
  filter_upwards [hup, hlow, hlim] with ω h1 h2 h3
  exact ⟨le_antisymm h3 (ProbabilityTheory.Occupancy.zero_le_liminf_log_distinctCountUpto ω),
    le_antisymm h1 h2⟩

end Draws

/-! ### The clause whole -/

/-- **The upper counting exponent of sparse levels** read on derivations:
`limsup_{x → ∞} ln ν(x)/ln x = 1/2`. -/
theorem limsup_log_countingFunction_div_log :
    limsup (fun x : ℝ => Real.log (levelSkeleton.countingFunction lawD.rows () x) / Real.log x)
      atTop = 1 / 2 := by
  simp_rw [countingFunction_lawD]
  exact limsup_countRatio

/-- **The lower counting exponent of sparse levels** read on derivations:
`liminf_{x → ∞} ln ν(x)/ln x = 0`. -/
theorem liminf_log_countingFunction_div_log :
    liminf (fun x : ℝ => Real.log (levelSkeleton.countingFunction lawD.rows () x) / Real.log x)
      atTop = 0 := by
  simp_rw [countingFunction_lawD]
  exact liminf_countRatio

/-- **Counting regularity fails.** The law of sparse levels is its own pricing output at the unit
charge, with zero mean matrix and expected size one; its discovery exponent is one half; the lower
exponent of its counting function is zero, below the discovery exponent, while the upper one is
one half; and drawing derivations independently, almost surely
`liminf_N ln U(N)/ln N = 0 < 1/2 = limsup_N ln U(N)/ln N`. -/
theorem countingRegularity_fails :
    (∀ p, levelSkeleton.pricingOutput levelSkeleton.unitCharge lawD.rows
      (levelSkeleton.chargedLfp levelSkeleton.unitCharge lawD.rows) () p = lawD.rows () p) ∧
    levelSkeleton.meanMatrix lawD.rows = 0 ∧ levelSkeleton.expectedSize lawD.rows () = 1 ∧
    levelSkeleton.discoveryExponent lawD.rows () = 1 / 2 ∧
    limsup (fun x : ℝ => Real.log (levelSkeleton.countingFunction lawD.rows () x) / Real.log x)
      atTop = 1 / 2 ∧
    liminf (fun x : ℝ => Real.log (levelSkeleton.countingFunction lawD.rows () x) / Real.log x)
      atTop = 0 ∧
    liminf (fun x : ℝ => Real.log (levelSkeleton.countingFunction lawD.rows () x) / Real.log x)
      atTop < levelSkeleton.discoveryExponent lawD.rows () ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (derivLaw : Measure (levelSkeleton.Derivation ()))),
      liminf (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) /
        Real.log N) atTop = 0 ∧
      limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) /
        Real.log N) atTop = 1 / 2 :=
  ⟨pricingOutput_of_isTerminal levelSkeleton_isTerminal lawD, meanMatrix_of_isTerminal
    levelSkeleton_isTerminal _, expectedSize_of_isTerminal levelSkeleton_isTerminal lawD (),
    discoveryExponent_lawD, limsup_log_countingFunction_div_log,
    liminf_log_countingFunction_div_log, by
      rw [liminf_log_countingFunction_div_log, discoveryExponent_lawD]; norm_num,
    ae_liminf_limsup_lawD⟩

end SparseLevelsWitness

end CountableSkeleton

end PricedGrammars

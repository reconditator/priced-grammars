/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChain
public import PricedGrammars.Countable.PassStopChainUniqueness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.SeriesParallelLowerBound
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Two solved charges on a pass/stop chain of finite total pass resistance and stop conductance

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{k_n}` (`k_n ≥ 1`) at positive finite shares `m` and a
positive charge `γ`, with the pass resistances `ρ_n` and the stop conductances `g_n` of
`PricedGrammars.Countable.PassStopChainUniqueness`, let `A = Σ_n ρ_n` and `B = Σ_n g_n`. When both
sums are finite, the least fixed point `Γ̄` and the greatest fixed point `x^⊤` of the charged
operator are two different solved charges, and

`exp(−2AB)/A ≤ 1/Γ̄(R_0) − 1/x^⊤(R_0)`.

With the uniqueness half (a divergent sum of pass resistances or of stop conductances leaves one
solved charge), the solved charge of a pass/stop chain is unique exactly when one of the two sums
diverges.

## Main results

* `CountableSkeleton.isSolvedCharge_chargedLfp_passStop`,
  `CountableSkeleton.isSolvedCharge_gfp_passStop` — on every pass/stop chain the least and the
  greatest fixed point are solved charges.
* `CountableSkeleton.passStop_exp_div_le_inv_chargedLfp_sub_inv_gfp` — when both sums are
  finite, `exp(−2AB)/A ≤ 1/Γ̄(R_0) − 1/x^⊤(R_0)`.
* `CountableSkeleton.passStop_exp_div_le_inv_iterate` — the same bound between the depth-`N`
  iterates from `0` and from `⊤` at `R_0`, for every `N ≥ 1`.
* `CountableSkeleton.passStop_chargedLfp_lt_gfp` — when both sums are finite,
  `Γ̄(R_0) < x^⊤(R_0)`.
* `CountableSkeleton.passStop_chargedLfp_eq_gfp_iff` — `Γ̄ = x^⊤` iff the sum of the pass
  resistances or the sum of the stop conductances diverges.
* `CountableSkeleton.passStop_eq_of_isSolvedCharge_iff` — any two solved charges are equal iff one
  of the two sums diverges.

All under the pass/stop chain's standing hypotheses: `k_n(a) = 0`, `k_n(p) ≥ 1`, shares positive
and finite at both productions, a positive charge.

## Modeling decisions

* **The chain and its units** are those of `PricedGrammars.Countable.PassStopChainUniqueness`:
  `passStopShareProduct`, `passStopPassResistance`, `passStopStopConductance`; divergence is
  `¬ Summable` of a nonnegative real sequence, and `A`, `B` are the real sums `∑'`.
* **The two fixed points** are `chargedLfp` and `OrderHom.gfp` of `chargedPhiAtShares`; on a
  pass/stop chain both are solved charges with no further hypothesis (two productions per rule,
  shares finite, the terminal production at every level), so the uniqueness criterion needs no
  hypothesis beyond the standing ones.
* **Route.** The least fixed point lies below a supersolution, the greatest above a subsolution;
  both are built in the chain's units from the tails of the two sums (the open tail `1/Σ_{j≥N} g_j`
  and the shorted tail `Σ_{j≥N} ρ_j`), and the gap between them is bounded below by
  `seriesParallel_inv_sub_inv_ge`, then `N → ∞`.

## Scope

* Only pass/stop chains are covered: two productions per level, one terminal, one passing `k_n`
  times to the next level. The statements are facts about this witness shape, not results on every
  admissible grammar.
* The bound is the one in `A` and `B` stated above; it is not claimed sharp.

## Tags

pass/stop chain, solved charge, uniqueness, least fixed point, greatest fixed point,
pass resistance, stop conductance
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section PassStop

variable {k : ℕ → Bool → ℕ} {γ : ℕ → Bool → ℝ≥0} {m : ℕ → Bool → ℝ≥0∞}

/-- **The real pricing step in the chain's units**: for `u ≥ 0`, the step of level `n` at
`β_{n+1}·u` is `β_n·(g_n + (ρ_n + u)⁻¹)⁻¹`, with `β` the share product, `ρ` the pass resistances and
`g` the stop conductances. Here every pass reference count `k_n(p)` is nonzero, the shares are
positive and finite and the charge is positive. -/
theorem passStopStep_passStopShareProduct_mul (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    passStopStep ((m n false).toReal / γ n false) (m n true).toReal (γ n true) (k n true)
        (passStopShareProduct k m (n + 1) * u) =
      passStopShareProduct k m n *
        (passStopStopConductance k γ m n + (passStopPassResistance k γ m n + u)⁻¹)⁻¹ := by
  have hβ := passStopShareProduct_pos hk1 hm n
  have hA : 0 < (m n false).toReal := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
  have hB : 0 < (m n true).toReal := ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  have hK : (0 : ℝ) < k n true := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hk1 n))
  have hCf : (0 : ℝ) < γ n false := hγ n false
  have hCt : (0 : ℝ) < γ n true := hγ n true
  have hβs : passStopShareProduct k m (n + 1) =
      passStopShareProduct k m n * ((m n true).toReal / k n true) := by
    unfold passStopShareProduct
    rw [Finset.prod_range_succ]
  rw [hβs]
  unfold passStopStep passStopStopConductance passStopPassResistance
  have h1 : 0 < (γ n true : ℝ) + k n true * (passStopShareProduct k m n *
      ((m n true).toReal / k n true) * u) := by positivity
  have h2 : 0 < (γ n true : ℝ) / ((m n true).toReal * passStopShareProduct k m n) + u := by
    positivity
  field_simp

/-- A pass/stop chain is productive: every level has its terminal production. -/
theorem productive_passStop (hk : ∀ n, k n false = 0) : (chain (fun _ => Bool) k).Productive :=
  fun n => (chain_isProductive_iff k).mpr ⟨n, le_rfl, false, hk n⟩

/-- **The least fixed point of a pass/stop chain is a solved charge.** Here the shares are positive
and finite and the charge is positive. -/
theorem isSolvedCharge_chargedLfp_passStop (hk : ∀ n, k n false = 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) :
    (chain (fun _ => Bool) k).IsSolvedCharge γ m ((chain (fun _ => Bool) k).chargedLfp γ m) :=
  isSolvedCharge_chargedLfp (productive_passStop hk) (fun n b => hm n b)
    (hasPositiveRuleFloor_of_hasFiniteProductions (G := chain (fun _ => Bool) k)
      (fun _ => inferInstanceAs (Finite Bool)) (fun n b => hγ n b)
      fun n b => (hm n b).2)

/-- **The greatest fixed point of a pass/stop chain is a solved charge.** Here the shares are
positive and finite and the charge is positive. -/
theorem isSolvedCharge_gfp_passStop (hk : ∀ n, k n false = 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) :
    (chain (fun _ => Bool) k).IsSolvedCharge γ m
      ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp :=
  isSolvedCharge_gfp (productive_passStop hk) (fun n b => hm n b)
    (hasPositiveRuleFloor_of_hasFiniteProductions (G := chain (fun _ => Bool) k)
      (fun _ => inferInstanceAs (Finite Bool)) (fun n b => hγ n b)
      fun n b => (hm n b).2)

/-- On a pass/stop chain every pass resistance is positive. Here the shares are positive and finite
and the charge is positive. -/
theorem passStopPassResistance_pos (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) (n : ℕ) : 0 < passStopPassResistance k γ m n := by
  have := passStopShareProduct_pos hk1 hm n
  have := hγ n true
  have := ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  unfold passStopPassResistance
  positivity

/-- On a pass/stop chain every stop conductance is positive. Here the shares are positive and finite
and the charge is positive. -/
theorem passStopStopConductance_pos (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b)
    (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) (n : ℕ) : 0 < passStopStopConductance k γ m n := by
  have := passStopShareProduct_pos hk1 hm n
  have := hγ n false
  have := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
  unfold passStopStopConductance
  positivity

/-- **Both sums finite give a gap between the least and the greatest solved charge**: on a pass/stop
chain with `A = Σ_n ρ_n < ∞` (pass resistances) and `B = Σ_n g_n < ∞` (stop conductances),
`exp(−2AB)/A ≤ 1/Γ̄(R_0) − 1/x^⊤(R_0)`. By a supersolution built on the tail sums of the pass
resistances and a subsolution built on those of the stop conductances. Here the shares are positive
and finite and the charge is positive. -/
theorem passStop_exp_div_le_inv_chargedLfp_sub_inv_gfp (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    (hρs : Summable (passStopPassResistance k γ m))
    (hgs : Summable (passStopStopConductance k γ m)) :
    Real.exp (-(2 * (∑' n, passStopPassResistance k γ m n) *
        ∑' n, passStopStopConductance k γ m n)) / ∑' n, passStopPassResistance k γ m n ≤
      (((chain (fun _ => Bool) k).chargedLfp γ m) 0).toReal⁻¹ -
        ((((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp) 0).toReal⁻¹ := by
  have hl := isSolvedCharge_chargedLfp_passStop hk hγ hm
  have hu := isSolvedCharge_gfp_passStop hk hγ hm
  set ρ := passStopPassResistance k γ m with hρdef
  set g := passStopStopConductance k γ m with hgdef
  set β := passStopShareProduct k m with hβdef
  have hβ := passStopShareProduct_pos hk1 hm
  have hβ0 : β 0 = 1 := by simp [hβdef, passStopShareProduct]
  have hρp : ∀ n, 0 < ρ n := passStopPassResistance_pos hk1 hγ hm
  have hgp : ∀ n, 0 < g n := passStopStopConductance_pos hk1 hγ hm
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n => (hρp n).le
  have hg0 : ∀ n, 0 ≤ g n := fun n => (hgp n).le
  set A := ∑' n, ρ n with hAdef
  set B := ∑' n, g n with hBdef
  -- the tails
  set r : ℕ → ℝ := fun n => ∑' j, ρ (j + n) with hrdef
  set G : ℕ → ℝ := fun n => ∑' j, g (j + n) with hGdef
  have hrs : ∀ n, r n = ρ n + r (n + 1) := tsum_nat_add_eq_add_tsum hρs
  have hGs : ∀ n, G n = g n + G (n + 1) := tsum_nat_add_eq_add_tsum hgs
  have hrp : ∀ n, 0 < r n := fun n => by
    have h1 := hρp n
    have h2 : 0 ≤ r (n + 1) := tsum_nonneg fun j => hρ0 _
    rw [hrs n]; linarith
  have hGp : ∀ n, 0 < G n := fun n => by
    have h1 := hgp n
    have h2 : 0 ≤ G (n + 1) := tsum_nonneg fun j => hg0 _
    rw [hGs n]; linarith
  have hrA : ∀ n, r n ≤ A := fun n => by
    have h1 := hρs.sum_add_tsum_nat_add n
    have h2 : 0 ≤ ∑ i ∈ range n, ρ i := sum_nonneg fun i _ => hρ0 i
    change ∑' j, ρ (j + n) ≤ A
    linarith
  have hGB : ∀ n, G n ≤ B := fun n => by
    have h1 := hgs.sum_add_tsum_nat_add n
    have h2 : 0 ≤ ∑ i ∈ range n, g i := sum_nonneg fun i _ => hg0 i
    change ∑' j, g (j + n) ≤ B
    linarith
  have hApos : 0 < A := (hrp 0).trans_le (hrA 0)
  have hB0 : 0 ≤ B := (hGp 0).le.trans (hGB 0)
  -- the pricing step on vectors in the chain's units
  have hΦapp : ∀ (X : ℕ → ℝ), (∀ n, 0 < X n) → ∀ n,
      (chain (fun _ => Bool) k).chargedPhiAtShares γ m (fun j => ENNReal.ofReal (β j * X j)) n =
        ENNReal.ofReal (β n * (g n + (ρ n + X (n + 1))⁻¹)⁻¹) := fun X hX n => by
    rw [chain_chargedPhiAtShares_apply,
      chainPricingStep_passStop_ofReal hk hγ hm n (mul_pos (hβ _) (hX _)).le,
      passStopStep_passStopShareProduct_mul hk1 hγ hm n (hX _).le]
  have hD : ∀ (X : ℕ → ℝ), (∀ n, 0 < X n) → ∀ n, 0 < g n + (ρ n + X (n + 1))⁻¹ :=
    fun X hX n =>
      add_pos_of_nonneg_of_pos (hg0 n) (inv_pos.mpr (add_pos_of_nonneg_of_pos (hρ0 n) (hX _)))
  have hsup : ∀ n, (r n)⁻¹ ≤ g n + (ρ n + r (n + 1))⁻¹ := fun n => by
    rw [← hrs n]; linarith [hg0 n]
  have hsub : ∀ n, g n + (ρ n + (G (n + 1))⁻¹)⁻¹ ≤ ((G n)⁻¹)⁻¹ := fun n => by
    have h1 := inv_pos.mpr (hGp (n + 1))
    rw [inv_inv, hGs n]
    refine add_le_add le_rfl ?_
    rw [inv_le_comm₀ (by linarith [hρ0 n]) (hGp _)]
    linarith [hρ0 n]
  -- the bound at depth `N`
  have hdepth : ∀ N, r N * G N ≤ 1 →
      Real.exp (-(2 * A * B)) / A * (1 - r N * G N) ≤
        (((chain (fun _ => Bool) k).chargedLfp γ m) 0).toReal⁻¹ -
          ((((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp) 0).toReal⁻¹ := by
    intro N hN
    obtain ⟨Xs, hXs, hXst, hXsr, hXsle, -⟩ := seriesParallel_exists_eq_tail hρ0 hg0 hrp N
    obtain ⟨Xu, hXu, hXut, hXur, -, hXuge⟩ := seriesParallel_exists_eq_tail hρ0 hg0
      (t := fun n => (G n)⁻¹) (fun n => inv_pos.mpr (hGp n)) N
    have hXsr' := hXsle hsup
    have hXug' := hXuge hsub
    have hXs_sup : ∀ n, (Xs n)⁻¹ ≤ g n + (ρ n + Xs (n + 1))⁻¹ := fun n => by
      rcases lt_or_ge n N with h | h
      · exact (hXsr n h).le
      · rw [hXst n h, hXst (n + 1) (by omega)]; exact hsup n
    have hXu_sub : ∀ n, g n + (ρ n + Xu (n + 1))⁻¹ ≤ (Xu n)⁻¹ := fun n => by
      rcases lt_or_ge n N with h | h
      · exact (hXur n h).ge
      · rw [hXut n h, hXut (n + 1) (by omega)]; exact hsub n
    have hlfp : (chain (fun _ => Bool) k).chargedLfp γ m ≤
        fun j => ENNReal.ofReal (β j * Xs j) := by
      refine chargedLfp_le_of_isSupersolution fun n => ?_
      rw [hΦapp Xs hXs n]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((inv_le_comm₀ (hD Xs hXs n) (hXs n)).mpr (hXs_sup n)) (hβ n).le)
    have hgfp : (fun j => ENNReal.ofReal (β j * Xu j)) ≤
        ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp := by
      refine OrderHom.le_gfp _ fun n => ?_
      rw [hΦapp Xu hXu n]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((le_inv_comm₀ (hXu n) (hD Xu hXu n)).mpr (hXu_sub n)) (hβ n).le)
    have hl0 : (((chain (fun _ => Bool) k).chargedLfp γ m) 0).toReal ≤ Xs 0 := by
      have h := hlfp 0
      simp only [hβ0, one_mul] at h
      exact ENNReal.toReal_le_of_le_ofReal (hXs 0).le h
    have hu0 : Xu 0 ≤ ((((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp) 0).toReal := by
      have h := hgfp 0
      simp only [hβ0, one_mul] at h
      exact (ENNReal.ofReal_le_iff_le_toReal (hu.ne_top 0)).mp h
    have ha0 : Xs 0 ≤ A := (hXsr' 0).trans (hrA 0)
    have ha : ∀ n < N, ρ n + Xs (n + 1) ≤ A := fun n _ => by
      have h1 := hXsr' (n + 1)
      have h2 := hrA n
      rw [hrs n] at h2
      linarith
    have hb : ∀ n < N, 1 ≤ B * Xu (n + 1) := fun n _ => by
      have h1 := hXug' (n + 1)
      have h3 := hGp (n + 1)
      calc (1 : ℝ) = G (n + 1) * (G (n + 1))⁻¹ := (mul_inv_cancel₀ h3.ne').symm
        _ ≤ B * Xu (n + 1) := mul_le_mul (hGB _) h1 (inv_pos.mpr h3).le hB0
    have hN' : Xs N ≤ Xu N := by
      rw [hXst N le_rfl, hXut N le_rfl, ← one_div, le_div_iff₀ (hGp N)]
      exact hN
    have hreal := seriesParallel_inv_sub_inv_ge hρ0 hg0 hXs hXu hXsr hXur ha0 ha hb hN'
    have hratio : Xs N / Xu N = r N * G N := by
      rw [hXst N le_rfl, hXut N le_rfl, div_inv_eq_mul]
    rw [hratio] at hreal
    have hexp : Real.exp (-(2 * A * B)) ≤
        Real.exp (-(A * ∑ n ∈ range N, g n + B * ∑ n ∈ range N, ρ n)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have h1 : ∑ n ∈ range N, g n ≤ B := hgs.sum_le_tsum _ (fun i _ => hg0 i)
      have h2 : ∑ n ∈ range N, ρ n ≤ A := hρs.sum_le_tsum _ (fun i _ => hρ0 i)
      calc A * ∑ n ∈ range N, g n + B * ∑ n ∈ range N, ρ n ≤ A * B + B * A :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hApos.le) (mul_le_mul_of_nonneg_left h2 hB0)
        _ = 2 * A * B := by ring
    have hlpos : 0 < (((chain (fun _ => Bool) k).chargedLfp γ m) 0).toReal :=
      ENNReal.toReal_pos (hl.pos 0).ne' (hl.ne_top 0)
    calc Real.exp (-(2 * A * B)) / A * (1 - r N * G N)
        ≤ Real.exp (-(A * ∑ n ∈ range N, g n + B * ∑ n ∈ range N, ρ n)) / A *
            (1 - r N * G N) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp hApos.le)
            (by linarith)
      _ ≤ (Xs 0)⁻¹ - (Xu 0)⁻¹ := hreal
      _ ≤ _ := sub_le_sub (inv_anti₀ hlpos hl0) (inv_anti₀ (hXu 0) hu0)
  -- `N → ∞`
  have htend : Tendsto (fun N => r N * G N) atTop (𝓝 0) := by
    have h1 : Tendsto r atTop (𝓝 0) := tendsto_sum_nat_add ρ
    have h2 : Tendsto G atTop (𝓝 0) := tendsto_sum_nat_add g
    simpa using h1.mul h2
  have hev : ∀ᶠ N in atTop, r N * G N ≤ 1 := htend.eventually (Iic_mem_nhds one_pos)
  have hlim : Tendsto (fun N => Real.exp (-(2 * A * B)) / A * (1 - r N * G N)) atTop
      (𝓝 (Real.exp (-(2 * A * B)) / A * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub htend)
  rw [sub_zero, mul_one] at hlim
  exact le_of_tendsto hlim (hev.mono fun N hN => hdepth N hN)

/-- **Both sums finite give two solved charges**: on a pass/stop chain whose pass resistances and
stop conductances both have finite sums, the least fixed point is strictly below the greatest at
`R_0`. Here the shares are positive and finite and the charge is positive. -/
theorem passStop_chargedLfp_lt_gfp (hk : ∀ n, k n false = 0) (hk1 : ∀ n, k n true ≠ 0)
    (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    (hρs : Summable (passStopPassResistance k γ m))
    (hgs : Summable (passStopStopConductance k γ m)) :
    (chain (fun _ => Bool) k).chargedLfp γ m 0 <
      ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0 := by
  have hl := isSolvedCharge_chargedLfp_passStop hk hγ hm
  have hu := isSolvedCharge_gfp_passStop hk hγ hm
  have h := passStop_exp_div_le_inv_chargedLfp_sub_inv_gfp hk hk1 hγ hm hρs hgs
  have hA : 0 < ∑' n, passStopPassResistance k γ m n :=
    hρs.tsum_pos (fun n => passStopPassResistance_nonneg n) 0
      (passStopPassResistance_pos hk1 hγ hm 0)
  have hpos := div_pos (Real.exp_pos (-(2 * (∑' n, passStopPassResistance k γ m n) *
    ∑' n, passStopStopConductance k γ m n))) hA
  have hlt : (((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0).toReal⁻¹ <
      ((chain (fun _ => Bool) k).chargedLfp γ m 0).toReal⁻¹ := by linarith
  rw [inv_lt_inv₀ (ENNReal.toReal_pos (hu.pos 0).ne' (hu.ne_top 0))
    (ENNReal.toReal_pos (hl.pos 0).ne' (hl.ne_top 0))] at hlt
  exact (ENNReal.toReal_lt_toReal (hl.ne_top 0) (hu.ne_top 0)).mp hlt

/-- **The uniqueness criterion on a pass/stop chain**: the least and the greatest fixed point
coincide iff the sum of the pass resistances or the sum of the stop conductances diverges. Here the
shares are positive and finite and the charge is positive. -/
theorem passStop_chargedLfp_eq_gfp_iff (hk : ∀ n, k n false = 0) (hk1 : ∀ n, k n true ≠ 0)
    (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) :
    (chain (fun _ => Bool) k).chargedLfp γ m =
        ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp ↔
      ¬ Summable (passStopPassResistance k γ m) ∨ ¬ Summable (passStopStopConductance k γ m) := by
  have hl := isSolvedCharge_chargedLfp_passStop hk hγ hm
  have hu := isSolvedCharge_gfp_passStop hk hγ hm
  constructor
  · intro h
    by_contra hs
    rw [not_or, not_not, not_not] at hs
    exact (passStop_chargedLfp_lt_gfp hk hk1 hγ hm hs.1 hs.2).ne (congrFun h 0)
  · rintro (hs | hs)
    · exact hl.eq_of_not_summable_passStopPassResistance hk hk1 hγ hm hs hu
    · exact hl.eq_of_not_summable_passStopStopConductance hk hk1 hγ hm hs hu

/-- **One solved charge exactly when one sum diverges**: on a pass/stop chain any two solved charges
are equal iff the sum of the pass resistances or the sum of the stop conductances diverges. Here the
shares are positive and finite and the charge is positive. -/
theorem passStop_eq_of_isSolvedCharge_iff (hk : ∀ n, k n false = 0) (hk1 : ∀ n, k n true ≠ 0)
    (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) :
    (∀ x x' : ℕ → ℝ≥0∞, (chain (fun _ => Bool) k).IsSolvedCharge γ m x →
        (chain (fun _ => Bool) k).IsSolvedCharge γ m x' → x = x') ↔
      ¬ Summable (passStopPassResistance k γ m) ∨ ¬ Summable (passStopStopConductance k γ m) := by
  constructor
  · intro h
    exact (passStop_chargedLfp_eq_gfp_iff hk hk1 hγ hm).mp
      (h _ _ (isSolvedCharge_chargedLfp_passStop hk hγ hm) (isSolvedCharge_gfp_passStop hk hγ hm))
  · rintro (hs | hs) x x' hx hx'
    · exact hx.eq_of_not_summable_passStopPassResistance hk hk1 hγ hm hs hx'
    · exact hx.eq_of_not_summable_passStopStopConductance hk hk1 hγ hm hs hx'

/-- **The same bound between the iterates at depth `N`**: on a pass/stop chain with
`A = Σ_n ρ_n < ∞` (pass resistances) and `B = Σ_n g_n < ∞` (stop conductances), for every `N ≥ 1`
the iterate from `0` (the network shorted at depth `N`) and the iterate from `⊤` (open at depth `N`)
obey `exp(−2AB)/A ≤ 1/Φ^N(0)(R_0) − 1/Φ^N(⊤)(R_0)` (an infinite value read as `1/∞ = 0`). Here the
shares are positive and finite and the charge is positive. -/
theorem passStop_exp_div_le_inv_iterate (hk : ∀ n, k n false = 0) (hk1 : ∀ n, k n true ≠ 0)
    (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    (hρs : Summable (passStopPassResistance k γ m))
    (hgs : Summable (passStopStopConductance k γ m)) {N : ℕ} (hN : N ≠ 0) :
    Real.exp (-(2 * (∑' n, passStopPassResistance k γ m n) *
        ∑' n, passStopStopConductance k γ m n)) / ∑' n, passStopPassResistance k γ m n ≤
      (((chain (fun _ => Bool) k).chargedPhiAtShares γ m)^[N] 0 0).toReal⁻¹ -
        ((((chain (fun _ => Bool) k).chargedPhiAtShares γ m)^[N] ⊤ 0).toReal)⁻¹ := by
  set Φ := (chain (fun _ => Bool) k).chargedPhiAtShares γ m with hΦ
  have hl := isSolvedCharge_chargedLfp_passStop hk hγ hm
  have hu := isSolvedCharge_gfp_passStop hk hγ hm
  have h := passStop_exp_div_le_inv_chargedLfp_sub_inv_gfp hk hk1 hγ hm hρs hgs
  have hlow := (iterate_zero_le_and_le_iterate_top (G := chain (fun _ => Bool) k) γ m
    hl.fixed N).1 0
  have hup := (iterate_zero_le_and_le_iterate_top (G := chain (fun _ => Bool) k) γ m
    hu.fixed N).2 0
  -- the iterate from `0` is positive at depth `N ≥ 1`
  have hpos : 0 < (Φ^[N] 0 0) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [Function.iterate_succ_apply']
    refine lt_of_lt_of_le ?_ (Φ.monotone (zero_le : (0 : ℕ → ℝ≥0∞) ≤ Φ^[M] 0) 0)
    rw [hΦ, chain_chargedPhiAtShares_apply, Pi.zero_apply, ← ENNReal.ofReal_zero,
      chainPricingStep_passStop_ofReal hk hγ hm 0 le_rfl]
    rw [ENNReal.ofReal_zero]
    refine ENNReal.ofReal_pos.mpr (passStopStep_pos ?_
      (ENNReal.toReal_pos (hm 0 true).1.ne' (hm 0 true).2)
      (by rw [mul_zero, add_zero]; exact_mod_cast hγ 0 true))
    have := hγ 0 false
    have := ENNReal.toReal_pos (hm 0 false).1.ne' (hm 0 false).2
    positivity
  have h1 : ((chain (fun _ => Bool) k).chargedLfp γ m 0).toReal⁻¹ ≤ (Φ^[N] 0 0).toReal⁻¹ :=
    inv_anti₀ (ENNReal.toReal_pos hpos.ne' (ne_top_of_le_ne_top (hl.ne_top 0) hlow))
      (ENNReal.toReal_mono (hl.ne_top 0) hlow)
  have h2 : (Φ^[N] ⊤ 0).toReal⁻¹ ≤ (Φ.gfp 0).toReal⁻¹ := by
    by_cases ht : Φ^[N] ⊤ 0 = ⊤
    · rw [ht, ENNReal.toReal_top, inv_zero]
      exact (inv_pos.mpr (ENNReal.toReal_pos (hu.pos 0).ne' (hu.ne_top 0))).le
    · exact inv_anti₀ (ENNReal.toReal_pos (hu.pos 0).ne' (hu.ne_top 0))
        (ENNReal.toReal_mono ht hup)
  linarith

end PassStop

end CountableSkeleton

end PricedGrammars

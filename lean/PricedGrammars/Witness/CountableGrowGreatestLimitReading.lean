/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainFrozenWindow
public import PricedGrammars.Countable.ComparisonAtInfinity
public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FrozenWindowScheme
import PricedGrammars.Witness.CountableGrowGreatestFixedPointWitness

/-!
# The greatest fixed point of the pass/stop chains at infinity, and the grow values

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the stop charged `1` and the
pass production of `R_n` charged `c^{−n}`, the greatest fixed point `x^⊤` is, for `c > 0` and
`bs ≥ 1`, a solved charge, at least `L = (2bs − 1)/bs` at every rule. This module shows that for
`c ≥ 1` it is at most `L + c^{−n}` at `R_n`, so for `c > 1` it tends to `L` along the chain: `L` is
the fixed point of `t ↦ 2bs·t/(bs·t + 1)`, the pricing step with the pass charge removed. Hence
`x^⊤` agrees at infinity with the constant `L`.

What that gives for the grow values (the iterates `Φ^N(1)` read at `R_0`, which are the window
solutions frozen at `1` from `R_N` on):

* the frozen-window scheme with frozen value `L` reads `x^⊤`, by the scheme theorem
  `CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity`, because `L` agrees
  with `x^⊤` at infinity;
* the grow values lie below that scheme's values and within `(L − 1)/2^N` of them, because the
  window forgets its frozen value at the rate `2^{−N}`.

So the grow values reach `x^⊤(R_0)` as the scheme frozen at `L` does; at `bs ≥ 2` the frozen value
`1` itself does not agree with `x^⊤` at infinity
(`SolvedChargeContinuumWitness.not_agreeAtInfinity_one_gfp_of_two_le`).

## Main results

* `SolvedChargeContinuumWitness.gfp_le_ofReal_add_inv_pow` — at `c ≥ 1` and `bs ≥ 1`:
  `x^⊤(R_n) ≤ (2bs − 1)/bs + c^{−n}`.
* `SolvedChargeContinuumWitness.tendsto_gfp` — at `c > 1` and `bs ≥ 1`: `x^⊤(R_n) → (2bs − 1)/bs`.
* `SolvedChargeContinuumWitness.agreeAtInfinity_gfp` — at `c > 1` and `bs ≥ 1`: `x^⊤` agrees at
  infinity with the constant `(2bs − 1)/bs`.
* `SolvedChargeContinuumWitness.growValue_windowScheme_reads_gfp` — at `c > 1` and `bs ≥ 1`: the
  scheme frozen at `(2bs − 1)/bs` reads `x^⊤(R_0)` by the scheme theorem; the grow value at level
  `N + 1` lies below that scheme's value at `R_0` and within `((2bs − 1)/bs − 1)/2^N` of it.

## Modeling decisions

* The skeletons, charges and shares are the shipped `SolvedChargeContinuumWitness.passChain bs`,
  `passCharge c` and `halfShares`; the grow values are `CountableSkeleton.growValue`; the window
  solutions are `CountableSkeleton.chainWindowSolution`, the windows the complements of
  `Set.Ici N`.
* The bounds are written in real numbers through `ENNReal.ofReal`, as in the shipped witness.

## Scope

* Witness readings on one family of chains. The upper bound needs `c ≥ 1` (the pass charges do not
  increase along the chain); the limit and the agreement need `c > 1`. Nothing here is said at
  `c < 1`.
* The limit of the grow values itself is the shipped
  `SolvedChargeContinuumWitness.tendsto_iterate_one_gfp`; here it is read through the scheme
  frozen at `(2bs − 1)/bs` and the window's forgetting, not re-proved.

## Tags

witness, pass/stop chain, greatest fixed point, grow values, window, agreement at infinity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0} {bs : ℕ}

/-- **The real pricing step above `L = (2b − 1)/b`**: for `b ≥ 1`, `ε ≥ 0` and `t ≥ L`,
`(1/2 + (1/2)/(ε + b·t))⁻¹ ≤ L + ε/2 + (t − L)/2`. -/
theorem inv_half_add_half_div_le_of_le {b ε t : ℝ} (hb : 1 ≤ b) (hε : 0 ≤ ε)
    (ht : (2 * b - 1) / b ≤ t) :
    (1 / 2 + 1 / 2 / (ε + b * t))⁻¹ ≤ (2 * b - 1) / b + ε / 2 + (t - (2 * b - 1) / b) / 2 := by
  have hb0 : 0 < b := by linarith
  set u := t - (2 * b - 1) / b with hu
  have hu0 : 0 ≤ u := by linarith
  have hbt : b * t = 2 * b - 1 + b * u := by
    rw [hu]; field_simp; ring
  set s := ε + b * t with hs
  have hs1 : 2 * b - 1 ≤ s := by nlinarith
  have hspos : 0 < s := by linarith
  have h : (1 / 2 + 1 / 2 / s)⁻¹ = 2 * s / (s + 1) := by
    field_simp
  rw [h, div_le_iff₀ (by linarith)]
  have key : 2 * s - (2 * b - 1) / b * (s + 1) = (ε + b * u) / b := by
    rw [hs, hbt]; field_simp; ring
  have hfrac : (ε + b * u) / b ≤ (ε / 2 + u / 2) * (s + 1) := by
    rw [div_le_iff₀ hb0]
    have h2b : 2 * b ≤ s + 1 := by linarith
    have heu : 0 ≤ ε + u := by linarith
    have h1 : (ε + u) * b ≤ (ε / 2 + u / 2) * (s + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hb heu]
  nlinarith

/-- The iterates from a constant `t ≥ 0`, in real numbers: `Φ^j(t)(R_n)` is `j` real pricing steps
backward from `t`. Here `c > 0` and `Φ` is the charged operator of the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the stop charged `1` and the pass of `R_n` charged
`c^{−n}`. -/
theorem iterate_ofReal_apply (hc : c ≠ 0) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    ∀ n, (⇑((passChain bs).chargedPhiAtShares (passCharge c) halfShares))^[j]
        (fun _ ↦ ENNReal.ofReal t) n = ENNReal.ofReal (realBack c bs n j t) := by
  have hcpos : (0 : ℝ) < c := by positivity
  induction j with
  | zero => intro n; simp [realBack]
  | succ j ih =>
    intro n
    rw [Function.iterate_succ_apply', chargedPhiAtShares_ofReal hc _
      (realBack_nonneg hcpos (Nat.cast_nonneg bs) j (n + 1) ht) n (ih (n + 1))]
    rfl

/-- **At `c ≥ 1` the greatest fixed point at `R_n` is at most `(2bs − 1)/bs + c^{−n}`.** Here
`bs ≥ 1`, and the chain is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the
stop charged `1` and the pass of `R_n` charged `c^{−n}`. -/
theorem gfp_le_ofReal_add_inv_pow (hc : 1 ≤ c) (hbs : bs ≠ 0) (n : ℕ) :
    ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp n ≤
      ENNReal.ofReal ((2 * bs - 1) / bs + ((c : ℝ)⁻¹) ^ n) := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  have hx := isSolvedCharge_greatest (bs := bs) hc0
  set x := ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp
  set L : ℝ := (2 * bs - 1) / bs with hL
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ (by linarith)]; linarith
  set ε : ℕ → ℝ := fun n ↦ ((c : ℝ)⁻¹) ^ n with hε
  have hε0 : ∀ n, 0 ≤ ε n := fun n ↦ by positivity
  have hεs : ∀ n, ε (n + 1) ≤ ε n := fun n ↦ by
    simp only [hε, pow_succ]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hcr)
  have hlo : ∀ n, L ≤ (x n).toReal := fun n ↦
    (ENNReal.ofReal_le_iff_le_toReal (hx.ne_top n)).mp (le_gfp hc0 hbs n)
  have hhi : ∀ n, (x n).toReal ≤ 2 := fun n ↦ by
    rw [toReal_eq hc0 hx n]
    exact realStep_le_two hcpos (Nat.cast_nonneg bs) n ENNReal.toReal_nonneg
  have hk : ∀ k n, (x n).toReal ≤ L + ε n + (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => intro n; simp only [pow_zero]; linarith [hhi n, hε0 n]
    | succ k ih =>
      intro n
      rw [toReal_eq hc0 hx n]
      refine (inv_half_add_half_div_le_of_le hb (hε0 n) (hlo (n + 1))).trans ?_
      have := ih (n + 1)
      rw [pow_succ]
      linarith [hεs n, hε0 n]
  have hlim : Tendsto (fun k : ℕ ↦ L + ε n + ((1 : ℝ) / 2) ^ k) atTop (𝓝 (L + ε n)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hle : (x n).toReal ≤ L + ε n := ge_of_tendsto' hlim fun k ↦ hk k n
  rw [← ENNReal.ofReal_toReal (hx.ne_top n)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **At `c > 1` the greatest fixed point tends to `(2bs − 1)/bs` along the chain.** Here `bs ≥ 1`,
and the chain is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the stop
charged `1` and the pass of `R_n` charged `c^{−n}`. -/
theorem tendsto_gfp (hc : 1 < c) (hbs : bs ≠ 0) :
    Tendsto ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp atTop
      (𝓝 (ENNReal.ofReal ((2 * bs - 1) / bs))) := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
  have hcr : (1 : ℝ) < c := by exact_mod_cast hc
  have hup : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * bs - 1) / bs + ((c : ℝ)⁻¹) ^ n)) atTop
      (𝓝 (ENNReal.ofReal ((2 * bs - 1) / bs))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2 * bs - 1) / bs + ((c : ℝ)⁻¹) ^ n) atTop
        (𝓝 ((2 * bs - 1) / bs + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0 : ℝ) ≤ (c : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hcr))
    simpa using ENNReal.tendsto_ofReal h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (le_gfp hc0 hbs)
    (gfp_le_ofReal_add_inv_pow hc.le hbs)

/-- **At `c > 1` the greatest fixed point agrees at infinity with the constant `(2bs − 1)/bs`.**
Here `bs ≥ 1`, and the chain is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`,
the stop charged `1` and the pass of `R_n` charged `c^{−n}`. -/
theorem agreeAtInfinity_gfp (hc : 1 < c) (hbs : bs ≠ 0) :
    AgreeAtInfinity (fun _ ↦ ENNReal.ofReal ((2 * bs - 1) / bs))
      ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp := by
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  have hL : (0 : ℝ) < (2 * bs - 1) / bs := div_pos (by linarith) (by linarith)
  have hL0 : ENNReal.ofReal ((2 * bs - 1) / bs) ≠ 0 := by simpa using hL
  refine (agreeAtInfinity_of_tendsto_div (fun _ ↦ hL0) (fun _ ↦ ENNReal.ofReal_ne_top) ?_).symm
  rw [Nat.cofinite_eq_atTop, ← ENNReal.div_self hL0 ENNReal.ofReal_ne_top]
  exact ENNReal.Tendsto.div_const (tendsto_gfp hc hbs) (Or.inr hL0)

/-- **The grow values of the pass/stop chain read through the frozen-window scheme** (`c > 1`,
`bs ≥ 1`, `L = (2bs − 1)/bs`): the window solutions frozen at `L` from `R_N` on, read at `R_0`,
tend to the greatest fixed point there, by the scheme theorem
`CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity`; and the grow value at
level `N + 1` at `R_0` lies below the window solution frozen at `L` and within `(L − 1)/2^N` of
it. -/
theorem growValue_windowScheme_reads_gfp (hc : 1 < c) (hbs : bs ≠ 0) :
    Tendsto (fun N ↦ chainWindowSolution (fun _ b ↦ bs * b.toNat) (passCharge c) halfShares N
        (fun _ ↦ ENNReal.ofReal ((2 * bs - 1) / bs)) 0) atTop
      (𝓝 (((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp 0)) ∧
    ∀ N, (passChain bs).growValue (passCharge c) halfShares (N + 1) 0 ≤
        chainWindowSolution (fun _ b ↦ bs * b.toNat) (passCharge c) halfShares N
          (fun _ ↦ ENNReal.ofReal ((2 * bs - 1) / bs)) 0 ∧
      (chainWindowSolution (fun _ b ↦ bs * b.toNat) (passCharge c) halfShares N
          (fun _ ↦ ENNReal.ofReal ((2 * bs - 1) / bs)) 0).toReal -
        ((passChain bs).growValue (passCharge c) halfShares (N + 1) 0).toReal ≤
        ((2 * bs - 1) / bs - 1) / 2 ^ N := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
  have hcpos : (0 : ℝ) < c := by positivity
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  have hL1 : (1 : ℝ) ≤ (2 * bs - 1) / bs := by rw [le_div_iff₀ (by linarith)]; linarith
  have hL0 : (0 : ℝ) ≤ (2 * bs - 1) / bs := zero_le_one.trans hL1
  have hx := isSolvedCharge_greatest (bs := bs) hc0
  set L : ℝ := (2 * bs - 1) / bs
  set w : ℕ → ℕ → ℝ≥0∞ := fun N ↦ chainWindowSolution (fun _ b ↦ bs * b.toNat)
    (passCharge c) halfShares N (fun _ ↦ ENNReal.ofReal L)
  have hw : ∀ N n, w N n = ENNReal.ofReal (realBack c bs n (N - n) L) := fun N n ↦
    iterate_ofReal_apply hc0 hL0 (N - n) n
  have hgv : ∀ N, (passChain bs).growValue (passCharge c) halfShares (N + 1) 0 =
      ENNReal.ofReal (realBack c bs 0 N 1) := fun N ↦ by
    rw [growValue_succ_eq_iterate hbs, iterate_one_apply hc0]
  refine ⟨?_, fun N ↦ ?_⟩
  · have hy : ∀ N, (passChain bs).layerPhiAtShares (passCharge c) halfShares (Set.Ici N)
        (fun _ ↦ ENNReal.ofReal L) (w N) = w N := fun N ↦
      chain_layerPhiAtShares_chainWindowSolution _ _ N _
    have hpos : (passChain bs).IsPositiveCharge (passCharge c) := fun n b ↦ passCharge_pos hc0 n b
    have hm : (passChain bs).IsUnnormalizedShares halfShares := isShareProfile_halfShares.1
    exact tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity
      (exists_pos_of_isPositiveCharge hpos) hm hx (Z := Set.Ici) (l := atTop)
      (fun N ↦ by simp) (fun R ↦ (eventually_gt_atTop R).mono fun N hN ↦ by simpa using hN)
      hy (fun N n ↦ by rw [hw]; exact ENNReal.ofReal_ne_top)
      (fun N n _ ↦ by
        rw [hw, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact zero_lt_one.trans_le (one_le_realBack_of_one_le hcpos hb _ n hL1))
      (agreeAtInfinity_gfp hc hbs) 0
  · have hw0 : w N 0 = ENNReal.ofReal (realBack c bs 0 N L) := by rw [hw]; rfl
    change _ ≤ w N 0 ∧ (w N 0).toReal - _ ≤ _
    rw [hgv, hw0, ENNReal.toReal_ofReal (realBack_nonneg hcpos (Nat.cast_nonneg bs) N 0 hL0),
      ENNReal.toReal_ofReal (realBack_nonneg hcpos (Nat.cast_nonneg bs) N 0 zero_le_one)]
    exact ⟨ENNReal.ofReal_le_ofReal
        (realBack_mono hcpos (Nat.cast_nonneg bs) N 0 zero_le_one hL1),
      realBack_sub_le_of_one_le hcpos hb N 0 le_rfl hL1⟩

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars

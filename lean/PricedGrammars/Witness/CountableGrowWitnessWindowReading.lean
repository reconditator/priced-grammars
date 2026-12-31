/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComparisonAtInfinity
public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableVanishingStopGrowWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ChainFrozenWindow
import PricedGrammars.Countable.FrozenWindowScheme
import PricedGrammars.Countable.SolvedChargeComparison
import PricedGrammars.Witness.CountableGrowGreatestFixedPointWitness

/-!
# The grow grammars of the pass/stop chains as a frozen-window scheme

On the pass/stop chain `R_n → a | R_{n+1}^{bs}` every rule has productive depth one, so the grow
value at level `N + 1` is `Φ^N(1)`, the `N`-th iterate of the charged operator from the stop's
own charge `1`. On a chain that iterate, read at `R_0`, is the solution on the window
`{R_0, …, R_{N−1}}` of the scheme that freezes every rule from `R_N` on at the value `1`
(`CountableSkeleton.chain_layerPhiAtShares_eq_self_apply_zero`). So the grow values at `R_0` are a
frozen-window scheme with frozen values `1`, and the scheme theorem
`CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity` says which solved
charge they read: the one that agrees with `1` at infinity, when there is one.

This module reads the two grow witnesses of the pass/stop chains that way.

* At the charge `c^{−n}` on the pass production of `R_n` and the shares `1/2`, with one reference
  in the pass production and `c > 1`, the greatest fixed point lies between `1` and `1 + c^{−n}`
  at `R_n`, so it agrees with `1` at infinity: the grow values read the greatest fixed point
  because the frozen value agrees with it at infinity.
* With two or more references in the pass production and `c > 0`, or with one reference and
  `0 < c ≤ 1`, the greatest fixed point stays at least `3/2`, respectively `4/3`, at every rule, so
  it does not agree with `1` at infinity: there the grow values still tend to the greatest fixed
  point (`SolvedChargeContinuumWitness.tendsto_iterate_one_gfp`), but not as a case of the scheme
  theorem.
* On the chain with the vanishing stop share, the constant `1` is a subsolution and
  `1 + 2·2^{−n}` a supersolution, so a solved charge lies between them; it agrees with `1` at
  infinity, it is the only solved charge that does, the grow values at `R_0` tend to its value
  there, and that value is strictly between the least and the greatest fixed point.

## Main results

* `PricedGrammars.agreeAtInfinity_one_of_tendsto` and
  `PricedGrammars.not_agreeAtInfinity_one_of_ofReal_le` — a vector on the naturals tending to `1`
  agrees with `1` at infinity; one bounded below by a constant `r > 1` does not.
* `SolvedChargeContinuumWitness.gfp_le_ofReal_one_add_inv_pow` — one reference, `c > 1`: the
  greatest fixed point at `R_n` is at most `1 + c^{−n}`.
* `SolvedChargeContinuumWitness.agreeAtInfinity_one_gfp` — one reference, `c > 1`: the greatest
  fixed point agrees with `1` at infinity.
* `SolvedChargeContinuumWitness.growValue_windowScheme_tendsto_gfp` — one reference, `c > 1`: the
  grow value at level `N + 1`, at `R_0`, is the window solution frozen at `1` from `R_N` on; the
  frozen value `1` agrees at infinity with the greatest fixed point; and the grow values at `R_0`
  tend to the greatest fixed point there, by the scheme theorem.
* `SolvedChargeContinuumWitness.not_agreeAtInfinity_one_gfp_of_two_le` and
  `SolvedChargeContinuumWitness.not_agreeAtInfinity_one_gfp_of_le_one` — at two or more
  references (any `c > 0`), or at one reference and `0 < c ≤ 1`, the greatest fixed point does not
  agree with `1` at infinity.
* `VanishingStopGrowWitness.growValue_windowScheme_reads_between` — on the chain with the
  vanishing stop share: the grow value at level `N + 1`, at `R_0`, is the window solution frozen
  at `1` from `R_N` on; some solved charge `x` agrees with `1` at infinity, and every solved
  charge that does is `x`; the grow values at `R_0` tend to `x(R_0)`, which is
  `⨆_j Φ^j(1)(R_0)` and lies strictly between the least and the greatest fixed point at `R_0`.

## Modeling decisions

* The skeletons, charges and shares are those of the shipped witnesses:
  `SolvedChargeContinuumWitness.passChain`, `passCharge c`, `halfShares`, and
  `VanishingStopGrowWitness.vanishingCharge`, `vanishingShares` on `passChain 1`. The grow values
  are the library's `CountableSkeleton.growValue`; the windows are the complements of
  `Set.Ici N`, exhausting the rules as `N → ∞`.
* "At infinity" is `AgreeAtInfinity`, read along the cofinite filter of the rules, which on the
  naturals is `atTop`.

## Scope

* These are readings of two witness grammars; the general statements they instantiate are
  `CountableSkeleton.chain_layerPhiAtShares_eq_self_apply_zero` (any chain) and
  `CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity` (any countable
  skeleton).
* With two or more references in the pass production, or at `0 < c ≤ 1`, nothing here derives the
  limit of the grow values from the scheme theorem; the limit itself is
  `SolvedChargeContinuumWitness.tendsto_iterate_one_gfp`.
* The witnesses' own statements are not restated here; nothing here bounds a rate.

## Tags

witness, grow grammar, pass/stop chain, window, frozen rules, solved charge, agreement at infinity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

/-- A vector on the naturals tending to `1` agrees with the constant `1` at infinity. -/
theorem agreeAtInfinity_one_of_tendsto {x : ℕ → ℝ≥0∞} (h : Tendsto x atTop (𝓝 1)) :
    AgreeAtInfinity 1 x := by
  refine (agreeAtInfinity_of_tendsto_div (fun _ ↦ one_ne_zero) (fun _ ↦ ENNReal.one_ne_top)
    ?_).symm
  rw [Nat.cofinite_eq_atTop]
  simpa using h

/-- A vector on the naturals bounded below by a constant `r > 1` does not agree with the constant
`1` at infinity. -/
theorem not_agreeAtInfinity_one_of_ofReal_le {x : ℕ → ℝ≥0∞} {r : ℝ} (hr : 1 < r)
    (h : ∀ n, ENNReal.ofReal r ≤ x n) : ¬ AgreeAtInfinity 1 x := by
  intro hx
  have hr0 : 0 < r := zero_lt_one.trans hr
  have ha : ENNReal.ofReal (2 / (1 + r)) < 1 :=
    ENNReal.ofReal_lt_one.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨n, -, hn⟩ := (hx _ ha).exists
  have h1 : ENNReal.ofReal (2 / (1 + r)) * ENNReal.ofReal r ≤ 1 :=
    (mul_le_mul_right (h n) _).trans hn
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one, div_mul_eq_mul_div,
    div_le_one (by linarith)] at h1
  linarith

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-- The pricing step of the pass/stop chain with one reference is at most the mean of `1` and its
argument: `(1/2 + (1/2)/s)⁻¹ ≤ (1 + s)/2` for `s > 0`. -/
theorem inv_half_add_half_div_le {s : ℝ} (hs : 0 < s) : (1 / 2 + 1 / 2 / s)⁻¹ ≤ (1 + s) / 2 := by
  have h : 1 / 2 + 1 / 2 / s = (s + 1) / (2 * s) := by field_simp
  rw [h, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (s - 1)]

/-- **One reference, `c > 1`: the greatest fixed point at `R_n` is at most `1 + c^{−n}`.** Here the
chain is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the shares `1/2`, the stop charged `1` and the
pass of `R_n` charged `c^{−n}`. -/
theorem gfp_le_ofReal_one_add_inv_pow (hc : 1 < c) (n : ℕ) :
    ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n ≤
      ENNReal.ofReal (1 + ((c : ℝ)⁻¹) ^ n) := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
  have hcr : (1 : ℝ) < c := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hx := isSolvedCharge_greatest (bs := 1) hc0
  set x := ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp
  set ε : ℕ → ℝ := fun n ↦ ((c : ℝ)⁻¹) ^ n with hε
  have hε0 : ∀ n, 0 ≤ ε n := fun n ↦ by positivity
  have hεs : ∀ n, ε (n + 1) ≤ ε n := fun n ↦ by
    simp only [hε, pow_succ]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hcr.le)
  have hlo : ∀ n, 1 ≤ (x n).toReal := fun n ↦ by
    have h := le_gfp hc0 one_ne_zero n
    norm_num at h
    simpa using ENNReal.toReal_mono (hx.ne_top n) h
  have hrec : ∀ n, (x n).toReal = (1 / 2 + 1 / 2 / (ε n + (x (n + 1)).toReal))⁻¹ := fun n ↦ by
    rw [toReal_eq hc0 hx n]
    simp [hε]
  have hhi : ∀ n, (x n).toReal ≤ 2 := fun n ↦ by
    rw [toReal_eq hc0 hx n]
    exact realStep_le_two hcpos (Nat.cast_nonneg 1) n ENNReal.toReal_nonneg
  have hk : ∀ k n, (x n).toReal ≤ 1 + ε n + (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => intro n; simp only [pow_zero]; linarith [hhi n, hε0 n]
    | succ k ih =>
      intro n
      have hs : 0 < ε n + (x (n + 1)).toReal := by linarith [hε0 n, hlo (n + 1)]
      rw [hrec n]
      refine (inv_half_add_half_div_le hs).trans ?_
      have := ih (n + 1)
      rw [pow_succ]
      linarith [hεs n]
  have hlim : Tendsto (fun k : ℕ ↦ 1 + ε n + ((1 : ℝ) / 2) ^ k) atTop (𝓝 (1 + ε n)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hle : (x n).toReal ≤ 1 + ε n := ge_of_tendsto' hlim fun k ↦ hk k n
  rw [← ENNReal.ofReal_toReal (hx.ne_top n)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **One reference, `c > 1`: the greatest fixed point agrees with `1` at infinity.** Here the chain
is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the shares `1/2`, the stop charged `1` and the pass
of `R_n` charged `c^{−n}`. -/
theorem agreeAtInfinity_one_gfp (hc : 1 < c) :
    AgreeAtInfinity 1 ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
  have hcr : (1 : ℝ) < c := by exact_mod_cast hc
  refine agreeAtInfinity_one_of_tendsto ?_
  have hup : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + ((c : ℝ)⁻¹) ^ n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 + ((c : ℝ)⁻¹) ^ n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0 : ℝ) ≤ (c : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hcr))
    have h := ENNReal.tendsto_ofReal h0
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n ↦ ?_)
    (gfp_le_ofReal_one_add_inv_pow hc)
  have h := le_gfp hc0 one_ne_zero n
  norm_num at h
  exact h

/-- The iterates from `1` on the pass/stop chain are at least `1` at every rule. Here `c > 0`,
`bs ≥ 1`, and the iterated operator is the charged operator of the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the stop charged `1` and the pass of `R_n` charged
`c^{−n}`. -/
theorem one_le_iterate_one (hc : c ≠ 0) {bs : ℕ} (hbs : bs ≠ 0) (j n : ℕ) :
    1 ≤ (⇑((passChain bs).chargedPhiAtShares (passCharge c) halfShares))^[j] 1 n := by
  have hcpos : (0 : ℝ) < c := by positivity
  have hb : (1 : ℝ) ≤ bs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbs
  rw [iterate_one_apply hc j n, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_realBack_of_one_le hcpos hb j n le_rfl)

/-- **The first grow witness read through the frozen-window scheme** (one reference, `c > 1`): the
grow value at level `N + 1`, at `R_0`, is every window solution frozen at `1` from `R_N` on, read at
`R_0`; the frozen value `1` agrees at infinity with the greatest fixed point; and the grow values at
`R_0` tend to the greatest fixed point there, by the scheme theorem
`CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity`. Here the chain is the
pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the shares `1/2`, the stop charged `1` and the pass of
`R_n` charged `c^{−n}`. -/
theorem growValue_windowScheme_tendsto_gfp (hc : 1 < c) :
    (∀ (N : ℕ) (y : ℕ → ℝ≥0∞),
      (passChain 1).layerPhiAtShares (passCharge c) halfShares (Set.Ici N) 1 y = y →
        (passChain 1).growValue (passCharge c) halfShares (N + 1) 0 = y 0) ∧
    AgreeAtInfinity 1 ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp ∧
    Tendsto (fun N ↦ (passChain 1).growValue (passCharge c) halfShares (N + 1) 0) atTop
      (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0)) := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
  have hx := isSolvedCharge_greatest (bs := 1) hc0
  have hgv : ∀ N, (passChain 1).growValue (passCharge c) halfShares (N + 1) 0 =
      (⇑((passChain 1).chargedPhiAtShares (passCharge c) halfShares))^[N] 1 0 := fun N ↦ by
    rw [growValue_succ_eq_iterate one_ne_zero]
  refine ⟨fun N y hy ↦ ?_, agreeAtInfinity_one_gfp hc, ?_⟩
  · rw [hgv, chain_layerPhiAtShares_eq_self_apply_zero _ _ hy]
  · set w : ℕ → ℕ → ℝ≥0∞ := fun N ↦ chainWindowSolution (fun _ b ↦ 1 * b.toNat)
      (passCharge c) halfShares N 1
    have hw1 : ∀ N n, 1 ≤ w N n := fun N n ↦ one_le_iterate_one hc0 one_ne_zero _ n
    have hwt : ∀ N n, w N n ≠ ⊤ := fun N n ↦ by
      refine ne_top_of_le_ne_top (hx.ne_top n) ?_
      have h1 : (1 : ℕ → ℝ≥0∞) ≤ ((passChain 1).chargedPhiAtShares (passCharge c)
          halfShares).gfp := fun m ↦ by
        have h := le_gfp hc0 one_ne_zero m
        norm_num at h
        exact h
      calc w N n ≤ (⇑((passChain 1).chargedPhiAtShares (passCharge c) halfShares))^[N - n]
            ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n :=
            Monotone.iterate ((passChain 1).chargedPhiAtShares (passCharge c)
              halfShares).monotone _ h1 n
        _ = _ := by rw [Function.iterate_fixed hx.fixed]
    have hy : ∀ N, (passChain 1).layerPhiAtShares (passCharge c) halfShares (Set.Ici N) 1 (w N) =
        w N := fun N ↦ chain_layerPhiAtShares_chainWindowSolution _ _ N 1
    have hpos : (passChain 1).IsPositiveCharge (passCharge c) := fun n b ↦ passCharge_pos hc0 n b
    have hm : (passChain 1).IsUnnormalizedShares halfShares := isShareProfile_halfShares.1
    have hlim := tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity
      (exists_pos_of_isPositiveCharge hpos) hm hx (Z := Set.Ici) (l := atTop) (g := 1) (y := w)
      (fun N ↦ by simp)
      (fun R ↦ (eventually_gt_atTop R).mono fun N hN ↦ by simpa using hN)
      hy
      (fun N n ↦ hwt N n) (fun N n _ ↦ (zero_lt_one.trans_le (hw1 N n)).ne')
      (agreeAtInfinity_one_gfp hc) 0
    refine hlim.congr fun N ↦ ?_
    rw [hgv]
    simp only [w, chainWindowSolution, Nat.sub_zero]

/-- **Two or more references and `c > 0`: the greatest fixed point does not agree with `1` at
infinity**; it is at least `3/2` at every rule. Here the chain is the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩^{bs}` at the shares `1/2`, the stop charged `1` and the pass of `R_n` charged
`c^{−n}`. -/
theorem not_agreeAtInfinity_one_gfp_of_two_le (hc : c ≠ 0) {bs : ℕ} (hbs : 2 ≤ bs) :
    ¬ AgreeAtInfinity 1 ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).gfp := by
  refine not_agreeAtInfinity_one_of_ofReal_le (r := 3 / 2) (by norm_num) fun n ↦ ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_gfp hc (by omega) n)
  have hb : (2 : ℝ) ≤ bs := by exact_mod_cast hbs
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **One reference at `0 < c ≤ 1`: the greatest fixed point does not agree with `1` at infinity**;
it is at least `4/3` at every rule. Here the chain is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at
the shares `1/2`, the stop charged `1` and the pass of `R_n` charged `c^{−n}`. -/
theorem not_agreeAtInfinity_one_gfp_of_le_one (hc0 : c ≠ 0) (hc : c ≤ 1) :
    ¬ AgreeAtInfinity 1 ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp := by
  have hx := isSolvedCharge_greatest (bs := 1) hc0
  have hcpos : (0 : ℝ) < c := by positivity
  have hcr : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine not_agreeAtInfinity_one_of_ofReal_le (r := 4 / 3) (by norm_num) fun n ↦ ?_
  have hlo : 1 ≤ (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp
      (n + 1)).toReal := by
    have h := le_gfp hc0 one_ne_zero (n + 1)
    norm_num at h
    simpa using ENNReal.toReal_mono (hx.ne_top (n + 1)) h
  have hε : 1 ≤ ((c : ℝ)⁻¹) ^ n := one_le_pow₀ (one_le_inv₀ hcpos |>.mpr hcr)
  rw [← ENNReal.ofReal_toReal (hx.ne_top n), toReal_eq hc0 hx n]
  refine ENNReal.ofReal_le_ofReal ?_
  set s : ℝ := ((c : ℝ)⁻¹) ^ n + ((1 : ℕ) : ℝ) *
    (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp (n + 1)).toReal
  have hs : 2 ≤ s := by simp only [s, Nat.cast_one, one_mul]; linarith
  have hq : 1 / 2 + 1 / 2 / s ≤ 3 / 4 := by
    have : 1 / 2 / s ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hq0 : 0 < 1 / 2 + 1 / 2 / s := by positivity
  rw [le_inv_comm₀ (by norm_num) hq0]
  linarith

end SolvedChargeContinuumWitness

namespace VanishingStopGrowWitness

open SolvedChargeContinuumWitness (passChain)

/-- **The second grow witness read through the frozen-window scheme** (the vanishing stop share):
the grow value at level `N + 1`, at `R_0`, is every window solution frozen at `1` from `R_N` on,
read at `R_0`; some solved charge `x` agrees with `1` at infinity, and every solved charge that does
is `x`; the grow values at `R_0` tend to `x(R_0)`, by the scheme theorem
`CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity`; and `x(R_0)` is
`⨆_j Φ^j(1)(R_0)`, strictly between the least and the greatest fixed point at `R_0`. Here the chain
is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`, `Φ` its charged operator, with the share `2^{−n}/4`
and the charge `1` on the stop of `R_n`, and the share `1 − 2^{−n}/4` and the charge `4^{−n}` on the
pass. -/
theorem growValue_windowScheme_reads_between :
    (∀ (N : ℕ) (y : ℕ → ℝ≥0∞),
      (passChain 1).layerPhiAtShares vanishingCharge vanishingShares (Set.Ici N) 1 y = y →
        (passChain 1).growValue vanishingCharge vanishingShares (N + 1) 0 = y 0) ∧
    ∃ x, (passChain 1).IsSolvedCharge vanishingCharge vanishingShares x ∧
      AgreeAtInfinity 1 x ∧
      (∀ x', (passChain 1).IsSolvedCharge vanishingCharge vanishingShares x' →
        AgreeAtInfinity 1 x' → x' = x) ∧
      Tendsto (fun N ↦ (passChain 1).growValue vanishingCharge vanishingShares (N + 1) 0) atTop
        (𝓝 (x 0)) ∧
      x 0 = ⨆ j, (⇑Φ)^[j] 1 0 ∧
      (passChain 1).chargedLfp vanishingCharge vanishingShares 0 < x 0 ∧
      x 0 < OrderHom.gfp Φ 0 := by
  have hgv : ∀ N, (passChain 1).growValue vanishingCharge vanishingShares (N + 1) 0 =
      (⇑Φ)^[N] 1 0 := fun N ↦ by rw [growValue_succ_eq_iterate]
  refine ⟨fun N y hy ↦ ?_, ?_⟩
  · rw [hgv, chain_layerPhiAtShares_eq_self_apply_zero _ _ hy]
  set s : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 + 2 * (1 / 2 : ℝ) ^ n)
  have h1s : (1 : ℕ → ℝ≥0∞) ≤ s := fun n ↦ by
    rw [Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [(by positivity : (0 : ℝ) ≤ 2 * (1 / 2) ^ n)])
  obtain ⟨x, hx, h1x, hxs⟩ := exists_isSolvedCharge_of_isSubsolution_le one_le_Φ_one
    (fun _ ↦ zero_lt_one) isSupersolution_one_add h1s (fun _ ↦ ENNReal.ofReal_ne_top)
  have hagree : AgreeAtInfinity 1 x := by
    refine agreeAtInfinity_one_of_tendsto ?_
    have hup : Tendsto (fun n ↦ ENNReal.ofReal (1 + 2 * (1 / 2 : ℝ) ^ n)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 + 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 + 2 * 0)) :=
        tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 2)
      have h := ENNReal.tendsto_ofReal h0
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup h1x hxs
  set w : ℕ → ℕ → ℝ≥0∞ := fun N ↦ chainWindowSolution (fun _ b ↦ 1 * b.toNat)
    vanishingCharge vanishingShares N 1
  have hw1 : ∀ N n, 1 ≤ w N n := fun N n ↦ monotone_iterate_one (Nat.zero_le (N - n)) n
  have hwt : ∀ N n, w N n ≠ ⊤ := fun N n ↦ by
    refine ne_top_of_le_ne_top (hx.ne_top n) ?_
    calc w N n ≤ (⇑Φ)^[N - n] x n := Monotone.iterate Φ.monotone _ h1x n
      _ = x n := by rw [Function.iterate_fixed hx.fixed]
  have hy : ∀ N, (passChain 1).layerPhiAtShares vanishingCharge vanishingShares (Set.Ici N) 1
      (w N) = w N := fun N ↦ chain_layerPhiAtShares_chainWindowSolution _ _ N 1
  have hlimR : ∀ x', (passChain 1).IsSolvedCharge vanishingCharge vanishingShares x' →
      AgreeAtInfinity 1 x' → ∀ R, Tendsto (fun N ↦ w N R) atTop (𝓝 (x' R)) := fun x' hx' h' R ↦
    tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity
      (exists_pos_of_isPositiveCharge isPositiveCharge_vanishingCharge)
      isShareProfile_vanishingShares.1 hx' (Z := Set.Ici) (l := atTop) (g := 1) (y := w)
      (fun N ↦ by simp)
      (fun R ↦ (eventually_gt_atTop R).mono fun N hN ↦ by simpa using hN)
      hy
      (fun N n ↦ hwt N n) (fun N n _ ↦ (zero_lt_one.trans_le (hw1 N n)).ne') h' R
  have hlim' : Tendsto (fun N ↦ (passChain 1).growValue vanishingCharge vanishingShares (N + 1) 0)
      atTop (𝓝 (x 0)) :=
    (hlimR x hx hagree 0).congr fun N ↦ by
      rw [hgv]; simp only [w, chainWindowSolution, Nat.sub_zero]
  have hx0 : x 0 = ⨆ j, (⇑Φ)^[j] 1 0 :=
    tendsto_nhds_unique hlim' ((tendsto_add_atTop_iff_nat 1).mpr tendsto_growValue_zero)
  have hb := growLimit_strictly_between
  exact ⟨x, hx, hagree, fun x' hx' h' ↦ funext fun R ↦
    tendsto_nhds_unique (hlimR x' hx' h' R) (hlimR x hx hagree R), hlim', hx0,
    hx0 ▸ hb.2.2.2.2.2.2.2.1, hx0 ▸ hb.2.2.2.2.2.2.2.2⟩

end VanishingStopGrowWitness

end CountableSkeleton

end PricedGrammars

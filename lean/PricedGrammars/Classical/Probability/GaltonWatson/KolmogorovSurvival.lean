/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.ProbGenFun
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Kolmogorov's estimate for critical Galton–Watson processes

For a single-type Galton–Watson process whose offspring law `p` has mean `1` and finite positive
variance `σ ^ 2`, the probability that generation `n` is nonempty decays like `2 / (σ ^ 2 n)`:
`n * survivalProb p n → 2 / σ ^ 2`.

## Main results

* `GaltonWatson.tendsto_mul_survivalProb_critical` — **Kolmogorov's estimate**: for `p k ≥ 0`,
  `HasSum p 1`, `HasSum (fun k ↦ k * p k) 1` (mean `1`) and
  `HasSum (fun k ↦ k * (k - 1) * p k) (σ ^ 2)` with `σ ≠ 0`,
  `Tendsto (fun n ↦ n * survivalProb p n) atTop (𝓝 (2 / σ ^ 2))`.
* `GaltonWatson.tendsto_mul_one_sub_iterate_twoPoint` — the estimate on the critical two-point
  offspring law with `1/j` on `j ≥ 2` children: `n·(1 − t_n) → 2/(j − 1)` for the orbit `t_n` of
  `0` under `t ↦ (1 − 1/j) + t^j/j`.

## Modeling decisions

* At mean `1` the second factorial moment `∑ k (k - 1) p k` equals the variance
  `∑ k ^ 2 p k - 1`, so the variance hypothesis is stated as the `HasSum` of the second
  factorial moment, with value `σ ^ 2`; its finiteness is part of the hypothesis.
* `σ ≠ 0` is the non-degeneracy hypothesis: it forces some `p k > 0` with `k ≥ 2`, hence
  `p 1 ≠ 1` and `p 0 ≠ 1`, which are not assumed separately.
* The survival probability is `GaltonWatson.survivalProb p n = 1 - (genFun p)^[n] 0`, read
  through the generating function of `GaltonWatson.genFun`; no random process is constructed.
* The proof is the classical one: `1 / (1 - genFun p s) - 1 / (1 - s) → σ ^ 2 / 2` as
  `s → 1⁻` (the second-order expansion `GaltonWatson.tendsto_genFun_sub_div_sq`), applied along
  `(genFun p)^[n] 0 → 1`, then a telescoping sum and Cesàro averaging
  (`Filter.Tendsto.cesaro`).

## Scope

* Only the critical case (mean exactly `1`) with finite variance is covered; the
  infinite-variance critical case and the subcritical and supercritical cases are not treated.
* The statement is the first-order asymptotic of the survival probability; the Yaglom limit law
  of `Z_n / n` given survival and any rate of convergence are not stated.
* Single-type processes only.

## References

* A. N. Kolmogorov, *Zur Lösung einer biologischen Aufgabe* (1938).
* H. Kesten, P. Ney and F. Spitzer, *The Galton–Watson process with mean one and finite
  variance* (1966).

## Tags

Galton–Watson process, critical branching, survival probability, Kolmogorov's estimate
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology

namespace GaltonWatson

/-- **Kolmogorov's estimate** for a critical Galton–Watson process with finite variance (Kesten,
Ney and Spitzer 1966 for the finite-variance form): if the offspring law `p` has mean `1` and
finite variance `σ ^ 2 ≠ 0`, then `n * survivalProb p n → 2 / σ ^ 2`. -/
theorem tendsto_mul_survivalProb_critical {p : ℕ → ℝ} {σ : ℝ} (hp : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) (hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) :
    Tendsto (fun n : ℕ ↦ n * survivalProb p n) atTop (𝓝 (2 / σ ^ 2)) := by
  obtain ⟨k, hk, hpk⟩ : ∃ k, 2 ≤ k ∧ p k ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) 0 := by
      have e : (fun k : ℕ ↦ (k : ℝ) * (k - 1) * p k) = fun _ ↦ 0 := by
        funext j
        rcases Nat.lt_or_ge j 2 with hj | hj
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          all_goals simp
        · simp [h j hj]
      rw [e]
      exact hasSum_zero
    exact hσ (pow_eq_zero_iff two_ne_zero |>.1 (hvar.unique h0))
  have hpk' : 0 < p k := (hp k).lt_of_ne' hpk
  have hpair : ∀ j, j ≠ k → p j < 1 := fun j hj ↦ by
    have := sum_le_hasSum {j, k} (fun i _ ↦ hp i) hp1
    rw [sum_pair hj] at this
    linarith
  have hp1' : p 1 ≠ 1 := (hpair 1 (by omega)).ne
  have hp0 : p 0 ≠ 1 := (hpair 0 (by omega)).ne
  set x : ℕ → ℝ := fun n ↦ (genFun p)^[n] 0 with hx
  have hxs : ∀ n, x (n + 1) = genFun p (x n) := fun n ↦ Function.iterate_succ_apply' _ n 0
  have hxlt : ∀ n, x n ∈ Ico (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rw [hxs]
      exact ⟨genFun_nonneg hp ih.1, genFun_lt_one hp hp1 hp0 ih⟩
  have hxlim : Tendsto x atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (hxlt n).2⟩
    have := tendsto_iterate_genFun_zero hp hp1
    rwa [extinctionProb_eq_one hp hp1 hmean le_rfl hp1'] at this
  set b : ℕ → ℝ := fun n ↦ 1 / (1 - x (n + 1)) - 1 / (1 - x n) with hbdef
  have hb : ∀ n, ((genFun p (x n) - 1 + 1 * (1 - x n)) / (1 - x n) ^ 2) /
      ((1 - genFun p (x n)) / (1 - x n)) = b n := by
    intro n
    have h1 : 1 - x n ≠ 0 := sub_ne_zero.2 (hxlt n).2.ne'
    have h2 : 1 - genFun p (x n) ≠ 0 := sub_ne_zero.2 (genFun_lt_one hp hp1 hp0 (hxlt n)).ne'
    rw [hbdef]
    simp only [hxs]
    field_simp
    ring
  have hblim : Tendsto b atTop (𝓝 (σ ^ 2 / 2 / 1)) :=
    (((tendsto_genFun_sub_div_sq hp hp1 hmean hvar).comp hxlim).div
      ((tendsto_one_sub_genFun_div hp hp1 hmean).comp hxlim) one_ne_zero).congr hb
  have htel : ∀ n, ∑ i ∈ range n, b i = 1 / (1 - x n) - 1 := by
    intro n
    rw [hbdef]
    simp only
    rw [sum_range_sub (fun i ↦ 1 / (1 - x i))]
    simp [hx]
  have hlim := (hblim.cesaro.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀
    (by simp [hσ] : σ ^ 2 / 2 / 1 + 0 ≠ 0)
  have hval : (σ ^ 2 / 2 / 1 + 0)⁻¹ = 2 / σ ^ 2 := by simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : 1 - x n ≠ 0 := sub_ne_zero.2 (hxlt n).2.ne'
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [htel, survivalProb]
  field_simp
  ring

/-- **Kolmogorov's estimate on a two-point offspring law.** For `j ≥ 2`, the orbit `t_n` of
`0` under `t ↦ (1 − 1/j) + t^j/j` (the generating function of the critical law putting `1/j` on
`j` children and the rest on none) satisfies `n·(1 − t_n) → 2/(j − 1)`. -/
theorem tendsto_mul_one_sub_iterate_twoPoint {j : ℕ} (hj : 2 ≤ j) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (fun t : ℝ => (1 - 1 / j) + t ^ j / j)^[n] 0)) atTop
      (𝓝 (2 / ((j : ℝ) - 1))) := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have h0j : (0 : ℕ) ≠ j := by omega
  set p : ℕ → ℝ := fun k => if k = 0 then 1 - 1 / j else if k = j then 1 / j else 0 with hp
  have hsupp : ∀ (f : ℕ → ℝ), (∀ k, p k = 0 → f k = 0) → ∀ k ∉ ({0, j} : Finset ℕ), f k = 0 := by
    intro f hf k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k (by simp [hp, hk.1, hk.2])
  have hgen : GaltonWatson.genFun p = fun t : ℝ => (1 - 1 / j) + t ^ j / j := by
    funext t
    rw [GaltonWatson.genFun, tsum_eq_sum (s := {0, j}) (hsupp _ fun k hk => by rw [hk, zero_mul]),
      Finset.sum_pair h0j]
    simp [hp, h0j.symm]
    ring
  have hpos : ∀ k, 0 ≤ p k := by
    intro k
    simp only [hp]
    split_ifs
    · rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast (show 1 ≤ j by omega)
    · positivity
    · exact le_rfl
  have hsum : HasSum p 1 := by
    have h : HasSum p (∑ k ∈ {0, j}, p k) := hasSum_sum_of_ne_finset_zero (hsupp p fun k hk => hk)
    rwa [Finset.sum_pair h0j, show p 0 + p j = 1 by simp [hp, h0j.symm]] at h
  have hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1 := by
    have h : HasSum (fun k : ℕ => (k : ℝ) * p k) (∑ k ∈ {0, j}, (k : ℝ) * p k) :=
      hasSum_sum_of_ne_finset_zero (hsupp _ fun k hk => by rw [hk, mul_zero])
    rwa [Finset.sum_pair h0j, show ((0 : ℕ) : ℝ) * p 0 + (j : ℝ) * p j = 1 by
      simp [hp, h0j.symm, hj0]] at h
  have hvar : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) (Real.sqrt ((j : ℝ) - 1) ^ 2) := by
    rw [Real.sq_sqrt hj1.le]
    have h : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k)
        (∑ k ∈ {0, j}, (k : ℝ) * (k - 1) * p k) :=
      hasSum_sum_of_ne_finset_zero (hsupp _ fun k hk => by rw [hk, mul_zero])
    rwa [Finset.sum_pair h0j, show ((0 : ℕ) : ℝ) * ((0 : ℕ) - 1) * p 0 +
      (j : ℝ) * (j - 1) * p j = j - 1 by simp [hp, h0j.symm]; field_simp] at h
  have h := GaltonWatson.tendsto_mul_survivalProb_critical hpos hsum hmean hvar
    (Real.sqrt_ne_zero'.2 hj1)
  rw [Real.sq_sqrt hj1.le] at h
  simpa only [GaltonWatson.survivalProb, hgen] using h

end GaltonWatson

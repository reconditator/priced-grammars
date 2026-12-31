/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PricedGrammars.Classical.Analysis.KaramataTauberian
import PricedGrammars.Classical.Probability.GaltonWatson.ProbGenFun

/-!
# The tail of the weighted total progeny of a critical Galton–Watson tree

Let every node of a single-type Galton–Watson tree draw, independently, a pair (an offspring count
`N`, a weight `w`) from a law `p` on a type `ι`, and let `S` be the total weight of the tree. Its
generating function `G(s) = 𝔼 s^S` solves `G(s) = Σᵢ pᵢ s^{wᵢ} G(s)^{Nᵢ}`. This module proves:
for every sub-probability law `t` on `ℕ` whose generating function solves this equation on
`[0, 1)`, at a critical law (`Σ pᵢ Nᵢ = 1`) with second factorial moment `σ² > 0` and mean weight
`m < ∞`, the law `t` has mass one and `√n · Σ_{k > n} t_k → √(2m / (π σ²))`. Otter's tail
`√(2 / (π σ²)) n^{-1/2}` of the total progeny is the weight-one case.

The route: the equation gives `(1 - G)²·Q(G) = (1 - s)·R(s)` with `Q → σ²/2` and `R → m` as
`s ↑ 1` (dominated convergence), so `(1 - G(s))² / (1 - s) → 2m/σ²`; Abel's theorem gives mass one;
the tail generating function is `(1 - G(s)) / (1 - s)`, and Karamata's theorem at `ρ = 1/2` with
the monotone density theorem (`Tauberian.tendsto_rpow_mul_of_tendsto_mul_tsum`) read the tail.

## Main results

* `GaltonWatson.tendsto_sqrt_mul_tail_of_genFun_eq` — the tail theorem: `p` a law on `ι`,
  critical, `σ ≠ 0`, finite mean weight; `t` a sub-probability law solving the equation on
  `[0, 1)`.
* `GaltonWatson.tendsto_sqrt_mul_tail_of_eq_mul_tsum` — Otter's tail, the weight-one case, for an
  offspring law on `ℕ`.
* `GaltonWatson.tendsto_one_sub_sq_div_of_eq_tsum` — the square-root singularity of any solution
  `x(s) ∈ [0, 1]` of the equation, for a critical `p` with `σ ≠ 0` and finite mean weight: `x → 1`
  and `(1 - x)² / (1 - s) → 2m/σ²`.
* `GaltonWatson.sq_mul_tsum_eq_of_eq_tsum` — the fixed-point identity behind it.
* `GaltonWatson.tsum_tail_mul_pow` — the generating function of the tails of a law on `ℕ`.

## Modeling decisions

* The tree is not built: the theorem holds for every solution `t` of the generating-function
  equation, so it reads the total weight of any construction whose law satisfies the branching
  identity at the root. The law `p` is real-valued with `HasSum` moments, in the convention of
  `GaltonWatson.tendsto_mul_survivalProb_critical`.
* The tail `P(S > n)` is `Σ_{k > n} t_k`, written `∑' k, t (k + (n + 1))`; the first conclusion
  (mass one) makes it the tail of a probability law.

## Scope

* Only the critical case with finite second factorial moment; infinite variance (stable tails) and
  the noncritical cases are not treated.
* That the law of the total weight of a constructed tree solves the equation is not proved here.
* The local form `P(S = n) ≍ n^{-3/2}` is not proved here.

## References

R. Otter, The multiplicative process, Ann. Math. Statist. 20 (1949); D. Aldous, Asymptotic
fringe distributions for general families of random trees (1991); S. Janson, Simply generated
trees, conditioned Galton–Watson trees, random allocations and condensation (2012), §15.

## Tags

Galton–Watson tree, total progeny, weighted progeny, Otter, critical, tail, Tauberian
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace GaltonWatson

variable {ι : Type*} {p : ι → ℝ} {N w : ι → ℕ}

/-- The second-order remainder polynomial `D_k(x) = Σ_{i<k} Σ_{j<i} xʲ` is at least one at
`x ≥ 0` when `k ≥ 2`. -/
theorem one_le_sum_geom_sum {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, x ^ j := by
  have h1 : (1 : ℕ) ∈ Finset.range k := Finset.mem_range.2 (by omega)
  have := Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range i, x ^ j)
    (fun i _ => Finset.sum_nonneg fun j _ => pow_nonneg hx j) h1
  simpa using this

/-- At `x = 1` the remainder polynomial `Σ_{i<k} Σ_{j<i} xʲ` is `k(k-1)/2`. -/
theorem sum_geom_sum_one (k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, (1 : ℝ) ^ j = (k : ℝ) * (k - 1) / 2 := by
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have := sum_range_natCast_mul_two k
  linarith

/-- The weight series `Σ pᵢ (Σ_{j<wᵢ} sʲ) x^{Nᵢ}` converges on `[0, 1]` under a finite mean weight
`m = Σ pᵢ wᵢ`, and is at most `m`. Here `p` is nonnegative. -/
theorem hasSum_le_of_mean_weight (hp : ∀ i, 0 ≤ p i) {m : ℝ}
    (hw : HasSum (fun i => (w i : ℝ) * p i) m) {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun i => p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x ^ N i)) ∧
      ∑' i, p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x ^ N i) ≤ m := by
  have hle : ∀ i, p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x ^ N i) ≤ (w i : ℝ) * p i := by
    intro i
    rw [mul_comm (w i : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (hp i)
    calc (∑ j ∈ Finset.range (w i), s ^ j) * x ^ N i ≤ (w i : ℝ) * 1 :=
          mul_le_mul (geom_sum_le_natCast hs _) (pow_le_one₀ hx.1 hx.2)
            (pow_nonneg hx.1 _) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  have h0 : ∀ i, 0 ≤ p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x ^ N i) := fun i =>
    mul_nonneg (hp i) (mul_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg hs.1 j)
      (pow_nonneg hx.1 _))
  have hsum := Summable.of_nonneg_of_le h0 hle hw.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hle hw.summable).trans_eq hw.tsum_eq⟩

/-- **The fixed-point identity of the weighted progeny.** Let `p` be a law on `ι` with offspring
counts `N` of mean one and finite second factorial moment and weights `w` of finite mean, and let
`x ∈ [0, 1]` solve `x = Σᵢ pᵢ s^{wᵢ} x^{Nᵢ}` at `s ∈ [0, 1]`. Then
`(1-x)²·Σᵢ pᵢ D_{Nᵢ}(x) = (1-s)·Σᵢ pᵢ (Σ_{j<wᵢ} sʲ) x^{Nᵢ}`, with `D_k(x) = Σ_{a<k} Σ_{b<a} xᵇ`. -/
theorem sq_mul_tsum_eq_of_eq_tsum (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hmean : HasSum (fun i => (N i : ℝ) * p i) 1) {v : ℝ}
    (hvar : HasSum (fun i => (N i : ℝ) * (N i - 1) * p i) v) {m : ℝ}
    (hw : HasSum (fun i => (w i : ℝ) * p i) m) {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hfix : x = ∑' i, p i * (s ^ w i * x ^ N i)) :
    (1 - x) ^ 2 * ∑' i, p i * ∑ a ∈ Finset.range (N i), ∑ b ∈ Finset.range a, x ^ b =
      (1 - s) * ∑' i, p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x ^ N i) := by
  have hQ := summable_mul_sum_geom_sum_of_hasSum hp hvar hx
  have hR := (hasSum_le_of_mean_weight hp hw (N := N) hs hx).1
  have hterm : ∀ i, p i * (s ^ w i * x ^ N i) = p i - (1 - x) * ((N i : ℝ) * p i) +
      (1 - x) ^ 2 * (p i * ∑ a ∈ Finset.range (N i), ∑ b ∈ Finset.range a, x ^ b) -
      (1 - s) * (p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x ^ N i)) := by
    intro i
    have h1 := pow_sub_one_add_mul_eq x (N i)
    have h2 := geom_sum_mul s (w i)
    linear_combination (p i) * h1 - (p i * x ^ N i) * h2
  have hsum : HasSum (fun i => p i * (s ^ w i * x ^ N i))
      (1 - (1 - x) * 1 + (1 - x) ^ 2 * (∑' i, p i * ∑ a ∈ Finset.range (N i),
        ∑ b ∈ Finset.range a, x ^ b) -
        (1 - s) * ∑' i, p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x ^ N i)) := by
    have := ((hp1.sub (hmean.mul_left (1 - x))).add (hQ.hasSum.mul_left ((1 - x) ^ 2))).sub
      (hR.hasSum.mul_left (1 - s))
    exact (funext hterm) ▸ this
  have := hfix.trans hsum.tsum_eq
  linarith

/-- **The square-root singularity of a solution of the weighted fixed-point equation.** Let `p`
be a law on `ι` with offspring counts `N` of mean one and second factorial moment `σ² > 0`, and
weights `w` of mean `m`. If `x(s) ∈ [0, 1]` solves `x(s) = Σᵢ pᵢ s^{wᵢ} x(s)^{Nᵢ}` for
`s ∈ [0, 1)`, then `x(s) → 1` and `(1 - x(s))² / (1 - s) → 2m/σ²` as `s ↑ 1`. -/
theorem tendsto_one_sub_sq_div_of_eq_tsum (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hmean : HasSum (fun i => (N i : ℝ) * p i) 1) {σ : ℝ}
    (hvar : HasSum (fun i => (N i : ℝ) * (N i - 1) * p i) (σ ^ 2)) (hσ : σ ≠ 0) {m : ℝ}
    (hw : HasSum (fun i => (w i : ℝ) * p i) m) {x : ℝ → ℝ}
    (hx : ∀ s ∈ Set.Ico (0 : ℝ) 1, x s ∈ Set.Icc (0 : ℝ) 1)
    (hfix : ∀ s ∈ Set.Ico (0 : ℝ) 1, x s = ∑' i, p i * (s ^ w i * x s ^ N i)) :
    Tendsto x (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun s => (1 - x s) ^ 2 / (1 - s)) (𝓝[<] 1) (𝓝 (2 * m / σ ^ 2)) := by
  have hev : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Set.Ico (0 : ℝ) 1 := Tauberian.eventually_mem_Ico_nhdsLT
  set Q : ℝ → ℝ := fun y => ∑' i, p i * ∑ a ∈ Finset.range (N i), ∑ b ∈ Finset.range a, y ^ b
    with hQ
  set R : ℝ → ℝ := fun s => ∑' i, p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x s ^ N i)
    with hR
  have hid : ∀ s ∈ Set.Ico (0 : ℝ) 1, (1 - x s) ^ 2 * Q (x s) = (1 - s) * R s := fun s hs =>
    sq_mul_tsum_eq_of_eq_tsum hp hp1 hmean hvar hw ⟨hs.1, hs.2.le⟩ (hx s hs) (hfix s hs)
  -- a positive floor for `Q` on `[0, 1]`
  set q₀ := ∑' i, p i * (if 2 ≤ N i then (1 : ℝ) else 0) with hq₀
  have hq₀s : Summable fun i => p i * (if 2 ≤ N i then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (by split_ifs <;> norm_num))
      (fun i => mul_le_of_le_one_right (hp i) (by split_ifs <;> norm_num)) hp1.summable
  have hq₀pos : 0 < q₀ := by
    refine lt_of_le_of_ne (tsum_nonneg fun i => mul_nonneg (hp i) (by split_ifs <;> norm_num))
      fun h0 => hσ ?_
    have hall : ∀ i, p i * (if 2 ≤ N i then (1 : ℝ) else 0) = 0 := fun i =>
      le_antisymm ((hq₀s.le_tsum i fun j _ => mul_nonneg (hp j)
        (by split_ifs <;> norm_num)).trans_eq h0.symm)
        (mul_nonneg (hp i) (by split_ifs <;> norm_num))
    have hz : (fun i => (N i : ℝ) * (N i - 1) * p i) = fun _ => 0 := by
      funext i
      have := hall i
      by_cases h2 : 2 ≤ N i
      · rw [if_pos h2, mul_one] at this
        rw [this, mul_zero]
      · have : N i = 0 ∨ N i = 1 := by omega
        rcases this with h | h <;> simp [h]
    rw [hz] at hvar
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hasSum_zero.unique hvar).symm
  have hQge : ∀ y ∈ Set.Icc (0 : ℝ) 1, q₀ ≤ Q y := by
    intro y hy
    refine hq₀s.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left ?_ (hp i))
      (summable_mul_sum_geom_sum_of_hasSum hp hvar hy)
    split_ifs with h2
    · exact one_le_sum_geom_sum hy.1 h2
    · exact (sum_geom_sum_mem_Icc hy _).1
  have hRle : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ R s ∧ R s ≤ m := fun s hs =>
    ⟨tsum_nonneg fun i => mul_nonneg (hp i) (mul_nonneg (Finset.sum_nonneg fun j _ =>
      pow_nonneg hs.1 j) (pow_nonneg (hx s hs).1 _)),
      (hasSum_le_of_mean_weight hp hw (N := N) ⟨hs.1, hs.2.le⟩ (hx s hs)).2⟩
  -- `x → 1`
  have hx1 : Tendsto x (𝓝[<] 1) (𝓝 1) := by
    have hbound : Tendsto (fun s : ℝ => √((1 - s) * m / q₀)) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => (1 - s) * m / q₀) (𝓝[<] 1) (𝓝 ((1 - 1) * m / q₀)) :=
        (((tendsto_const_nhds.sub tendsto_id).mul_const m).div_const q₀).mono_left
          nhdsWithin_le_nhds
      simpa using this.sqrt
    have hsq : Tendsto (fun s => 1 - x s) (𝓝[<] 1) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [hev] with s hs using sub_nonneg.2 (hx s hs).2
      · filter_upwards [hev] with s hs
        refine Real.le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ hq₀pos]
        calc (1 - x s) ^ 2 * q₀ ≤ (1 - x s) ^ 2 * Q (x s) :=
              mul_le_mul_of_nonneg_left (hQge _ (hx s hs)) (sq_nonneg _)
          _ = (1 - s) * R s := hid s hs
          _ ≤ (1 - s) * m := mul_le_mul_of_nonneg_left (hRle s hs).2 (by linarith [hs.2])
    have := hsq.const_sub 1
    simpa using this
  refine ⟨hx1, ?_⟩
  -- the limits of `Q ∘ x` and `R`
  have hQlim : Tendsto (fun s => Q (x s)) (𝓝[<] 1) (𝓝 (σ ^ 2 / 2)) := by
    have hlim : ∀ i, Tendsto (fun s => p i * ∑ a ∈ Finset.range (N i),
        ∑ b ∈ Finset.range a, x s ^ b) (𝓝[<] 1) (𝓝 ((N i : ℝ) * (N i - 1) * p i / 2)) := by
      intro i
      have hc : Continuous fun y : ℝ => ∑ a ∈ Finset.range (N i), ∑ b ∈ Finset.range a, y ^ b :=
        by fun_prop
      have := ((hc.tendsto 1).comp hx1).const_mul (p i)
      rw [sum_geom_sum_one] at this
      rw [show (N i : ℝ) * (N i - 1) * p i / 2 = p i * ((N i : ℝ) * (N i - 1) / 2) by ring]
      exact this
    have := tendsto_tsum_of_dominated_convergence (bound := fun i =>
      (N i : ℝ) * (N i - 1) * p i / 2) (hvar.summable.div_const 2) hlim ?_
    · rw [hvar.div_const 2 |>.tsum_eq] at this
      exact this
    · filter_upwards [hev] with s hs i
      rw [Real.norm_of_nonneg (mul_nonneg (hp i) (sum_geom_sum_mem_Icc (hx s hs) _).1)]
      have := mul_le_mul_of_nonneg_left (sum_geom_sum_mem_Icc (hx s hs) (N i)).2 (hp i)
      linarith
  have hRlim : Tendsto R (𝓝[<] 1) (𝓝 m) := by
    have hlim : ∀ i, Tendsto (fun s => p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x s ^ N i))
        (𝓝[<] 1) (𝓝 ((w i : ℝ) * p i)) := by
      intro i
      have hg : Tendsto (fun s : ℝ => ∑ j ∈ Finset.range (w i), s ^ j) (𝓝[<] 1)
          (𝓝 (w i : ℝ)) := by
        have hc : Continuous fun s : ℝ => ∑ j ∈ Finset.range (w i), s ^ j := by fun_prop
        have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa using this
      have := (hg.mul ((hx1.pow (N i)))).const_mul (p i)
      rw [one_pow, mul_one, mul_comm] at this
      exact this
    have := tendsto_tsum_of_dominated_convergence (bound := fun i => (w i : ℝ) * p i)
      hw.summable hlim ?_
    · rwa [hw.tsum_eq] at this
    · filter_upwards [hev] with s hs i
      have h0 : 0 ≤ p i * ((∑ j ∈ Finset.range (w i), s ^ j) * x s ^ N i) :=
        mul_nonneg (hp i) (mul_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg hs.1 j)
          (pow_nonneg (hx s hs).1 _))
      rw [Real.norm_of_nonneg h0, mul_comm (w i : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      calc (∑ j ∈ Finset.range (w i), s ^ j) * x s ^ N i ≤ (w i : ℝ) * 1 :=
            mul_le_mul (geom_sum_le_natCast ⟨hs.1, hs.2.le⟩ _)
              (pow_le_one₀ (hx s hs).1 (hx s hs).2) (pow_nonneg (hx s hs).1 _) (Nat.cast_nonneg _)
        _ = _ := mul_one _
  have hσ2 : σ ^ 2 / 2 ≠ 0 := by positivity
  have := hRlim.div hQlim hσ2
  rw [show m / (σ ^ 2 / 2) = 2 * m / σ ^ 2 by field_simp] at this
  refine this.congr' ?_
  filter_upwards [hev] with s hs
  have hQp : 0 < Q (x s) := lt_of_lt_of_le hq₀pos (hQge _ (hx s hs))
  have h1s : 0 < 1 - s := by linarith [hs.2]
  change R s / Q (x s) = _
  rw [div_eq_div_iff hQp.ne' h1s.ne']
  linarith [hid s hs]

/-- **The tail series**: for a law `t` on `ℕ` (`Σ tₙ = 1`) and `s ∈ [0, 1)`, the generating
function of the tails `P(S > n) = Σ_{k > n} t_k` is `(1 - Σ tₙ sⁿ) / (1 - s)`. -/
theorem tsum_tail_mul_pow {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (hts : Summable t)
    (ht1 : ∑' n, t n = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∑' n, (∑' k, t (k + (n + 1))) * s ^ n = (1 - ∑' n, t n * s ^ n) / (1 - s) := by
  set T : ℕ → ℝ := fun n => ∑' k, t (k + (n + 1)) with hTdef
  have hTs : ∀ n, Summable fun k => t (k + n) := fun n => (summable_nat_add_iff n).2 hts
  have hT0 : ∀ n, 0 ≤ T n := fun n => tsum_nonneg fun k => ht _
  have hT1 : ∀ n, T n ≤ 1 := fun n => by
    have := Summable.sum_add_tsum_nat_add (n + 1) hts
    rw [ht1] at this
    have h0 := Finset.sum_nonneg (s := Finset.range (n + 1)) fun k _ => ht k
    simp only [hTdef]
    linarith
  have hstep : ∀ n, T n = t (n + 1) + T (n + 1) := by
    intro n
    simp only [hTdef]
    rw [(hTs (n + 1)).tsum_eq_zero_add, zero_add]
    congr 1
    exact tsum_congr fun k => by congr 1; ring
  have hTzero : T 0 = 1 - t 0 := by
    have := hts.tsum_eq_zero_add
    rw [ht1] at this
    simp only [hTdef]
    linarith
  have hsT : Summable fun n => T n * s ^ n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hT0 n) (pow_nonneg hs0 n))
      (fun n => mul_le_of_le_one_left (pow_nonneg hs0 n) (hT1 n))
      (summable_geometric_of_lt_one hs0 hs1)
  have hsG : Summable fun n => t n * s ^ n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (ht n) (pow_nonneg hs0 n))
      (fun n => mul_le_of_le_one_right (ht n) (pow_le_one₀ hs0 hs1.le)) hts
  set A := ∑' n, T n * s ^ n with hA
  have hA1 : A = T 0 + ∑' n, T (n + 1) * s ^ (n + 1) := by
    rw [hA, hsT.tsum_eq_zero_add, pow_zero, mul_one]
  have hshift : ∑' n, T (n + 1) * s ^ (n + 1) =
      s * A - (∑' n, t n * s ^ n - t 0) := by
    have h1 : ∀ n, T (n + 1) * s ^ (n + 1) = s * (T n * s ^ n) - t (n + 1) * s ^ (n + 1) := by
      intro n
      rw [hstep n]
      ring
    simp_rw [h1]
    have hs2 : Summable fun n => t (n + 1) * s ^ (n + 1) :=
      (summable_nat_add_iff 1).2 hsG
    rw [Summable.tsum_sub (hsT.mul_left s) hs2, tsum_mul_left, hsG.tsum_eq_zero_add, pow_zero,
      mul_one]
    ring
  rw [hshift, hTzero] at hA1
  have h1s : 1 - s ≠ 0 := by linarith
  rw [eq_div_iff h1s]
  linarith

/-- **The tail of the weighted total progeny of a critical Galton–Watson tree.** Let `p` be a
law on a type `ι` of pairs (offspring count `Nᵢ`, weight `wᵢ`) with `Σ pᵢ Nᵢ = 1` (critical),
`Σ pᵢ Nᵢ(Nᵢ - 1) = σ² > 0` and `Σ pᵢ wᵢ = m < ∞`, and let `t` be a sub-probability law on `ℕ`
whose generating function `G(s) = Σ tₙ sⁿ` solves `G(s) = Σᵢ pᵢ s^{wᵢ} G(s)^{Nᵢ}` on `[0, 1)`
(the equation of the total weight of the tree). Then `Σ tₙ = 1` and
`√n · Σ_{k > n} t_k → √(2m / (π σ²))`. -/
theorem tendsto_sqrt_mul_tail_of_genFun_eq (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hmean : HasSum (fun i => (N i : ℝ) * p i) 1) {σ : ℝ}
    (hvar : HasSum (fun i => (N i : ℝ) * (N i - 1) * p i) (σ ^ 2)) (hσ : σ ≠ 0) {m : ℝ}
    (hw : HasSum (fun i => (w i : ℝ) * p i) m) {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hts : Summable t) (ht1 : ∑' n, t n ≤ 1)
    (hgf : ∀ s, 0 ≤ s → s < 1 →
      ∑' n, t n * s ^ n = ∑' i, p i * (s ^ w i * (∑' n, t n * s ^ n) ^ N i)) :
    ∑' n, t n = 1 ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * ∑' k, t (k + (n + 1))) atTop
        (𝓝 (√(2 * m / (π * σ ^ 2)))) := by
  set x : ℝ → ℝ := fun s => ∑' n, t n * s ^ n with hxdef
  have hsG : ∀ s ∈ Set.Ico (0 : ℝ) 1, Summable fun n => t n * s ^ n := fun s hs =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (ht n) (pow_nonneg hs.1 n))
      (fun n => mul_le_of_le_one_right (ht n) (pow_le_one₀ hs.1 hs.2.le)) hts
  have hx : ∀ s ∈ Set.Ico (0 : ℝ) 1, x s ∈ Set.Icc (0 : ℝ) 1 := fun s hs =>
    ⟨tsum_nonneg fun n => mul_nonneg (ht n) (pow_nonneg hs.1 n),
      ((hsG s hs).tsum_le_tsum (fun n => mul_le_of_le_one_right (ht n)
        (pow_le_one₀ hs.1 hs.2.le)) hts).trans ht1⟩
  obtain ⟨hx1, hsq⟩ := tendsto_one_sub_sq_div_of_eq_tsum hp hp1 hmean hvar hσ hw hx
    fun s hs => hgf s hs.1 hs.2
  have hsum1 : ∑' n, t n = 1 := by
    have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hts.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique habel hx1
  refine ⟨hsum1, ?_⟩
  set T : ℕ → ℝ := fun n => ∑' k, t (k + (n + 1)) with hTdef
  have hT0 : ∀ n, 0 ≤ T n := fun n => tsum_nonneg fun k => ht _
  have hTanti : Antitone T := by
    refine antitone_nat_of_succ_le fun n => ?_
    simp only [hTdef]
    rw [((summable_nat_add_iff (n + 1)).2 hts).tsum_eq_zero_add]
    have : ∑' k, t (k + 1 + (n + 1)) = ∑' k, t (k + (n + 1 + 1)) :=
      tsum_congr fun k => by congr 1; ring
    rw [this]
    linarith [ht (0 + (n + 1))]
  have hTsum : ∀ s, 0 ≤ s → s < 1 → Summable fun n => T n * s ^ n := fun s hs0 hs1 =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hT0 n) (pow_nonneg hs0 n))
      (fun n => mul_le_of_le_one_left (pow_nonneg hs0 n) (by
        have := Summable.sum_add_tsum_nat_add (n + 1) hts
        rw [hsum1] at this
        have h0 := Finset.sum_nonneg (s := Finset.range (n + 1)) fun k _ => ht k
        simp only [hTdef]
        linarith))
      (summable_geometric_of_lt_one hs0 hs1)
  have hlim : Tendsto (fun s => (1 - s) ^ (1 / 2 : ℝ) * ∑' n, T n * s ^ n) (𝓝[<] 1)
      (𝓝 √(2 * m / σ ^ 2)) := by
    refine hsq.sqrt.congr' ?_
    filter_upwards [Tauberian.eventually_mem_Ico_nhdsLT] with s hs
    rw [tsum_tail_mul_pow ht hts hsum1 hs.1 hs.2]
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have h1x : 0 ≤ 1 - x s := sub_nonneg.2 (hx s hs).2
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h1x, ← Real.sqrt_eq_rpow]
    have hsq1 := Real.sq_sqrt h1s.le
    have hsq0 : 0 < √(1 - s) := Real.sqrt_pos.2 h1s
    field_simp
    rw [hsq1, hxdef]
    ring
  have := Tauberian.tendsto_rpow_mul_of_tendsto_mul_tsum (by norm_num : (0 : ℝ) < 1 / 2) hT0
    hTanti hTsum hlim
  rw [Real.Gamma_one_half_eq] at this
  have hval : √(2 * m / σ ^ 2) / √π = √(2 * m / (π * σ ^ 2)) := by
    rw [← Real.sqrt_div' _ (Real.pi_pos.le)]
    congr 1
    field_simp
  rw [hval] at this
  refine this.congr fun n => ?_
  rw [Real.sqrt_eq_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-- **Otter's tail of the total progeny**, the weight-one case: for a critical offspring law
`p` on `ℕ` with second factorial moment `σ² > 0`, a sub-probability law `t` on `ℕ` whose
generating function solves `G(s) = s·Σ_k p_k G(s)^k` on `[0, 1)` has `Σ tₙ = 1` and
`√n · Σ_{k > n} t_k → √(2 / (π σ²))`. -/
theorem tendsto_sqrt_mul_tail_of_eq_mul_tsum {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1) {σ : ℝ}
    (hvar : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) {t : ℕ → ℝ}
    (ht : ∀ n, 0 ≤ t n) (hts : Summable t) (ht1 : ∑' n, t n ≤ 1)
    (hgf : ∀ s, 0 ≤ s → s < 1 →
      ∑' n, t n * s ^ n = s * ∑' k, p k * (∑' n, t n * s ^ n) ^ k) :
    ∑' n, t n = 1 ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * ∑' k, t (k + (n + 1))) atTop
        (𝓝 (√(2 / (π * σ ^ 2)))) := by
  have hw : HasSum (fun k => ((fun _ : ℕ => (1 : ℕ)) k : ℝ) * p k) 1 := by
    simpa using hp1
  have := tendsto_sqrt_mul_tail_of_genFun_eq (N := id) hp hp1 hmean hvar hσ hw ht hts ht1
    fun s hs0 hs1 => by
      refine (hgf s hs0 hs1).trans ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by simp only [id, pow_one]; ring
  simpa only [mul_one] using this

end GaltonWatson

end

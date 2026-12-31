/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
import PricedGrammars.Classical.Analysis.DepthTailChainCore

/-!
# One-step sub- and supersolutions of order 1/√n for the critical chain recursion

For a one-step map `G n` with the quadratic expansion `x + β c_n − B x² + O(x c_n + c_n² + x³)` and
`n c_n → γ`, where `β, γ > 0` and `c_n ∈ [0, 1]`, the sequences `l / √(n + N)`, `l > 0`, are
sub-solutions for large `n` when `B l² < β γ`, and `μ / √j` at `n = N + j`, `μ > 0`, are
super-solutions for large `j` and `n` when `β γ < B μ²`, uniformly in the shift `N`.

## Main results

* `DepthTail.sub_step`, `DepthTail.super_step` — the one-step estimates.
* `DepthTail.tendsto_zero_of_mul_tendsto` — the bottom tends to zero.

## Modeling decisions

* The expansion is the hypothesis `hT` on the closed interval `[0, 1]`, as in `chain_taylor`.

## Scope

General real sequences; no grammar.

## Tags

subsolution, supersolution, margin
-/

@[expose] public section

open Filter Topology Set

namespace PricedGrammars.DepthTail

open _root_.DepthTail

variable {c : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {B β K γ : ℝ}

/-- **The bottom tends to zero.** If `n c_n → γ` then `c_n → 0`. -/
theorem tendsto_zero_of_mul_tendsto (hcl : Tendsto (fun n : ℕ => (n : ℝ) * c n) atTop (𝓝 γ)) :
    Tendsto c atTop (𝓝 0) := by
  have h := hcl.div_atTop tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- When `|G_n(x) − (x + β c_n − B x²)| ≤ K (x c_n + c_n² + x³)` on `[0, 1]`, the value `G_n(x)` at
`x ∈ [0, 1]` lies between the polynomial `x + β c_n − B x²` minus and plus that remainder bound. -/
theorem le_of_taylor (hT : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
    |G n x - (x + β * c n - B * x ^ 2)| ≤ K * (x * c n + c n ^ 2 + x ^ 3)) {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    x + β * c n - B * x ^ 2 - K * (x * c n + c n ^ 2 + x ^ 3) ≤ G n x ∧
      G n x ≤ x + β * c n - B * x ^ 2 + K * (x * c n + c n ^ 2 + x ^ 3) := by
  have := abs_le.1 (hT n x hx)
  constructor <;> linarith [this.1, this.2]

/-- **The sub-solution step.** Let `β, γ, l > 0` with `B l² < β γ`, `K ≥ 0`, `c_n ∈ [0, 1]`,
`n c_n → γ` and `|G_n(x) − (x + β c_n − B x²)| ≤ K (x c_n + c_n² + x³)` on `[0, 1]`. Then there is
`n₀` such that for all `N` and `n ≥ n₀`, `l ≤ √(n + N)` and `l / √(n + 1 + N) ≤ G_n(l / √(n + N))`.
-/
theorem sub_step (hβ : 0 < β) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hc : ∀ n, c n ∈ Icc (0 : ℝ) 1)
    (hT : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      |G n x - (x + β * c n - B * x ^ 2)| ≤ K * (x * c n + c n ^ 2 + x ^ 3))
    (hcl : Tendsto (fun n : ℕ => (n : ℝ) * c n) atTop (𝓝 γ))
    {l : ℝ} (hl : 0 < l)
    (hL : B * l ^ 2 < β * γ) :
    ∃ n0 : ℕ, ∀ N n : ℕ, n0 ≤ n → l ≤ Real.sqrt ((n : ℝ) + N) ∧
      l / Real.sqrt (((n + 1 : ℕ) : ℝ) + N) ≤ G n (l / Real.sqrt ((n : ℝ) + N)) := by
  set D := β * γ - B * l ^ 2 with hDdef
  have hD : 0 < D := by linarith
  set η := min (min (D / (4 * (β + γ))) (β / 2)) (γ / 2) with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hη1 : η ≤ D / (4 * (β + γ)) := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ β / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ γ / 2 := min_le_right _ _
  have hη4 : η * (β + γ) ≤ D / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (β + γ))).1 hη1
    nlinarith
  have hDη : B * l ^ 2 + D / 2 ≤ (β - η) * (γ - η) := by
    nlinarith [sq_nonneg η]
  set θ := η / (2 * (K + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hKθ : K * θ ≤ η / 2 := by
    rw [hθ]
    have : K * (η / (2 * (K + 1))) = (η / 2) * (K / (K + 1)) := by field_simp
    rw [this]
    have : K / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  set S0 := l + 2 * (K + 1) * l / η + 2 * (K * l ^ 3) / D with hS0
  have hS0a : 0 ≤ 2 * (K + 1) * l / η := by positivity
  have hS0b : 0 ≤ 2 * (K * l ^ 3) / D := by positivity
  have hS0pos : 0 < S0 := by linarith
  have hev := (tendsto_zero_of_mul_tendsto hcl).eventually
    (ge_mem_nhds hθ0 : ∀ᶠ x in 𝓝 (0 : ℝ), x ≤ θ)
  have hev2 := hcl.eventually (lt_mem_nhds (by linarith : γ - η < γ))
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hev.and (hev2.and (eventually_ge_atTop 1)))
  refine ⟨max n1 ⌈S0 ^ 2⌉₊, fun N n hn => ?_⟩
  obtain ⟨hcθ, hcn, hn1'⟩ := hn1 n ((le_max_left _ _).trans hn)
  have hnS : S0 ^ 2 ≤ (n : ℝ) := by
    have := (le_max_right n1 ⌈S0 ^ 2⌉₊).trans hn
    exact (Nat.ceil_le.1 this)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1'
  set s := Real.sqrt ((n : ℝ) + N) with hs
  have hs2 : s ^ 2 = (n : ℝ) + N := Real.sq_sqrt (by positivity)
  have hSs : S0 ≤ s := by
    have : S0 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hnS
    exact this.trans (Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
  have hspos : 0 < s := lt_of_lt_of_le hS0pos hSs
  have hls : l ≤ s := by linarith
  have hKl : K * l / s ≤ η / 2 := by
    rw [div_le_iff₀ hspos]
    have : 2 * (K + 1) * l / η ≤ s := by linarith
    rw [div_le_iff₀ hη0] at this
    nlinarith
  have hDs : 2 * (K * l ^ 3) ≤ D * s := by
    have : 2 * (K * l ^ 3) / D ≤ s := by linarith
    rw [div_le_iff₀ hD] at this
    linarith
  have hc0 := (hc n).1
  have hc1 := (hc n).2
  have hKc : K * c n ≤ η / 2 := by nlinarith
  have hℓ : l / s ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hspos]; exact hls⟩
  have hcore := core_sub (B := B) (β := β) (K := K) (γ := γ) (D := D) (c := c n) (n := (n : ℝ))
      hl hspos (by rw [hs2]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hc0 hcn.le hKc hKl
    (by linarith) hDη hDs
  refine ⟨hls, ?_⟩
  have h1 := (le_of_taylor hT (n := n) hℓ).1
  have h2 : l / Real.sqrt (((n + 1 : ℕ) : ℝ) + N) ≤ l / s := by
    apply div_le_div_of_nonneg_left hl.le hspos
    apply Real.sqrt_le_sqrt
    push_cast; linarith
  nlinarith

/-- **The super-solution step.** Let `β, γ, μ > 0` with `β γ < B μ²`, `K ≥ 0`, `c_n ∈ [0, 1]`,
`n c_n → γ` and `|G_n(x) − (x + β c_n − B x²)| ≤ K (x c_n + c_n² + x³)` on `[0, 1]`. Then there are
`j₀` and `n₀` such that for all `N` and `j ≥ j₀` with `N + j ≥ n₀`, `μ ≤ √j` and
`G_{N+j}(μ / √j) ≤ μ / √(j + 1)`. -/
theorem super_step (hβ : 0 < β) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hc : ∀ n, c n ∈ Icc (0 : ℝ) 1)
    (hT : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      |G n x - (x + β * c n - B * x ^ 2)| ≤ K * (x * c n + c n ^ 2 + x ^ 3))
    (hcl : Tendsto (fun n : ℕ => (n : ℝ) * c n) atTop (𝓝 γ)) {μ : ℝ} (hμ : 0 < μ)
    (hL : β * γ < B * μ ^ 2) :
    ∃ j0 n0 : ℕ, ∀ N j : ℕ, j0 ≤ j → n0 ≤ N + j → μ ≤ Real.sqrt (j : ℝ) ∧
      G (N + j) (μ / Real.sqrt (j : ℝ)) ≤ μ / Real.sqrt ((j + 1 : ℕ) : ℝ) := by
  set D := B * μ ^ 2 - β * γ with hDdef
  have hD : 0 < D := by linarith
  set η := min 1 (D / (4 * (β + γ + 1))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ D / (4 * (β + γ + 1)) := min_le_right _ _
  have hη4 : η * (β + γ + 1) ≤ D / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (β + γ + 1))).1 hη2
    nlinarith
  have hDη : (β + η) * (γ + η) + D / 2 ≤ B * μ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hη1 hη0.le]
  set θ := η / (2 * (K + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hKθ : K * θ ≤ η / 2 := by
    rw [hθ]
    have : K * (η / (2 * (K + 1))) = (η / 2) * (K / (K + 1)) := by field_simp
    rw [this]
    have : K / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  set S0 := μ + 2 * (K + 1) * μ / η + 2 * (K * μ ^ 3 + μ / 2) / D with hS0
  have hS0a : 0 ≤ 2 * (K + 1) * μ / η := by positivity
  have hS0b : 0 ≤ 2 * (K * μ ^ 3 + μ / 2) / D := by positivity
  have hS0pos : 0 < S0 := by linarith
  have hev := (tendsto_zero_of_mul_tendsto hcl).eventually
    (ge_mem_nhds hθ0 : ∀ᶠ x in 𝓝 (0 : ℝ), x ≤ θ)
  have hev2 := hcl.eventually (gt_mem_nhds (by linarith : γ < γ + η))
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hev.and (hev2.and (eventually_ge_atTop 1)))
  refine ⟨⌈S0 ^ 2⌉₊, n1, fun N j hj hn => ?_⟩
  obtain ⟨hcθ, hcn, hn1'⟩ := hn1 (N + j) hn
  have hjS : S0 ^ 2 ≤ (j : ℝ) := Nat.ceil_le.1 hj
  have hjpos : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hjS
  set s := Real.sqrt (j : ℝ) with hs
  have hs2 : s ^ 2 = (j : ℝ) := Real.sq_sqrt hjpos.le
  have hSs : S0 ≤ s := Real.le_sqrt_of_sq_le hjS
  have hspos : 0 < s := lt_of_lt_of_le hS0pos hSs
  have hμs : μ ≤ s := by linarith
  refine ⟨hμs, ?_⟩
  have hKl : K * μ / s ≤ η / 2 := by
    rw [div_le_iff₀ hspos]
    have : 2 * (K + 1) * μ / η ≤ s := by linarith
    rw [div_le_iff₀ hη0] at this
    nlinarith
  have hDs : 2 * (K * μ ^ 3 + μ / 2) ≤ D * s := by
    have : 2 * (K * μ ^ 3 + μ / 2) / D ≤ s := by linarith
    rw [div_le_iff₀ hD] at this
    linarith
  have hc0 := (hc (N + j)).1
  have hc1 := (hc (N + j)).2
  have hKc : K * c (N + j) ≤ η / 2 := by nlinarith
  have hℓ : μ / s ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hspos]; exact hμs⟩
  have hcore := core_super (B := B) (β := β) (K := K) (γ := γ) (D := D) (c := c (N + j))
    (n := ((N + j : ℕ) : ℝ)) hspos
    (by rw [hs2]; push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hc0 hcn.le hKc hKl
    (by linarith) hDη hDs
  have h1 := (le_of_taylor hT (n := N + j) hℓ).2
  have h2 : μ / s - μ / Real.sqrt (((j + 1 : ℕ) : ℝ)) ≤ μ / (2 * s ^ 3) := by
    have := sqrt_inv_sub_le hspos
    have e : Real.sqrt (((j + 1 : ℕ) : ℝ)) = Real.sqrt (s ^ 2 + 1) := by
      rw [hs2]; push_cast; rfl
    rw [e]
    have h3 : μ / s - μ / Real.sqrt (s ^ 2 + 1) = μ * (1 / s - 1 / Real.sqrt (s ^ 2 + 1)) := by ring
    rw [h3]
    calc μ * (1 / s - 1 / Real.sqrt (s ^ 2 + 1)) ≤ μ * (1 / (2 * s ^ 3)) :=
          mul_le_mul_of_nonneg_left this hμ.le
      _ = μ / (2 * s ^ 3) := by ring
  nlinarith

end PricedGrammars.DepthTail

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainSteps

/-!
# The square-root decay of a one-step recursion driven by a sequence of order 1/n

A monotone one-step recursion `a_{n+1} = G_n(a_n)` with
`G_n(x) = x + β c_n − B x² + O(x c_n + c_n² + x³)`, `n c_n → γ` and `a_n → 0`, where `B, β, γ > 0`
and `a_n, c_n ∈ [0, 1]`, has `√n a_n → √(β γ / B)`: sub- and supersolutions `l / √(n + N)` and
`μ / √(n − N)`, compared through the monotonicity of `G_n` on `[0, 1]`.

## Main results

* `DepthTail.chain_comparison` — the limit of `√n a_n`.
* `DepthTail.lower_of_step`, `DepthTail.upper_of_step` — the comparison by induction.

## Modeling decisions

* The grammar enters only through the hypotheses (monotone, Taylor, bottom limit); the expansion
  for a polynomial system is `DepthTail.chain_taylor`.
* `a_n → 0` is a hypothesis; the statement without it is not treated here.

## Scope

General real sequences; no grammar appears.

## Tags

comparison, subsolution, supersolution, critical chain
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace PricedGrammars.DepthTail

variable {a c : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {B β K γ : ℝ}

/-- **Comparison from below.** If `a_{n+1} = G_n(a_n)` with `a_n ∈ [0, 1]`, every `G_n` is monotone
on `[0, 1]`, and `ℓ_n ∈ [0, 1]` satisfies `ℓ_{n+1} ≤ G_n(ℓ_n)` for `n ≥ n₁` and `ℓ_{n₁} ≤ a_{n₁}`,
then `ℓ_n ≤ a_n` for every `n ≥ n₁`. -/
theorem lower_of_step (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hrec : ∀ n, a (n + 1) = G n (a n))
    (hmono : ∀ n, MonotoneOn (G n) (Icc (0 : ℝ) 1)) {ℓ : ℕ → ℝ} {n1 : ℕ}
    (hℓ : ∀ n, n1 ≤ n → ℓ n ∈ Icc (0 : ℝ) 1) (hstep : ∀ n, n1 ≤ n → ℓ (n + 1) ≤ G n (ℓ n))
    (h0 : ℓ n1 ≤ a n1) : ∀ n, n1 ≤ n → ℓ n ≤ a n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    rw [hrec n]
    exact (hstep n hn).trans (hmono n (hℓ n hn) (ha n) ih)

/-- **Comparison from above.** If `a_{n+1} = G_n(a_n)` with `a_n ∈ [0, 1]`, every `G_n` is monotone
on `[0, 1]`, and `u_n ∈ [0, 1]` satisfies `G_n(u_n) ≤ u_{n+1}` for `n ≥ n₁` and `a_{n₁} ≤ u_{n₁}`,
then `a_n ≤ u_n` for every `n ≥ n₁`. -/
theorem upper_of_step (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hrec : ∀ n, a (n + 1) = G n (a n))
    (hmono : ∀ n, MonotoneOn (G n) (Icc (0 : ℝ) 1)) {u : ℕ → ℝ} {n1 : ℕ}
    (hu : ∀ n, n1 ≤ n → u n ∈ Icc (0 : ℝ) 1) (hstep : ∀ n, n1 ≤ n → G n (u n) ≤ u (n + 1))
    (h0 : a n1 ≤ u n1) : ∀ n, n1 ≤ n → a n ≤ u n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    rw [hrec n]
    exact (hmono n (ha n) (hu n hn) ih).trans (hstep n hn)

theorem tendsto_sqrt_ratio (N : ℕ) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + N)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + (N : ℝ) / n)) atTop (𝓝 ((1 : ℝ) / (1 + 0))) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ)))
      (by norm_num))
  have h2 : Tendsto (fun n : ℕ => Real.sqrt ((1 : ℝ) / (1 + (N : ℝ) / n))) atTop
      (𝓝 (Real.sqrt ((1 : ℝ) / (1 + 0)))) := (Real.continuous_sqrt.tendsto _).comp h1
  simp only [add_zero, div_one, Real.sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_div hn'.le]
  congr 1
  field_simp

theorem tendsto_sqrt_ratio_inv (N : ℕ) :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + N) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
  have := (tendsto_sqrt_ratio N).inv₀ one_ne_zero
  simpa [inv_div] using this

theorem eventually_pos (hβ : 0 < β) (hγ : 0 < γ) (hK : 0 ≤ K)
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hrec : ∀ n, a (n + 1) = G n (a n)) (hmono : ∀ n, MonotoneOn (G n) (Icc (0 : ℝ) 1))
    (hT : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      |G n x - (x + β * c n - B * x ^ 2)| ≤ K * (x * c n + c n ^ 2 + x ^ 3))
    (hcl : Tendsto (fun n : ℕ => (n : ℝ) * c n) atTop (𝓝 γ)) : ∀ᶠ n in atTop, 0 < a n := by
  have hz := tendsto_zero_of_mul_tendsto hcl
  have hθ : 0 < β / (2 * (K + 1)) := by positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((hz.eventually (ge_mem_nhds hθ)).and
    ((hcl.eventually (lt_mem_nhds hγ)).and (eventually_ge_atTop 1)))
  rw [eventually_atTop]
  refine ⟨n0 + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2, h3⟩ := hn0 m (by omega)
  have hm : (0 : ℝ) < m := by exact_mod_cast h3
  have hcp : 0 < c m := by
    by_contra h
    push Not at h
    nlinarith
  have hKc : K * c m ≤ β / 2 := by
    have : K * c m ≤ K * (β / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK
    have e : K * (β / (2 * (K + 1))) = (β / 2) * (K / (K + 1)) := by field_simp
    have : K / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hG0 := (le_of_taylor hT (n := m) h0).1
  rw [hrec m]
  have := hmono m h0 (ha m) (ha m).1
  simp only [zero_add, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, add_zero] at hG0
  nlinarith

/-- **The chain comparison.** For `B, β, γ > 0`, `a_n, c_n ∈ [0, 1]`, `G_n` monotone on `[0, 1]`
with `a_{n+1} = G_n(a_n)` and `|G_n(x) − (x + β c_n − B x²)| ≤ K (x c_n + c_n² + x³)` on `[0, 1]`,
`n c_n → γ` and `a_n → 0`: `√n a_n → √(β γ / B)`. -/
theorem chain_comparison (hB : 0 < B) (hβ : 0 < β) (hγ : 0 < γ)
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hc : ∀ n, c n ∈ Icc (0 : ℝ) 1)
    (hrec : ∀ n, a (n + 1) = G n (a n)) (hmono : ∀ n, MonotoneOn (G n) (Icc (0 : ℝ) 1))
    (hT : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      |G n x - (x + β * c n - B * x ^ 2)| ≤ K * (x * c n + c n ^ 2 + x ^ 3))
    (hcl : Tendsto (fun n : ℕ => (n : ℝ) * c n) atTop (𝓝 γ))
    (hlim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.sqrt n * a n) atTop (𝓝 (Real.sqrt (β * γ / B))) := by
  have hT' : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      |G n x - (x + β * c n - B * x ^ 2)| ≤ max K 0 * (x * c n + c n ^ 2 + x ^ 3) := fun n x hx =>
    (hT n x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
      have h1 := hx.1; have h2 := (hc n).1; positivity))
  have hK : 0 ≤ max K 0 := le_max_right _ _
  clear hT
  set K' := max K 0
  set L := Real.sqrt (β * γ / B) with hLdef
  have hLpos : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hL2 : B * L ^ 2 = β * γ := by
    rw [hLdef, Real.sq_sqrt (by positivity)]; field_simp
  have hpos := eventually_pos hβ hγ hK ha hrec hmono hT' hcl
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · -- lower bound
    set l := (max a' 0 + L) / 2 with hl
    have hl0 : 0 < l := by have := le_max_right a' 0; linarith
    have hlL : l < L := by
      have : max a' 0 < L := max_lt ha' hLpos
      linarith
    have hal : a' < l := by have := le_max_left a' 0; linarith
    have hB' : B * l ^ 2 < β * γ := by
      rw [← hL2]; exact mul_lt_mul_of_pos_left (by nlinarith) hB
    obtain ⟨n0, hn0⟩ := sub_step hβ hγ hK hc hT' hcl hl0 hB'
    obtain ⟨n2, hn2⟩ := eventually_atTop.1 hpos
    set n1 := max n0 n2 with hn1
    have han1 : 0 < a n1 := hn2 n1 (le_max_right _ _)
    set N : ℕ := ⌈(l / a n1) ^ 2⌉₊ with hN
    have hNs : l / a n1 ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (Nat.le_ceil _)
    let ℓ : ℕ → ℝ := fun n => l / Real.sqrt ((n : ℝ) + N)
    have hℓ : ∀ n, n1 ≤ n → ℓ n ∈ Icc (0 : ℝ) 1 := fun n hn => by
      have h := (hn0 N n ((le_max_left _ _).trans hn)).1
      have hsp : 0 < Real.sqrt ((n : ℝ) + N) := lt_of_lt_of_le hl0 h
      exact ⟨by positivity, by rw [div_le_one hsp]; exact h⟩
    have h0 : ℓ n1 ≤ a n1 := by
      have hsq : Real.sqrt (N : ℝ) ≤ Real.sqrt ((n1 : ℝ) + N) :=
        Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg n1 : (0 : ℝ) ≤ n1)])
      have : l / a n1 ≤ Real.sqrt ((n1 : ℝ) + N) := hNs.trans hsq
      rw [div_le_iff₀ han1] at this
      have hsp : 0 < Real.sqrt ((n1 : ℝ) + N) := lt_of_lt_of_le hl0 (hn0 N n1 (le_max_left _ _)).1
      change l / _ ≤ _
      rw [div_le_iff₀ hsp]
      linarith
    have hle := lower_of_step ha hrec hmono hℓ
      (fun n hn => (hn0 N n ((le_max_left _ _).trans hn)).2) h0
    have hlim2 :
        Tendsto (fun n : ℕ => l * (Real.sqrt n / Real.sqrt ((n : ℝ) + N))) atTop (𝓝 l) := by
      simpa using (tendsto_sqrt_ratio N).const_mul l
    have hev := hlim2.eventually (lt_mem_nhds hal : ∀ᶠ x in 𝓝 l, a' < x)
    filter_upwards [hev, eventually_ge_atTop n1] with n hn hn1'
    have : l * (Real.sqrt n / Real.sqrt ((n : ℝ) + N)) = Real.sqrt n * ℓ n := by
      change _ = Real.sqrt n * (l / _)
      ring
    rw [this] at hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (hle n hn1') (Real.sqrt_nonneg _))
  · -- upper bound
    set μ := (L + a') / 2 with hμ
    have hμL : L < μ := by linarith
    have hμa : μ < a' := by linarith
    have hμ0 : 0 < μ := by linarith
    have hB' : β * γ < B * μ ^ 2 := by
      rw [← hL2]; exact mul_lt_mul_of_pos_left (by nlinarith) hB
    obtain ⟨j0, n0, hj⟩ := super_step hβ hγ hK hc hT' hcl hμ0 hB'
    set j1 := max j0 (max n0 1) with hj1
    have hj1pos : (0 : ℝ) < j1 := by
      have : 1 ≤ j1 := (le_max_right _ _).trans' (le_max_right _ _)
      exact_mod_cast this
    have hsj : 0 < Real.sqrt (j1 : ℝ) := Real.sqrt_pos.2 hj1pos
    obtain ⟨n2, hn2⟩ := eventually_atTop.1
      (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < μ / Real.sqrt (j1 : ℝ))))
    set n1 := max n2 j1 with hn1
    set N := n1 - j1 with hN
    have hNj : N + j1 = n1 := by omega
    let u : ℕ → ℝ := fun n => μ / Real.sqrt (((n - N : ℕ) : ℝ))
    have hjN : ∀ n, n1 ≤ n → ∃ j, n = N + j ∧ j1 ≤ j := fun n hn =>
      ⟨n - N, by omega, by omega⟩
    have hstepj : ∀ j, j1 ≤ j → μ ≤ Real.sqrt (j : ℝ) ∧
        G (N + j) (μ / Real.sqrt (j : ℝ)) ≤ μ / Real.sqrt ((j + 1 : ℕ) : ℝ) := fun j hjj =>
      hj N j ((le_max_left _ _).trans hjj) (by
        have : n0 ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hjj
        omega)
    have hu : ∀ n, n1 ≤ n → u n ∈ Icc (0 : ℝ) 1 := fun n hn => by
      obtain ⟨j, rfl, hjj⟩ := hjN n hn
      have h := (hstepj j hjj).1
      have hsp : 0 < Real.sqrt (j : ℝ) := lt_of_lt_of_le hμ0 h
      have e : N + j - N = j := by omega
      change 0 ≤ μ / Real.sqrt (((N + j - N : ℕ) : ℝ)) ∧
        μ / Real.sqrt (((N + j - N : ℕ) : ℝ)) ≤ 1
      rw [e]
      exact ⟨by positivity, by rw [div_le_one hsp]; exact h⟩
    have hstep : ∀ n, n1 ≤ n → G n (u n) ≤ u (n + 1) := fun n hn => by
      obtain ⟨j, rfl, hjj⟩ := hjN n hn
      have e : N + j - N = j := by omega
      have e' : N + j + 1 - N = j + 1 := by omega
      change G (N + j) (μ / Real.sqrt (((N + j - N : ℕ) : ℝ))) ≤
        μ / Real.sqrt (((N + j + 1 - N : ℕ) : ℝ))
      rw [e, e']
      exact (hstepj j hjj).2
    have h0 : a n1 ≤ u n1 := by
      have e : n1 - N = j1 := by omega
      change a n1 ≤ μ / Real.sqrt (((n1 - N : ℕ) : ℝ))
      rw [e]
      exact hn2 n1 (le_max_left _ _)
    have hle := upper_of_step ha hrec hmono hu hstep h0
    have hlim2 : Tendsto (fun n : ℕ => μ * (Real.sqrt n / Real.sqrt (((n - N : ℕ) : ℝ)))) atTop
        (𝓝 μ) := by
      have h1 := (tendsto_sqrt_ratio_inv N).comp (tendsto_sub_atTop_nat N)
      have h2 : Tendsto (fun n : ℕ => Real.sqrt n / Real.sqrt (((n - N : ℕ) : ℝ))) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        simp only [Function.comp]
        rw [Nat.cast_sub hn]
        congr 2
        ring
      simpa using h2.const_mul μ
    have hev := hlim2.eventually (gt_mem_nhds hμa : ∀ᶠ x in 𝓝 μ, x < a')
    filter_upwards [hev, eventually_ge_atTop n1] with n hn hn1'
    have : μ * (Real.sqrt n / Real.sqrt (((n - N : ℕ) : ℝ))) = Real.sqrt n * u n := by
      change _ = Real.sqrt n * (μ / _)
      ring
    rw [this] at hn
    exact (mul_le_mul_of_nonneg_left (hle n hn1') (Real.sqrt_nonneg _)).trans_lt hn

end PricedGrammars.DepthTail

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival

/-!
# Limits of a finite product near one

Let `P = Π_i (1 − δ_i) ^ {e_i}` be a finite product whose factors tend to one. This module reads
off the second order of `1 − P` and the first two orders of the logarithmic derivative sum
`P Σ_i e_i E_i / (1 − δ_i)` when the `δ_i`, divided by a scale, and the `E_i`, multiplied by a
scale, have limits. The first order of `1 − P` is `Finset.tendsto_one_sub_prod_pow_div`.

## Main results

* `Finset.tendsto_one_sub_prod_sub_div_sq` — the second order: the limit of
  `(1 − P − Σ_{i ∈ C} e_i δ_i) / σ ^ 2` when `δ_i / σ` has a limit at the indices of a set `C` and
  `δ_i / σ ^ 2` at the others.
* `Finset.tendsto_mul_prod_mul_sum` and `Finset.tendsto_mul_prod_mul_sum_sub` — the first two orders
  for the logarithmic derivative sum, the second after `Σ_{i ∈ C} e_i E_i` is subtracted.

## Modeling decisions

* The limits are asked only at the indices of positive exponent.
* `Finset.tendsto_one_sub_prod_sub_div_sq` asks `0 ≤ δ_i ≤ 1` eventually, at every index; the other
  statements ask no bound and no sign of the `δ_i`.
* The scales are functions along an arbitrary filter.

## Scope

* Limits only: no rate is given.

## Tags

finite product, asymptotic expansion, logarithmic derivative
-/

@[expose] public section

open Filter Topology

namespace Finset

variable {ι α : Type*} [Fintype ι] {l : Filter α} {δ E : ι → α → ℝ} {e : ι → ℕ}
  {σ ρ : α → ℝ}

/-- If `f_i → ℓ_i` at every index of positive exponent, then `Σ_i e_i f_i → Σ_i e_i ℓ_i`. -/
theorem tendsto_sum_natCast_mul {f : ι → α → ℝ} {ℓ : ι → ℝ}
    (h : ∀ i, 0 < e i → Tendsto (f i) l (𝓝 (ℓ i))) :
    Tendsto (fun x => ∑ i, (e i : ℝ) * f i x) l (𝓝 (∑ i, (e i : ℝ) * ℓ i)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  rcases Nat.eq_zero_or_pos (e i) with h0 | h0
  · simpa [h0] using tendsto_const_nhds
  · exact (h i h0).const_mul _

/-- **The second order of a product near one.** Let `P = Π_i (1 − δ_i) ^ {e_i}`, let `0 ≤ δ_i ≤ 1`
eventually, `σ → 0` with `σ > 0`, `δ_i / σ → ℓ_i` on `C` and `δ_i / σ ^ 2 → m_i` off `C`. Then
`(1 − P − Σ_{i ∈ C} e_i δ_i) / σ ^ 2` tends to
`Σ_{i ∉ C} e_i m_i − ((Σ_{i ∈ C} e_i ℓ_i) ^ 2 − Σ_{i ∈ C} e_i ℓ_i ^ 2) / 2`. -/
theorem tendsto_one_sub_prod_sub_div_sq [DecidableEq ι] (C : Finset ι)
    (h0 : ∀ i, ∀ᶠ x in l, 0 ≤ δ i x) (h1 : ∀ i, ∀ᶠ x in l, δ i x ≤ 1)
    (hσ : Tendsto σ l (𝓝 0)) (hσ0 : ∀ᶠ x in l, 0 < σ x) {ℓ m : ι → ℝ}
    (hC : ∀ i ∈ C, 0 < e i → Tendsto (fun x => δ i x / σ x) l (𝓝 (ℓ i)))
    (hN : ∀ i ∉ C, 0 < e i → Tendsto (fun x => δ i x / σ x ^ 2) l (𝓝 (m i))) :
    Tendsto (fun x => (1 - ∏ i, (1 - δ i x) ^ e i - ∑ i ∈ C, (e i : ℝ) * δ i x) / σ x ^ 2) l
      (𝓝 (∑ i ∈ Cᶜ, (e i : ℝ) * m i -
        ((∑ i ∈ C, (e i : ℝ) * ℓ i) ^ 2 - ∑ i ∈ C, (e i : ℝ) * ℓ i ^ 2) / 2)) := by
  set ℓ' : ι → ℝ := fun i => if i ∈ C then ℓ i else 0 with hℓ'
  have h : ∀ i, 0 < e i → Tendsto (fun x => δ i x / σ x) l (𝓝 (ℓ' i)) := fun i hi => by
    by_cases hiC : i ∈ C
    · simpa [hℓ', hiC] using hC i hiC hi
    · have h2 : Tendsto (fun x => δ i x / σ x ^ 2 * σ x) l (𝓝 0) := by
        simpa using (hN i hiC hi).mul hσ
      simp only [hℓ', if_neg hiC]
      refine h2.congr' ?_
      filter_upwards [hσ0] with x hx
      field_simp
  have hs := tendsto_sum_natCast_mul h
  have hq : Tendsto (fun x => ∑ i, (e i : ℝ) * (δ i x / σ x) ^ 2) l
      (𝓝 (∑ i, (e i : ℝ) * ℓ' i ^ 2)) :=
    tendsto_sum_natCast_mul (f := fun i x => (δ i x / σ x) ^ 2) fun i hi => (h i hi).pow 2
  have hm : Tendsto (fun x => ∑ i ∈ Cᶜ, (e i : ℝ) * (δ i x / σ x ^ 2)) l
      (𝓝 (∑ i ∈ Cᶜ, (e i : ℝ) * m i)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    rcases Nat.eq_zero_or_pos (e i) with hz | hz
    · simpa [hz] using tendsto_const_nhds
    · exact (hN i (Finset.mem_compl.1 hi) hz).const_mul _
  have hℓs : ∑ i, (e i : ℝ) * ℓ' i = ∑ i ∈ C, (e i : ℝ) * ℓ i := by
    simp [hℓ', mul_ite, Finset.sum_ite_mem]
  have hℓq : ∑ i, (e i : ℝ) * ℓ' i ^ 2 = ∑ i ∈ C, (e i : ℝ) * ℓ i ^ 2 := by
    simp [hℓ', ite_pow, mul_ite, Finset.sum_ite_mem]
  rw [hℓs] at hs
  rw [hℓq] at hq
  set s := fun x => ∑ i, (e i : ℝ) * (δ i x / σ x) with hsdef
  set q := fun x => ∑ i, (e i : ℝ) * (δ i x / σ x) ^ 2 with hqdef
  set r := fun x => ∑ i ∈ Cᶜ, (e i : ℝ) * (δ i x / σ x ^ 2) with hrdef
  have hrem : Tendsto (fun x =>
      (1 - ∏ i, (1 - δ i x) ^ e i - ∑ i ∈ C, (e i : ℝ) * δ i x) / σ x ^ 2 -
      (r x - (s x ^ 2 - q x) / 2)) l (𝓝 0) := by
    have hb : Tendsto (fun x => σ x * s x ^ 3) l (𝓝 0) := by
      simpa using hσ.mul (hs.pow 3)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hσ0, eventually_all.2 h0, eventually_all.2 h1] with x hx hx0 hx1
    have key := Finset.abs_prod_pow_one_sub_sub_le hx0 hx1 e
    have e1 : ∑ i, (e i : ℝ) * δ i x = σ x * s x := by
      rw [hsdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    have e2 : ∑ i, (e i : ℝ) * δ i x ^ 2 = σ x ^ 2 * q x := by
      rw [hqdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    have e4 : ∑ i ∈ C, (e i : ℝ) * δ i x = σ x * s x - σ x ^ 2 * r x := by
      rw [← e1, ← Finset.sum_add_sum_compl C, hrdef, Finset.mul_sum, eq_sub_iff_add_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [e1, e2] at key
    have e3 : (1 - ∏ i, (1 - δ i x) ^ e i - ∑ i ∈ C, (e i : ℝ) * δ i x) / σ x ^ 2 -
        (r x - (s x ^ 2 - q x) / 2) =
        -((∏ i, (1 - δ i x) ^ e i - (1 - σ x * s x +
          ((σ x * s x) ^ 2 - σ x ^ 2 * q x) / 2)) / σ x ^ 2) := by
      rw [e4]
      field_simp
      ring
    rw [Real.norm_eq_abs, e3, abs_neg, abs_div, abs_of_pos (pow_pos hx 2),
      div_le_iff₀ (pow_pos hx 2)]
    exact key.trans_eq (by ring)
  have hmain := hm.sub (((hs.pow 2).sub hq).div_const 2)
  simpa using hrem.add hmain

/-- If `δ_i → 0` at every index of positive exponent, then `Π_i (1 − δ_i) ^ {e_i} → 1`. -/
theorem tendsto_prod_one_sub_pow (h : ∀ i, 0 < e i → Tendsto (δ i) l (𝓝 0)) :
    Tendsto (fun x => ∏ i, (1 - δ i x) ^ e i) l (𝓝 1) := by
  have : Tendsto (fun x => ∏ i, (1 - δ i x) ^ e i) l (𝓝 (∏ _i : ι, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    rcases Nat.eq_zero_or_pos (e i) with h0 | h0
    · simpa [h0] using tendsto_const_nhds
    · simpa using ((h i h0).const_sub 1).pow (e i)
  simpa using this

/-- **The first order of the logarithmic derivative sum** of a product near one: if `δ_i → 0` and
`ρ E_i → w_i`, then `ρ P Σ_i e_i E_i / (1 − δ_i) → Σ_i e_i w_i`, where `P = Π_i (1 − δ_i) ^ {e_i}`.
-/
theorem tendsto_mul_prod_mul_sum (h : ∀ i, 0 < e i → Tendsto (δ i) l (𝓝 0)) {w : ι → ℝ}
    (hE : ∀ i, 0 < e i → Tendsto (fun x => ρ x * E i x) l (𝓝 (w i))) :
    Tendsto (fun x => ρ x * ((∏ i, (1 - δ i x) ^ e i) * ∑ i, (e i : ℝ) * (E i x / (1 - δ i x)))) l
      (𝓝 (∑ i, (e i : ℝ) * w i)) := by
  have h1 : Tendsto (fun x => ∑ i, (e i : ℝ) * (ρ x * E i x / (1 - δ i x))) l
      (𝓝 (∑ i, (e i : ℝ) * w i)) :=
    tendsto_sum_natCast_mul (f := fun i x => ρ x * E i x / (1 - δ i x)) fun i hi => by
      simpa [Pi.div_def] using (hE i hi).div ((h i hi).const_sub 1) (by norm_num)
  have h2 := (tendsto_prod_one_sub_pow h).mul h1
  rw [one_mul] at h2
  refine h2.congr fun x => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The second order of the logarithmic derivative sum** of a product near one, after
`Σ_{i ∈ C} e_i E_i` is subtracted: on `C` the functions `δ_i / σ` and `ρ σ E_i` converge, off `C`
`δ_i / σ` tends to zero and `ρ E_i` converges. Then
`ρ (P Σ_i e_i E_i / (1 − δ_i) − Σ_{i ∈ C} e_i E_i)` has a limit, where `P = Π_i (1 − δ_i) ^ {e_i}`.
No sign of `δ_i` or `E_i` is asked. Here `σ → 0` with `σ > 0` eventually. -/
theorem tendsto_mul_prod_mul_sum_sub [DecidableEq ι] (C : Finset ι)
    (hσ : Tendsto σ l (𝓝 0)) (hσ0 : ∀ᶠ x in l, 0 < σ x) {ℓ w m : ι → ℝ}
    (hC : ∀ i ∈ C, 0 < e i → Tendsto (fun x => δ i x / σ x) l (𝓝 (ℓ i)))
    (hN : ∀ i ∉ C, 0 < e i → Tendsto (fun x => δ i x / σ x) l (𝓝 0))
    (hEC : ∀ i ∈ C, 0 < e i → Tendsto (fun x => ρ x * σ x * E i x) l (𝓝 (w i)))
    (hEN : ∀ i ∉ C, 0 < e i → Tendsto (fun x => ρ x * E i x) l (𝓝 (m i))) :
    Tendsto (fun x => ρ x *
        ((∏ i, (1 - δ i x) ^ e i) * (∑ i, (e i : ℝ) * (E i x / (1 - δ i x))) -
          ∑ i ∈ C, (e i : ℝ) * E i x)) l
      (𝓝 (∑ i ∈ Cᶜ, (e i : ℝ) * m i -
        ((∑ i ∈ C, (e i : ℝ) * w i) * (∑ i ∈ C, (e i : ℝ) * ℓ i) -
          ∑ i ∈ C, (e i : ℝ) * (w i * ℓ i)))) := by
  set ℓ' : ι → ℝ := fun i => if i ∈ C then ℓ i else 0 with hℓ'
  have h : ∀ i, 0 < e i → Tendsto (fun x => δ i x / σ x) l (𝓝 (ℓ' i)) := fun i hi => by
    by_cases hiC : i ∈ C
    · simpa [hℓ', hiC] using hC i hiC hi
    · simpa [hℓ', hiC] using hN i hiC hi
  have hz : ∀ i, 0 < e i → Tendsto (δ i) l (𝓝 0) := fun i hi => by
    have := (h i hi).mul hσ
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hσ0] with x hx
    field_simp
  have hP := tendsto_prod_one_sub_pow hz
  have hP1 := tendsto_one_sub_prod_pow_div Finset.univ (y := fun i x => 1 - δ i x) e
    (fun i _ hi => by simpa using (hz i (Nat.pos_of_ne_zero hi)).const_sub 1)
    fun i _ hi => by simpa using h i (Nat.pos_of_ne_zero hi)
  have hℓs : ∑ i, (e i : ℝ) * ℓ' i = ∑ i ∈ C, (e i : ℝ) * ℓ i := by
    simp [hℓ', mul_ite, Finset.sum_ite_mem]
  rw [hℓs] at hP1
  set P := fun x => ∏ i, (1 - δ i x) ^ e i with hPdef
  have hinN : Tendsto (fun x => ∑ i ∈ Cᶜ, (e i : ℝ) * (P x * (ρ x * E i x) / (1 - δ i x))) l
      (𝓝 (∑ i ∈ Cᶜ, (e i : ℝ) * m i)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    rcases Nat.eq_zero_or_pos (e i) with h2 | h2
    · simpa [h2] using tendsto_const_nhds
    · refine Tendsto.const_mul _ ?_
      simpa [Pi.div_def] using (hP.mul (hEN i (Finset.mem_compl.1 hi) h2)).div
        ((hz i h2).const_sub 1) (by norm_num)
  have hinC : Tendsto (fun x => ∑ i ∈ C, (e i : ℝ) * ((ρ x * σ x * E i x) *
      ((δ i x / σ x - (1 - P x) / σ x) / (1 - δ i x)))) l
      (𝓝 (∑ i ∈ C, (e i : ℝ) * (w i * (ℓ i - ∑ j ∈ C, (e j : ℝ) * ℓ j)))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    rcases Nat.eq_zero_or_pos (e i) with h2 | h2
    · simpa [h2] using tendsto_const_nhds
    · refine Tendsto.const_mul _ ((hEC i hi h2).mul ?_)
      simpa [Pi.div_def] using ((hC i hi h2).sub hP1).div ((hz i h2).const_sub 1) (by norm_num)
  have hsum := hinN.add hinC
  have hlim : ∑ i ∈ Cᶜ, (e i : ℝ) * m i +
      ∑ i ∈ C, (e i : ℝ) * (w i * (ℓ i - ∑ j ∈ C, (e j : ℝ) * ℓ j)) =
      ∑ i ∈ Cᶜ, (e i : ℝ) * m i - ((∑ i ∈ C, (e i : ℝ) * w i) * (∑ i ∈ C, (e i : ℝ) * ℓ i) -
          ∑ i ∈ C, (e i : ℝ) * (w i * ℓ i)) := by
    have h2 : ∑ i ∈ C, (e i : ℝ) * (w i * (ℓ i - ∑ j ∈ C, (e j : ℝ) * ℓ j)) =
        ∑ i ∈ C, (e i : ℝ) * (w i * ℓ i) -
          (∑ i ∈ C, (e i : ℝ) * w i) * ∑ j ∈ C, (e j : ℝ) * ℓ j := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    ring
  rw [hlim] at hsum
  have hne : ∀ᶠ x in l, ∀ i, 0 < e i → δ i x < 1 := by
    refine eventually_all.2 fun i => ?_
    rcases Nat.eq_zero_or_pos (e i) with h2 | h2
    · exact Eventually.of_forall fun x h3 => absurd h3 (by omega)
    · filter_upwards [(hz i h2).eventually (gt_mem_nhds one_pos)] with x hx _ using hx
  refine hsum.congr' ?_
  filter_upwards [hσ0, hne] with x hx hx1
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_sum_compl C,
    add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos (e i) with h2 | h2
    · simp [h2]
    · have h3 : 1 - δ i x ≠ 0 := (sub_pos.2 (hx1 i h2)).ne'
      change _ = ρ x * (P x * _) - _
      field_simp
      ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ρ x * (P x * _)
    ring

end Finset

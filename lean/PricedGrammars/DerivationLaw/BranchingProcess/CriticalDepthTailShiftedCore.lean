/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailPerturbedOrbit
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The shifted perturbed orbit

The analytic core of the Laplace limit of deep generation. A monotone self-map `Ĝ` of the cube, with
`Ĝ (y + e) ≤ Ĝ y + A e` for a nonnegative matrix `A` whose powers have bounded row sums, and with a
Yaglom limit at the Perron start, `N • Ĝ^N((c/N) v) → f(c) v`, is driven by a family of orbits
`Y n k` (`n` the scale, `k` the time) that move as the perturbed orbits of
`CriticalDepthTailPerturbedOrbit`, with perturbations `≤ (K/n) r^k`, and whose limits at scale `1/n`
after `m` steps lie, for every `δ > 0` and all large `m`, within `δ v` of the Perron direction
`ℓ v`, `ℓ ≥ 0`. Then `n • Y n n → f(ℓ) v`.

## Main results

* `DepthTail.ComplementLike.tendsto_mul_shifted` — `n • Y n n → f(ℓ) • v`.

## Modeling decisions

* The Yaglom limit is a hypothesis on the map (`hY`), with `f` any function continuous on `[0,∞)`
  at `ℓ` and `f 0 = 0` (`f c = c / (1 + c B)` in the application).
* The direction after `m` steps is given as a limit `p m` of `n • Y n m` (a vector in the order
  interval `[(ℓ − δ) v, (ℓ + δ) v]` for large `m`), which is what the first-order expansion of the
  system at `𝟙` provides.

## Scope

General mathematics on `ι → ℝ`; no grammar appears. The Yaglom limit (`hY`) and the direction
(`hpv`) are hypotheses; no instance is built here.

## Tags

Yaglom limit, critical branching, perturbed orbit, shifted start
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tendsto_div_sub_nat (m : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n - m : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (m : ℝ) / ((n - m : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).comp (tendsto_sub_atTop_nat m))
  have h2 := h1.const_add 1
  simp only [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  have hn' : ((n - m : ℕ) : ℝ) = n - m := Nat.cast_sub (by omega)
  have hpos : (0 : ℝ) < n - m := by
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  rw [hn']
  field_simp
  ring

theorem tendsto_sub_div_nat (m : ℕ) :
    Tendsto (fun n : ℕ => ((n - m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (m : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := h1.const_sub 1
  simp only [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  have hn' : ((n - m : ℕ) : ℝ) = n - m := Nat.cast_sub (by omega)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [hn']
  field_simp

omit [Fintype ι] [DecidableEq ι] in
/-- The Yaglom limit read at the shifted time `n - m`, multiplied up to scale `n`: if
`N • G^[N] ((c / N) • v) → f c • v` for every `c ≥ 0`, then
`n * G^[n - m] ((c / (n - m)) • v) i → f c * v i` for `c ≥ 0`. -/
theorem tendsto_mul_iterate_shift {G : (ι → ℝ) → ι → ℝ} {v : ι → ℝ} {f : ℝ → ℝ}
    (hY : ∀ c : ℝ, 0 ≤ c →
      Tendsto (fun N : ℕ => (N : ℝ) • G^[N] ((c / N) • v)) atTop (𝓝 (f c • v)))
    {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (i : ι) :
    Tendsto (fun n : ℕ => (n : ℝ) * G^[n - m] ((c / ((n - m : ℕ) : ℝ)) • v) i) atTop
      (𝓝 (f c * v i)) := by
  have h1 := ((continuous_apply i).tendsto _).comp ((hY c hc).comp (tendsto_sub_atTop_nat m))
  simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := (tendsto_div_sub_nat m).mul h1
  simp only [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by
    have : 0 < n - m := by omega
    exact_mod_cast this
  field_simp

omit [Fintype ι] [DecidableEq ι] in
/-- If `n • Y n → q`, then the coordinate `(n − m) Y n j` also tends to `q j`. -/
private theorem tendsto_sub_nat_mul_of_tendsto_smul {Y : ℕ → ι → ℝ} {q : ι → ℝ}
    (hq : Tendsto (fun n : ℕ => (n : ℝ) • Y n) atTop (𝓝 q)) (m : ℕ) (j : ι) :
    Tendsto (fun n : ℕ => ((n - m : ℕ) : ℝ) * Y n j) atTop (𝓝 (q j)) := by
  have h1 := ((continuous_apply j).tendsto _).comp hq
  simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := (tendsto_sub_div_nat m).mul h1
  simp only [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

omit [Fintype ι] [DecidableEq ι] in
/-- For `c ≥ 0` and `v ≥ 0`, the vector `(c / (n − m)) v` lies in the unit cube for every
large `n`. -/
private theorem eventually_div_sub_nat_smul_mem_Icc [Finite ι] {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (c / ((n - m : ℕ) : ℝ)) • v ∈ Set.Icc (0 : ι → ℝ) 1 := by
  have hj : ∀ j, ∀ᶠ n : ℕ in atTop, c * v j / ((n - m : ℕ) : ℝ) ≤ 1 := by
    intro j
    have h1 : Tendsto (fun n : ℕ => c * v j / ((n - m : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop).comp (tendsto_sub_atTop_nat m))
    exact (h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono fun n hn => hn
  filter_upwards [eventually_all.2 hj, eventually_ge_atTop (m + 1)] with n hn hnm
  have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact mul_nonneg (div_nonneg hc hpos.le) (hv j)
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    have := hn j
    rwa [div_mul_eq_mul_div]

namespace ComplementLike

variable {G : (ι → ℝ) → ι → ℝ} {A : Matrix ι ι ℝ}

/-- **The diagonal dominates the iterates of a smaller start.** Let the orbit values `Y n m` lie in
the cube, `Ĝ^k(Y n m) ≤ Y n (m + k)`, and `n • Y n m → q`. If `c ≥ 0`, `v ≥ 0` and `c v_j < q_j`
at every `j`, then `Ĝ^{n−m}((c / (n − m)) v) ≤ Y n n` in each coordinate, for every large `n`. -/
private theorem eventually_iterate_le_diag (h : ComplementLike G A) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) {Y : ℕ → ℕ → ι → ℝ} {m : ℕ} (hy : ∀ n, Y n m ∈ Set.Icc (0 : ι → ℝ) 1)
    (hlow : ∀ n k, G^[k] (Y n m) ≤ Y n (m + k)) {q : ι → ℝ}
    (hq : Tendsto (fun n : ℕ => (n : ℝ) • Y n m) atTop (𝓝 q)) {c : ℝ} (hc : 0 ≤ c)
    (hlt : ∀ j, c * v j < q j) (i : ι) :
    ∀ᶠ n : ℕ in atTop, G^[n - m] ((c / ((n - m : ℕ) : ℝ)) • v) i ≤ Y n n i := by
  have hev : ∀ j, ∀ᶠ n : ℕ in atTop, c * v j < ((n - m : ℕ) : ℝ) * Y n m j := fun j =>
    (tendsto_sub_nat_mul_of_tendsto_smul hq m j).eventually_const_lt (hlt j)
  filter_upwards [eventually_all.2 hev, eventually_div_sub_nat_smul_mem_Icc hv hc m,
    eventually_ge_atTop (m + 1)] with n h2 h3 hnm
  have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hle : (c / ((n - m : ℕ) : ℝ)) • v ≤ Y n m := by
    intro j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith [h2 j, mul_comm ((n - m : ℕ) : ℝ) (Y n m j)]
  have hlo := hlow n (n - m)
  rw [show m + (n - m) = n by omega] at hlo
  exact (h.iterate_mono h3 (hy n) hle (n - m) i).trans (hlo i)

/-- **The diagonal is dominated by the iterates of a larger start, up to the perturbations.** Let
`Y n` be perturbed orbits in the cube with `0 ≤ E n k ≤ (K / n) r^k` for `n ≥ 1`, `0 < r < 1`,
let the row sums of the powers of `A` be at most `b`, and let `n • Y n m → q`. If `c ≥ 0` and
`q_j < c v_j` at every `j`, then for every large `n`, in each coordinate,
`Y n n ≤ Ĝ^{n−m}((c / (n − m)) v) + (K / n) (b r^m / (1 − r))`. -/
private theorem eventually_diag_le_iterate_add (h : ComplementLike G A) {v : ι → ℝ}
    {Y E : ℕ → ℕ → ι → ℝ} {K r b : ℝ}
    (hy : ∀ n k, Y n k ∈ Set.Icc (0 : ι → ℝ) 1) (hlow : ∀ n k, G (Y n k) ≤ Y n (k + 1))
    (hup : ∀ n k, Y n (k + 1) ≤ G (Y n k) + E n k) (hE0 : ∀ n k, 0 ≤ E n k)
    (hr0 : 0 < r) (hr1 : r < 1) (hEb : ∀ n k i, 1 ≤ n → E n k i ≤ K / (n : ℝ) * r ^ k)
    (hb : ∀ (k : ℕ) (i : ι), ∑ j, (A ^ k) i j ≤ b) {m : ℕ} {q : ι → ℝ}
    (hq : Tendsto (fun n : ℕ => (n : ℝ) • Y n m) atTop (𝓝 q)) {c : ℝ} (hc : 0 ≤ c)
    (hlt : ∀ j, q j < c * v j) (i : ι) :
    ∀ᶠ n : ℕ in atTop, Y n n i ≤
      G^[n - m] ((c / ((n - m : ℕ) : ℝ)) • v) i + K / n * (b * r ^ m / (1 - r)) := by
  have hK : 0 ≤ K := by simpa using (hE0 1 0 i).trans (hEb 1 0 i le_rfl)
  have hv : ∀ j, 0 ≤ v j := fun j => by
    have hq0 : 0 ≤ q j := ge_of_tendsto' ((tendsto_pi_nhds.1 hq) j) fun n =>
      mul_nonneg (Nat.cast_nonneg n) ((hy n m).1 j)
    exact (pos_of_mul_pos_right (hq0.trans_lt (hlt j)) hc).le
  have hev : ∀ j, ∀ᶠ n : ℕ in atTop, ((n - m : ℕ) : ℝ) * Y n m j < c * v j := fun j =>
    (tendsto_sub_nat_mul_of_tendsto_smul hq m j).eventually_lt_const (hlt j)
  filter_upwards [eventually_all.2 hev, eventually_div_sub_nat_smul_mem_Icc hv hc m,
    eventually_ge_atTop (m + 1)] with n h2 h3 hnm
  have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hle : Y n m ≤ (c / ((n - m : ℕ) : ℝ)) • v := by
    intro j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith [h2 j, mul_comm ((n - m : ℕ) : ℝ) (Y n m j)]
  have hmono := h.iterate_mono (hy n m) h3 hle (n - m)
  have hup2 := (h.iterate_le_and_le_add (hy n) (hlow n) (hup n) m (n - m)).2
  rw [show m + (n - m) = n by omega] at hup2
  have hacc := h.accum_le hb (hE0 n) (div_nonneg hK (Nat.cast_nonneg n)) hr0 hr1
    (fun k j => hEb n k j (by omega)) m (n - m) i
  have := hup2 i
  simp only [Pi.add_apply] at this
  have h5 : b * (K / (n : ℝ)) * r ^ m / (1 - r) = K / n * (b * r ^ m / (1 - r)) := by ring
  linarith [hmono i]

/-- **The shifted perturbed estimate**: `n • Y n n → f ℓ • v`. Here `G` has the properties of
`ComplementLike`: it maps the cube `[0, 1]^ι` into itself, is monotone there and satisfies
`G (y + e) ≤ G y + A *ᵥ e` for a nonnegative matrix `A` whose powers have bounded row sums; `v` is
strictly positive; `N • G^[N] ((c / N) • v) → f c • v` for every `c ≥ 0`, with `f 0 = 0` and `f`
continuous on `[0, ∞)` at `ℓ ≥ 0`; the orbits `Y n k` lie in the cube and
`G (Y n k) ≤ Y n (k+1) ≤ G (Y n k) + E n k`, with `0 ≤ E n k`, and `E n k ≤ (K/n) r^k` for `n ≥ 1`,
`0 < r < 1`; and `n • Y n m → p m`, where for every `δ > 0` and all large `m` the vector `p m` lies
between `(ℓ − δ) v` and `(ℓ + δ) v`. -/
theorem tendsto_mul_shifted (h : ComplementLike G A) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hY : ∀ c : ℝ, 0 ≤ c →
      Tendsto (fun N : ℕ => (N : ℝ) • G^[N] ((c / N) • v)) atTop (𝓝 (f c • v)))
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hfc : ContinuousWithinAt f (Set.Ici 0) ℓ)
    {Y E : ℕ → ℕ → ι → ℝ} {K r : ℝ} (hy : ∀ n k, Y n k ∈ Set.Icc (0 : ι → ℝ) 1)
    (hlow : ∀ n k, G (Y n k) ≤ Y n (k + 1)) (hup : ∀ n k, Y n (k + 1) ≤ G (Y n k) + E n k)
    (hE0 : ∀ n k, 0 ≤ E n k) (hr0 : 0 < r) (hr1 : r < 1)
    (hEb : ∀ n k i, 1 ≤ n → E n k i ≤ K / (n : ℝ) * r ^ k)
    {p : ℕ → ι → ℝ} (hp : ∀ m, Tendsto (fun n : ℕ => (n : ℝ) • Y n m) atTop (𝓝 (p m)))
    (hpv : ∀ δ : ℝ, 0 < δ → ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ i,
      (ℓ - δ) * v i ≤ p m i ∧ p m i ≤ (ℓ + δ) * v i) :
    Tendsto (fun n : ℕ => (n : ℝ) • Y n n) atTop (𝓝 (f ℓ • v)) := by
  obtain ⟨c, hc⟩ := h.bdd
  set K' : ℝ := c * K / (1 - r) with hK'
  rw [tendsto_pi_nhds]
  intro i
  have hvi := hv i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hYi : ∀ n k, 0 ≤ Y n k i := fun n k => (hy n k).1 i
  rw [tendsto_order]
  constructor
  · intro a ha
    rcases hℓ.eq_or_lt with h0 | hpos
    · subst h0
      rw [hf0, zero_mul] at ha
      exact Eventually.of_forall fun n => lt_of_lt_of_le ha
        (mul_nonneg (Nat.cast_nonneg n) (hYi n n))
    · -- ℓ > 0
      have hε : 0 < ((f ℓ * v i - a) / v i) := div_pos (by linarith) hvi
      obtain ⟨δ', hδ', hδ'f⟩ := Metric.continuousWithinAt_iff.1 hfc _ hε
      set δ : ℝ := min (δ' / 4) (ℓ / 4) with hδ
      have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ δ' / 4 := min_le_left _ _
      have hδ2 : δ ≤ ℓ / 4 := min_le_right _ _
      set cm : ℝ := ℓ - 3 * δ with hcm
      have hcm0 : 0 ≤ cm := by linarith
      have hf1 := hδ'f (x := cm) hcm0 (by
        rw [Real.dist_eq, hcm, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at hf1
      have hfa : a < f cm * v i := by
        have h1 : f ℓ - (f ℓ * v i - a) / v i < f cm := by linarith [hf1.1]
        have h2 := mul_lt_mul_of_pos_right h1 hvi
        rw [sub_mul, div_mul_cancel₀ _ hvi.ne'] at h2
        linarith
      obtain ⟨m0, hm0⟩ := hpv δ hδ0
      set m := m0
      have hconv := tendsto_mul_iterate_shift hY hcm0 m i
      have hev1 : ∀ᶠ n : ℕ in atTop, a < (n : ℝ) * G^[n - m] ((cm / ((n - m : ℕ) : ℝ)) • v) i :=
        hconv.eventually_const_lt hfa
      have hlt : ∀ j, cm * v j < p m j := fun j => by
        have := (hm0 m le_rfl j).1
        have h3 : cm * v j < (ℓ - δ) * v j := mul_lt_mul_of_pos_right (by linarith) (hv j)
        linarith
      have hlow' : ∀ n k, G^[k] (Y n m) ≤ Y n (m + k) := fun n k =>
        (h.iterate_le_and_le_add (hy n) (hlow n) (hup n) m k).1
      filter_upwards [hev1, h.eventually_iterate_le_diag (fun j => (hv j).le) (fun n => hy n m)
        hlow' (hp m) hcm0 hlt i] with n h1 h4
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n))
  · intro b hb
    have hgap : 0 < b - f ℓ * v i := by linarith
    have hε : 0 < ((b - f ℓ * v i) / 2 / v i) := div_pos (by linarith) hvi
    obtain ⟨δ', hδ', hδ'f⟩ := Metric.continuousWithinAt_iff.1 hfc _ hε
    set δ : ℝ := δ' / 4 with hδ
    have hδ0 : 0 < δ := by positivity
    set cp : ℝ := ℓ + 3 * δ with hcp
    have hcp0 : 0 ≤ cp := by linarith
    have hf1 := hδ'f (x := cp) hcp0 (by
      rw [Real.dist_eq, hcp, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hf1
    have hfb : f cp * v i < f ℓ * v i + (b - f ℓ * v i) / 2 := by
      have h1 : f cp < f ℓ + (b - f ℓ * v i) / 2 / v i := by linarith [hf1.2]
      have h2 := mul_lt_mul_of_pos_right h1 hvi
      rw [add_mul, div_mul_cancel₀ _ hvi.ne'] at h2
      linarith
    obtain ⟨m0, hm0⟩ := hpv δ hδ0
    have hrm : Tendsto (fun m : ℕ => K' * r ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul K'
    obtain ⟨m, hm1, hm2⟩ := ((eventually_ge_atTop m0).and
      (hrm.eventually (gt_mem_nhds (show (0 : ℝ) < (b - f ℓ * v i) / 4 by linarith)))).exists
    have hconv := (tendsto_mul_iterate_shift hY hcp0 m i).add_const (K' * r ^ m)
    have hlt : f cp * v i + K' * r ^ m < b := by linarith
    have hev1 : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * G^[n - m] ((cp / ((n - m : ℕ) : ℝ)) • v) i + K' * r ^ m < b :=
      hconv.eventually_lt_const hlt
    have hlt' : ∀ j, p m j < cp * v j := fun j => by
      have := (hm0 m hm1 j).2
      have h3 : (ℓ + δ) * v j < cp * v j := mul_lt_mul_of_pos_right (by linarith) (hv j)
      linarith
    filter_upwards [hev1, h.eventually_diag_le_iterate_add hy hlow hup hE0
      hr0 hr1 hEb hc (hp m) hcp0 hlt' i, eventually_gt_atTop 0] with n h1 h4 hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h6 : (n : ℝ) * (K / n * (c * r ^ m / (1 - r))) = K' * r ^ m := by
      rw [hK']; field_simp
    calc (n : ℝ) * Y n n i ≤ (n : ℝ) * (G^[n - m] ((cp / ((n - m : ℕ) : ℝ)) • v) i +
          K / n * (c * r ^ m / (1 - r))) := mul_le_mul_of_nonneg_left h4 hnpos.le
      _ = (n : ℝ) * G^[n - m] ((cp / ((n - m : ℕ) : ℝ)) • v) i + K' * r ^ m := by
        rw [mul_add, h6]
      _ < b := h1

end ComplementLike

end PricedGrammars.DepthTail

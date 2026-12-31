/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PricedGrammars.Classical.Analysis.ThirdDifferenceSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# A chain of analytic functions whose first value is not analytic

Functions `yₙ` with values in `[0, 1]` satisfy `yₙ = uₙ/(1 + uₙ)`, `uₙ = (φ_{Nₙ} + yₙ₊₁)/2`, where
the `φ_N` are analytic at zero and jump by a constant factor of `V_N = 1/(1 + 4N²)` between zero and
`31/N`. The first value `y₀` is a function of `t` and `yₙ`, analytic in both and increasing in `yₙ`.
So its third difference at `31/Nₙ` is that of a function fixed by the earlier indices, at most a
multiple of `Nₙ⁻³`, plus a term at least a multiple of `Nₙ⁻²`; and along indices that grow fast
enough `y₀` is not analytic at zero.

## Main definitions

* `chainStep` — the map `(a, b) ↦ u/(1 + u)`, `u = (a + b)/2`.
* `IsAnalyticIncreasing` — a function of `t` and `y`, analytic at `t = 0` and `y ≥ 0`, with a
  positive derivative in `y` there.

## Main results

* `IsAnalyticIncreasing.comp_chainStep` — one step of the chain keeps the property.
* `IsAnalyticIncreasing.eventually_lt_abs_thirdDifference` — the third difference is large at
  `31/N` for all large `N`.
* `exists_not_analyticAt_chain` — indices along which the first value is not analytic at zero.

## Modeling decisions

* The functions `yₙ` are given with their equations; that such functions exist is not asserted.
* The dependence on `yₙ` is compared with its linear part by strict differentiability.

## Scope

The indices are shown to exist and are not computed.

## Tags

third difference, real-analytic, strict derivative, recursion, lacunary sequence
-/

@[expose] public section

noncomputable section

open Filter Topology

/-- The map `(a, b) ↦ u/(1 + u)`, `u = (a + b)/2`. -/
def chainStep (a b : ℝ) : ℝ := (a + b) / (2 + a + b)

theorem chainStep_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ chainStep a b :=
  div_nonneg (by linarith) (by linarith)

theorem chainStep_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : chainStep a b ≤ (a + b) / 2 := by
  unfold chainStep
  exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)

theorem le_chainStep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / 2 - a ^ 2 / 4 ≤ chainStep a b := by
  unfold chainStep
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg ha hb, pow_nonneg ha 3, mul_nonneg (pow_nonneg ha 2) hb]

/-- **Analytic and increasing in the second variable**: at `t = 0` and every `y ≥ 0` the function is
analytic in `(t, y)` and has a positive derivative in `y`. -/
def IsAnalyticIncreasing (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ y, 0 ≤ y → AnalyticAt ℝ (fun p : ℝ × ℝ => G p.1 p.2) (0, y) ∧
    ∃ D, 0 < D ∧ HasDerivAt (G 0) D y

theorem isAnalyticIncreasing_snd : IsAnalyticIncreasing fun _ y => y := fun y _ =>
  ⟨analyticAt_snd, 1, one_pos, hasDerivAt_id y⟩

namespace IsAnalyticIncreasing

variable {G : ℝ → ℝ → ℝ}

/-- **One step of the chain** keeps a function analytic and increasing: if `G` is analytic and
increasing in the second variable, so is `(t, y) ↦ G t (chainStep (φ t) y)`, for `φ` analytic at
zero with `φ 0 ≥ 0`. -/
theorem comp_chainStep (hG : IsAnalyticIncreasing G) {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0)
    (h0 : 0 ≤ φ 0) : IsAnalyticIncreasing fun t y => G t (chainStep (φ t) y) := by
  intro y hy
  obtain ⟨ha, D, hD, hd⟩ := hG (chainStep (φ 0) y) (chainStep_nonneg h0 hy)
  have hden : 2 + φ 0 + y ≠ 0 := by linarith
  constructor
  · have h1 : AnalyticAt ℝ (fun p : ℝ × ℝ => φ p.1) (0, y) :=
      AnalyticAt.comp_of_eq (g := φ) (f := fun p : ℝ × ℝ => p.1) hφ analyticAt_fst rfl
    have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ => chainStep (φ p.1) p.2) (0, y) :=
      (h1.add analyticAt_snd).div ((analyticAt_const.add h1).add analyticAt_snd) hden
    exact AnalyticAt.comp_of_eq (g := fun p : ℝ × ℝ => G p.1 p.2)
      (f := fun p : ℝ × ℝ => (p.1, chainStep (φ p.1) p.2)) ha (analyticAt_fst.prod h2) rfl
  · have h3 : HasDerivAt (chainStep (φ 0)) (2 / (2 + φ 0 + y) ^ 2) y := by
      have h4 := HasDerivAt.fun_div ((hasDerivAt_id y).const_add (φ 0))
        ((hasDerivAt_id y).const_add (2 + φ 0)) hden
      refine h4.congr_deriv ?_
      simp only [id]
      congr 1
      ring
    exact ⟨D * (2 / (2 + φ 0 + y) ^ 2), by positivity, hd.comp y h3⟩

/-- **The dependence on `y` near `(0, 0)`** is linear up to a small proportion, uniformly in `t`,
for `G` analytic and increasing in the second variable. -/
theorem exists_abs_sub_le (hG : IsAnalyticIncreasing G) :
    ∃ D, 0 < D ∧ ∃ ρ, 0 < ρ ∧ ∀ t y, |t| < ρ → 0 ≤ y → y < ρ →
      |G t y - G t 0 - D * y| ≤ D / 1000 * y := by
  obtain ⟨ha, D, hD, hd⟩ := hG 0 le_rfl
  have hs := ha.hasStrictFDerivAt
  set F' := fderiv ℝ (fun p : ℝ × ℝ => G p.1 p.2) (0, 0) with hF'
  have hF : F' (0, 1) = D := by
    have h1 : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have h2 : HasDerivAt (G 0) (F' (0, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => G p.1 p.2) (0 : ℝ) hs.hasFDerivAt h1
    exact h2.unique hd
  have hb := hs.isLittleO.def (c := D / 1000) (by positivity)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨D, hD, ρ, hρ, fun t y ht hy0 hy => ?_⟩
  have hdist : dist (((t, y), (t, 0)) : (ℝ × ℝ) × (ℝ × ℝ)) ((0, 0), (0, 0)) < ρ := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hy0, abs_zero]
    simp [ht, hy]
  have h1 := h hdist
  have h2 : ((t, y) : ℝ × ℝ) - (t, 0) = y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have h3 : ‖y • ((0 : ℝ), (1 : ℝ))‖ = y := by
    rw [norm_smul, Prod.norm_def]
    simp [abs_of_nonneg hy0]
  dsimp only at h1
  rw [h2, h3, map_smul, hF, smul_eq_mul, Real.norm_eq_abs, mul_comm y D] at h1
  exact h1

/-- **The third difference is large.** For every constant `K` and all large `N`: if `Y` is
nonnegative, at least `(31/64 - 1/1000)·V_N` at `31/N` and `93/N`, at most `(1/2 + 1/1000)·V_N` at
these points and at `62/N`, and at most `(2/5 + 1/1000)·V_N` at zero, `V_N = 1/(1 + 4N²)`, the third
difference of `t ↦ G t (Y t)` at `s = 31/N` is above `K s³`. Here `G` is analytic and increasing in
the second variable. -/
theorem eventually_lt_abs_thirdDifference (hG : IsAnalyticIncreasing G) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ Y : ℝ → ℝ, 0 ≤ Y 0 → 0 ≤ Y (2 * (31 / N)) →
      (31 / 64 - 1 / 1000) * gapValue N ≤ Y (31 / N) →
      (31 / 64 - 1 / 1000) * gapValue N ≤ Y (3 * (31 / N)) →
      Y (31 / N) ≤ (1 / 2 + 1 / 1000) * gapValue N →
      Y (2 * (31 / N)) ≤ (1 / 2 + 1 / 1000) * gapValue N →
      Y (3 * (31 / N)) ≤ (1 / 2 + 1 / 1000) * gapValue N →
      Y 0 ≤ (2 / 5 + 1 / 1000) * gapValue N →
      K * (31 / N) ^ 3 < |thirdDifference (fun t => G t (Y t)) (31 / N)| := by
  obtain ⟨D, hD, ρ, hρ, hlin⟩ := hG.exists_abs_sub_le
  have hg : AnalyticAt ℝ (fun t => G t 0) 0 :=
    AnalyticAt.comp_of_eq (g := fun p : ℝ × ℝ => G p.1 p.2) (f := fun t : ℝ => (t, (0 : ℝ)))
      (hG 0 le_rfl).1 (analyticAt_id.prod analyticAt_const) rfl
  obtain ⟨C, hC0, δ, hδ, hC⟩ := hg.exists_abs_thirdDifference_le
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hcast.eventually_gt_atTop (1 : ℝ), hcast.eventually_gt_atTop (93 / ρ),
    hcast.eventually_gt_atTop (31 / δ),
    hcast.eventually_gt_atTop ((C + |K|) * 29791 * 250 / D)] with N hN1 hNρ hNδ hNK
  intro Y hY0 hY2 l1 l3 u1 u2 u3 u0
  have hN0 : (0 : ℝ) < N := by linarith
  set s : ℝ := 31 / N with hs
  have hs0 : 0 < s := by positivity
  have h3s : 3 * s < ρ := by
    rw [hs, ← mul_div_assoc, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hρ] at hNρ
    linarith
  have hsδ : s < δ := by
    rw [hs, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hNδ
    linarith
  set v := gapValue N with hv
  have hv0 : 0 < v := gapValue_pos N
  have hvs : v ≤ s := by
    rw [hv, gapValue, hs, div_le_div_iff₀ (by positivity) hN0]
    nlinarith
  have hvlow : 1 / (5 * (N : ℝ) ^ 2) ≤ v :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hY1 : 0 ≤ Y s := le_trans (by nlinarith) l1
  have hY3 : 0 ≤ Y (3 * s) := le_trans (by nlinarith) l3
  have habs : ∀ {c : ℝ}, 0 ≤ c → c ≤ 3 → |c * s| < ρ := fun {c} hc hc3 => by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsmall : ∀ {y : ℝ}, y ≤ (1 / 2 + 1 / 1000) * v → y < ρ := fun {y} hy => by nlinarith
  have k0 := abs_le.1 (hlin 0 (Y 0) (by simpa using hρ) hY0 (hsmall (by nlinarith)))
  have k1 := abs_le.1 (hlin s (Y s) (by simpa using habs (c := 1) (by norm_num) (by norm_num))
    hY1 (hsmall u1))
  have k2 := abs_le.1 (hlin (2 * s) _ (habs (by norm_num) (by norm_num)) hY2 (hsmall u2))
  have k3 := abs_le.1 (hlin (3 * s) _ (habs (by norm_num) le_rfl) hY3 (hsmall u3))
  have hgs := (abs_le.1 (hC s hs0 hsδ)).1
  have hDv : 0 < D * v := mul_pos hD hv0
  have m1 := mul_le_mul_of_nonneg_left l1 hD.le
  have m3 := mul_le_mul_of_nonneg_left l3 hD.le
  have n1 := mul_le_mul_of_nonneg_left u1 hD.le
  have n2 := mul_le_mul_of_nonneg_left u2 hD.le
  have n3 := mul_le_mul_of_nonneg_left u3 hD.le
  have n0 := mul_le_mul_of_nonneg_left u0 hD.le
  have hmain : D * v / 50 - C * s ^ 3 ≤ thirdDifference (fun t => G t (Y t)) s := by
    simp only [thirdDifference] at hgs ⊢
    linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  have hbig : (C + |K|) * s ^ 3 < D * v / 50 := by
    have e : (C + |K|) * s ^ 3 = (C + |K|) * 29791 / (N : ℝ) ^ 3 := by
      rw [hs, div_pow]
      ring
    have h1 : D * (1 / (5 * (N : ℝ) ^ 2)) / 50 ≤ D * v / 50 := by gcongr
    refine lt_of_lt_of_le ?_ h1
    rw [div_lt_iff₀ hD] at hNK
    have e2 : D * (1 / (5 * (N : ℝ) ^ 2)) / 50 = D * N / 250 / (N : ℝ) ^ 3 := by
      field_simp
      norm_num
    rw [e, e2]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hKs : K * s ^ 3 ≤ |K| * s ^ 3 :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  refine lt_of_lt_of_le ?_ ((hmain).trans (le_abs_self _))
  linarith

end IsAnalyticIncreasing

theorem gapValue_mul_hundred_le {N M : ℕ} (hN : 1 ≤ N) (h : 100 * N ≤ M) :
    gapValue M ≤ 1 / 1000 * gapValue N := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 100 * (N : ℝ) ≤ M := by exact_mod_cast h
  have h3 : (100 * (N : ℝ)) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  unfold gapValue
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Indices along which the first value of the chain is not analytic.** If every `φ N` is analytic
at zero and, for `N ≥ 100`, takes values in `[0, V_N]` on `(-1, 1)`, `V_N = 1/(1 + 4N²)`, is at
least `31V_N/32` at `31/N` and at `93/N`, and at most `4V_N/5` at zero, there are indices
`Nₙ ≥ 100` such that, for all functions `yₙ` with values in `[0, 1]` on `(-1, 1)` and
`yₙ = u/(1 + u)` there, `u = (φ_{Nₙ} + yₙ₊₁)/2`, the function `y₀` is not analytic at zero. -/
theorem exists_not_analyticAt_chain {φ : ℕ → ℝ → ℝ} (ha : ∀ N, AnalyticAt ℝ (φ N) 0)
    (h0 : ∀ N, 100 ≤ N → ∀ t, |t| < 1 → 0 ≤ φ N t)
    (h1 : ∀ N, 100 ≤ N → ∀ t, |t| < 1 → φ N t ≤ gapValue N)
    (h2 : ∀ N, 100 ≤ N → 31 / 32 * gapValue N ≤ φ N (31 / N))
    (h3 : ∀ N, 100 ≤ N → 31 / 32 * gapValue N ≤ φ N (3 * (31 / N)))
    (h4 : ∀ N, 100 ≤ N → φ N 0 ≤ 4 / 5 * gapValue N) :
    ∃ N : ℕ → ℕ, (∀ n, 100 ≤ N n) ∧ ∀ y : ℕ → ℝ → ℝ,
      (∀ n t, |t| < 1 → 0 ≤ y n t ∧ y n t ≤ 1 ∧ y n t = chainStep (φ (N n) t) (y (n + 1) t)) →
      ¬ AnalyticAt ℝ (y 0) 0 := by
  have hnx : ∀ (G : {G // IsAnalyticIncreasing G}) (M : ℕ), ∃ N : ℕ, 100 ≤ N ∧ M ≤ N ∧
      ∀ Y : ℝ → ℝ, 0 ≤ Y 0 → 0 ≤ Y (2 * (31 / N)) →
      (31 / 64 - 1 / 1000) * gapValue N ≤ Y (31 / N) →
      (31 / 64 - 1 / 1000) * gapValue N ≤ Y (3 * (31 / N)) →
      Y (31 / N) ≤ (1 / 2 + 1 / 1000) * gapValue N →
      Y (2 * (31 / N)) ≤ (1 / 2 + 1 / 1000) * gapValue N →
      Y (3 * (31 / N)) ≤ (1 / 2 + 1 / 1000) * gapValue N →
      Y 0 ≤ (2 / 5 + 1 / 1000) * gapValue N →
      (M : ℝ) * (31 / N) ^ 3 < |thirdDifference (fun t => G.1 t (Y t)) (31 / N)| := fun G M => by
    obtain ⟨N, hN, hN'⟩ := ((G.2.eventually_lt_abs_thirdDifference M).and
      ((eventually_ge_atTop 100).and (eventually_ge_atTop M))).exists
    exact ⟨N, hN'.1, hN'.2, hN⟩
  choose nx hnx100 hnxM hnxY using hnx
  -- the function of `t` and `yₙ`, with a lower bound for the next index
  let next : {G // IsAnalyticIncreasing G} × ℕ → {G // IsAnalyticIncreasing G} × ℕ := fun s =>
    (⟨fun t y => s.1.1 t (chainStep (φ (nx s.1 s.2) t) y),
      s.1.2.comp_chainStep (ha _) (h0 _ (hnx100 _ _) 0 (by simp))⟩, 100 * nx s.1 s.2)
  let st : ℕ → {G // IsAnalyticIncreasing G} × ℕ := fun n =>
    next^[n] (⟨fun _ y => y, isAnalyticIncreasing_snd⟩, 0)
  have hst : ∀ n, st (n + 1) = next (st n) := fun n => Function.iterate_succ_apply' _ _ _
  set N : ℕ → ℕ := fun n => nx (st n).1 (st n).2 with hN
  have hN100 : ∀ n, 100 ≤ N n := fun n => hnx100 _ _
  have hst2 : ∀ n, (st (n + 1)).2 = 100 * N n := fun n => by rw [hst]
  have hNs : ∀ n, 100 * N n ≤ N (n + 1) := fun n => (hst2 n).symm.le.trans (hnxM _ _)
  have hstn : ∀ n, n ≤ (st n).2 := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [hst2]
      have := ih.trans (hnxM (st n).1 (st n).2)
      have h5 := hN100 n
      change n ≤ N n at this
      omega
  refine ⟨N, hN100, fun y hy hana => ?_⟩
  have habs : ∀ n {c : ℝ}, 0 ≤ c → c ≤ 3 → |c * (31 / (N n : ℝ))| < 1 := fun n {c} hc hc3 => by
    have h5 : (100 : ℝ) ≤ N n := by exact_mod_cast hN100 n
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_lt_one (by linarith)]
    linarith
  -- `yₙ ≤ V_{Nₙ}`
  have hb : ∀ j n t, |t| < 1 → y n t ≤ gapValue (N n) + (1 / 2) ^ j := by
    intro j
    induction j with
    | zero =>
      intro n t ht
      have := gapValue_pos (N n)
      have := (hy n t ht).2.1
      rw [pow_zero]
      linarith
    | succ j ih =>
      intro n t ht
      have k1 := ih (n + 1) t ht
      have k2 := gapValue_mul_hundred_le (by have := hN100 n; omega) (hNs n)
      have k3 := h1 _ (hN100 n) t ht
      have k4 := gapValue_pos (N n)
      have k5 := chainStep_le (h0 _ (hN100 n) t ht) (hy (n + 1) t ht).1
      rw [← (hy n t ht).2.2] at k5
      rw [pow_succ]
      linarith
  have hyV : ∀ n t, |t| < 1 → y n t ≤ gapValue (N n) := fun n t ht => by
    have hl : Tendsto (fun j : ℕ => gapValue (N n) + (1 / 2 : ℝ) ^ j) atTop
        (𝓝 (gapValue (N n) + 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_add _
    rw [add_zero] at hl
    exact ge_of_tendsto' hl fun j => hb j n t ht
  have hrep : ∀ n t, |t| < 1 → y 0 t = (st n).1.1 t (y n t) := by
    intro n t ht
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih, hst]
      change _ = (st n).1.1 t (chainStep (φ (N n) t) (y (n + 1) t))
      rw [← (hy n t ht).2.2]
  obtain ⟨C, hC0, δ, hδ, hC⟩ := hana.exists_abs_thirdDifference_le
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 31 / δ)
  have hδ' : 0 < 31 / δ := by positivity
  have hstR : (n : ℝ) ≤ (st n).2 := by exact_mod_cast hstn n
  have hNR : ((st n).2 : ℝ) ≤ N n := by exact_mod_cast hnxM _ _
  have hNpos : (0 : ℝ) < N n := by linarith
  set s : ℝ := 31 / (N n : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hsδ : s < δ := by
    have h5 : 31 / δ < N n := by linarith
    rw [div_lt_iff₀ hδ] at h5
    rw [hs, div_lt_iff₀ hNpos]
    linarith
  have t0 : |(0 : ℝ)| < 1 := by simp
  have t1 : |s| < 1 := by simpa using habs n (c := 1) (by norm_num) (by norm_num)
  have t2 : |2 * s| < 1 := habs n (by norm_num) (by norm_num)
  have t3 : |3 * s| < 1 := habs n (by norm_num) le_rfl
  set v := gapValue (N n) with hv
  have hv0 : 0 < v := gapValue_pos _
  have hvsmall : v ≤ 1 / 1000 := by
    have h5 : (100 : ℝ) ≤ N n := by exact_mod_cast hN100 n
    rw [hv, gapValue]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hup : ∀ {t c : ℝ}, |t| < 1 → φ (N n) t ≤ c * v → y n t ≤ (c / 2 + 1 / 1000) * v :=
    fun {t c} ht hc => by
      have k1 := chainStep_le (h0 _ (hN100 n) t ht) (hy (n + 1) t ht).1
      rw [← (hy n t ht).2.2] at k1
      have k2 := hyV (n + 1) t ht
      have k3 := gapValue_mul_hundred_le (by have := hN100 n; omega) (hNs n)
      change _ ≤ 1 / 1000 * v at k3
      linarith
  have hlo : ∀ {t : ℝ}, |t| < 1 → 31 / 32 * v ≤ φ (N n) t →
      (31 / 64 - 1 / 1000) * v ≤ y n t := fun {t} ht hc => by
    have k1 := le_chainStep (h0 _ (hN100 n) t ht) (hy (n + 1) t ht).1
    rw [← (hy n t ht).2.2] at k1
    have k2 := h1 _ (hN100 n) t ht
    change _ ≤ v at k2
    have k3 : φ (N n) t ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (h0 _ (hN100 n) t ht) k2 2
    nlinarith
  have hone : ∀ {t : ℝ}, |t| < 1 → y n t ≤ (1 / 2 + 1 / 1000) * v := fun {t} ht =>
    hup ht (by rw [one_mul]; exact h1 _ (hN100 n) t ht)
  have hlarge := hnxY (st n).1 (st n).2 (y n) (hy n 0 t0).1 (hy n _ t2).1
    (hlo t1 (h2 _ (hN100 n))) (hlo t3 (h3 _ (hN100 n))) (hone t1) (hone t2) (hone t3)
    ((hup t0 (h4 _ (hN100 n))).trans_eq (by norm_num [hv]; rfl))
  change ((st n).2 : ℝ) * s ^ 3 < |thirdDifference (fun t => (st n).1.1 t (y n t)) s| at hlarge
  have he : thirdDifference (fun t => (st n).1.1 t (y n t)) s = thirdDifference (y 0) s := by
    simp only [thirdDifference]
    rw [← hrep n _ t0, ← hrep n _ t1, ← hrep n _ t2, ← hrep n _ t3]
  rw [he] at hlarge
  have h6 := hC s hs0 hsδ
  have h7 : C * s ^ 3 ≤ ((st n).2 : ℝ) * s ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

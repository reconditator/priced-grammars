/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lines near a real function, and slopes at infinity

A real function on `[0, ∞)` that at each time is within `K` of one of finitely many lines through
the origin may pass from one line to another while the lines are close. If it is continuous it can
only do so early: it stays near one line for ever, at a distance that depends only on `K` and
the number of lines. A function near one line has the slope of that line as its mean slope at
infinity; the logarithm of a finite sum of positive functions has the greatest of the slopes of the
logarithms of its terms.

## Main results

* `Finset.exists_forall_lt_abs_sub` — a finite set leaves a gap in an interval that is long
  compared with its size.
* `ContinuousOn.exists_near_line` — for `F` continuous on `[0, ∞)` and `s` finite, if at every
  `t ≥ 0` some `c ∈ s` has `|F t − t c| ≤ K`, then one `c ∈ s` has `|F t − t c| ≤ (2|s| + 1)K` at
  every `t ≥ 0`.
* `Real.eq_of_near_line` — that slope is unique, even among all reals.
* `Real.tendsto_div_atTop_of_near_line` — if `|F t − t c| ≤ K` at every `t ≥ 0`, then `F t / t`
  tends to `c`.
* `Filter.Tendsto.log_sum_div` — if `t → ∞` and `ln f_i/t` tends to `a_i` for finitely many positive
  `f_i`, then `ln (Σ_i f_i)/t` tends to the greatest `a_i`.
* `Real.neg_iSup_neg` — the infimum of a real family is minus the supremum of the opposite family.

## Modeling decisions

* The lines are given by the finite set `s` of their slopes; the slope near `F` may depend on `t` in
  the hypothesis and does not in the conclusion.
* The slope of the logarithm of a sum is read along any filter on which `t` tends to infinity.

## Scope

* The constant `2|s| + 1` is not claimed to be the best one.
* `ContinuousOn.exists_near_line` asks for a continuous function.

## Tags

finite set, slope, intermediate value theorem, ray, logarithm of a sum
-/

@[expose] public section

open Filter Topology

/-- Between two points that are more than `|s|·D` apart, the first in the finite set `s`, there is a
point at distance more than `D/2` from every element of `s`. Here `D ≥ 0`. -/
lemma Finset.exists_forall_lt_abs_sub (s : Finset ℝ) {a b D : ℝ} (ha : a ∈ s) (hD : 0 ≤ D)
    (h : s.card * D < b - a) : ∃ x, a < x ∧ x < b ∧ ∀ c ∈ s, D / 2 < |c - x| := by
  classical
  have hr : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
  have hr' : (0 : ℝ) < s.card := by exact_mod_cast hr
  set δ := (b - a) / s.card with hδ
  have hδD : D < δ := by rw [hδ, lt_div_iff₀ hr']; linarith
  have hδ0 : 0 < δ := hD.trans_lt hδD
  have hδr : s.card * δ = b - a := by rw [hδ]; field_simp
  by_contra hcon
  push Not at hcon
  have hex : ∀ i : Fin s.card, ∃ c ∈ s, |c - (a + (i + 1 / 2) * δ)| ≤ D / 2 := by
    intro i
    refine hcon _ ?_ ?_
    · have : 0 < ((i : ℕ) + 1 / 2 : ℝ) * δ := by positivity
      linarith
    · have h1 : ((i : ℕ) : ℝ) + 1 ≤ s.card := by exact_mod_cast i.2
      nlinarith
  choose c hc hcd using hex
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have h1 := hcd i
    have h2 := hcd j
    rw [hij] at h1
    rw [abs_le] at h1 h2
    have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      nlinarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      nlinarith
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin s.card)), c i ∈ s.erase a := by
    intro i _
    refine Finset.mem_erase.2 ⟨fun he => ?_, hc i⟩
    have h1 := hcd i
    rw [he, abs_le] at h1
    have : 0 ≤ ((i : ℕ) : ℝ) * δ := by positivity
    nlinarith
  have := Finset.card_le_card_of_injOn c hmaps hinj.injOn
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem ha] at this
  omega

/-- If a continuous function on `[0, ∞)` stays within `K` of one of finitely many lines through the
origin, those with slopes in a set `s`, the line it is near at `t₀` and a steeper one it is near at
a later `t₁` are at most `2K|s|` apart at `t₀`. -/
lemma ContinuousOn.mul_sub_le_of_near_lines (s : Finset ℝ) {K : ℝ} (hK : 0 ≤ K) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Ici 0)) (h : ∀ t, 0 ≤ t → ∃ c ∈ s, |F t - t * c| ≤ K)
    {t₀ t₁ c₀ c₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (hc₀ : c₀ ∈ s) (hc₁ : c₁ ∈ s) (h₀ : |F t₀ - t₀ * c₀| ≤ K) (h₁ : |F t₁ - t₁ * c₁| ≤ K) :
    t₀ * (c₁ - c₀) ≤ s.card * (2 * K) := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < t₀ := by
    rcases ht₀.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hcon
      have : (0 : ℝ) ≤ s.card * (2 * K) := by positivity
      linarith
    · exact h0
  obtain ⟨x, hx0, hx1, hx⟩ := Finset.exists_forall_lt_abs_sub s (b := c₁) (D := 2 * K / t₀) hc₀
    (by positivity) (by rw [← mul_div_assoc, div_lt_iff₀ hpos]; linarith)
  have hfar : ∀ c, 2 * K / t₀ / 2 < |c - x| → ∀ t, t₀ ≤ t → K < t * |c - x| := by
    intro c hc t htt
    have h1 : 2 * K / t₀ / 2 = K / t₀ := by ring
    rw [h1, div_lt_iff₀ hpos] at hc
    nlinarith [abs_nonneg (c - x)]
  have hcont : ContinuousOn (fun t => F t - t * x) (Set.Icc t₀ t₁) :=
    (hF.mono fun t ht' => ht₀.trans ht'.1).sub (by fun_prop)
  have e0 : F t₀ - t₀ * x ≤ 0 := by
    have := hfar c₀ (hx c₀ hc₀) t₀ le_rfl
    rw [abs_of_neg (by linarith)] at this
    have := (abs_le.1 h₀).2
    nlinarith
  have e1 : 0 ≤ F t₁ - t₁ * x := by
    have := hfar c₁ (hx c₁ hc₁) t₁ ht
    rw [abs_of_pos (by linarith)] at this
    have := (abs_le.1 h₁).1
    nlinarith
  obtain ⟨t, htm, hFt⟩ := intermediate_value_Icc ht hcont ⟨e0, e1⟩
  obtain ⟨c, hc, hcF⟩ := h t (ht₀.trans htm.1)
  have h1 := hfar c (hx c hc) t htm.1
  have h2 : F t - t * c = -(t * (c - x)) := by linear_combination hFt
  rw [h2, abs_neg, abs_mul, abs_of_nonneg (ht₀.trans htm.1)] at hcF
  linarith

/-- **One line for the whole ray.** A continuous function on `[0, ∞)` that at every `t` is within
`K` of some line `t ↦ t·c` with `c` in a finite set `s` is, on the whole ray, within
`(2|s| + 1)·K` of one of them. -/
theorem ContinuousOn.exists_near_line (s : Finset ℝ) {K : ℝ} (hK : 0 ≤ K) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Ici 0)) (h : ∀ t, 0 ≤ t → ∃ c ∈ s, |F t - t * c| ≤ K) :
    ∃ c ∈ s, ∀ t, 0 ≤ t → |F t - t * c| ≤ (2 * s.card + 1) * K := by
  classical
  have hfreq : ∃ c ∈ s, ∀ T : ℝ, ∃ t, T ≤ t ∧ 0 ≤ t ∧ |F t - t * c| ≤ K := by
    by_contra hcon
    push Not at hcon
    choose! T hT using hcon
    let M : ℝ := ∑ c ∈ s, |T c|
    have hM : 0 ≤ M := Finset.sum_nonneg fun c _ => abs_nonneg _
    obtain ⟨c, hc, hcK⟩ := h M hM
    have h1 : T c ≤ M := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun c => |T c|) (fun c _ => abs_nonneg _) hc)
    exact absurd hcK (not_le.2 (hT c hc M h1 hM))
  obtain ⟨c, hc, hcf⟩ := hfreq
  refine ⟨c, hc, fun t ht => ?_⟩
  obtain ⟨c₀, hc₀, h₀⟩ := h t ht
  obtain ⟨t₁, ht₁, _, h₁⟩ := hcf t
  have k1 := ContinuousOn.mul_sub_le_of_near_lines s hK hF h ht ht₁ hc₀ hc h₀ h₁
  have k2 := ContinuousOn.mul_sub_le_of_near_lines (s.image fun x => -x) hK
    (F := fun t => -F t) (c₀ := -c₀) (c₁ := -c) hF.neg (fun t ht => by
      obtain ⟨c, hc, hcK⟩ := h t ht
      refine ⟨-c, Finset.mem_image_of_mem _ hc, ?_⟩
      rw [← abs_neg]; convert hcK using 2; ring) ht ht₁
    (Finset.mem_image_of_mem _ hc₀) (Finset.mem_image_of_mem _ hc)
    (by rw [← abs_neg]; convert h₀ using 2; ring) (by rw [← abs_neg]; convert h₁ using 2; ring)
  rw [Finset.card_image_of_injective _ neg_injective] at k2
  rw [abs_le] at h₀ ⊢
  constructor <;> nlinarith

/-- A function on `[0, ∞)` is at bounded distance from at most one line through the origin. -/
lemma Real.eq_of_near_line {F : ℝ → ℝ} {K K' c c' : ℝ} (h : ∀ t, 0 ≤ t → |F t - t * c| ≤ K)
    (h' : ∀ t, 0 ≤ t → |F t - t * c'| ≤ K') : c = c' := by
  by_contra hne
  have hd : 0 < |c - c'| := abs_pos.2 (sub_ne_zero.2 hne)
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 0 le_rfl)
  have hK' : 0 ≤ K' := (abs_nonneg _).trans (h' 0 le_rfl)
  let t := (K + K' + 1) / |c - c'|
  have ht : 0 ≤ t := by positivity
  have h1 : t * |c - c'| = K + K' + 1 := by simp only [t]; field_simp
  have h2 : t * |c - c'| ≤ K + K' := by
    rw [← abs_of_nonneg ht, ← abs_mul]
    have := h t ht
    have := h' t ht
    rw [abs_le] at *
    constructor <;> nlinarith
  linarith

/-- A function at bounded distance from the line of slope `c` on the ray has mean slope `c`. -/
lemma Real.tendsto_div_atTop_of_near_line {F : ℝ → ℝ} {c K : ℝ}
    (h : ∀ t, 0 ≤ t → |F t - t * c| ≤ K) :
    Tendsto (fun t => F t / t) atTop (𝓝 c) := by
  have h0 : Tendsto (fun t : ℝ => K / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ h0)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e : F t / t - c = (F t - t * c) / t := by field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (h t ht.le) ht.le

/-! ### The logarithm of a finite sum -/

/-- The infimum of a real family is minus the supremum of the opposite family. -/
lemma Real.neg_iSup_neg {κ : Sort*} (f : κ → ℝ) : -⨆ i, -f i = ⨅ i, f i := by
  rw [iInf, Real.sInf_def, iSup]
  congr 2
  ext x
  simp [neg_eq_iff_eq_neg]

/-- **The logarithm of a finite sum grows like its fastest term**: if `t → ∞` and `ln (f_i)/t`
tends to `a_i` for each of finitely many positive `f_i`, then `ln (Σ_i f_i)/t` tends to the greatest
of the `a_i`. -/
theorem Filter.Tendsto.log_sum_div {ι κ : Type*} {l : Filter ι} {t : ι → ℝ} {s : Finset κ}
    (hs : s.Nonempty) {f : κ → ι → ℝ} {a : κ → ℝ} (ht : Tendsto t l atTop)
    (hf : ∀ j ∈ s, ∀ i, 0 < f j i)
    (h : ∀ j ∈ s, Tendsto (fun i => Real.log (f j i) / t i) l (𝓝 (a j))) :
    Tendsto (fun i => Real.log (∑ j ∈ s, f j i) / t i) l (𝓝 (s.sup' hs a)) := by
  have h1 : Tendsto (fun i => s.sup' hs fun j => Real.log (f j i) / t i) l (𝓝 (s.sup' hs a)) := by
    have := Tendsto.finset_sup'_nhds hs h
    refine this.congr fun i => ?_
    rw [Finset.sup'_apply]
  have h2 : Tendsto (fun i => (s.sup' hs fun j => Real.log (f j i) / t i) +
      Real.log s.card / t i) l (𝓝 (s.sup' hs a + 0)) :=
    h1.add (tendsto_const_nhds.div_atTop ht)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [ht.eventually_gt_atTop 0] with i hi
    refine Finset.sup'_le _ _ fun j hj => div_le_div_of_nonneg_right ?_ hi.le
    exact Real.log_le_log (hf j hj i)
      (Finset.single_le_sum (f := fun j => f j i) (fun j hj => (hf j hj i).le) hj)
  · filter_upwards [ht.eventually_gt_atTop 0] with i hi
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun j => f j i) hs
    have h3 : ∑ j ∈ s, f j i ≤ s.card * f j i := by
      simpa using Finset.sum_le_card_nsmul s (fun j => f j i) (f j i) hmax
    have h4 := Real.log_le_log (Finset.sum_pos (fun j hj => hf j hj i) hs) h3
    rw [Real.log_mul (by exact_mod_cast hs.card_pos.ne') (hf j hj i).ne'] at h4
    have h5 := Finset.le_sup' (fun j => Real.log (f j i) / t i) hj
    have h6 := div_le_div_of_nonneg_right h4 hi.le
    rw [add_div] at h6
    linarith

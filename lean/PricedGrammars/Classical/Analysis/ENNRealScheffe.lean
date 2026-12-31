/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Scheffé's lemma for series in `[0, ∞]`

If families `f n` of numbers in `[0, ∞]` converge termwise to a family `g` of finite sum, and
`Σ_a f n a → Σ_a g a`, then `Σ_a |f n a − g a| → 0`, the absolute difference written with
truncated subtraction as `(f n a − g a) + (g a − f n a)`. The proof bounds the distance by the
excess of the sums plus twice the negative parts, which vanish by dominated convergence. For
probability vectors on a countable set: termwise convergence is convergence in total variation.

## Main results

* `ENNReal.tsum_tsub_add_tsub_le` — `∑ |f - g| ≤ (∑ f - ∑ g) + 2 ∑ (g - f)` when `∑ g` is finite.
* `ENNReal.tendsto_tsum_tsub_add_tsub_of_tendsto_tsum` — Scheffé's lemma along any filter with
  converging sums; `∑ g` finite.
* `ENNReal.tendsto_tsum_tsub_add_tsub_of_tendsto` — the case where the sums are eventually equal
  to the limit's.
* `ENNReal.tendsto_tsum_tsub_add_tsub_of_le_liminf`,
  `ENNReal.tendsto_apply_of_le_liminf_of_tendsto_tsum` — the same when every term of `g` is only
  at most the lower limit of the terms of `f n`, and then the terms converge.
* `ENNReal.tendsto_of_le_add_of_le_add`, `ENNReal.tendsto_tsub_zero_of_le_liminf` — the two facts
  about one family these rest on.
* `ENNReal.tendsto_left_of_tendsto_add` — the case of two terms: where a sum of two terms converges
  to a finite `a + b`, and `a` and `b` are at most the lower limits of the two, the first converges
  to `a`.
* `tendsto_tsum_abs_sub_of_hasSum_one` — the real form for laws: nonnegative real families of sum
  one that converge termwise to one of sum one converge to it in `ℓ¹`.

## Modeling decisions

* **Absolute difference by truncated subtraction.** In `[0, ∞]` the absolute difference of two
  finite numbers is `(x − y) + (y − x)`, one of the two terms being zero.

## Scope

Only the series form over an arbitrary index type is stated; the hypothesis is convergence of
the sums, and the measure-theoretic form for densities is not stated.

## References

* H. Scheffé, *A useful convergence theorem for probability distributions*, Ann. Math. Statist.
  18 (1947).

## Tags

Scheffé's lemma, total variation, series, extended nonnegative reals, dominated convergence, ℓ¹
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace ENNReal

variable {α : Type*}

/-- The `ℓ¹` distance of two families in `[0, ∞]`, when `∑ g` is finite, is at most the excess of
`∑ f` over `∑ g` plus twice the sum of the negative parts `g - f`. -/
theorem tsum_tsub_add_tsub_le {f g : α → ℝ≥0∞} (hg : ∑' a, g a ≠ ∞) :
    ∑' a, ((f a - g a) + (g a - f a)) ≤
      (∑' a, f a - ∑' a, g a) + 2 * ∑' a, (g a - f a) := by
  have hid : ∑' a, (f a - g a) + ∑' a, g a = ∑' a, f a + ∑' a, (g a - f a) := by
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    exact tsum_congr fun a => by rw [tsub_add_eq_max, add_tsub_eq_max]
  have hpos : ∑' a, (f a - g a) ≤ (∑' a, f a - ∑' a, g a) + ∑' a, (g a - f a) := by
    rw [← ENNReal.add_le_add_iff_right hg, hid]
    calc ∑' a, f a + ∑' a, (g a - f a)
        ≤ (∑' a, f a - ∑' a, g a + ∑' a, g a) + ∑' a, (g a - f a) := by
          gcongr; exact le_tsub_add
      _ = _ := by ring
  rw [ENNReal.tsum_add, two_mul, ← add_assoc]
  gcongr

/-- **Scheffé's lemma for series in `[0, ∞]`, with converging sums.** Along any filter, if
`f n a → g a` at every index, `∑_a g a` is finite and `∑_a f n a → ∑_a g a`, then the `ℓ¹`
distance `∑_a |f n a - g a|` (written `(f - g) + (g - f)` in `[0, ∞]`) tends to `0`. -/
theorem tendsto_tsum_tsub_add_tsub_of_tendsto_tsum {β : Type*} {l : Filter β}
    {f : β → α → ℝ≥0∞} {g : α → ℝ≥0∞} (hg : ∑' a, g a ≠ ∞)
    (hsum : Tendsto (fun n ↦ ∑' a, f n a) l (𝓝 (∑' a, g a)))
    (hlim : ∀ a, Tendsto (fun n ↦ f n a) l (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑' a, ((f n a - g a) + (g a - f n a))) l (𝓝 0) := by
  have hgfin : ∀ a, g a ≠ ∞ := fun a ↦ ENNReal.ne_top_of_tsum_ne_top hg a
  have hneg : Tendsto (fun n ↦ ∑' a, (g a - f n a)) l (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence hg
      (Eventually.of_forall fun n a ↦ (tsub_le_self : g a - f n a ≤ g a))
      (fun a ↦ ENNReal.Tendsto.sub tendsto_const_nhds (hlim a) (Or.inl (hgfin a)))
    simpa using h
  have hdiff : Tendsto (fun n ↦ ∑' a, f n a - ∑' a, g a) l (𝓝 0) := by
    have h := ENNReal.Tendsto.sub hsum (tendsto_const_nhds (x := ∑' a, g a)) (Or.inr hg)
    simpa using h
  have hup : Tendsto (fun n ↦ (∑' a, f n a - ∑' a, g a) + 2 * ∑' a, (g a - f n a)) l (𝓝 0) := by
    have h := hdiff.add (ENNReal.Tendsto.const_mul hneg (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)))
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => zero_le) fun n => tsum_tsub_add_tsub_le hg

/-- **Scheffé's lemma for series in `[0, ∞]`.** Along any filter, if `f n a → g a` at every
index, `Σ_a g a` is finite and eventually `Σ_a f n a = Σ_a g a`, then the series of the absolute
differences `(f n a − g a) + (g a − f n a)` tends to `0`. -/
theorem tendsto_tsum_tsub_add_tsub_of_tendsto {β : Type*} {l : Filter β} {f : β → α → ℝ≥0∞}
    {g : α → ℝ≥0∞} (hg : ∑' a, g a ≠ ∞) (hsum : ∀ᶠ n in l, ∑' a, f n a = ∑' a, g a)
    (hlim : ∀ a, Tendsto (fun n ↦ f n a) l (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑' a, ((f n a - g a) + (g a - f n a))) l (𝓝 0) :=
  tendsto_tsum_tsub_add_tsub_of_tendsto_tsum hg
    (tendsto_const_nhds.congr' (hsum.mono fun _ hn ↦ hn.symm)) hlim

/-! ### Series whose terms are bounded below in the limit -/

section LowerLimits

variable {ι β : Type*} {l : Filter β}

/-- A family within a vanishing error of a finite value, on both sides, tends to that value. -/
theorem tendsto_of_le_add_of_le_add {u e : β → ℝ≥0∞} {c : ℝ≥0∞} (he : Tendsto e l (𝓝 0))
    (h1 : ∀ n, u n ≤ c + e n) (h2 : ∀ n, c ≤ u n + e n) : Tendsto u l (𝓝 c) := by
  have hlow : Tendsto (fun n => c - e n) l (𝓝 c) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := c)) he (Or.inr zero_ne_top)
  have hup : Tendsto (fun n => c + e n) l (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun n => tsub_le_iff_right.2 (h2 n)) h1

/-- If a finite value is at most the lower limit of a family, the amount by which the family falls
short of it tends to zero. -/
theorem tendsto_tsub_zero_of_le_liminf {u : β → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : c ≤ liminf u l) : Tendsto (fun n => c - u n) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hcε : c ≤ ε
  · exact Eventually.of_forall fun n => tsub_le_self.trans hcε
  · have hlt : c - ε < liminf u l :=
      (ENNReal.sub_lt_self hc (hε.trans (not_le.1 hcε)).ne' hε.ne').trans_le h
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    exact tsub_le_iff_left.2 (tsub_le_iff_right.1 hn.le)

/-- **Scheffé's lemma in `[0, ∞]` from lower limits**: if every term `g i` is at most the lower
limit of `f n i`, the series `∑ g` is finite and `∑ f n → ∑ g`, then the series of the absolute
differences, `(f n i - g i) + (g i - f n i)`, tends to `0`. -/
theorem tendsto_tsum_tsub_add_tsub_of_le_liminf {f : β → ι → ℝ≥0∞} {g : ι → ℝ≥0∞}
    (hg : ∑' i, g i ≠ ⊤) (hsum : Tendsto (fun n => ∑' i, f n i) l (𝓝 (∑' i, g i)))
    (hlow : ∀ i, g i ≤ liminf (fun n => f n i) l) :
    Tendsto (fun n => ∑' i, ((f n i - g i) + (g i - f n i))) l (𝓝 0) := by
  have hneg : Tendsto (fun n => ∑' i, (g i - f n i)) l (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hg
      (Eventually.of_forall fun n i => (tsub_le_self : g i - f n i ≤ g i))
      (fun i => tendsto_tsub_zero_of_le_liminf (ENNReal.ne_top_of_tsum_ne_top hg i) (hlow i))
  have hdiff : Tendsto (fun n => ∑' i, f n i - ∑' i, g i) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub hsum (tendsto_const_nhds (x := ∑' i, g i)) (Or.inr hg)
  have hup := hdiff.add (ENNReal.Tendsto.const_mul hneg (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)))
  rw [mul_zero, add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le)
    fun n => tsum_tsub_add_tsub_le hg

/-- **A series that converges to the sum of its lower limits converges term by term**: if every
term `g i` is at most the lower limit of `f n i`, the series `∑ g` is finite and `∑ f n → ∑ g`,
then `f n i → g i` at every index. -/
theorem tendsto_apply_of_le_liminf_of_tendsto_tsum {f : β → ι → ℝ≥0∞} {g : ι → ℝ≥0∞}
    (hg : ∑' i, g i ≠ ⊤) (hsum : Tendsto (fun n => ∑' i, f n i) l (𝓝 (∑' i, g i)))
    (hlow : ∀ i, g i ≤ liminf (fun n => f n i) l) (i : ι) :
    Tendsto (fun n => f n i) l (𝓝 (g i)) := by
  refine tendsto_of_le_add_of_le_add (tendsto_tsum_tsub_add_tsub_of_le_liminf hg hsum hlow)
    (fun n => ?_) fun n => ?_
  · exact (tsub_le_iff_left.1 (le_self_add.trans (ENNReal.le_tsum
      (f := fun i => (f n i - g i) + (g i - f n i)) i)))
  · exact (tsub_le_iff_left.1 (le_add_self.trans (ENNReal.le_tsum
      (f := fun i => (f n i - g i) + (g i - f n i)) i)))

/-- When a sum of two terms tends to a finite `a + b`, and `a` and `b` are at most the lower limits
of the two terms, the first term tends to `a`. -/
theorem tendsto_left_of_tendsto_add {β : Type*} {l : Filter β} {u w : β → ℝ≥0∞} {a b : ℝ≥0∞}
    (hab : a + b ≠ ⊤) (h : Tendsto (fun n => u n + w n) l (𝓝 (a + b))) (hu : a ≤ liminf u l)
    (hw : b ≤ liminf w l) : Tendsto u l (𝓝 a) := by
  have h2 : ∀ x y : ℝ≥0∞, ∑' i : Bool, (bif i then x else y) = x + y := fun x y => by
    rw [tsum_fintype, Fintype.sum_bool]
    rfl
  exact tendsto_apply_of_le_liminf_of_tendsto_tsum
    (f := fun n (i : Bool) => bif i then u n else w n)
    (g := fun i : Bool => bif i then a else b) (by rwa [h2]) (by simpa only [h2] using h)
    (fun i => by cases i <;> assumption) true

end LowerLimits

end ENNReal

open Filter Topology

/-- Nonnegative families that sum to one and converge pointwise to a family that sums to one
converge to it in `ℓ¹`. -/
theorem tendsto_tsum_abs_sub_of_hasSum_one {α : Type*} {a : ℕ → α → ℝ} {b : α → ℝ}
    (hb0 : ∀ x, 0 ≤ b x) (hb : HasSum b 1) (ha0 : ∀ n x, 0 ≤ a n x)
    (ha : ∀ᶠ n in atTop, HasSum (a n) 1) (hlim : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => ∑' x, |a n x - b x|) atTop (𝓝 0) := by
  have hmax : Tendsto (fun n => ∑' x, max (b x - a n x) 0) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := fun n x => max (b x - a n x) 0)
      (g := fun _ => 0) hb.summable (fun x => by
        have h := ((tendsto_const_nhds (x := b x)).sub (hlim x)).max
          (tendsto_const_nhds (x := (0 : ℝ)))
        simpa using h)
      (Eventually.of_forall fun n x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (ha0 n x)) (hb0 x))
    simpa using h
  have habs : ∀ x y : ℝ, |x - y| = x - y + 2 * max (y - x) 0 := fun x y => by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  have h2 := hmax.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [ha] with n hn
  have hsm : Summable fun x => max (b x - a n x) 0 :=
    hb.summable.of_nonneg_of_le (fun _ => le_max_right _ _) fun x =>
      max_le (sub_le_self _ (ha0 n x)) (hb0 x)
  have h := (hn.sub hb).add (hsm.hasSum.mul_left 2)
  rw [sub_self, zero_add] at h
  rw [← h.tsum_eq]
  exact tsum_congr fun x => (habs _ _).symm

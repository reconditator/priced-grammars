/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.Instances.ENNReal.Lemmas
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.ConvergenceNormSemicontinuity

/-!
# Limits inferior and superior of series and finite sums in `[0, ∞]`

Fatou's lemma for series in `[0, ∞]` (`ENNReal.tsum_liminf_le_liminf_tsum`) bounds the series of
the limits inferior by the limit inferior of the series. Its reverse holds under domination: if
every term is bounded by a summable sequence, the limit superior of the series is at most the
series of the limits superior. For sequences indexed by `ℕ`, the limit superior is subadditive
(the filter `atTop` is not closed under countable intersections, so the countable-intersection
form does not apply), a constant times the limit inferior is at most the limit inferior of the
multiples, and the limits of finite sums compare with the sums of the limits.

## Main results

* `ENNReal.limsup_tsum_le_tsum_limsup` — the reverse Fatou lemma for series under a summable
  dominating sequence, along any nontrivial filter.
* `ENNReal.limsup_add_le_nat`, `ENNReal.const_mul_liminf_le` — subadditivity of the limit
  superior of sequences, and `c·liminf u ≤ liminf (c·u)`.
* `ENNReal.sum_liminf_le_liminf_sum`, `ENNReal.limsup_sum_le_sum_limsup` — the same for finite
  sums of sequences.
* `ENNReal.sum_le_liminf_sum`, `ENNReal.mul_le_liminf_mul` — a finite sum, or a product, of values
  each at most a lower limit is at most the lower limit of the sum, or of the product, along any
  filter.
* `ENNReal.tendsto_tsum_of_finset_tail_le` — a sequence of series whose terms converge and whose
  tails are uniformly small converges to the series of the limits.

## Modeling decisions

* **Values in `[0, ∞]`.** Every statement is in `ℝ≥0∞`; the domination hypothesis of the reverse
  Fatou lemma makes every series finite, which is where the subtraction argument is valid.

## Scope

The statements on the limits inferior and superior of sums and multiples are for sequences indexed
by `ℕ` along `atTop`; the reverse Fatou lemma is along any nontrivial filter, and the lower bounds
of a finite sum and of a product along any filter.

## Tags

Fatou's lemma, reverse Fatou, limit inferior, limit superior, series, extended nonnegative reals
-/

@[expose] public section

open scoped ENNReal
open Filter

namespace ENNReal

/-- **The reverse Fatou lemma for series in `[0, ∞]`**: if `f t i ≤ g i` for every `t` and `i`
and `Σ g < ∞`, then `limsup_t Σ_i f t i ≤ Σ_i limsup_t f t i`. -/
theorem limsup_tsum_le_tsum_limsup {ι β : Type*} {l : Filter β} [l.NeBot]
    (f : β → ι → ℝ≥0∞) (g : ι → ℝ≥0∞) (hfg : ∀ t i, f t i ≤ g i) (hg : ∑' i, g i ≠ ⊤) :
    limsup (fun t => ∑' i, f t i) l ≤ ∑' i, limsup (fun t => f t i) l := by
  have hgi : ∀ i, g i ≠ ⊤ := fun i => ne_top_of_le_ne_top hg (ENNReal.le_tsum i)
  have hf_ne : ∀ t, ∑' i, f t i ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum (hfg t))
  have hls : ∀ i, limsup (fun t => f t i) l ≤ g i := fun i =>
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun t => hfg t i)
  have hsum_ls : ∑' i, limsup (fun t => f t i) l ≠ ⊤ :=
    ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum hls)
  have fatou := ENNReal.tsum_liminf_le_liminf_tsum (l := l) fun t i => g i - f t i
  simp_rw [ENNReal.liminf_const_sub l _ (hgi _)] at fatou
  rw [ENNReal.tsum_sub_of_le hsum_ls hls] at fatou
  have : (fun t => ∑' i, (g i - f t i)) = fun t => ∑' i, g i - ∑' i, f t i := by
    funext t
    exact ENNReal.tsum_sub_of_le (hf_ne t) (hfg t)
  rw [this, ENNReal.liminf_const_sub l _ hg] at fatou
  have hle : limsup (fun t => ∑' i, f t i) l ≤ ∑' i, g i :=
    limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun t => ENNReal.tsum_le_tsum (hfg t))
  exact (ENNReal.sub_le_sub_iff_left hle hg).mp fatou

/-- **The limit superior of sequences is subadditive** in `[0, ∞]`. -/
theorem limsup_add_le_nat (u v : ℕ → ℝ≥0∞) :
    limsup (u + v) atTop ≤ limsup u atTop + limsup v atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat]
  have ha : ∀ w : ℕ → ℝ≥0∞, Antitone fun n => ⨆ i ≥ n, w i := fun w _ _ hab =>
    iSup₂_le fun i hi => le_iSup₂ (f := fun i _ => w i) i (hab.trans hi)
  rw [ENNReal.iInf_add_iInf fun i j => ⟨max i j, add_le_add (ha u (le_max_left i j))
    (ha v (le_max_right i j))⟩]
  exact iInf_mono fun n => iSup₂_le fun i hi => add_le_add (le_iSup₂ (f := fun i _ => u i) i hi)
    (le_iSup₂ (f := fun i _ => v i) i hi)

/-- **A constant times the limit inferior** is at most the limit inferior of the multiples. -/
theorem const_mul_liminf_le (c : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    c * liminf u atTop ≤ liminf (fun n => c * u n) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  exact iSup_mono fun n => le_iInf₂ fun i hi => by gcongr; exact iInf₂_le i hi

/-- **The limit inferior of finite sums** of sequences is at least the sum of the limits inferior.
-/
theorem sum_liminf_le_liminf_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, liminf (u i) atTop ≤ liminf (fun n => ∑ i ∈ s, u i n) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (liminf_add_liminf_le (u a) _)

/-- **The limit superior of finite sums** of sequences is at most the sum of the limits superior.
-/
theorem limsup_sum_le_sum_limsup {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    limsup (fun n => ∑ i ∈ s, u i n) atTop ≤ ∑ i ∈ s, limsup (u i) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (limsup_add_le_nat (u a) fun n => ∑ i ∈ s, u i n).trans (add_le_add le_rfl ih)

section LowerBounds

variable {ι β : Type*} {l : Filter β}

/-- A finite sum of values, each at most a lower limit, is at most the lower limit of the sum. -/
theorem sum_le_liminf_sum {f : β → ι → ℝ≥0∞} {g : ι → ℝ≥0∞} (s : Finset ι)
    (h : ∀ i ∈ s, g i ≤ liminf (fun n => f n i) l) :
    ∑ i ∈ s, g i ≤ liminf (fun n => ∑ i ∈ s, f n i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).trans (liminf_add_liminf_le _ _)

/-- A value at most the lower limit of a family, times a value at most the lower limit of another,
is at most the lower limit of the product. -/
theorem mul_le_liminf_mul {u w : β → ℝ≥0∞} {b c : ℝ≥0∞} (hb : b ≤ liminf u l)
    (hc : c ≤ liminf w l) : b * c ≤ liminf (fun n => u n * w n) l :=
  (mul_le_mul' hb hc).trans ENNReal.le_liminf_mul

end LowerBounds

open Topology in
/-- **Limits of series with uniformly small tails**: if each term converges, and for every `c > 0`
the terms outside some finite set of indices eventually sum to at most `c`, the series converges to
the series of the limits. -/
theorem tendsto_tsum_of_finset_tail_le {ι : Type*} {f : ℕ → ι → ℝ≥0∞} {a : ι → ℝ≥0∞}
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (a i)))
    (htail : ∀ c : ℝ≥0∞, c ≠ 0 → ∃ F : Finset ι, ∀ᶠ n in atTop,
      ∑' i : {i // i ∉ F}, f n i ≤ c) :
    Tendsto (fun n => ∑' i, f n i) atTop (𝓝 (∑' i, a i)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · exact (ENNReal.tsum_le_tsum fun i => (hf i).liminf_eq.ge).trans
      (tsum_liminf_le_liminf_tsum _)
  · refine ENNReal.le_of_forall_pos_le_add fun c hc _ => ?_
    obtain ⟨F, hF⟩ := htail c (by exact_mod_cast hc.ne')
    have h1 : Tendsto (fun n => ∑ i ∈ F, f n i + (c : ℝ≥0∞)) atTop
        (𝓝 (∑ i ∈ F, a i + c)) :=
      (tendsto_finsetSum F fun i _ => hf i).add tendsto_const_nhds
    calc limsup (fun n => ∑' i, f n i) atTop
        ≤ limsup (fun n => ∑ i ∈ F, f n i + (c : ℝ≥0∞)) atTop := by
          refine limsup_le_limsup ?_
          filter_upwards [hF] with n hn
          have h2 : ∑' i : ((F : Set ι) : Set ι), f n i + ∑' i : ((F : Set ι)ᶜ : Set ι), f n i =
              ∑' i, f n i := ENNReal.summable.tsum_add_tsum_compl ENNReal.summable
          have h3 : ∑' i : ((F : Set ι) : Set ι), f n i = ∑ i ∈ F, f n i :=
            Finset.tsum_subtype F (f n)
          rw [← h2, h3]
          exact add_le_add le_rfl hn
      _ = ∑ i ∈ F, a i + c := h1.limsup_eq
      _ ≤ ∑' i, a i + c := add_le_add (ENNReal.sum_le_tsum F) le_rfl

end ENNReal

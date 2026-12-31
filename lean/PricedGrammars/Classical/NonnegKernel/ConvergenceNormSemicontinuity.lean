/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
import PricedGrammars.Classical.NonnegKernel.LinePathBound

/-!
# Lower semicontinuity of the powers and of the convergence norm

Let kernels `K_t` (along a filter) dominate a kernel `K` from below in the limit entrywise:
`K(i, j) ≤ liminf_t K_t(i, j)`. Then every power does the same,
`K^n(i, j) ≤ liminf_t K_t^n(i, j)` (Fatou's lemma for series in `[0, ∞]`, and
`liminf a · liminf b ≤ liminf ab`). Consequently, if eventually the convergence norm of `K_t` at a
state is at most one, so is that of `K`: a convergence norm at most one is a closed condition
under entrywise lower limits. A finite potential of the constant one at a state makes the
convergence norm there at most one.

## Main results

* `ENNReal.tsum_liminf_le_liminf_tsum` — Fatou's lemma for series in `[0, ∞]`.
* `NonnegKernel.pow_apply_le_liminf` — entrywise lower limits pass to every power.
* `NonnegKernel.convergenceNorm_le_one_of_le_liminf` — `K ≤ liminf K_t` entrywise and eventually
  `ρ(K_t, o) ≤ 1` give `ρ(K, o) ≤ 1`.
* `NonnegKernel.convergenceNorm_le_one_of_potential_ne_top` — `Σ_n (K^n 𝟙)(o) < ∞` gives
  `ρ(K, o) ≤ 1`.

## Modeling decisions

* The filter is arbitrary (sequences, nets, the product topology's neighbourhood filters); the
  hypothesis is an entrywise lower limit, weaker than entrywise convergence.

## Scope

* Only the threshold one is treated for the convergence norm; the inequality
  `ρ(K, o) ≤ liminf ρ(K_t, o)` in general is not stated.

## Tags

nonnegative kernel, convergence norm, lower semicontinuity, Fatou lemma, liminf
-/

@[expose] public section

noncomputable section

open Filter

open scoped ENNReal

namespace ENNReal

/-- **Lower limits are superadditive in `[0, ∞]`**: `liminf u + liminf v ≤ liminf (u + v)`. -/
theorem liminf_add_liminf_le {β : Type*} {l : Filter β} (u v : β → ℝ≥0∞) :
    liminf u l + liminf v l ≤ liminf (u + v) l := by
  rcases eq_or_ne (liminf u l) 0 with hu | hu
  · rw [hu, zero_add]
    exact liminf_le_liminf (Eventually.of_forall fun t => le_add_self)
  rcases eq_or_ne (liminf v l) 0 with hv | hv
  · rw [hv, add_zero]
    exact liminf_le_liminf (Eventually.of_forall fun t => le_self_add)
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_lt_add_of_lt_add hc hu hv
  refine hab.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_lt_of_lt_liminf ha, eventually_lt_of_lt_liminf hb] with t ht1 ht2
  exact add_le_add ht1.le ht2.le

/-- **Fatou's lemma for series in `[0, ∞]`**: `Σ_i liminf_t f_t(i) ≤ liminf_t Σ_i f_t(i)`. -/
theorem tsum_liminf_le_liminf_tsum {ι β : Type*} {l : Filter β} (f : β → ι → ℝ≥0∞) :
    ∑' i, liminf (fun t => f t i) l ≤ liminf (fun t => ∑' i, f t i) l := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  classical
  have hfin : ∑ i ∈ s, liminf (fun t => f t i) l ≤ liminf (fun t => ∑ i ∈ s, f t i) l := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (liminf_add_liminf_le _ _)
  exact hfin.trans (liminf_le_liminf (Eventually.of_forall fun t => ENNReal.sum_le_tsum s))

end ENNReal

namespace NonnegKernel

variable {ι β : Type*} {l : Filter β}

/-- **Entrywise lower limits pass to the powers**: `K ≤ liminf K_t` entrywise gives
`K^n ≤ liminf K_t^n` entrywise for every `n`. -/
theorem pow_apply_le_liminf {K : NonnegKernel ι} {Kt : β → NonnegKernel ι}
    (hK : ∀ i j, K i j ≤ liminf (fun t => Kt t i j) l) (n : ℕ) (i j : ι) :
    (K ^ n) i j ≤ liminf (fun t => (Kt t ^ n) i j) l := by
  induction n generalizing i j with
  | zero =>
    classical
    simp only [pow_zero]
    by_cases h : i = j
    · subst h
      simp only [one_apply_self]
      exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)
    · simp [one_apply, h]
  | succ n ih =>
    simp only [pow_succ', mul_apply]
    calc ∑' k, K i k * (K ^ n) k j
        ≤ ∑' k, liminf (fun t => Kt t i k) l * liminf (fun t => (Kt t ^ n) k j) l :=
          ENNReal.tsum_le_tsum fun k => mul_le_mul' (hK i k) (ih k j)
      _ ≤ ∑' k, liminf (fun t => Kt t i k * (Kt t ^ n) k j) l :=
          ENNReal.tsum_le_tsum fun k => ENNReal.le_liminf_mul
      _ ≤ liminf (fun t => ∑' k, Kt t i k * (Kt t ^ n) k j) l :=
          ENNReal.tsum_liminf_le_liminf_tsum _

/-- **A convergence norm at most one is closed under entrywise lower limits**: if `K ≤ liminf K_t`
entrywise and eventually `ρ(K_t, o) ≤ 1`, then `ρ(K, o) ≤ 1`. Here the filter is nontrivial. -/
theorem convergenceNorm_le_one_of_le_liminf [l.NeBot] {K : NonnegKernel ι}
    {Kt : β → NonnegKernel ι} (hK : ∀ i j, K i j ≤ liminf (fun t => Kt t i j) l) {o : ι}
    (h : ∀ᶠ t in l, (Kt t).convergenceNorm o ≤ 1) : K.convergenceNorm o ≤ 1 :=
  convergenceNorm_le_one fun n => (pow_apply_le_liminf hK n o o).trans
    (liminf_le_of_frequently_le' (h.frequently.mono fun _ ht =>
      (pow_apply_self_le_convergenceNorm_pow _ o n).trans (pow_le_one₀ zero_le ht)))

/-- **A finite potential bounds the convergence norm by one**: `Σ_n (K^n 𝟙)(o) < ∞` gives
`ρ(K, o) ≤ 1`. -/
theorem convergenceNorm_le_one_of_potential_ne_top {K : NonnegKernel ι} {o : ι}
    (h : K.potential 1 o ≠ ⊤) : K.convergenceNorm o ≤ 1 := by
  refine convergenceNorm_le_one_of_isExcessive (x := K.potential 1) ?_ ?_ h
  · intro i
    have := congrFun (potential_eq K 1) i
    rw [Pi.add_apply] at this
    rw [this]
    exact le_add_self
  · have := congrFun (potential_eq K 1) o
    rw [Pi.add_apply, Pi.one_apply] at this
    rw [this]
    exact ne_of_gt (lt_of_lt_of_le one_pos le_self_add)

end NonnegKernel

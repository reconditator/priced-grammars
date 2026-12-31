/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.KilledStripWalkCriterion
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.OneCounterLevelRows

/-!
# One-counter laws whose limiting mean exceeds one at every exponential

On a one-counter pattern with finitely many rules per level let the interior rows converge to `q`
as the level grows, with no rate asked. If over the class `C` of an index with an up-cycle at the
productions of positive limiting probability some `θ > 1` has no `𝔷 ≥ 1` and `v > 0` with
`Σ_p q(p) Σ_{ψ ∈ C} c_p(j, ψ) 𝔷^j v(ψ) ≤ θ v(φ)` on `C`, the law does not finish. The walk with the
row `q/θ`, a particle dying with the remaining probability `1 − 1/θ`, still survives above a
boundary, and `q/θ` lies below the rows of the law at all high levels; its survival probability is a
lower bound of the probability of not finishing.

## Main definitions

* `OneCounterPattern.supportMult` — the references of the interior productions of positive limiting
  probability.

## Main results

* `OneCounterPattern.not_isFinishing_of_tendsto_of_forall_exists_lt` — the statement for a class.
* `OneCounterPattern.not_isFinishing_of_tendsto_of_forall_le` — one rule per level: the law does not
  finish if some `θ > 1` is at most the limiting mean at every `𝔷 ≥ 1`.

## Modeling decisions

* The up-cycle and the class are those of the productions with `q(p) > 0`: a reference whose
  probability tends to zero does not serve as a step.
* `θ` stands for an infimum above one; the infimum itself is not formed.

## Scope

* A sufficient condition. No positive probability is asked of a production, and the skeleton need
  not be productive.
* With several rules per level a class without an up-cycle is not treated.

## Tags

one-counter pattern, finishing, survival, asymptotically homogeneous, branching random walk
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology KilledStripWalk

namespace PricedGrammars

universe u v

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **The references of the interior productions of positive weight.** -/
def supportMult (O : OneCounterPattern.{u} Φ) (q : ∀ φ, O.InteriorProduction φ → ℝ) (φ : Φ)
    (p : {p : O.InteriorProduction φ // 0 < q φ p}) : (ℤ × Φ) →₀ ℕ := O.interiorMult φ p

/-- The references of the walk with an added offspring type without children. -/
def killedMult (O : OneCounterPattern.{u} Φ) (q : ∀ φ, O.InteriorProduction φ → ℝ) (φ : Φ) :
    Option {p : O.InteriorProduction φ // 0 < q φ p} → (ℤ × Φ) →₀ ℕ
  | none => 0
  | some p => O.interiorMult φ p

/-- The row `q/θ` with the remaining probability `1 − 1/θ` at the type without children. -/
def killedRow (O : OneCounterPattern.{u} Φ) (q : ∀ φ, O.InteriorProduction φ → ℝ) (θ : ℝ)
    (φ : Φ) : Option {p : O.InteriorProduction φ // 0 < q φ p} → ℝ
  | none => 1 - θ⁻¹
  | some p => θ⁻¹ * q φ p

/-- Adding a production with no references does not change the steps. -/
theorem step_killedMult (q : ∀ φ, O.InteriorProduction φ → ℝ) :
    Step (O.killedMult q) = Step (O.supportMult q) := by
  funext a b
  refine propext ⟨?_, fun ⟨p, hp⟩ => ⟨some p, hp⟩⟩
  rintro ⟨_ | p, hp⟩
  · exact absurd rfl hp
  · exact ⟨p, hp⟩

/-- **A limiting mean above one at every exponential: the law does not finish**, finitely many rules
per level, any class with an up-cycle. The interior rows converge to `q`; `C` is the class of an
index `φ₀` with an up-cycle at the productions with `q(p) > 0`; and for some `θ > 1`, whatever
`𝔷 ≥ 1` and `v > 0`, `Σ_p q(p) Σ_{ψ ∈ C} c_p(j, ψ) 𝔷^j v(ψ) > θ v(φ)` at some `φ ∈ C`. -/
theorem not_isFinishing_of_tendsto_of_forall_exists_lt [Finite Φ] {Q : (oneCounter O).ProperLaw}
    {q : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ φ p, Tendsto (fun i : ℕ => (Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal) atTop (𝓝 (q φ p)))
    {φ₀ : Φ} (hup : HasUpCycle (O.supportMult q) φ₀) {θ : ℝ} (hθ : 1 < θ)
    (h : ∀ z : ℝ, 1 ≤ z → ∀ v : Φ → ℝ, (∀ φ, 0 < v φ) →
      ∃ φ ∈ indexClass (O.supportMult q) φ₀,
        θ * v φ < expMean q O.interiorMult (indexClass (O.supportMult q) φ₀) z v φ) :
    ¬ (oneCounter O).IsFinishing Q.rows := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hθ1 : 0 < θ⁻¹ := inv_pos.2 hθ0
  have hθ2 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hlev : ∀ φ p, Tendsto (fun n => O.levelProb Q n φ p) atTop (𝓝 (q φ p)) := fun φ p =>
    tendsto_levelProb (hlim φ p)
  have hq0 : ∀ φ p, 0 ≤ q φ p := fun φ p => ge_of_tendsto' (hlev φ p) fun n =>
    levelProb_nonneg _ _ _
  have hq1 : ∀ φ, ∑ p, q φ p = 1 := fun φ =>
    tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun p _ => hlev φ p)
      (by simp only [sum_levelProb]; exact tendsto_const_nhds)
  -- a sum over the productions of positive weight
  have hsub : ∀ φ (F : O.InteriorProduction φ → ℝ), (∀ p, q φ p = 0 → F p = 0) →
      ∑ p : {p : O.InteriorProduction φ // 0 < q φ p}, F p = ∑ p, F p := fun φ F hF => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p => 0 < q φ p) (by simp) F,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rfl
    · exact (hF p (le_antisymm (not_lt.1 hp) (hq0 φ p))).symm
  set w := O.killedRow q θ with hw
  set c := O.killedMult q with hc
  have hw0 : ∀ φ p, 0 < w φ p := fun φ p => by
    rcases p with _ | p
    · exact sub_pos.2 hθ2
    · exact mul_pos hθ1 p.2
  have hw1 : ∀ φ, ∑ p, w φ p = 1 := fun φ => by
    rw [Fintype.sum_option]
    have h1 : ∑ p : {p : O.InteriorProduction φ // 0 < q φ p}, θ⁻¹ * q φ p = θ⁻¹ := by
      rw [← Finset.mul_sum, hsub φ (q φ) fun _ => id, hq1, mul_one]
    exact (congrArg (fun x => 1 - θ⁻¹ + x) h1).trans (sub_add_cancel _ _)
  have hcl : indexClass c φ₀ = indexClass (O.supportMult q) φ₀ := by
    simp only [indexClass, IndexReach, hc, step_killedMult]
  have hupc : HasUpCycle c φ₀ := by
    simpa only [HasUpCycle, hc, step_killedMult] using hup
  -- the walk with the reduced row survives
  have hsurv : ∃ n, ∃ φ, survivalLimit w c (n, φ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, v, hv, hle⟩ := exists_expMean_le_of_survivalLimit_eq_zero hw0 hw1 hupc
      fun n φ _ => hcon n φ
    obtain ⟨φ, hφ, hlt⟩ := h z hz v hv
    have h1 := hle φ (hcl ▸ hφ)
    rw [hcl] at h1
    set C := indexClass (O.supportMult q) φ₀
    have h2 : expMean w c C z v φ = θ⁻¹ * expMean q O.interiorMult C z v φ := by
      have h3 : w φ none * ∑ y ∈ (c φ none).support with y.2 ∈ C,
          (c φ none y : ℝ) * (z ^ y.1 * v y.2) = 0 := by
        rw [show c φ none = 0 from rfl]
        simp
      have h4 : θ⁻¹ * expMean q O.interiorMult C z v φ = ∑ p, θ⁻¹ * (q φ p *
          ∑ y ∈ (O.interiorMult φ p).support with y.2 ∈ C,
            (O.interiorMult φ p y : ℝ) * (z ^ y.1 * v y.2)) := Finset.mul_sum _ _ _
      rw [h4, expMean, Fintype.sum_option, h3, zero_add,
        ← hsub φ _ fun p hp => by rw [hp, zero_mul, mul_zero]]
      exact Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
    rw [h2, inv_mul_le_iff₀ hθ0] at h1
    exact absurd h1 (not_le.2 hlt)
  -- the levels where the reduced row lies below the rows of the law
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ φ, ∀ p, 0 < q φ p →
      θ⁻¹ * q φ p ≤ O.levelProb Q n φ p := by
    refine eventually_atTop.1 (eventually_all.2 fun φ => eventually_all.2 fun p => ?_)
    by_cases hp : 0 < q φ p
    · exact ((hlev φ p).eventually_const_lt (mul_lt_of_lt_one_left hp hθ2)).mono
        fun n hn _ => hn.le
    · exact Eventually.of_forall fun _ h => absurd h hp
  set N := max N₀ O.nBd with hN
  have hm := fun a => survivalLimit_mem (w := w) (c := c) hw0 hw1 a
  refine not_isFinishing_of_le_someChild (f := fun a => survivalLimit w c (a.1 - N, a.2))
    (fun a => (hm _).1) (fun a => (hm _).2) (N := N) (le_max_right _ _) (fun n φ hn => ?_)
    (fun n φ hn => ?_) ?_
  · exact survivalLimit_of_neg hw0 hw1 (by simp only; omega)
  · simp only
    rw [survivalLimit_eq_step hw0 hw1, survivalStep, if_pos (by simp only; omega),
      Fintype.sum_option]
    have h3 : someChild c (survivalLimit w c) ((n : ℤ) - N, φ) none = 0 := by
      simp only [someChild]
      rw [show c φ none = 0 from rfl]
      simp
    rw [h3, mul_zero, zero_add]
    set F : O.InteriorProduction φ → ℝ := fun p =>
      someChild O.interiorMult (fun a => survivalLimit w c (a.1 - N, a.2)) (n, φ) p with hF
    have hF0 : ∀ p, 0 ≤ F p := fun p => (someChild_mem (fun a => hm _) _ _).1
    calc _ = ∑ p : {p : O.InteriorProduction φ // 0 < q φ p}, θ⁻¹ * q φ p * F p := by
          refine Finset.sum_congr rfl fun p _ => congrArg (θ⁻¹ * q φ p * ·) ?_
          simp only [hF, someChild]
          refine congrArg (1 - ·) (Finset.prod_congr rfl fun y _ => ?_)
          rw [show (n : ℤ) - N + y.1 = n + y.1 - N by ring]
          rfl
      _ = ∑ p, θ⁻¹ * q φ p * F p := hsub φ (fun p => θ⁻¹ * q φ p * F p) fun p hp => by
          simp only [hp, mul_zero, zero_mul]
      _ ≤ _ := Finset.sum_le_sum fun p _ => by
          refine mul_le_mul_of_nonneg_right ?_ (hF0 p)
          rcases (hq0 φ p).eq_or_lt with hp | hp
          · rw [← hp, mul_zero]
            exact levelProb_nonneg _ _ _
          · exact hN₀ n ((le_max_left _ _).trans hn) φ p hp
  · obtain ⟨n, φ, hne⟩ := hsurv
    refine ⟨n.toNat + N, φ, ?_⟩
    have h4 := survivalLimit_mono_level (w := w) (c := c) hw0 hw1 (Int.self_le_toNat n) φ
    have h5 : 0 < survivalLimit w c (n, φ) := lt_of_le_of_ne (hm _).1 (Ne.symm hne)
    simp only
    rw [show ((n.toNat + N : ℕ) : ℤ) - N = n.toNat by push_cast; ring]
    exact (h5.trans_le h4).ne'

/-- **One rule per level: a limiting mean above one at every exponential.** The interior rows
converge to `q`. If some `θ > 1` is at most `Σ_p q(p) Σ_j c_p(j) 𝔷^j` at every `𝔷 ≥ 1`, the law does
not finish. -/
theorem not_isFinishing_of_tendsto_of_forall_le {O : OneCounterPattern.{u} Unit}
    {Q : (oneCounter O).ProperLaw} {q : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal) atTop (𝓝 (q () p)))
    {θ : ℝ} (hθ : 1 < θ)
    (h : ∀ z : ℝ, 1 ≤ z → θ ≤ expMean q O.interiorMult Set.univ z (fun _ => 1) ()) :
    ¬ (oneCounter O).IsFinishing Q.rows := by
  classical
  have hlev : ∀ p, Tendsto (fun n => O.levelProb Q n () p) atTop (𝓝 (q () p)) := fun p =>
    tendsto_levelProb (hlim p)
  have hq0 : ∀ φ p, 0 ≤ q φ p := fun φ p => ge_of_tendsto' (hlev p) fun n =>
    levelProb_nonneg _ _ _
  by_cases hup : ∃ p y, 0 < q () p ∧ O.interiorMult () p y ≠ 0 ∧ 0 < y.1
  · obtain ⟨p, ⟨j, ⟨⟩⟩, hp, hy, hj⟩ := hup
    have hcl : indexClass (O.supportMult q) () = Set.univ :=
      Set.eq_univ_of_forall fun _ => mem_indexClass_self _
    obtain ⟨η, hη1, hη⟩ := exists_between hθ
    refine not_isFinishing_of_tendsto_of_forall_exists_lt (fun _ p => hlim p) (φ₀ := ())
      ⟨j, hj, .single ⟨⟨p, hp⟩, by simpa [supportMult] using hy⟩⟩ hη1 fun z hz v hv =>
        ⟨(), mem_indexClass_self _, ?_⟩
    rw [hcl]
    have h1 : expMean q O.interiorMult Set.univ z v () =
        expMean q O.interiorMult Set.univ z (fun _ => 1) () * v () := by
      simp only [expMean, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    exact mul_lt_mul_of_pos_right (hη.trans_le (h z hz)) (hv ())
  · -- no reference goes up: the references at the same level have mean above one
    push Not at hup
    have hEq : ∀ z : ℝ, expMean q O.interiorMult Set.univ z (fun _ => 1) () =
        ∑ y ∈ O.interiorRefs (), O.refMean q () y * z ^ y.1 := fun z => by
      simp only [expMean_eq_sum_refMean, Set.mem_univ, if_true, mul_one]
    have hr : ∀ y : ℤ × Unit, 0 < y.1 → O.refMean q () y = 0 := fun y hy =>
      Finset.sum_eq_zero fun p _ => by
        rcases (hq0 () p).eq_or_lt with hp | hp
        · rw [← hp, zero_mul]
        · by_cases hc : O.interiorMult () p y = 0
          · rw [hc, Nat.cast_zero, mul_zero]
          · exact absurd hy (not_lt.2 (hup p y hp hc))
    have hT : Tendsto (fun z : ℝ => ∑ y ∈ O.interiorRefs (), O.refMean q () y * z ^ y.1) atTop
        (𝓝 (∑ y ∈ O.interiorRefs (), O.refMean q () y * if y.1 = 0 then 1 else 0)) := by
      refine tendsto_finsetSum _ fun y _ => ?_
      rcases lt_trichotomy y.1 0 with hy | hy | hy
      · rw [if_neg hy.ne]
        exact (tendsto_zpow_atTop_zero hy).const_mul _
      · simp only [hy, zpow_zero, if_true]
        exact tendsto_const_nhds
      · simp only [hr y hy, zero_mul]
        exact tendsto_const_nhds
    have h0 : θ ≤ ∑ y ∈ O.interiorRefs (), O.refMean q () y * if y.1 = 0 then 1 else 0 :=
      ge_of_tendsto hT ((eventually_ge_atTop 1).mono fun z hz => (h z hz).trans_eq (hEq z))
    obtain ⟨bd, hbd⟩ := exists_degree_interiorMult_le O
    have hlt := hθ.trans_le h0
    have hT2 : Tendsto (fun n => ∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q n) () y *
        if y.1 = 0 then 1 else 0) atTop
        (𝓝 (∑ y ∈ O.interiorRefs (), O.refMean q () y * if y.1 = 0 then 1 else 0)) :=
      tendsto_finsetSum _ fun y _ =>
        (tendsto_finsetSum _ fun p _ => (hlev p).mul_const _).mul_const _
    obtain ⟨N, hN, hNb⟩ := ((hT2.eventually_const_lt hlt).and (eventually_ge_atTop O.nBd)).exists
    set S := ∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q N) () y *
      (if y.1 = 0 then 1 else 0 : ℝ) with hS
    obtain ⟨ε, hε, hε1, hεS⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (bd : ℝ) ^ 2 ≤ S - 1 := by
      have h2 : 0 < S - 1 := sub_pos.2 hN
      refine ⟨min 1 ((S - 1) / ((bd : ℝ) ^ 2 + 1)), by positivity, min_le_left _ _, ?_⟩
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (bd : ℝ)]
    refine not_isFinishing_of_add_sq_le (f := fun a => if a.1 = N then ε else 0) (fun a => ?_)
      (fun a => ?_) hNb (fun n φ hn => if_neg (by simp only; omega)) hbd
      (fun n φ hn hpos => ?_) ⟨N, (), by simpa using hε.ne'⟩
    · split_ifs
      exacts [hε.le, le_rfl]
    · split_ifs
      exacts [hε1, zero_le_one]
    · obtain ⟨⟩ := φ
      obtain rfl : n = N := by
        by_contra hne
        rw [if_neg (by simpa using hne)] at hpos
        exact lt_irrefl _ hpos
      refine ⟨1, ε, ?_, fun y _ => ?_, ?_⟩
      · rw [← sum_levelProb (Q := Q) n ()]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => levelProb_nonneg _ _ _
      · simp only
        split_ifs
        exacts [le_rfl, hε.le]
      · have h3 : ∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q n) () y *
            (if (n : ℤ) + y.1 = n then ε else 0) = ε * S := by
          rw [hS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [add_eq_left]
          split_ifs <;> ring
        simp only [if_true]
        rw [h3]
        nlinarith

end OneCounterPattern

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.KilledStripWalk
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.CriticalWindowSubharmonic
import PricedGrammars.Classical.NonnegKernel.FiniteSupportSubharmonic
import PricedGrammars.Countable.CoreRuleSetLocalRates
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.OneCounterAsymptoticFinishing

/-!
# Finishing of one-counter laws with corrections of order one over the level

On a one-counter pattern with one rule per level let the interior row at the level `n` be
`q + d/n + o(1/n)`, production by production, and let `𝔷 > 0` be a critical point of the interior
mean `x ↦ Σ_p q(p) Σ_j c_p(j) x^j` of the limiting row. Let some production of positive limiting
probability have a reference at a shift other than zero, and let the pattern be productive. Where
the mean at `𝔷` is above one, or is one and `Σ_p d(p) Σ_j c_p(j) 𝔷^j > 0`, some local rate is above
one, and a strictly positive law does not finish. Where `𝔷 > 1`, the mean at `𝔷` is one and that sum
is negative, the exponential `𝔷^n` is superharmonic at high levels. So at a mean equal to one at a
critical point `𝔷 > 1`, with a first-order term that is not zero, the law finishes iff every local
rate is at most one.

## Main results

* `OneCounterPattern.exists_one_lt_localRate_of_firstOrder` — a local rate above one.
* `OneCounterPattern.isFinishing_iff_localRate_of_firstOrder` — the finishing criterion.
* `OneCounterPattern.not_isFinishing_of_firstOrder` — a positive first-order term: the law does not
  finish.

## Modeling decisions

* The interior mean is `KilledStripWalk.expMean` at the constant function one, the indices being the
  one rule per level; the corrections `d` are real numbers, one for each interior production.
* The critical point is given by the vanishing of `Σ_p q(p) Σ_j c_p(j) j 𝔷^j`.

## Scope

* One rule per level.
* At a mean equal to one, a first-order term equal to zero is not treated.
* A mean equal to one at `𝔷 = 1` with no critical point there is not treated.

## Tags

one-counter pattern, finishing, first-order correction, critical, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology KilledStripWalk

namespace PricedGrammars

universe u

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern.{u} Unit}

/-- The shifts of the interior references of a pattern with one rule per level. -/
def interiorShifts (O : OneCounterPattern.{u} Unit) : Finset ℤ :=
  Finset.univ.biUnion fun p => (O.interiorMult () p).support.image Prod.fst

/-- A sum over the references of an interior production, as a sum over the shifts. -/
theorem sum_support_eq_sum_interiorShifts (p : O.InteriorProduction ()) (F : ℤ → ℝ) :
    ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) * F y.1 =
      ∑ j ∈ O.interiorShifts, (O.interiorMult () p (j, ()) : ℝ) * F j := by
  classical
  have h1 : (O.interiorMult () p).support ⊆ O.interiorShifts.image fun j => (j, ()) := by
    rintro ⟨j, ⟨⟩⟩ hy
    exact Finset.mem_image.2 ⟨j, Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _,
      Finset.mem_image.2 ⟨_, hy, rfl⟩⟩, rfl⟩
  rw [Finset.sum_subset h1 fun y _ hy => by
    rw [Finsupp.notMem_support_iff.1 hy, Nat.cast_zero, zero_mul],
    Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).1]

/-- A weighted sum over the interior productions, by shifts. -/
theorem sum_mul_sum_support_eq (r : O.InteriorProduction () → ℝ) (F : ℤ → ℝ) :
    ∑ p, r p * ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) * F y.1 =
      ∑ j ∈ O.interiorShifts, (∑ p, r p * (O.interiorMult () p (j, ()) : ℝ)) * F j := by
  simp only [sum_support_eq_sum_interiorShifts, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The interior mean at one rule per level, as a sum over the productions. -/
theorem expMean_unit_one (r : ∀ φ, O.InteriorProduction φ → ℝ) (z : ℝ) :
    expMean r O.interiorMult Set.univ z (fun _ => 1) () =
      ∑ p, r () p * ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) *
        z ^ y.1 := by
  simp only [expMean, Set.mem_univ, Finset.filter_true, mul_one]

/-- **A local rate above one from a critical point of the limiting mean**: one rule per level, any
law whose interior row at the level `i + n_∂` is `q + d/i + o(1/i)`. If `𝔷 > 0` is a critical point
of the mean of `q`, some production of positive limiting probability has a reference at a shift
other than zero, and the mean at `𝔷` is above one, or is one with `Σ_p d(p) Σ_j c_p(j) 𝔷^j > 0`,
then `ρ_loc > 1` at some rule. -/
theorem exists_one_lt_localRate_of_firstOrder {Q : (oneCounter O).ProperLaw}
    {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    {z : ℝ} (hz : 0 < z)
    (hcrit : ∑ p, q () p * ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) *
      (y.1 * z ^ y.1) = 0)
    (hne : ∃ p y, q () p ≠ 0 ∧ O.interiorMult () p y ≠ 0 ∧ y.1 ≠ 0)
    (h1 : 1 ≤ expMean q O.interiorMult Set.univ z (fun _ => 1) ())
    (hd : expMean q O.interiorMult Set.univ z (fun _ => 1) () = 1 →
      0 < expMean d O.interiorMult Set.univ z (fun _ => 1) ()) :
    ∃ R, 1 < (oneCounter O).localRate Q.rows R := by
  classical
  -- the rows read at every level, with the first interior row below the boundary
  let r : ℕ → O.InteriorProduction () → ℝ := fun n p =>
    (Q.rows (n - O.nBd + O.nBd, ()) (O.interiorProd (Nat.le_add_left _ _) p)).toReal
  have hr0 : ∀ n p, 0 ≤ r n p := fun _ _ => ENNReal.toReal_nonneg
  have hshift : Tendsto (fun n : ℕ => n - O.nBd) atTop atTop := tendsto_sub_atTop_nat _
  have hrq : ∀ p, Tendsto (fun n => r n p) atTop (𝓝 (q () p)) := fun p =>
    (Subharmonic.tendsto_of_tendsto_mul_sub_of_atTop tendsto_natCast_atTop_atTop
      (hlim p)).comp hshift
  have hrd : ∀ p, Tendsto (fun n : ℕ => (n : ℝ) * (r n p - q () p)) atTop (𝓝 (d () p)) :=
    fun p => by
      have h2 := ((hlim p).comp hshift).add (((hrq p).sub_const (q () p)).const_mul (O.nBd : ℝ))
      rw [sub_self, mul_zero, add_zero] at h2
      refine h2.congr' ((eventually_ge_atTop O.nBd).mono fun n hn => ?_)
      simp only [Function.comp_apply, r]
      rw [Nat.cast_sub hn]
      ring
  let a : ℕ → ℤ → ℝ := fun n j => ∑ p, r n p * (O.interiorMult () p (j, ()) : ℝ)
  have hq0 : ∀ p, 0 ≤ q () p := fun p => ge_of_tendsto' (hrq p) fun n => hr0 n p
  rw [expMean_unit_one, sum_mul_sum_support_eq (q ()) fun j => z ^ j] at h1 hd
  rw [expMean_unit_one, sum_mul_sum_support_eq (d ()) fun j => z ^ j] at hd
  rw [sum_mul_sum_support_eq (q ()) fun j => j * z ^ j] at hcrit
  obtain ⟨F, h, hF, hh0, hF1, hF0, hlt⟩ := Subharmonic.exists_finset_lt_sum
    (J := O.interiorShifts) (a := a)
    (α := fun j => ∑ p, q () p * (O.interiorMult () p (j, ()) : ℝ))
    (d := fun j => ∑ p, d () p * (O.interiorMult () p (j, ()) : ℝ))
    (fun n j => Finset.sum_nonneg fun p _ => mul_nonneg (hr0 n p) (Nat.cast_nonneg _))
    (fun j _ => by
      refine (tendsto_finsetSum Finset.univ fun p _ =>
        (hrd p).mul_const (O.interiorMult () p (j, ()) : ℝ)).congr fun n => ?_
      simp only [a]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring) hz h1
    (by
      rw [← hcrit]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      obtain ⟨p, ⟨j, ⟨⟩⟩, hp, hy, hj⟩ := hne
      refine ⟨j, Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Finset.mem_image.2
        ⟨_, Finsupp.mem_support_iff.2 hy, rfl⟩⟩, hj, (Finset.sum_pos' (fun p _ =>
          mul_nonneg (hq0 p) (Nat.cast_nonneg _)) ⟨p, Finset.mem_univ _, ?_⟩).ne'⟩
      exact mul_pos (lt_of_le_of_ne (hq0 p) (Ne.symm hp))
        (Nat.cast_pos.2 (Nat.pos_of_ne_zero hy))) hd O.nBd
  -- the function on the rules
  let v : ℕ × Unit → ℝ≥0∞ := fun R => ENNReal.ofReal (h R.1)
  have hstep : ∀ n : ℕ, O.nBd ≤ n → ((oneCounter O).meanMatrix Q.rows • v) (n, ()) =
      ENNReal.ofReal (∑ j ∈ O.interiorShifts, a n j * h (n + j)) := fun n hn => by
    have hrow : ∀ p, Q.rows (n, ()) (O.interiorProd hn p) = ENNReal.ofReal (r n p) := fun p => by
      have h4 : ∀ (m m' : ℕ) (hm : O.nBd ≤ m) (hm' : O.nBd ≤ m'), m = m' →
          Q.rows (m, ()) (O.interiorProd hm p) = Q.rows (m', ()) (O.interiorProd hm' p) := by
        rintro m _ hm hm' rfl
        rfl
      exact (h4 _ _ _ _ (Nat.sub_add_cancel hn).symm).trans
        (ENNReal.ofReal_toReal ((Q.productionLaw _).apply_ne_top _)).symm
    have hin : ∀ (p : O.InteriorProduction ()), ∀ y ∈ (O.interiorMult () p).support,
        (0 : ℝ) ≤ (O.interiorMult () p y : ℝ) * h (n + y.1) := fun p y _ =>
      mul_nonneg (Nat.cast_nonneg _) (hh0 _)
    rw [← sum_mul_sum_support_eq (r n) fun j => h (n + j), meanMatrix_smul_apply,
      ← (O.interiorEquiv hn ()).tsum_eq, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hr0 n p) (Finset.sum_nonneg (hin p))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [interiorEquiv_apply, mult_interiorProd, O.sum_interiorMultAt hn, hrow,
      ENNReal.ofReal_mul (hr0 n p), ENNReal.ofReal_sum_of_nonneg (hin p)]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp only [v]
    rw [O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)]
  obtain ⟨R, -, hR⟩ := NonnegKernel.exists_one_lt_convergenceNorm_of_lt_smul
    (K := (oneCounter O).meanMatrix Q.rows) (F := F.image fun n => (n, ())) (v := v)
    (hF.image _)
    (fun R hR => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hR
      exact (ENNReal.ofReal_pos.2 (hF1 n hn).2).ne')
    (fun _ _ => ENNReal.ofReal_ne_top)
    (fun R hR => by
      obtain ⟨n, ⟨⟩⟩ := R
      have : n ∉ F := fun hn => hR (Finset.mem_image.2 ⟨n, hn, rfl⟩)
      simp only [v, hF0 n this, ENNReal.ofReal_zero])
    fun R hR => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hR
      rw [hstep n (hF1 n hn).1]
      exact (ENNReal.ofReal_lt_ofReal_iff ((hF1 n hn).2.trans (hlt n hn))).2 (hlt n hn)
  exact ⟨R, hR⟩

/-- **A positive first-order term: the law does not finish**: one rule per level, productive
pattern, strictly positive law whose interior row at the level `i + n_∂` is `q + d/i + o(1/i)`. If
`𝔷 > 0` is a critical point of the mean of `q`, some production of positive limiting probability has
a reference at a shift other than zero, and the mean at `𝔷` is above one, or is one with
`Σ_p d(p) Σ_j c_p(j) 𝔷^j > 0`, the law does not finish. -/
theorem not_isFinishing_of_firstOrder (hG : (oneCounter O).Productive)
    {Q : (oneCounter O).ProperLaw} (hpos : IsPositiveLaw Q)
    {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    {z : ℝ} (hz : 0 < z)
    (hcrit : ∑ p, q () p * ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) *
      (y.1 * z ^ y.1) = 0)
    (hne : ∃ p y, q () p ≠ 0 ∧ O.interiorMult () p y ≠ 0 ∧ y.1 ≠ 0)
    (h1 : 1 ≤ expMean q O.interiorMult Set.univ z (fun _ => 1) ())
    (hd : expMean q O.interiorMult Set.univ z (fun _ => 1) () = 1 →
      0 < expMean d O.interiorMult Set.univ z (fun _ => 1) ()) :
    ¬ (oneCounter O).IsFinishing Q.rows := fun hfin => by
  obtain ⟨R, hR⟩ := exists_one_lt_localRate_of_firstOrder hlim hz hcrit hne h1 hd
  exact absurd hR (not_lt.2
    (localRate_le_one_of_extinctionVector_eq_one hG hpos (congrFun hfin R)))

/-- **The finishing criterion at a critical limiting row with corrections of order `1/n`**: one rule
per level, productive pattern, strictly positive law whose interior row at the level `i + n_∂` is
`q + d/i + o(1/i)`. If some production of positive limiting probability has a reference at a shift
other than zero, `𝔷 > 1` is a critical point of the mean of `q`, the mean there is one, and
`Σ_p d(p) Σ_j c_p(j) 𝔷^j ≠ 0`, the law finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_firstOrder (hG : (oneCounter O).Productive)
    {Q : (oneCounter O).ProperLaw} (hpos : IsPositiveLaw Q)
    {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    {z : ℝ} (hz : 1 < z)
    (hcrit : ∑ p, q () p * ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) *
      (y.1 * z ^ y.1) = 0)
    (hne : ∃ p y, q () p ≠ 0 ∧ O.interiorMult () p y ≠ 0 ∧ y.1 ≠ 0)
    (h1 : expMean q O.interiorMult Set.univ z (fun _ => 1) () = 1)
    (hd : expMean d O.interiorMult Set.univ z (fun _ => 1) () ≠ 0) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  rcases lt_or_gt_of_ne hd with hneg | hgt
  · refine isFinishing_iff_localRate_of_eventually_le hG hpos hz (v := fun _ => 1)
      (fun _ => one_pos) ?_
    have h2 : Tendsto (fun i : ℕ => (i : ℝ) * (expMean (fun φ p => (Q.rows (i + O.nBd, φ)
        (O.interiorProd (Nat.le_add_left _ _) p)).toReal) O.interiorMult Set.univ z
          (fun _ => 1) () - 1)) atTop
        (𝓝 (expMean d O.interiorMult Set.univ z (fun _ => 1) ())) := by
      simp only [expMean_unit_one] at h1 ⊢
      refine (tendsto_finsetSum Finset.univ fun p _ => (hlim p).mul_const
        (∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) * z ^ y.1)).congr
          fun i => ?_
      rw [← h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ((h2.eventually_lt_const hneg).and (eventually_gt_atTop 0)).mono fun i hi φ => ?_
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi.2
    have h3 := neg_of_mul_neg_right hi.1 hi0.le
    exact (sub_neg.1 h3).le
  · obtain ⟨R, hR⟩ := exists_one_lt_localRate_of_firstOrder hlim (one_pos.trans hz) hcrit hne
      h1.ge fun _ => hgt
    exact ⟨fun hfin => absurd hR (not_lt.2
      (localRate_le_one_of_extinctionVector_eq_one hG hpos (congrFun hfin R))),
      fun hloc => absurd hR (not_lt.2 (hloc R))⟩

end OneCounterPattern

end PricedGrammars

end

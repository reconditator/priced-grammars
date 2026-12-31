/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.Convex.GradedPressure
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.DerivationLaw.Moments.PricedChargeVariance
import PricedGrammars.Diversity.RenyiRowLadder

/-!
# The row generating function of a priced grammar as an exponential family

At a rule `R` of a priced grammar with charge `γ`, shares `m` and solved charges `Γ̄`, the row
generating function `ψ^m_R(ξ) = ln mom^m_ξ(R)` (`Skeleton.rowGen`) is the logarithm of the share
moment `n_R⁻¹·Σ_p m_p·Γ̄(p)^ξ`. The members `ρ_ξ(p) = m_p·Γ̄(p)^ξ / Σ_q m_q·Γ̄(q)^ξ` form an
exponential family in `ln Γ̄(·)` whose log-partition is `ψ^m_R + ln n_R`; the priced row `P(·|R)` is
the member `ξ = −1`, and the normalised shares `m/n_R` the member `ξ = 0`. This file proves the row
calculus of that family on a skeleton, at every positive charge and every share vector.

## Main results

* The calculus of `ξ ↦ ln Σ_i a_i·w_i^ξ` this module reads (smoothness, the derivative as the
  family mean of `ln w`, the Bregman form of the relative entropy, the monotone Lehmer ratios) is
  in `PricedGrammars.Classical.Calculus.RpowSums`; its convexity is
  `Real.convexOn_log_sum_mul_rpow` of `GradedPressure`.
* `RowGenFamily.hasDerivAt_log_sum_rpow_mul_rpow_one_sub`,
  `RowGenFamily.tendsto_log_sum_rpow_mul_rpow_one_sub_div` — for a strictly positive law `q`
  and a positive vector `r` on a finite type, `k ↦ ln Σ q^k·r^{1−k}` has derivative
  `Σ q·ln(q/r)` at `k = 1`, so the Rényi quotient tends to the relative entropy as `k → 1`.
* At a priced grammar on a skeleton: the row formula `P(p|R) = m_p·Γ̄(p)^{−1} / Σ_q m_q·Γ̄(q)^{−1}`
  (`PricedGrammar.output_eq_shares_mul_rpow_neg_one_div`) and the log-partition
  (`PricedGrammar.log_sum_shares_mul_rpow`); `ψ^m_R(0) = 0` and `ψ^m_R(−1) = −ln Γ̄(R)`
  (`PricedGrammar.rowGen_zero`, `PricedGrammar.rowGen_neg_one`); convexity, smoothness and the
  derivative of `ψ^m_R` (`PricedGrammar.convexOn_rowGen`, `PricedGrammar.contDiff_rowGen`,
  `PricedGrammar.hasDerivAt_rowGen`); monotonicity of the share Lehmer means `L^m_ξ(R)`
  (`PricedGrammar.monotone_shareLehmer`); the relative entropy of `m/n_R` against `P(·|R)`
  (`PricedGrammar.sum_shareLaw_mul_log_ratio_eq`), which is zero together with that of `P(·|R)`
  against `m/n_R` exactly when `Γ̄(·)` is constant on `R` (`PricedGrammar.kl_pair_eq_zero_iff`); the
  Bregman form of the relative entropy between two members
  (`PricedGrammar.sum_tilt_mul_log_ratio_eq_rowGen`); the Rényi divergence of `P(·|R)` from `m/n_R`
  (`PricedGrammar.log_sum_output_rpow_mul_shareLaw_rpow`) and its limit at order one
  (`PricedGrammar.tendsto_renyi_shareLaw`); at equal shares `n_R·Σ_p P(p|R)² = L_0(R)/L_{−1}(R)`
  (`PricedGrammar.n_mul_sum_output_sq_eq_shareLehmer_div`); and, at every share vector, the variance
  source `d_V(R) = L_0(R)·(L_1(R) − L_0(R))` (`PricedGrammar.varSource_charge_eq_shareLehmer`).
* `Skeleton.PricedGrammar.log_sum_output_rpow_div_eq` — the Rényi divergence of a priced row
  from its share law through the row generating function.

## Modeling decisions

* Every statement at a priced grammar reads its own pricing coordinates (charge, shares, solved
  charges); probabilities appear only as the priced row `P.output`, the output of the pricing. The
  members `ρ_ξ` are written as explicit share-and-charge quotients, not installed as laws.
* Every share, every solved charge through a production and every row entry is strictly
  positive (`RenyiRowLadder.isPricedRow_of_pricedGrammar`), so every logarithm and real power is
  taken at a positive argument.
* Relative entropies are the finite sums `Σ_p μ_p·ln(μ_p/ν_p)`; the Rényi divergence of order `k`
  is `ln(Σ_p P^k·(m/n_R)^{1−k})/(k − 1)`. Real powers are `Real.rpow`. The derivative of `ψ^m_R`
  is Mathlib's `deriv`, legitimate because `ψ^m_R` is differentiable everywhere.
* `ContDiff ℝ ⊤` is the top smoothness order of Mathlib's `ContDiff` scale.
* The identities `ψ^m_R(0) = 0`, `ψ^m_R(−1) = −ln Γ̄(R)`, `L^m_0(R) = Γ̄(R)` and the variance
  source clause hold at every share vector; only `n_R·Σ_p P(p|R)² = L_0/L_{−1}` uses equal shares.

## Scope

* The statements are about one rule at a time; nothing here concerns whole derivations.
* The family is studied on the real line in `ξ`; strict convexity of `ψ^m_R` is not claimed.
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace RowGenFamily

variable {ι : Type*} [Fintype ι]

/-- For a strictly positive law `q` and a positive vector `r`, `k ↦ ln Σ q^k·r^{1−k}` has
derivative `Σ q·ln(q/r)` at `k = 1`. -/
theorem hasDerivAt_log_sum_rpow_mul_rpow_one_sub {q r : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hr : ∀ i, 0 < r i) (hq1 : ∑ i, q i = 1) :
    HasDerivAt (fun k : ℝ => Real.log (∑ i, q i ^ k * r i ^ (1 - k)))
      (∑ i, q i * Real.log (q i / r i)) 1 := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq1
  have hform : (fun k : ℝ => Real.log (∑ i, q i ^ k * r i ^ (1 - k))) =
      fun k : ℝ => Real.log (∑ i, r i * (q i / r i) ^ k) := by
    funext k
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.div_rpow (hq i).le (hr i).le, Real.rpow_sub (hr i), Real.rpow_one]
    field_simp
  have hd := Real.hasDerivAt_log_sum_mul_rpow hr (fun i => div_pos (hq i) (hr i)) 1
  have hval : ∀ i, r i * (q i / r i) ^ (1 : ℝ) = q i := fun i => by
    rw [Real.rpow_one, mul_div_cancel₀ _ (hr i).ne']
  simp only [hval, hq1, div_one] at hd
  rw [hform]
  exact hd

/-- **Rényi tends to the relative entropy**: `ln(Σ q^k·r^{1−k})/(k − 1) → Σ q·ln(q/r)` as
`k → 1`, for a strictly positive law `q` and a positive vector `r`. -/
theorem tendsto_log_sum_rpow_mul_rpow_one_sub_div {q r : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hr : ∀ i, 0 < r i) (hq1 : ∑ i, q i = 1) :
    Tendsto (fun k : ℝ => Real.log (∑ i, q i ^ k * r i ^ (1 - k)) / (k - 1)) (𝓝[≠] 1)
      (𝓝 (∑ i, q i * Real.log (q i / r i))) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log_sum_rpow_mul_rpow_one_sub hq hr hq1)
  convert h using 2 with k
  rw [slope_def_field]
  simp [hq1]

end RowGenFamily

namespace Skeleton

namespace PricedGrammar

open RenyiRowLadder RowGenFamily

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The normaliser of the family**: at a rule `R` of a priced grammar with shares `m` and solved
charges `Γ̄(p)` through the productions, `ln Σ_q m_q·Γ̄(q)^ξ = ψ^m_R(ξ) + ln n_R`, with `ψ^m_R` the
row generating function. -/
theorem log_sum_shares_mul_rpow (P : G.PricedGrammar) (R : V) (ξ : ℝ) :
    Real.log (∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) =
      G.rowGen P.charge P.shares P.solvedCharge R ξ + Real.log (G.n R : ℝ) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have := G.nonempty R
  have hS := Real.sum_mul_rpow_pos hrow.shares_pos hrow.prodSolvedCharge_pos ξ
  change _ = Real.log ((∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) /
    (G.n R : ℝ)) + _
  rw [Real.log_div hS.ne' ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)).ne']
  ring

/-- The row generating function at a rule `R` of a priced grammar is the log-partition
`ln Σ_q m_q·Γ̄(q)^ξ` less `ln n_R`, with `m` the shares and `Γ̄(q)` the solved charge through `q`.
-/
theorem rowGen_eq_log_sub (P : G.PricedGrammar) (R : V) :
    G.rowGen P.charge P.shares P.solvedCharge R = fun ξ =>
      Real.log (∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) -
        Real.log (G.n R : ℝ) := by
  funext ξ
  rw [log_sum_shares_mul_rpow P R ξ]
  ring

/-- **The priced row is the member `ξ = −1`** of the family `m_p·Γ̄(p)^ξ / Σ_q m_q·Γ̄(q)^ξ`, at a
rule `R` of a priced grammar with shares `m` and solved charges `Γ̄(p)` through the productions:
`P(p|R) = m_p·Γ̄(p)^{−1}/Σ_q m_q·Γ̄(q)^{−1}`. -/
theorem output_eq_shares_mul_rpow_neg_one_div (P : G.PricedGrammar) (R : V)
    (p : G.Production R) :
    P.output R p = P.shares R p * P.prodSolvedCharge R p ^ (-1 : ℝ) /
      ∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ (-1 : ℝ) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have hn := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  have hs := hrow.sum_pos
  simp only [Real.rpow_neg_one, ← div_eq_mul_inv]
  rw [hrow.row_eq p, hrow.harmonic]
  have hw := hrow.prodSolvedCharge_pos p
  field_simp

/-- The share moment of order `0` at a rule of a priced grammar is one: the shares sum to the
out-degree. -/
theorem shareMoment_zero (P : G.PricedGrammar) (R : V) :
    G.shareMoment P.charge P.shares P.solvedCharge R 0 = 1 := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  change (∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ (0 : ℝ)) / (G.n R : ℝ) = 1
  simp only [Real.rpow_zero, mul_one]
  rw [P.isShareVector.2 R, div_self ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)).ne']

/-- The share moment of order `−1` at a rule `R` of a priced grammar is `Γ̄(R)⁻¹`: the solved charge
is the share-weighted harmonic mean of the solved charges through the productions. -/
theorem shareMoment_neg_one (P : G.PricedGrammar) (R : V) :
    G.shareMoment P.charge P.shares P.solvedCharge R (-1) = (P.solvedCharge R)⁻¹ := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  change (∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ (-1 : ℝ)) / (G.n R : ℝ)
      = _
  simp only [Real.rpow_neg_one, ← div_eq_mul_inv]
  rw [hrow.harmonic, inv_div]

/-- The row generating function `ψ^m_R` at a rule `R` of a priced grammar is zero at order `0`:
`ψ^m_R(0) = 0`. -/
theorem rowGen_zero (P : G.PricedGrammar) (R : V) :
    G.rowGen P.charge P.shares P.solvedCharge R 0 = 0 := by
  rw [rowGen_eq, shareMoment_zero P R, Real.log_one]

/-- The row generating function `ψ^m_R` at a rule `R` of a priced grammar is, at order `−1`, minus
the logarithm of the solved charge: `ψ^m_R(−1) = −ln Γ̄(R)`. -/
theorem rowGen_neg_one (P : G.PricedGrammar) (R : V) :
    G.rowGen P.charge P.shares P.solvedCharge R (-1) = -Real.log (P.solvedCharge R) := by
  rw [rowGen_eq, shareMoment_neg_one P R, Real.log_inv]

/-- **The row generating function is convex** in its order, at every rule of a priced grammar. -/
theorem convexOn_rowGen (P : G.PricedGrammar) (R : V) :
    ConvexOn ℝ Set.univ (G.rowGen P.charge P.shares P.solvedCharge R) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have := G.nonempty R
  rw [rowGen_eq_log_sub P R]
  exact (Real.convexOn_log_sum_mul_rpow hrow.shares_pos hrow.prodSolvedCharge_pos).add_const _

/-- **The row generating function is smooth** (`ContDiff ℝ ⊤`) in its order, at every rule of a
priced grammar. -/
theorem contDiff_rowGen (P : G.PricedGrammar) (R : V) :
    ContDiff ℝ ⊤ (G.rowGen P.charge P.shares P.solvedCharge R) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have := G.nonempty R
  rw [rowGen_eq_log_sub P R]
  exact ((Real.contDiff_sum_mul_rpow hrow.prodSolvedCharge_pos).log fun ξ =>
    (Real.sum_mul_rpow_pos hrow.shares_pos hrow.prodSolvedCharge_pos ξ).ne').sub contDiff_const

/-- **The derivative of the row generating function** at an order `ξ` is the mean of `ln Γ̄(·)`
under the member `m_p·Γ̄(p)^ξ / Σ_q m_q·Γ̄(q)^ξ` of the family, at every rule of a priced grammar
with shares `m` and solved charges `Γ̄(p)` through the productions. -/
theorem hasDerivAt_rowGen (P : G.PricedGrammar) (R : V) (ξ : ℝ) :
    HasDerivAt (G.rowGen P.charge P.shares P.solvedCharge R)
      ((∑ p : G.Production R,
          P.shares R p * P.prodSolvedCharge R p ^ ξ * Real.log (P.prodSolvedCharge R p)) /
        ∑ p : G.Production R, P.shares R p * P.prodSolvedCharge R p ^ ξ) ξ := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have := G.nonempty R
  rw [rowGen_eq_log_sub P R]
  exact (Real.hasDerivAt_log_sum_mul_rpow hrow.shares_pos hrow.prodSolvedCharge_pos ξ).sub_const _

/-- **The share Lehmer means are nondecreasing in the order**, at every rule of a priced grammar. -/
theorem monotone_shareLehmer (P : G.PricedGrammar) (R : V) :
    Monotone (G.shareLehmer P.charge P.shares P.solvedCharge R) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have := G.nonempty R
  have hS := Real.sum_mul_rpow_pos hrow.shares_pos hrow.prodSolvedCharge_pos
  have hfun : G.shareLehmer P.charge P.shares P.solvedCharge R = fun ξ => Real.exp
      (Real.log (∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) -
        Real.log (∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ (ξ - 1))) := by
    funext ξ
    rw [Real.exp_sub, Real.exp_log (hS ξ), Real.exp_log (hS (ξ - 1))]
    change (∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) / (G.n R : ℝ) /
      ((∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ (ξ - 1)) / (G.n R : ℝ)) = _
    rw [div_div_div_cancel_right₀ ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)).ne']
  rw [hfun]
  exact Real.exp_monotone.comp
    (Real.monotone_log_sum_mul_rpow_sub hrow.shares_pos hrow.prodSolvedCharge_pos)

/-- **The reverse relative entropy**: `KL(m/n_R ‖ P(·|R)) = ū^m_R(ln Γ̄(·)) − ln Γ̄(R)`, at a rule
`R` of a priced grammar with shares `m`, solved charges `Γ̄`, priced row `P(·|R)` and share average
`ū^m_R`. -/
theorem sum_shareLaw_mul_log_ratio_eq (P : G.PricedGrammar) (R : V) :
    ∑ p : G.Production R, (P.shares R p / (G.n R : ℝ)) *
        Real.log ((P.shares R p / (G.n R : ℝ)) / P.output R p) =
      G.shareAvg P.shares R (fun p => Real.log (P.prodSolvedCharge R p)) -
        Real.log (P.solvedCharge R) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have hn := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  have hW := hrow.solvedCharge_pos
  have hterm : ∀ p : G.Production R, Real.log ((P.shares R p / (G.n R : ℝ)) / P.output R p) =
      Real.log (P.prodSolvedCharge R p) - Real.log (P.solvedCharge R) := by
    intro p
    have hm := hrow.shares_pos p
    have hw := hrow.prodSolvedCharge_pos p
    rw [hrow.row_eq p, ← Real.log_div hw.ne' hW.ne']
    congr 1
    field_simp
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    P.isShareVector.2 R, div_self hn.ne', one_mul, shareAvg_apply, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-- When the relative entropy `KL(m/n_R ‖ P(·|R))` of the normalised shares against the priced row
vanishes at a rule `R` of a priced grammar, every solved charge through a production of `R` equals
the solved charge `Γ̄(R)` (Gibbs' equality case). -/
theorem prodSolvedCharge_eq_of_sum_shareLaw_mul_log_ratio_eq_zero
    (P : G.PricedGrammar) (R : V)
    (h : ∑ p : G.Production R, (P.shares R p / (G.n R : ℝ)) *
        Real.log ((P.shares R p / (G.n R : ℝ)) / P.output R p) = 0) (p : G.Production R) :
    P.prodSolvedCharge R p = P.solvedCharge R := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have hn := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  have hN1 : ∑ j : G.Production R, P.shares R j / (G.n R : ℝ) = 1 := by
    rw [← Finset.sum_div, P.isShareVector.2 R, div_self hn.ne']
  have hgibbs := (Real.sum_mul_log_div_sum_sub_nonneg_and_eq (q := P.output R)
    (N := fun j => P.shares R j / (G.n R : ℝ)) hrow.row_pos hrow.sum_eq_one
    (fun j => (div_pos (hrow.shares_pos j) hn).le) (by rw [hN1]; exact one_pos)).2
  have hle : ∑ i : G.Production R, P.shares R i / (G.n R : ℝ) *
      (Real.log (P.shares R i / (G.n R : ℝ) / ∑ j : G.Production R, P.shares R j / (G.n R : ℝ)) -
        Real.log (P.output R i)) ≤ 0 := by
    rw [hN1]
    refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h)
    rw [div_one, Real.log_div (div_pos (hrow.shares_pos i) hn).ne' (hrow.row_pos i).ne']
  have hq := hgibbs hle p
  rw [hN1, div_one, hrow.row_eq p] at hq
  have hm := hrow.shares_pos p
  have hw := hrow.prodSolvedCharge_pos p
  field_simp at hq
  exact hq.symm

/-- **Both relative entropies vanish exactly when `Γ̄(·)` is constant on the rule**: that of the
priced row against the normalised shares and that of the normalised shares against the priced row,
at a rule of a priced grammar with solved charges `Γ̄(p)` through the productions. -/
theorem kl_pair_eq_zero_iff (P : G.PricedGrammar) (R : V) :
    ((∑ p : G.Production R, P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ)))
        = 0 ∧
      ∑ p : G.Production R, (P.shares R p / (G.n R : ℝ)) *
        Real.log ((P.shares R p / (G.n R : ℝ)) / P.output R p) = 0) ↔
      ∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have hn := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  constructor
  · rintro ⟨-, h⟩ p q
    rw [prodSolvedCharge_eq_of_sum_shareLaw_mul_log_ratio_eq_zero P R h p,
      prodSolvedCharge_eq_of_sum_shareLaw_mul_log_ratio_eq_zero P R h q]
  · intro hc
    have := G.nonempty R
    obtain ⟨p₀⟩ := this
    have hw0 := hrow.prodSolvedCharge_pos p₀
    have hWc : P.solvedCharge R = P.prodSolvedCharge R p₀ := by
      rw [hrow.harmonic]
      simp_rw [hc _ p₀, ← Finset.sum_div, P.isShareVector.2 R]
      field_simp
    have hQ : ∀ p : G.Production R, P.output R p = P.shares R p / (G.n R : ℝ) := by
      intro p
      rw [hrow.row_eq p, hWc, hc p p₀]
      field_simp
    simp [hQ, div_self (div_pos (hrow.shares_pos _) hn).ne']

/-- **The relative entropy between two members** `ξ`, `ξ'` is the Bregman gap
`ψ^m_R(ξ') − ψ^m_R(ξ) − (ξ' − ξ)·ψ^m_R′(ξ)`. -/
theorem sum_tilt_mul_log_ratio_eq_rowGen (P : G.PricedGrammar) (R : V)
    (ξ ξ' : ℝ) :
    ∑ p : G.Production R,
        (P.shares R p * P.prodSolvedCharge R p ^ ξ /
          ∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) *
        Real.log ((P.shares R p * P.prodSolvedCharge R p ^ ξ /
            ∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ) /
          (P.shares R p * P.prodSolvedCharge R p ^ ξ' /
            ∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ ξ')) =
      G.rowGen P.charge P.shares P.solvedCharge R ξ'
          - G.rowGen P.charge P.shares P.solvedCharge R ξ -
        (ξ' - ξ) * deriv (G.rowGen P.charge P.shares P.solvedCharge R) ξ := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have := G.nonempty R
  rw [(hasDerivAt_rowGen P R ξ).deriv,
    Real.sum_tilt_mul_log_ratio_eq hrow.shares_pos hrow.prodSolvedCharge_pos ξ ξ',
    rowGen_eq_log_sub P R]
  ring

/-- The power sum of the priced row `P(·|R)` against the normalised shares `m/n_R`, at a rule `R` of
a priced grammar: `ln Σ_p P(p|R)^k·(m_p/n_R)^{1−k} = ψ^m_R(−k) − k·ψ^m_R(−1)` for every real `k`,
with `ψ^m_R` the row generating function. -/
theorem log_sum_output_rpow_mul_shareLaw_rpow (P : G.PricedGrammar) (R : V)
    (k : ℝ) :
    Real.log (∑ p : G.Production R, P.output R p ^ k * (P.shares R p / (G.n R : ℝ)) ^ (1 - k)) =
      G.rowGen P.charge P.shares P.solvedCharge R (-k) -
        k * G.rowGen P.charge P.shares P.solvedCharge R (-1) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have := G.nonempty R
  have hn := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  have hW := hrow.solvedCharge_pos
  have hterm : ∀ p : G.Production R,
      P.output R p ^ k * (P.shares R p / (G.n R : ℝ)) ^ (1 - k) =
        P.solvedCharge R ^ k * (P.shares R p * P.prodSolvedCharge R p ^ (-k)) /
          (G.n R : ℝ) := by
    intro p
    have hm := hrow.shares_pos p
    have hw := hrow.prodSolvedCharge_pos p
    have hQ : P.output R p = P.shares R p / (G.n R : ℝ) * (P.solvedCharge R /
        P.prodSolvedCharge R p) := by
      rw [hrow.row_eq p]; field_simp
    rw [hQ, Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hW.le hw.le,
      Real.rpow_neg hw.le, mul_comm (_ ^ k), mul_assoc, ← Real.rpow_add (by positivity),
      add_sub_cancel, Real.rpow_one]
    field_simp
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  rw [mul_div_assoc, Real.log_mul (Real.rpow_pos_of_pos hW k).ne'
      (div_pos (Real.sum_mul_rpow_pos hrow.shares_pos hrow.prodSolvedCharge_pos _) hn).ne',
    Real.log_rpow hW, rowGen_neg_one P R]
  change _ = Real.log ((∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ (-k)) /
    (G.n R : ℝ)) - _
  ring

/-- **The Rényi divergence of the priced row from the normalised shares tends to the relative
entropy**: as `k → 1`, `ln(Σ_p P(p|R)^k·(m_p/n_R)^{1−k})/(k − 1) → Σ_p P(p|R)·ln(P(p|R)/(m_p/n_R))`,
on a skeleton. Its value at an order `k ≠ 1` in terms of `ψ^m_R` is
`log_sum_output_rpow_mul_shareLaw_rpow` divided by `k − 1`. -/
theorem tendsto_renyi_shareLaw (P : G.PricedGrammar) (R : V) :
    Tendsto (fun k : ℝ =>
        Real.log (∑ p : G.Production R, P.output R p ^ k * (P.shares R p / (G.n R : ℝ)) ^ (1 - k))
            /
          (k - 1)) (𝓝[≠] 1)
      (𝓝 (∑ p : G.Production R,
        P.output R p * Real.log (P.output R p / (P.shares R p / (G.n R : ℝ))))) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  exact tendsto_log_sum_rpow_mul_rpow_one_sub_div hrow.row_pos
    (fun p => div_pos (hrow.shares_pos p) ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))) hrow.sum_eq_one

/-- The share Lehmer mean of order `0` at a rule `R` of a priced grammar is the solved charge:
`L^m_0(R) = Γ̄(R)`, at every share vector. -/
theorem shareLehmer_zero (P : G.PricedGrammar) (R : V) :
    G.shareLehmer P.charge P.shares P.solvedCharge R 0 = P.solvedCharge R := by
  rw [shareLehmer_eq, zero_sub, shareMoment_zero P R, shareMoment_neg_one P R,
    one_div, inv_inv]

/-- **The collision sum of the priced row at equal shares**: `n_R·Σ_p P(p|R)² = L_0(R)/L_{−1}(R)`,
with `L_ξ(R)` the share Lehmer mean of order `ξ`. -/
theorem n_mul_sum_output_sq_eq_shareLehmer_div (P : G.PricedGrammar) (R : V)
    (hm : P.shares = G.equalShares) :
    (G.n R : ℝ) * ∑ p : G.Production R, P.output R p ^ (2 : ℝ) =
      G.shareLehmer P.charge P.shares P.solvedCharge R 0 /
        G.shareLehmer P.charge P.shares P.solvedCharge R (-1) := by
  have hrow := isPricedRow_of_pricedGrammar G P R
  have hn := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  have hW := hrow.solvedCharge_pos
  rw [hrow.sum_rpow 2, shareLehmer_zero P R, shareLehmer_eq,
    show (-1 : ℝ) - 1 = -2 by norm_num, shareMoment_neg_one P R]
  change _ = _ / ((P.solvedCharge R)⁻¹ /
    ((∑ q : G.Production R, P.shares R q * P.prodSolvedCharge R q ^ (-2 : ℝ)) / (G.n R : ℝ)))
  have h1 : ∀ p : G.Production R, P.shares R p = 1 := fun p => by
    rw [hm]; rfl
  simp only [h1, Real.one_rpow, one_mul]
  rw [Real.div_rpow hW.le hn.le, Real.rpow_two, Real.rpow_two]
  field_simp

/-- **The variance source of the accumulated charge in share Lehmer means**: `d_V(R) =
L_0(R)·(L_1(R) − L_0(R))`, at every share vector, on a skeleton. -/
theorem varSource_charge_eq_shareLehmer [DecidableEq V] (P : G.PricedGrammar)
    (R : V) :
    G.varSource P.output P.charge (P.statMean P.charge) R =
      G.shareLehmer P.charge P.shares P.solvedCharge R 0 *
        (G.shareLehmer P.charge P.shares P.solvedCharge R 1 -
          G.shareLehmer P.charge P.shares P.solvedCharge R 0) := by
  rw [P.varSource_charge_eq_shareMoment R, shareLehmer_zero P R, shareLehmer_eq,
    sub_self, shareMoment_zero P R, div_one]

open scoped BigOperators in
/-- The Rényi divergence of order `k` of a priced row from its share law, through the row
generating function. -/
theorem log_sum_output_rpow_div_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) (R : V)
    (k : ℝ) : Real.log (∑ p, P.output R p ^ k * (P.shares R p / (↑(G.n R) : ℝ)) ^ ((1 : ℝ) - k)) /
    (k - (1 : ℝ)) = (G.rowGen P.charge P.shares P.solvedCharge R (-k) - k * G.rowGen P.charge
    P.shares P.solvedCharge R (-1 : ℝ)) / (k - (1 : ℝ)) := by
  rw [log_sum_output_rpow_mul_shareLaw_rpow P R k]

end PricedGrammar

end Skeleton

end PricedGrammars

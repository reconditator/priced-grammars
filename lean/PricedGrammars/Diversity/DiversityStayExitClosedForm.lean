/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
public import PricedGrammars.Diversity.DiversityPricing
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Visitation.VisitationIteration
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# The Diversity pricing on a stay-exit rule, in closed form

A rule `A` is a **stay-exit rule** when it has exactly two productions: a stay `st` whose only
reference is one occurrence of `A`, and a terminal exit `ex` with no reference. Its component is
`{A}`, a linear cyclic component whose one edge is the self-loop of the dependency graph at `A`. On
a productive skeleton the Diversity pricing on such a rule is explicit at every positive export
vector and every share vector `m`: both charges are `1`, the solved charge satisfies
`m_ex·Γ̄(A)² = 2` with `m_ex` the share of the exit, the exit probability is `√(m_ex/2)`, and the
diversity of the derivation law from `A` is `exp(h(P_st)/(1 − P_st))`, `P_st` the stay probability
and `h` the binary entropy. At equal shares `Γ̄(A) = √2`, `P_st = (2 − √2)/2`, and the diversity
lies in `(2.351855, 2.351865)`.

## Main results

* `Skeleton.IsStayExit` — the stay-exit shape of a rule.
* `Skeleton.IsStayExit.diversityChargedLfp_sq_mul` — `Γ̄(A)²·m_ex = 2`, on a productive skeleton, at
  a positive export vector and a share vector.
* `Skeleton.IsStayExit.diversityRows_exit_eq` — `P_ex = √(m_ex/2)`, under the same hypotheses.
* `Skeleton.IsStayExit.exportMap_eq` — `eff_m(A) = exp(h(P_st)/(1 − P_st))`, under the same
  hypotheses.
* `Skeleton.IsStayExit.diversityChargedLfp_equalShares`,
  `Skeleton.IsStayExit.diversityRows_stay_equalShares`,
  `Skeleton.IsStayExit.exportMap_equalShares_bounds` — on a productive skeleton, at a positive
  export vector and equal shares, `Γ̄(A) = √2`, `P_st = (2 − √2)/2` and
  `2.351855 < eff(A) < 2.351865`.

## Modeling decisions

* **Pricing coordinates only.** The probabilities are the output of the pricing at the charge of the
  export vector and the shares; nothing is edited in probability space.
* **Any export vector.** A stay-exit rule has no reference below its component, so its charges are
  `1` at every positive export vector; every statement holds at every positive export vector, the
  Diversity export vector included.

## Scope

Only the stay-exit shape is treated: one stay with one occurrence of the rule itself and one
terminal exit. The rest of the skeleton is arbitrary (productive); it does not
enter the pricing at `A`.

## Tags

diversity, closed form, self-loop, stay-exit rule, binary entropy, harmonic mean
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **A stay-exit rule**: `A` has exactly the two productions `st ≠ ex`; the stay `st` has one
occurrence of `A` and no other reference, the exit `ex` has no reference. -/
structure IsStayExit (A : V) (st ex : G.Production A) : Prop where
  /-- The two productions are distinct. -/
  ne : st ≠ ex
  /-- They are the only productions of `A`. -/
  cover : ∀ p : G.Production A, p = st ∨ p = ex
  /-- The stay has one occurrence of `A` and nothing else. -/
  stay_mult : ∀ S, G.mult A st S = if S = A then 1 else 0
  /-- The exit is terminal. -/
  exit_mult : ∀ S, G.mult A ex S = 0

namespace IsStayExit

variable {G} {A : V} {st ex : G.Production A} (h : G.IsStayExit A st ex)
include h

/-- A sum over the productions of a stay-exit rule is the stay term plus the exit term. -/
theorem sum_production {M : Type*} [AddCommMonoid M] (f : G.Production A → M) :
    ∑ p, f p = f st + f ex :=
  Fintype.sum_eq_add st ex h.ne fun x hx => ((h.cover x).elim hx.1 hx.2).elim

/-- A stay-exit rule has two productions. -/
theorem n_eq : G.n A = 2 := by
  have := h.sum_production (fun _ => (1 : ℕ))
  simpa [Skeleton.n, Finset.card_univ] using this

/-- The count below every production of a stay-exit rule is `1`, at every export vector. -/
theorem below_eq_one (pool : V → ℝ) (p : G.Production A) : Condensation.below G pool A p = 1 := by
  unfold Condensation.below
  refine Finset.prod_eq_one fun S hS => ?_
  have hSA : S ≠ A := by
    rintro rfl
    exact (Finset.mem_filter.mp hS).2 (Condensation.mem_component_self G S)
  rcases h.cover p with rfl | rfl
  · rw [h.stay_mult, if_neg hSA, pow_zero]
  · rw [h.exit_mult, pow_zero]

/-- The charge of every production of a stay-exit rule is `1`, at every export vector. -/
theorem charge_eq_one (pool : V → ℝ) (p : G.Production A) : Condensation.charge G pool A p = 1 := by
  rw [Condensation.charge, h.below_eq_one pool p, inv_one]

/-- The Diversity production charge of the stay of a stay-exit rule `A` is `1 + Γ̄(A)`, with `Γ̄(A)`
the Diversity from-zero solve at `A`, at every export vector and all shares. -/
theorem diversityProdCharge_stay (pool : V → ℝ) (m : G.ProdFun) :
    G.diversityProdCharge pool m A st = 1 + G.diversityChargedLfp pool m A := by
  rw [diversityProdCharge_eq_charge_add_inSum, h.charge_eq_one, diversityInSum_apply,
    Finset.sum_eq_single A]
  · rw [h.stay_mult, if_pos rfl, Nat.cast_one, one_mul]
  · intro S _ hS
    rw [h.stay_mult, if_neg hS, Nat.cast_zero, zero_mul]
  · intro hA
    exact absurd (Condensation.mem_component_self G A) hA

/-- The Diversity production charge of the exit of a stay-exit rule is `1`, at every export vector
and all shares. -/
theorem diversityProdCharge_exit (pool : V → ℝ) (m : G.ProdFun) :
    G.diversityProdCharge pool m A ex = 1 := by
  rw [diversityProdCharge_eq_charge_add_inSum, h.charge_eq_one, diversityInSum_apply]
  simp [h.exit_mult]

/-- The exit probability of a stay-exit rule `A` is `m_ex·Γ̄(A)/2`, with `m_ex` the share of the
exit and `Γ̄(A)` the Diversity from-zero solve at `A`. -/
theorem diversityRows_exit (pool : V → ℝ) (m : G.ProdFun) :
    G.diversityRows pool m A ex = m A ex * G.diversityChargedLfp pool m A / 2 := by
  rw [diversityRows_apply, h.diversityProdCharge_exit, h.n_eq]
  norm_num

/-- The row of a stay-exit rule `A` in the mean matrix `M` of the Diversity rows: `M(A, S) = P_st`,
the stay probability, at `S = A`, else `0`. -/
theorem diversityMean_apply (pool : V → ℝ) (m : G.ProdFun) (S : V) :
    G.diversityMean pool m A S = if S = A then G.diversityRows pool m A st else 0 := by
  rw [Skeleton.diversityMean_apply, h.sum_production, h.stay_mult, h.exit_mult]
  split_ifs <;> simp

variable (hG : G.Productive) {pool : V → ℝ} (hpool : ∀ S, 0 < pool S)
  {m : G.ProdFun} (hm : G.IsShareVector m)
include hG hpool hm

/-- **The solved charge of a stay-exit rule** satisfies `Γ̄(A)²·m_ex = 2`. Here `G` is productive,
`m` is a share vector and `pool` is strictly positive. -/
theorem diversityChargedLfp_sq_mul :
    G.diversityChargedLfp pool m A ^ 2 * m A ex = 2 := by
  obtain ⟨hΓ, hΓpos⟩ :=
      G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1
  have hfix := hΓ.2 A
  have hn : (Condensation.cutGraph G).n A = 2 := h.n_eq
  have hsum : ∑ p : G.Production A, m A p = 2 := by
    have := hm.2 A
    rwa [h.n_eq, Nat.cast_ofNat] at this
  rw [h.sum_production] at hsum
  unfold chargedPhiAtShares at hfix
  rw [hn] at hfix
  change (2 : ℝ) / ∑ p : G.Production A, m A p * (G.diversityProdCharge pool m A p)⁻¹ =
    G.diversityChargedLfp pool m A at hfix
  rw [h.sum_production, h.diversityProdCharge_stay, h.diversityProdCharge_exit,
      inv_one,
    mul_one] at hfix
  set Γ := G.diversityChargedLfp pool m A
  have hΓp : 0 < Γ := hΓpos A
  have hpos : 0 < m A st * (1 + Γ)⁻¹ + m A ex :=
    add_pos (mul_pos (hm.1 A st) (inv_pos.mpr (by linarith))) (hm.1 A ex)
  rw [div_eq_iff hpos.ne'] at hfix
  field_simp at hfix
  nlinarith

/-- **The solved charge of a stay-exit rule** is `√(2/m_ex)`. Here `G` is productive, `m` is a share
vector and `pool` is strictly positive. -/
theorem diversityChargedLfp_eq :
    G.diversityChargedLfp pool m A = Real.sqrt (2 / m A ex) := by
  have hsq := h.diversityChargedLfp_sq_mul hG hpool hm
  have hWp := (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1).2 A
  have hex := hm.1 A ex
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) hWp.le, div_eq_iff hex.ne', ← hsq]

/-- **The exit probability of a stay-exit rule** is `√(m_ex/2)`. Here `G` is productive, `m` is a
share vector and `pool` is strictly positive. -/
theorem diversityRows_exit_eq :
    G.diversityRows pool m A ex = Real.sqrt (m A ex / 2) := by
  have hsq := h.diversityChargedLfp_sq_mul hG hpool hm
  have hWp := (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1).2 A
  have hex := hm.1 A ex
  rw [h.diversityRows_exit pool m, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  have : m A ex / 2 = m A ex ^ 2 * (G.diversityChargedLfp pool m A ^ 2 * m A ex) / (4
      * m A ex) := by
    rw [hsq]; field_simp; ring
  rw [this]; field_simp; ring

/-- The stay and exit probabilities of a stay-exit rule add to one. Here `G` is productive, `m` is a
share vector and `pool` is strictly positive. -/
theorem diversityRows_stay_add_exit :
    G.diversityRows pool m A st + G.diversityRows pool m A ex = 1 := by
  have hP := (G.diversityRows_isProperLaw_and_summable hG hpool hm).1
  rw [← h.sum_production]
  exact hP.2 A

/-- **The visits from a stay-exit rule**: `1/(1 − P_st)` at `A` itself and `0` elsewhere. Here `G`
is productive, `m` is a share vector and `pool` is strictly positive. -/
theorem visits_eq :
    CriticalVisits.visits G (G.diversityRows pool m) A =
      fun T => if A = T then (1 - G.diversityRows pool m A st)⁻¹ else 0 := by
  obtain ⟨hP, hPpos, hsub, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool hm
  have hex : 0 < G.diversityRows pool m A ex := hPpos A ex
  have h1 : 1 - G.diversityRows pool m A st = G.diversityRows pool m A ex := by
    linarith [h.diversityRows_stay_add_exit hG hpool hm]
  symm
  refine CriticalVisits.eq_visits_of_eq_single_add_transpose hP.1 hP.2 hsub A ?_
  funext T
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_eq_single A]
  · rw [← diversityMean, h.diversityMean_apply pool m]
    rw [h1]
    by_cases hT : A = T
    · subst hT
      simp only [if_true]
      have := hex.ne'
      field_simp
      linarith [h.diversityRows_stay_add_exit hG hpool hm]
    · simp [hT, Ne.symm hT]
  · intro U _ hU
    simp [Ne.symm hU]
  · simp

/-- **The diversity of a stay-exit rule**: `eff_m(A) = exp(h(P_st)/(1 − P_st))`, `h` the binary
entropy and `P_st` the stay probability, at every positive export vector and every share vector.
Here `G` is productive. -/
theorem exportMap_eq :
    G.exportMap m pool A =
      Real.exp (Real.binEntropy (G.diversityRows pool m A st) /
        (1 - G.diversityRows pool m A st)) := by
  obtain ⟨hP, -, hsub, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool hm
  rw [exportMap_apply, derivationDiversity_eq,
    EntropyLedger.derivationEntropy_eq_sum_visits_mul G hP hsub, h.visits_eq hG hpool hm]
  congr 1
  rw [Finset.sum_eq_single A (fun U _ hU => by simp [Ne.symm hU]) (by simp)]
  simp only [if_true]
  rw [DerivationLaw.ruleEntropy_def, h.sum_production,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h1 : 1 - G.diversityRows pool m A st = G.diversityRows pool m A ex := by
    linarith [h.diversityRows_stay_add_exit hG hpool hm]
  rw [h1, div_eq_inv_mul]

end IsStayExit

/-! ### Numerics at equal shares -/

/-- Two-sided bound on `−log(1 − x)` for `x ∈ [0.1715728, 0.171573]`, from ten terms of the
logarithmic series and its remainder. -/
theorem neg_log_one_sub_bounds (x : ℝ) (h0 : 0.1715728 ≤ x) (h1 : x ≤ 0.171573) :
    0.18822631 ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ 0.18822657 := by
  have hx : |x| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 10
  rw [abs_of_pos (show (0:ℝ) < x by linarith), abs_le] at h
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∑ i ∈ Finset.range 10, a ^ (i + 1) / (i + 1) ≤
        ∑ i ∈ Finset.range 10, b ^ (i + 1) / (i + 1) := by
    intro a b ha hab
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
  have hlo := hmono _ _ (by norm_num) h0
  have hhi := hmono _ _ (by linarith) h1
  have herr : x ^ (10 + 1) / (1 - x) ≤ (0.171573 : ℝ) ^ 11 / (1 - 0.171573) := by
    gcongr
  generalize ∑ i ∈ Finset.range 10, x ^ (i + 1) / ((i : ℝ) + 1) = S at h hlo hhi
  generalize x ^ (10 + 1) / (1 - x) = E at h herr
  norm_num [Finset.sum_range_succ] at hlo hhi herr
  constructor <;> linarith [h.1, h.2]

/-- **The stay-exit diversity at equal shares, numerically**: with `P = (2 − √2)/2` the stay
probability and `h` the binary entropy, `2.351855 < exp(h(P)/(1 − P)) < 2.351865`. -/
theorem exp_binEntropy_stayExit_bounds :
    (2.351855 : ℝ) < Real.exp (Real.binEntropy ((2 - Real.sqrt 2) / 2) /
      (1 - (2 - Real.sqrt 2) / 2)) ∧
    Real.exp (Real.binEntropy ((2 - Real.sqrt 2) / 2) / (1 - (2 - Real.sqrt 2) / 2)) <
      2.351865 := by
  set r := Real.sqrt 2 with hr
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrlo : (1.4142135 : ℝ) < r := by rw [hr, Real.lt_sqrt (by norm_num)]; norm_num
  have hrhi : r < 1.4142136 := by rw [hr, Real.sqrt_lt' (by norm_num)]; norm_num
  set L := Real.log 2 with hL
  have hLlo := Real.log_two_gt_d9
  have hLhi := Real.log_two_lt_d9
  set x := 3 - 2 * r with hx
  obtain ⟨hylo, hyhi⟩ := neg_log_one_sub_bounds x (by linarith) (by linarith)
  set y := -Real.log (1 - x) with hy
  have hq : 1 - (2 - r) / 2 = r / 2 := by ring
  have hP : (2 - r) / 2 = (1 - x) * r / 4 := by rw [hx]; nlinarith
  have hlogr : Real.log r = L / 2 := by rw [hr, Real.log_sqrt (by norm_num)]
  have hlogq : Real.log (r / 2) = -(L / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), hlogr]; ring
  have hlogP : Real.log ((2 - r) / 2) = -y - 3 / 2 * L := by
    rw [hP, Real.log_div (by nlinarith) (by norm_num),
      Real.log_mul (by nlinarith) (by positivity), hlogr, hy,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hE : Real.binEntropy ((2 - r) / 2) / (1 - (2 - r) / 2) =
      (r - 1) * (y + 3 / 2 * L) + L / 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, hq]
    simp only
    rw [hlogq, hlogP]
    field_simp
    nlinarith
  rw [hE]
  have h1 : (0.855205 : ℝ) < (r - 1) * (y + 3 / 2 * L) + L / 2 := by nlinarith
  have h2 : (r - 1) * (y + 3 / 2 * L) + L / 2 < 0.855207 := by nlinarith
  constructor
  · have h := Real.exp_bound (x := (0.855205 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 14) (by norm_num)
    rw [abs_sub_le_iff] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith [h.2, Real.exp_lt_exp.mpr h1]
  · have h := Real.exp_bound (x := (0.855207 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 14) (by norm_num)
    rw [abs_sub_le_iff] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith [h.1, Real.exp_lt_exp.mpr h2]

namespace IsStayExit

variable {G} {A : V} {st ex : G.Production A} (h : G.IsStayExit A st ex)
  (hG : G.Productive) {pool : V → ℝ} (hpool : ∀ S, 0 < pool S)
include h hG hpool

/-- **The solved charge of a stay-exit rule at equal shares** is `Γ̄(A) = √2`, at every positive
export vector. Here `G` is productive. -/
theorem diversityChargedLfp_equalShares :
    G.diversityChargedLfp pool G.equalShares A = Real.sqrt 2 := by
  have h1 : G.equalShares A ex = 1 := rfl
  rw [h.diversityChargedLfp_eq hG hpool G.isShareVector_equalShares, h1, div_one]

/-- **The stay probability of a stay-exit rule at equal shares** is `P_st = (2 − √2)/2`, at every
positive export vector. Here `G` is productive. -/
theorem diversityRows_stay_equalShares :
    G.diversityRows pool G.equalShares A st = (2 - Real.sqrt 2) / 2 := by
  have hm := G.isShareVector_equalShares
  have h1 : G.equalShares A ex = 1 := rfl
  have hsum := h.diversityRows_stay_add_exit hG hpool hm
  rw [h.diversityRows_exit_eq hG hpool hm, h1] at hsum
  have : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

/-- **The diversity of a stay-exit rule at equal shares** lies in `(2.351855, 2.351865)`, at every
positive export vector. Here `G` is productive. -/
theorem exportMap_equalShares_bounds :
    (2.351855 : ℝ) < G.exportMap G.equalShares pool A ∧
      G.exportMap G.equalShares pool A < 2.351865 := by
  rw [h.exportMap_eq hG hpool G.isShareVector_equalShares,
    h.diversityRows_stay_equalShares hG hpool]
  exact exp_binEntropy_stayExit_bounds


omit hpool in
/-- **The Diversity export vector of a stay-exit rule** lies in `(2.351855, 2.351865)`. Here `G` is
productive. -/
theorem diversityExportVector_bounds :
    (2.351855 : ℝ) < G.diversityExportVector A ∧ G.diversityExportVector A < 2.351865 := by
  have hfix : G.exportMap G.equalShares G.diversityExportVector A = G.diversityExportVector A :=
    congrFun (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).2 A
  have := h.exportMap_equalShares_bounds hG (G.diversityExportVector_pos)
  rw [hfix] at this
  exact this

end IsStayExit

end Skeleton

end PricedGrammars

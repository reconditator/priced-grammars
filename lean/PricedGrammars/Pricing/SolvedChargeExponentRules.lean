/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SolvedChargeExponent
public import PricedGrammars.Pricing.SolvedChargeLoop
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Analysis.HarmonicLoop
import PricedGrammars.Classical.Analysis.NearLine
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.ThomsonEquality
import PricedGrammars.Pricing.UnitChargePositive

/-!
# The exponent of the solved charge, rule by rule

On a productive skeleton the exponents of the solved charges satisfy one equation at every rule: the
exponent of a rule is the least, over its productions, of the excess of the power over the least
power at the rule plus the greatest exponent among the references. At a loop, a production that
references its own rule, the exponent of the rule stands on both sides. Two theorems remove it, and
they depend on how often the production references the rule. With two or more references the minimum
may be taken over the other productions. With one reference the solved charge is, up to a constant
factor, `max(E, min(E/ρ, √(hE/ρ)))`, where `ρ` is the share of the rest of the row, `E` its charge
and `h` the loop charge (`Skeleton.restShare`, `Skeleton.restCharge`, `Skeleton.loopCharge`), and
the exponent is read off this size.

## Main definitions

* `Skeleton.referenceExponent` — the greatest exponent among the rules of a bag of references, zero
  for the empty bag.

## Main results

On a productive skeleton:

* `Skeleton.solvedChargeExponent_eq_iInf` — `𝔵_R(k)` is the minimum over the productions `p` of `R`
  of the excess of `k_p` plus the exponent of the references of `p`.
* `Skeleton.solvedChargeExponent_eq_of_branching_loop` — at a production with two or more references
  to `R`, the minimum may be taken over the other productions.
* `Skeleton.solvedChargeExponent_eq_of_linear_loop` — at a production with exactly one reference to
  `R`, `𝔵_R(k) = max(W − w, min(W, (σ + W)/2))`: `W` is the minimum over the other productions of
  the excess plus the exponent of the references, `w` the least excess among them and `σ` the
  exponent of the other references of the loop.
* `Skeleton.exists_forall_abs_log_add_sum_sub_referenceExponent_le` — at a positive charge, a
  positive number plus the sum of a bag of solved charges is, up to one constant factor at all
  powers, `e` to the exponent of the bag.

## Modeling decisions

* A bag of references is a function `V → ℕ`; the exponent of a production's references is that of
  its multiplicities, and removing the references to `R` is `Function.update _ R 0`.
* The other productions may lead back to `R`, directly or through other rules; then `W` depends on
  the exponent of `R` itself, and the statements are equations that this exponent satisfies.
* Minima and maxima over productions and rules are written `⨅` and `⨆` over finite types.

## Scope

* The exponents are not characterised among the solutions of their equation in this module.

## Tags

solved charge, exponent, loop, harmonic mean, quadratic equation
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The exponent of a bag of references -/

variable (G) in
/-- **The exponent of a bag of references**: the greatest exponent among the rules that occur in the
bag `c`, and zero for the empty bag; on a productive skeleton exponents are nonnegative. -/
noncomputable def referenceExponent (k : G.ProdFun) (c : V → ℕ) : ℝ :=
  ⨆ S, if c S = 0 then 0 else G.solvedChargeExponent k S

section Reference

variable (hG : G.Productive)

include hG

omit hG in
/-- The exponent of a rule in the bag is at most that of the bag. -/
lemma le_referenceExponent (k : G.ProdFun) {c : V → ℕ} {S : V} (hS : c S ≠ 0) :
    G.solvedChargeExponent k S ≤ G.referenceExponent k c := by
  have := le_ciSup (f := fun S => if c S = 0 then 0 else G.solvedChargeExponent k S)
    (Set.finite_range _).bddAbove S
  simp only [hS, if_false] at this
  exact this

/-- On a productive skeleton the exponent of a bag is nonnegative. -/
lemma referenceExponent_nonneg (k : G.ProdFun) (c : V → ℕ) : 0 ≤ G.referenceExponent k c :=
  Real.iSup_nonneg fun S => by
    split_ifs
    · exact le_rfl
    · exact solvedChargeExponent_nonneg hG k S

/-- On a productive skeleton the exponent of a bag is homogeneous under nonnegative factors. -/
lemma referenceExponent_smul (k : G.ProdFun) {t : ℝ} (ht : 0 ≤ t) (c : V → ℕ) :
    G.referenceExponent (t • k) c = t * G.referenceExponent k c := by
  unfold referenceExponent
  rw [Real.mul_iSup_of_nonneg ht]
  refine iSup_congr fun S => ?_
  split_ifs
  · rw [mul_zero]
  · exact solvedChargeExponent_smul hG k ht S

/-- **A bag of solved charges has the exponent of the bag.** On a productive skeleton, at a positive
charge, for `a > 0` and a bag `c`, there is `K` with `|ln (a + Σ_S c_S Γ̄(S)) − exponent of c| ≤ K`
at all powers `k`, the shares proportional to `e^{-k}`. -/
theorem exists_forall_abs_log_add_sum_sub_referenceExponent_le {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {a : ℝ} (ha : 0 < a) (c : V → ℕ) :
    ∃ K : ℝ, ∀ k : G.ProdFun,
      |Real.log (a + ∑ S, (c S : ℝ) * G.chargedLfp γ (G.softmaxShare (-k)) S) -
        G.referenceExponent k c| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_abs_log_chargedLfp_sub_exponent_le hG hγ
  let M : ℝ := a + ∑ S, (c S : ℝ) * Real.exp K
  have hM : 0 < M := by positivity
  refine ⟨|Real.log M| + |Real.log a| + K, fun k => ?_⟩
  have hpos := chargedLfp_pos hG hγ (isShareVector_softmaxShare (G := G) (-k)).1
  set Γ := G.chargedLfp γ (G.softmaxShare (-k))
  set τ := G.referenceExponent k c with hτ
  have hτ0 : 0 ≤ τ := referenceExponent_nonneg hG k c
  have hsum : ∀ S, (c S : ℝ) * Γ S ≤ ∑ S, (c S : ℝ) * Γ S := fun S =>
    Finset.single_le_sum (f := fun S => (c S : ℝ) * Γ S)
      (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hpos S).le) (Finset.mem_univ S)
  have hs0 : 0 ≤ ∑ S, (c S : ℝ) * Γ S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hpos S).le
  have hup : a + ∑ S, (c S : ℝ) * Γ S ≤ M * Real.exp τ := by
    simp only [M]
    rw [add_mul, Finset.sum_mul]
    refine add_le_add (le_mul_of_one_le_right ha.le (Real.one_le_exp hτ0))
      (Finset.sum_le_sum fun S _ => ?_)
    by_cases hS : c S = 0
    · simp [hS]
    · rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← Real.log_le_iff_le_exp (hpos S)]
      linarith [(abs_le.1 (hK k S)).2, le_referenceExponent k hS]
  have h1 := Real.log_le_log (by linarith) hup
  rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
  have h2 := Real.log_le_log ha (le_add_of_nonneg_right hs0)
  have h3 : τ - K - |Real.log a| ≤ Real.log (a + ∑ S, (c S : ℝ) * Γ S) := by
    have h4 := neg_abs_le (Real.log a)
    rcases hτ0.eq_or_lt with h0 | h0
    · linarith
    · have : Nonempty V := by
        by_contra hV
        rw [not_nonempty_iff] at hV
        rw [hτ, referenceExponent, Real.iSup_of_isEmpty] at h0
        exact lt_irrefl _ h0
      obtain ⟨S, hS⟩ := exists_eq_ciSup_of_finite
        (f := fun S => if c S = 0 then 0 else G.solvedChargeExponent k S)
      change _ = τ at hS
      by_cases hc : c S = 0
      · rw [if_pos hc] at hS
        linarith
      · rw [if_neg hc] at hS
        have h5 : Γ S ≤ a + ∑ S, (c S : ℝ) * Γ S := by
          have h6 : (1 : ℝ) ≤ c S := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
          nlinarith [hsum S, hpos S]
        have h7 := Real.log_le_log (hpos S) h5
        have h8 := (abs_le.1 (hK k S)).1
        rw [hS] at h8
        linarith [abs_nonneg (Real.log a)]
  have h9 := le_abs_self (Real.log M)
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (Real.log a), abs_nonneg (Real.log M)]

/-- On a productive skeleton, at a positive charge, along the ray `t k` the logarithm of a positive
number plus a bag of solved charges, over `t`, tends to the exponent of the bag, the shares
proportional to `e^{-t k}`. -/
lemma tendsto_log_add_sum_div {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {a : ℝ} (ha : 0 < a)
    (c : V → ℕ) (k : G.ProdFun) :
    Tendsto (fun t : ℝ => Real.log (a + ∑ S, (c S : ℝ) *
      G.chargedLfp γ (G.softmaxShare (-(t • k))) S) / t) atTop
      (𝓝 (G.referenceExponent k c)) := by
  obtain ⟨K, hK⟩ := exists_forall_abs_log_add_sum_sub_referenceExponent_le hG hγ ha c
  refine Real.tendsto_div_atTop_of_near_line (K := K) fun t ht => ?_
  rw [← referenceExponent_smul hG k ht]
  exact hK (t • k)

omit hG in
/-- Along the ray `t k` the logarithm of a normalised share, over `t`, tends to minus the excess of
its power, the shares proportional to `e^{-t k}`. -/
lemma tendsto_log_softmaxShare_div (k : G.ProdFun) (R : V) (p : G.Production R) :
    Tendsto (fun t : ℝ => Real.log (G.softmaxShare (-(t • k)) R p / G.n R) / t) atTop
      (𝓝 (-(k R p - leastPower k R))) := by
  refine Real.tendsto_div_atTop_of_near_line (K := G.n R) fun t ht => ?_
  have h := abs_log_softmaxShare_neg_add (t • k) R p
  rw [leastPower_smul _ _ ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at h
  convert h using 2
  ring

/-- On a productive skeleton, at a positive charge, the normalised share of a production over the
charge through it, along the ray `t k` with shares proportional to `e^{-t k}`: its logarithm over
`t` tends to minus the sum of the excess and the exponent of the references. -/
lemma tendsto_log_share_div_prodCharge_div {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (k : G.ProdFun) (R : V) (p : G.Production R) :
    Tendsto (fun t : ℝ => Real.log (G.softmaxShare (-(t • k)) R p / G.n R *
      (G.prodCharge γ (G.chargedLfp γ (G.softmaxShare (-(t • k)))) p)⁻¹) / t) atTop
      (𝓝 (-(k R p - leastPower k R + G.referenceExponent k (G.mult R p)))) := by
  have h := (tendsto_log_softmaxShare_div k R p).sub
    (tendsto_log_add_sum_div hG hγ (hγ R p) (G.mult R p) k)
  rw [neg_add, ← sub_eq_add_neg]
  refine h.congr fun t => ?_
  have hm := isShareVector_softmaxShare (G := G) (-(t • k))
  have h1 := div_pos (hm.1 R p) (cast_n_pos (G := G) R)
  have h2 : 0 < G.prodCharge γ (G.chargedLfp γ (G.softmaxShare (-(t • k)))) p :=
    prodCharge_pos_of_pos_charge hγ (fun S => (chargedLfp_pos hG hγ hm.1 S).le) p
  rw [Real.log_mul h1.ne' (inv_pos.2 h2).ne', Real.log_inv, ← sub_eq_add_neg, sub_div]
  rfl

/-- **The equation of the exponents.** On a productive skeleton the exponent of a rule is the least,
over its productions, of the excess of the power over the least one plus the exponent of the
references. -/
theorem solvedChargeExponent_eq_iInf (k : G.ProdFun) (R : V) :
    G.solvedChargeExponent k R =
      ⨅ p, (k R p - leastPower k R + G.referenceExponent k (G.mult R p)) := by
  have hγ := G.isPositiveCharge_unitCharge
  have : Nonempty (G.Production R) := G.nonempty R
  have h1 := Filter.Tendsto.log_sum_div (s := Finset.univ) Finset.univ_nonempty tendsto_id
    (fun p _ t => ?_) (fun p _ => tendsto_log_share_div_prodCharge_div hG hγ k R p)
  · have h2 := (tendsto_log_chargedLfp_div_exponent hG hγ k R).neg
    have h3 := tendsto_nhds_unique (h2.congr fun t => ?_) h1
    · rw [← neg_neg (G.solvedChargeExponent k R), h3, Finset.sup'_univ_eq_ciSup]
      exact Real.neg_iSup_neg _
    · rw [(isShareVector_softmaxShare (G := G) (-(t • k))).sum_div_mul_inv_prodCharge hG hγ R,
        Real.log_inv, neg_div]
      rfl
  · have hm := isShareVector_softmaxShare (G := G) (-(t • k))
    exact mul_pos (div_pos (hm.1 R p) (cast_n_pos R)) (inv_pos.2
      (prodCharge_pos_of_pos_charge hγ (fun S => (chargedLfp_pos hG hγ hm.1 S).le) p))

end Reference

/-! ### The exponent at a loop -/

section Exponent

variable (hG : G.Productive)

include hG

omit hG in
/-- The logarithm of the share of the rest over `t`, along the ray `t k`, tends to minus the least
excess among the other productions, when there is another production, the shares proportional to
`e^{-t k}`. -/
lemma tendsto_log_restShare_div (k : G.ProdFun) {R : V} {p : G.Production R} (hp : ∃ q, q ≠ p) :
    Tendsto (fun t : ℝ => Real.log (restShare (G.softmaxShare (-(t • k))) p) / t) atTop
      (𝓝 (-⨅ q : {q // q ≠ p}, (k R q - leastPower k R))) := by
  classical
  have : Nonempty {q // q ≠ p} := let ⟨q, hq⟩ := hp; ⟨⟨q, hq⟩⟩
  have h1 := Filter.Tendsto.log_sum_div (s := (Finset.univ : Finset {q // q ≠ p}))
    Finset.univ_nonempty tendsto_id
    (fun q _ t => div_pos ((isShareVector_softmaxShare (G := G) (-(t • k))).1 R q)
      (cast_n_pos R)) (fun q _ => tendsto_log_softmaxShare_div k R q)
  rw [Finset.sup'_univ_eq_ciSup, ← neg_neg (⨆ q : {q // q ≠ p}, _), Real.neg_iSup_neg] at h1
  exact h1

/-- The logarithm of the charge of the rest over its share, over `t`, along the ray `t k`, tends to
the minimum over the other productions of the excess plus the exponent of the references. Here the
skeleton is productive, the charge is positive, there is another production and the shares are
proportional to `e^{-t k}`. -/
lemma tendsto_log_restCharge_div_restShare_div {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (k : G.ProdFun) {R : V} {p : G.Production R} (hp : ∃ q, q ≠ p) :
    Tendsto (fun t : ℝ => Real.log (restCharge γ (G.softmaxShare (-(t • k))) p /
        restShare (G.softmaxShare (-(t • k))) p) / t) atTop
      (𝓝 (⨅ q : {q // q ≠ p},
        (k R q - leastPower k R + G.referenceExponent k (G.mult R q)))) := by
  classical
  have : Nonempty {q // q ≠ p} := let ⟨q, hq⟩ := hp; ⟨⟨q, hq⟩⟩
  have h1 := Filter.Tendsto.log_sum_div (s := (Finset.univ : Finset {q // q ≠ p}))
    Finset.univ_nonempty tendsto_id
    (fun q _ t => ?_) (fun q _ => tendsto_log_share_div_prodCharge_div hG hγ k R q)
  · rw [Finset.sup'_univ_eq_ciSup] at h1
    have h2 := h1.neg
    rw [Real.neg_iSup_neg] at h2
    refine h2.congr fun t => ?_
    have h3 := ((isShareVector_softmaxShare (G := G) (-(t • k))).restShare_pos hp).ne'
    rw [restCharge, div_div, mul_comm, ← div_div, div_self h3, one_div, Real.log_inv, neg_div]
    rfl
  · have hm := isShareVector_softmaxShare (G := G) (-(t • k))
    exact mul_pos (div_pos (hm.1 R q) (cast_n_pos R)) (inv_pos.2
      (prodCharge_pos_of_pos_charge hγ (fun S => (chargedLfp_pos hG hγ hm.1 S).le) q.1))

/-- **At a loop with two or more references to its rule the loop drops out**: on a productive
skeleton the exponent is the minimum of the excess plus the exponent of the references over the
other productions. -/
theorem solvedChargeExponent_eq_of_branching_loop (k : G.ProdFun) {R : V} {p : G.Production R}
    (hc : 2 ≤ G.mult R p R) :
    G.solvedChargeExponent k R = ⨅ q : {q // q ≠ p},
      (k R q - leastPower k R + G.referenceExponent k (G.mult R q)) := by
  have hγ := G.isPositiveCharge_unitCharge
  have hp := exists_ne_of_mult_self_ne_zero hG (by omega : G.mult R p R ≠ 0)
  have h1 := tendsto_log_restCharge_div_restShare_div hG hγ k hp
  have h2 := tendsto_log_chargedLfp_div_exponent hG hγ k R
  have hc' : (2 : ℝ) ≤ G.mult R p R := by exact_mod_cast hc
  have hc0 : 0 < ((G.mult R p R : ℝ) - 1) / G.mult R p R := div_pos (by linarith) (by linarith)
  have h3 : Tendsto (fun t : ℝ =>
      Real.log (((G.mult R p R : ℝ) - 1) / G.mult R p R) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h4 := h3.add h1
  rw [zero_add] at h4
  refine le_antisymm (le_of_tendsto_of_tendsto h2 h1 ?_) (le_of_tendsto_of_tendsto h4 h2 ?_)
  all_goals
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hm := isShareVector_softmaxShare (G := G) (-(t • k))
    have hb := hm.chargedLfp_bounds_of_branching_loop hG hγ hp (by omega)
    have he := div_pos (hm.sum_rest_pos hG hγ hp).2 (hm.restShare_pos hp)
  · exact div_le_div_of_nonneg_right (Real.log_le_log (chargedLfp_pos hG hγ hm.1 R) hb.2) ht.le
  · rw [← add_div, ← Real.log_mul hc0.ne' he.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hc0 he) hb.1) ht.le

open Classical in
/-- **The exponent at a loop with exactly one reference to its rule.** On a productive skeleton let
`W` be the minimum over the other productions of the excess plus the exponent of the references, `w`
the least excess among them, and `σ` the exponent of the references of the loop to other rules, zero
when there is none. Then `𝔵_R(k) = max(W − w, min(W, (σ + W)/2))`. -/
theorem solvedChargeExponent_eq_of_linear_loop (k : G.ProdFun) {R : V} {p : G.Production R}
    (hc : G.mult R p R = 1) :
    G.solvedChargeExponent k R =
      max ((⨅ q : {q // q ≠ p}, (k R q - leastPower k R + G.referenceExponent k (G.mult R q))) -
          ⨅ q : {q // q ≠ p}, (k R q - leastPower k R))
        (min (⨅ q : {q // q ≠ p}, (k R q - leastPower k R + G.referenceExponent k (G.mult R q)))
          ((G.referenceExponent k (Function.update (G.mult R p) R 0) +
            ⨅ q : {q // q ≠ p},
              (k R q - leastPower k R + G.referenceExponent k (G.mult R q))) / 2)) := by
  have hγ := G.isPositiveCharge_unitCharge
  have hp := exists_ne_of_mult_self_ne_zero hG (by omega : G.mult R p R ≠ 0)
  have : Nonempty {q // q ≠ p} := let ⟨q, hq⟩ := hp; ⟨⟨q, hq⟩⟩
  have hW := tendsto_log_restCharge_div_restShare_div hG hγ k hp
  have hw := tendsto_log_restShare_div k hp
  have hσ := tendsto_log_add_sum_div hG hγ (hγ R p) (Function.update (G.mult R p) R 0) k
  have hy := tendsto_log_chargedLfp_div_exponent hG hγ k R
  set W := ⨅ q : {q // q ≠ p}, (k R q - leastPower k R + G.referenceExponent k (G.mult R q))
  set w := ⨅ q : {q // q ≠ p}, (k R q - leastPower k R)
  set σ := G.referenceExponent k (Function.update (G.mult R p) R 0)
  have hw0 : 0 ≤ w := le_ciInf fun q => sub_nonneg.2 (leastPower_le k R q)
  have hE : Tendsto (fun t : ℝ =>
      Real.log (restCharge G.unitCharge (G.softmaxShare (-(t • k))) p) / t) atTop (𝓝 (W - w)) := by
    rw [sub_eq_add_neg]
    refine (hW.add hw).congr fun t => ?_
    have hm := isShareVector_softmaxShare (G := G) (-(t • k))
    rw [Real.log_div (hm.sum_rest_pos hG hγ hp).2.ne' (hm.restShare_pos hp).ne', ← add_div,
      sub_add_cancel]
  have hup : G.solvedChargeExponent k R ≤ W := by
    refine le_of_tendsto_of_tendsto hy hW ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hm := isShareVector_softmaxShare (G := G) (-(t • k))
    exact div_le_div_of_nonneg_right (Real.log_le_log (chargedLfp_pos hG hγ hm.1 R)
      (hm.chargedLfp_bounds_of_branching_loop hG hγ hp (by omega)).2) ht.le
  rcases hw0.eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (max_le ?_ ((min_le_left _ _).trans ?_))
    · exact le_max_of_le_left (by rwa [← h0, sub_zero])
    all_goals
      have hlow : W - w ≤ G.solvedChargeExponent k R := by
        refine le_of_tendsto_of_tendsto hE hy ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        have hm := isShareVector_softmaxShare (G := G) (-(t • k))
        have h := hm.loop_equation hG hγ hp
        rw [hc, Nat.cast_one, one_mul] at h
        exact div_le_div_of_nonneg_right (Real.log_le_log (hm.sum_rest_pos hG hγ hp).2
          (HarmonicLoop.rest_lt_of_linear (hm.restShare_pos hp) hm.restShare_lt_one
            (hm.sum_rest_pos hG hγ hp).2 (hm.loopCharge_pos hG hγ)
            (chargedLfp_pos hG hγ hm.1 R) h).le) ht.le
    · exact hlow
    · rwa [← h0, sub_zero] at hlow
  · have hmax : Tendsto (fun t : ℝ =>
        max (Real.log (restCharge G.unitCharge (G.softmaxShare (-(t • k))) p) / t)
          (min (Real.log (restCharge G.unitCharge (G.softmaxShare (-(t • k))) p /
              restShare (G.softmaxShare (-(t • k))) p) / t)
            ((Real.log (loopCharge G.unitCharge (G.softmaxShare (-(t • k))) p) / t +
              Real.log (restCharge G.unitCharge (G.softmaxShare (-(t • k))) p /
                restShare (G.softmaxShare (-(t • k))) p) / t) / 2))) atTop
        (𝓝 (max (W - w) (min W ((σ + W) / 2)))) :=
      hE.max (hW.min ((hσ.add hW).div_const 2))
    have hc4 : Tendsto (fun t : ℝ => Real.log 4 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hl := hmax.sub hc4
    have hu := hmax.add hc4
    rw [sub_zero] at hl
    rw [add_zero] at hu
    have key : ∀ᶠ t : ℝ in atTop, ∃ x : ℝ, 0 < x ∧
        x / 4 ≤ G.chargedLfp G.unitCharge (G.softmaxShare (-(t • k))) R ∧
        G.chargedLfp G.unitCharge (G.softmaxShare (-(t • k))) R ≤ 2 * x ∧
        Real.log x / t =
          max (Real.log (restCharge G.unitCharge (G.softmaxShare (-(t • k))) p) / t)
          (min (Real.log (restCharge G.unitCharge (G.softmaxShare (-(t • k))) p /
              restShare (G.softmaxShare (-(t • k))) p) / t)
            ((Real.log (loopCharge G.unitCharge (G.softmaxShare (-(t • k))) p) / t +
              Real.log (restCharge G.unitCharge (G.softmaxShare (-(t • k))) p /
                restShare (G.softmaxShare (-(t • k))) p) / t) / 2)) := by
      filter_upwards [eventually_gt_atTop 0] with t ht0
      have hm := isShareVector_softmaxShare (G := G) (-(t • k))
      have hb := hm.chargedLfp_bounds_of_linear_loop hG hγ hp hc
      have e0 := (hm.sum_rest_pos hG hγ hp).2
      have r0 := hm.restShare_pos hp
      have l0 : 0 < loopCharge G.unitCharge (G.softmaxShare (-(t • k))) p :=
        hm.loopCharge_pos hG hγ
      have er := div_pos e0 r0
      have hs : 0 < √(loopCharge G.unitCharge (G.softmaxShare (-(t • k))) p *
          restCharge G.unitCharge (G.softmaxShare (-(t • k))) p /
          restShare (G.softmaxShare (-(t • k))) p) :=
        Real.sqrt_pos.2 (div_pos (mul_pos l0 e0) r0)
      refine ⟨_, lt_max_of_lt_left e0, hb.1, hb.2, ?_⟩
      have hlm : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log (max a b) = max (Real.log a) (Real.log b) :=
        fun ha hb => Real.strictMonoOn_log.monotoneOn.map_max ha hb
      have hln : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log (min a b) = min (Real.log a) (Real.log b) :=
        fun ha hb => Real.strictMonoOn_log.monotoneOn.map_min ha hb
      rw [hlm e0 (lt_min er hs), hln er hs, Real.log_sqrt (div_pos (mul_pos l0 e0) r0).le,
        mul_div_assoc, Real.log_mul l0.ne' er.ne', ← add_div, div_right_comm _ t,
        min_div_div_right ht0.le, max_div_div_right ht0.le]
    refine le_antisymm (le_of_tendsto_of_tendsto hy hu ?_) (le_of_tendsto_of_tendsto hl hy ?_)
    all_goals
      filter_upwards [key, eventually_gt_atTop 0] with t ⟨x, hx, h1, h2, h3⟩ ht0
      have hm := isShareVector_softmaxShare (G := G) (-(t • k))
      rw [← h3]
    · rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ ht0.le
      rw [← Real.log_mul hx.ne' (by norm_num)]
      exact Real.log_le_log (chargedLfp_pos hG hγ hm.1 R) (by linarith)
    · rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ ht0.le
      rw [← Real.log_div hx.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) h1

end Exponent

end Skeleton

end PricedGrammars

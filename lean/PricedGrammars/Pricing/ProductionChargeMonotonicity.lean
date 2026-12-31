/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Monotonicity in a production's charge

Lower the charge of one production `p` of a rule `R`, keep every other charge and the share
vector `m`, and re-solve. This module compares the pricing before and after: the solved charges
`Γ̄` (at the rules and through the productions) and the pricing output `P` at `(γ, m)` with `Γ̄′`,
`P'` at `(γ', m)`, where `γ'` equals `γ` off `p` and `0 < γ'(p) < γ(p)`. The standing assumptions
are every rule productive, `γ` positive on every production and `m` a
share vector. Write `θ(T) = Γ̄′(T)/Γ̄(T)` and `η(q) = Γ̄′(q)/Γ̄(q)`.

## Main results

* `Skeleton.recharge_chart_lt` — when `R` has at least two productions, `P'(p|R) > P(p|R)`.
* `Skeleton.recharge_chart_rival_lt` — every other production of `R` has
  `P'(q|R) < P(q|R)`.
* `Skeleton.recharge_chart_single` — when `R` has one production, both outputs are `1`.
* `Skeleton.recharge_chargedLfp_le` — `Γ̄′ ≤ Γ̄` at every rule and through every
  production.
* `Skeleton.recharge_chargedLfp_lt_iff` — `Γ̄′(T) < Γ̄(T)` exactly when `T` reaches
  `R` (`R` itself included), and `Γ̄′(T) = Γ̄(T)` otherwise.
* `Skeleton.recharge_prodChargeFun_lt_iff` — `Γ̄′(q) < Γ̄(q)` exactly at `p` and at the
  productions referencing a rule that reaches `R`.
* `Skeleton.recharge_ratio_min` — `θ(R) < θ(T)` at every rule `T ≠ R`, and
  `θ(R)·Γ̄(q) < Γ̄′(q)` at every production `q ≠ p`;
  `Skeleton.recharge_ratio_lt_prodChargeFun_div` states the second clause as
  `θ(R) < η(q)`.
* `Skeleton.recharge_prodChargeFun_div_lt` — when `R` has at least two productions,
  `η(p) < θ(R)`.
* `Skeleton.recharge_chart_div` — `P'(q|R)/P(q|R) = θ(R)/η(q)` at every production of `R`.
* `Skeleton.mul_chargedLfp_lt_of_prodChargeFun` — the comparison everything runs
  on: at one share vector and two positive charges, if every production of a rule `T` has
  `c·Γ̄₁(q) ≤ Γ̄₂(q)`,
  strictly at one, then `c·Γ̄₁(T) < Γ̄₂(T)`.
* `Skeleton.mul_chargedLfp_lt_of_shareRow` — the same comparison at one charge and two
  share vectors whose rows agree at `T`.
* `Skeleton.chart_eq_one_of_n_eq_one` — at a positive charge and positive unnormalised shares
  on a productive skeleton, the chart of a rule with a single production is `1` there.
* `ProductionChargeMonotonicityWitness.selfPair_formula`,
  `ProductionChargeMonotonicityWitness.selfPair_values`,
  `ProductionChargeMonotonicityWitness.selfPair_bound` — on `R → ⟨S⟩ | ⟨R⟩⟨R⟩`, `S → ε` at charge
  `a` on `R → ⟨R⟩⟨R⟩` and `1` elsewhere, equal shares: the closed forms
  `Γ̄(R) = ((6 − a) + √((a+2)(a+18)))/4`, `P(p|R) = Γ̄(R)/(2(a + 2Γ̄(R)))`, two exact points, and
  `P(p|R) < 1/4` for every `a > 0` with `P(p|R) → 1/4`, `Γ̄(R) → 3` as `a ↓ 0`.

## Modeling decisions

* **The re-charge is a second charge.** The lowered charge is given as a charge `γ'` equal to `γ`
  off one production `p` with `0 < γ'(p) < γ(p)`; nothing else moves, and the shares are held.
  It is the multiplicative re-charge `γ·e^h` with `h(p) = ln(γ'(p)/γ(p))` and `h = 0` elsewhere.
  Its positivity is derived, not assumed.
* **The pricing is the from-zero solve.** `Γ̄` is `chargedLfp`, `Γ̄(p)` is
  `prodChargeFun` at it, and `P` is `chart`, the pricing output at that solution; the
  probabilities are an output of the
  charges and shares, never edited.
* **Finite comparison, no derivative.** The proofs compare the fixed-point equations
  `Γ̄(T) = n_T / Σ_q m_q/Γ̄(q)` at the two charges: the weighted harmonic mean rises strictly when
  every production charge rises by a factor, strictly at one. The minimum of `θ` over the finite
  rule set is attained, and the cushion `γ(q) > 0` puts every production other than `p` strictly
  above it.
* **Reachability** is `Skeleton.Reach`, reflexive (`R` reaches itself).
* **The witness** is a witness grammar `ProductionChargeMonotonicityWitness.selfPair` with charge
  `ProductionChargeMonotonicityWitness.selfPairCharge a`; it shows that the pricing output of
  `R → ⟨R⟩⟨R⟩` stays below `1/4`, at equal shares, at every charge `a > 0` and tends to `1/4` as
  `a ↓ 0` (`selfPair_bound`).

## Scope

* The general results assume every rule productive, a charge positive on
  every production and a share vector; an admissible grammar meets all three. Nothing is assumed on
  the grammar's shape (acyclic or cyclic, linear or branching), the references of `p`, or the size
  of `γ(p) − γ'(p)`.
* One production is re-charged at a time; re-charging several productions at once is not covered.
* Nothing is claimed about the pricing output of rules other than `R`.
* The witness results hold for that one grammar and charge family only.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-- **A weighted harmonic mean rises with its production charges.** If every production charge `v i`
is at least `c` times the production charge `u i`, strictly at one index, then `n / Σ m/v` exceeds
`c` times `n / Σ m/u`, for positive `n`, `c`, weights `m` and production charges `u`. -/
theorem mul_div_sum_div_lt {ι : Type*} [Fintype ι] {n c : ℝ} {m u v : ι → ℝ} (hn : 0 < n)
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hu : ∀ i, 0 < u i) (hle : ∀ i, c * u i ≤ v i)
    (hlt : ∃ i, c * u i < v i) : c * (n / ∑ i, m i / u i) < n / ∑ i, m i / v i := by
  obtain ⟨i₀, hi₀⟩ := hlt
  have hcu : ∀ i, 0 < c * u i := fun i => mul_pos hc (hu i)
  have hv : ∀ i, 0 < v i := fun i => (hcu i).trans_le (hle i)
  have hSv : 0 < ∑ i, m i / v i :=
    Finset.sum_pos (fun i _ => div_pos (hm i) (hv i)) ⟨i₀, Finset.mem_univ _⟩
  have hsum : ∑ i, m i / v i < ∑ i, m i / (c * u i) :=
    Finset.sum_lt_sum (fun i _ => div_le_div_of_nonneg_left (hm i).le (hcu i) (hle i))
      ⟨i₀, Finset.mem_univ _, div_lt_div_of_pos_left (hm i₀) (hcu i₀) hi₀⟩
  have heq : ∑ i, m i / (c * u i) = (∑ i, m i / u i) / c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [heq] at hsum
  have hSu : 0 < ∑ i, m i / u i := by
    have := hSv.trans hsum
    exact (div_pos_iff_of_pos_right hc).mp this
  calc c * (n / ∑ i, m i / u i) = n / ((∑ i, m i / u i) / c) := by field_simp
    _ < n / ∑ i, m i / v i := div_lt_div_of_pos_left hn hSv hsum

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Two charges, one share vector: a strict scaled comparison of the solved charges.** On a
productive skeleton, at positive charges `γ₁`, `γ₂` and a share vector `m`, if at a
rule `T` the solved charge through every production at `γ₂` is at least `c > 0` times the solved
charge through it at `γ₁`, strictly at one production, then `c·Γ̄₁(T) < Γ̄₂(T)`. -/
theorem mul_chargedLfp_lt_of_prodChargeFun (hpr : G.Productive)
    {γ₁ γ₂ m : G.ProdFun} (hγ₁ : G.IsPositiveCharge γ₁) (hγ₂ : G.IsPositiveCharge γ₂)
    (hm : G.IsShareVector m) {c : ℝ} (hc : 0 < c) (T : V)
    (hle : ∀ q : G.Production T, c * G.prodChargeFun γ₁ (G.chargedLfp γ₁ m) T q ≤
      G.prodChargeFun γ₂ (G.chargedLfp γ₂ m) T q)
    (hlt : ∃ q : G.Production T, c * G.prodChargeFun γ₁ (G.chargedLfp γ₁ m) T q <
      G.prodChargeFun γ₂ (G.chargedLfp γ₂ m) T q) :
    c * G.chargedLfp γ₁ m T < G.chargedLfp γ₂ m T := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ₁ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ₁ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ₂ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ₂ hm.1 hpr)
  rw [h₁.harmonic T, h₂.harmonic T]
  have hn : (0 : ℝ) < G.n T := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero T)
  exact mul_div_sum_div_lt hn hc (fun q => hm.1 T q) (fun q =>
      h₁.prodSolvedCharge_pos T q) hle hlt


/-- **A rule with one production prices it at probability one.** On a productive skeleton, at a
positive charge and positive unnormalised shares, the chart of a rule with exactly one production is
`1` there. -/
theorem chart_eq_one_of_n_eq_one (hpr : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {R : V} (h1 : G.n R = 1)
    (p : G.Production R) : G.chart γ m R p = 1 := by
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hpr)
  have hall : ∀ q : G.Production R, q = p := fun q =>
    Fintype.card_le_one_iff.mp (le_of_eq h1) q p
  have hsum := hP.2 R
  rw [Fintype.sum_eq_single p (fun q hq => absurd (hall q) hq)] at hsum
  rw [chart_eq]
  exact hsum

/-! ### One production re-charged downwards -/

section Recharge

variable {γ γ' m : G.ProdFun} {R : V} {p : G.Production R}

/-- A charge lowered at one production `p` and held elsewhere is pointwise at most the old
charge. -/
theorem recharge_le
    (hoff : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ → γ' T q = γ T q)
    (hplt : γ' R p < γ R p) (T : V) (q : G.Production T) : γ' T q ≤ γ T q := by
  by_cases h : (⟨T, q⟩ : (T : V) × G.Production T) = ⟨R, p⟩
  · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    cases h2
    exact hplt.le
  · exact (hoff T q h).le

/-- A charge positive everywhere, lowered at one production `p` to a positive value and held
elsewhere, stays positive. -/
theorem isPositiveCharge_recharge (hγ : G.IsPositiveCharge γ)
    (hoff : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ → γ' T q = γ T q)
    (hp0 : 0 < γ' R p) : G.IsPositiveCharge γ' := by
  intro T q
  by_cases h : (⟨T, q⟩ : (T : V) × G.Production T) = ⟨R, p⟩
  · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    cases h2
    exact hp0
  · rw [hoff T q h]
    exact hγ T q

variable (hpr : G.Productive) (hγ : G.IsPositiveCharge γ)
  (hm : G.IsShareVector m)
  (hoff : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ → γ' T q = γ T q)
  (hp0 : 0 < γ' R p) (hplt : γ' R p < γ R p)
include hpr hγ hm hoff hp0 hplt

/-- **The solved charges fall under a re-charge.** On a productive skeleton, at a positive charge
`γ` and a share vector `m`, lowering the charge of one production to a positive value and keeping
every other charge lowers (weakly) the solved charge at every rule and through every production. -/
theorem recharge_chargedLfp_le :
    (∀ T, G.chargedLfp γ' m T ≤ G.chargedLfp γ m T) ∧
    ∀ T (q : G.Production T),
      G.prodChargeFun γ' (G.chargedLfp γ' m) T q
          ≤ G.prodChargeFun γ (G.chargedLfp γ m) T q := by
  have hW : ∀ T, G.chargedLfp γ' m T ≤ G.chargedLfp γ m T :=
    SolveSensitivity.chargedLfp_mono_charge hpr (isPositiveCharge_recharge hγ hoff hp0) hγ
      hm.1 (recharge_le hoff hplt)
  refine ⟨hW, fun T q => ?_⟩
  rw [prodChargeFun_apply, prodChargeFun_apply]
  gcongr with S
  · exact recharge_le hoff hplt T q
  · exact hW S


/-- At the re-charged production the solved charge through it falls strictly. Here `G` is
productive, `γ` a positive charge, `m` a share vector, and `γ'` is `γ` with the charge of one
production `p` of `R` lowered to a positive value. -/
theorem recharge_prodChargeFun_lt_self :
    G.prodChargeFun γ' (G.chargedLfp γ' m) R p
        < G.prodChargeFun γ (G.chargedLfp γ m) R p := by
  have hW := (recharge_chargedLfp_le hpr hγ hm hoff hp0 hplt).1
  rw [prodChargeFun_apply, prodChargeFun_apply]
  refine add_lt_add_of_lt_of_le hplt (Finset.sum_le_sum fun S _ => ?_)
  exact mul_le_mul_of_nonneg_left (hW S) (Nat.cast_nonneg _)

/-- **The re-charged rule's solved charge falls strictly.** Here `G` is productive, `γ` a positive
charge, `m` a share vector, and `γ'` agrees with `γ` off the production `p`, where it is strictly
smaller and still positive. -/
theorem recharge_chargedLfp_lt_self : G.chargedLfp γ' m R
    < G.chargedLfp γ m R := by
  have h :=
      mul_chargedLfp_lt_of_prodChargeFun hpr (isPositiveCharge_recharge hγ
          hoff hp0) hγ
    hm one_pos R (fun q => by
      rw [one_mul]; exact (recharge_chargedLfp_le hpr hγ hm hoff hp0 hplt).2 R q)
    ⟨p, by rw [one_mul]; exact recharge_prodChargeFun_lt_self hpr hγ hm hoff hp0 hplt⟩
  rwa [one_mul] at h

/-- **The proportional fall is largest at the re-charged rule, and only there.** With `θ(T) =
Γ̄′(T)/Γ̄(T)`: `θ(R) < θ(T)` at every other rule `T`, and every production `q` other than `p` has
`θ(R)·Γ̄(q) < Γ̄′(q)`. Here `G` is productive, `γ` is a positive charge, `m` is a share vector and
`γ'` agrees with `γ` except at the production `p` of `R`, where it is lower and still positive. -/
theorem recharge_ratio_min :
    (∀ T, T ≠ R → G.chargedLfp γ' m R / G.chargedLfp γ m R <
      G.chargedLfp γ' m T / G.chargedLfp γ m T) ∧
    ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ →
      G.chargedLfp γ' m R / G.chargedLfp γ m R
          * G.prodChargeFun γ (G.chargedLfp γ m) T q <
        G.prodChargeFun γ' (G.chargedLfp γ' m) T q := by
  have hγ' := isPositiveCharge_recharge hγ hoff hp0
  have hWpos : ∀ T, 0 < G.chargedLfp γ m T := chargedLfp_pos_of_fixedPoint hγ
    hm.isClosedShare (ChargedLfp.isNonnegFixedPoint_chargedLfp
        hγ hm.1 hpr)
  have hW'pos : ∀ T, 0 < G.chargedLfp γ' m T :=
      chargedLfp_pos_of_fixedPoint hγ'
    hm.isClosedShare (ChargedLfp.isNonnegFixedPoint_chargedLfp
        hγ' hm.1 hpr)
  have : Nonempty V := ⟨R⟩
  obtain ⟨T₀, hT₀⟩ := Finite.exists_min fun T =>
      G.chargedLfp γ' m T / G.chargedLfp γ m T
  set θ₀ := G.chargedLfp γ' m T₀ / G.chargedLfp γ m T₀ with hθ₀
  have hθ₀pos : 0 < θ₀ := div_pos (hW'pos T₀) (hWpos T₀)
  have hθR : G.chargedLfp γ' m R / G.chargedLfp γ m R < 1 :=
    (div_lt_one (hWpos R)).2 (recharge_chargedLfp_lt_self hpr hγ hm hoff hp0 hplt)
  have hθ₀1 : θ₀ < 1 := (hT₀ R).trans_lt hθR
  have hB : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ →
      θ₀ * G.prodChargeFun γ (G.chargedLfp γ m) T q
          < G.prodChargeFun γ' (G.chargedLfp γ' m) T q := by
    intro T q hq
    have hsum : ∑ S, θ₀ * ((G.mult T q S : ℝ) * G.chargedLfp γ m S) ≤
        ∑ S, (G.mult T q S : ℝ) * G.chargedLfp γ' m S := by
      refine Finset.sum_le_sum fun S _ => ?_
      have h1 : θ₀ * G.chargedLfp γ m S ≤ G.chargedLfp γ' m S :=
        (le_div_iff₀ (hWpos S)).1 (hT₀ S)
      nlinarith [(Nat.cast_nonneg (G.mult T q S) : (0 : ℝ) ≤ _)]
    have hγlt : θ₀ * γ T q < γ T q := mul_lt_of_lt_one_left (hγ T q) hθ₀1
    rw [prodChargeFun_apply, prodChargeFun_apply, hoff T q hq, mul_add, Finset.mul_sum]
    linarith
  have hC : ∀ T, T ≠ R → θ₀ < G.chargedLfp γ' m T / G.chargedLfp γ m T := by
    intro T hT
    have hne : ∀ q : G.Production T, (⟨T, q⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ :=
      fun q h => hT (Sigma.mk.inj_iff.mp h).1
    have : Nonempty (G.Production T) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero T))
    obtain ⟨q₀⟩ := this
    have h := mul_chargedLfp_lt_of_prodChargeFun hpr hγ hγ' hm hθ₀pos T
      (fun q => (hB T q (hne q)).le) ⟨q₀, hB T q₀ (hne q₀)⟩
    exact (lt_div_iff₀ (hWpos T)).2 h
  have hR : T₀ = R := by
    by_contra h
    exact lt_irrefl _ (hC T₀ h)
  subst hR
  exact ⟨hC, hB⟩

omit hplt in
/-- **The ratio of pricing outputs.** At the re-charged rule `R`, the ratio `P'(q|R)/P(q|R)` of the
pricing outputs is `θ(R)/η(q)`, with `θ(T) = Γ̄′(T)/Γ̄(T)` and `η(q) = Γ̄′(q)/Γ̄(q)`. Here `G` is
productive, `γ` is a positive charge, `m` is a share vector and `γ'` differs from `γ` only at the
production `p` of `R`, where it is still positive. -/
theorem recharge_chart_div (q : G.Production R) :
    G.chart γ' m R q / G.chart γ m R q =
      (G.chargedLfp γ' m R / G.chargedLfp γ m R) /
        (G.prodChargeFun γ' (G.chargedLfp γ' m) R q
            / G.prodChargeFun γ (G.chargedLfp γ m) R q) := by
  have hγ' := isPositiveCharge_recharge hγ hoff hp0
  have hWpos := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr) R
  have hW'pos := chargedLfp_pos_of_fixedPoint hγ' hm.isClosedShare
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm.1 hpr) R
  have hw := G.prodChargeFun_pos_of_nonneg hγ (fun S =>
      (chargedLfp_pos_of_fixedPoint hγ
    hm.isClosedShare (ChargedLfp.isNonnegFixedPoint_chargedLfp
        hγ hm.1 hpr) S).le) R q
  have hw' := G.prodChargeFun_pos_of_nonneg hγ' (fun S =>
      (chargedLfp_pos_of_fixedPoint hγ'
    hm.isClosedShare (ChargedLfp.isNonnegFixedPoint_chargedLfp
        hγ' hm.1 hpr) S).le) R q
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hmq := hm.1 R q
  simp only [chart_eq, pricingOutput_apply]
  change m R q * _ / (_ * G.prodChargeFun γ' _ R q) / (m R q * _ / (_
      * G.prodChargeFun γ _ R q)) = _
  field_simp

/-- Every production other than the re-charged one falls proportionally less than the re-charged
rule: `θ(R) < η(q)` for `q ≠ p`, with `θ(T) = Γ̄′(T)/Γ̄(T)` and `η(q) = Γ̄′(q)/Γ̄(q)`. Here `G` is
productive, `γ` is a positive charge, `m` is a share vector and `γ'` agrees with `γ` except at the
production `p` of `R`, where it is lower and still positive. -/
theorem recharge_ratio_lt_prodChargeFun_div (T : V) (q : G.Production T)
    (hq : (⟨T, q⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩) :
    G.chargedLfp γ' m R / G.chargedLfp γ m R <
      G.prodChargeFun γ' (G.chargedLfp γ' m) T q
          / G.prodChargeFun γ (G.chargedLfp γ m) T q := by
  have hw := G.prodChargeFun_pos_of_nonneg hγ (fun S =>
      (chargedLfp_pos_of_fixedPoint hγ
    hm.isClosedShare (ChargedLfp.isNonnegFixedPoint_chargedLfp
        hγ hm.1 hpr) S).le) T q
  exact (lt_div_iff₀ hw).2 ((recharge_ratio_min hpr hγ hm hoff hp0 hplt).2 T q hq)

/-- **The re-charged production falls proportionally more than its rule** when the rule has a rival:
`η(p) < θ(R)` when `n_R ≥ 2`. Here `G` is productive, `γ` is a positive charge, `m` is a share
vector and `γ'` agrees with `γ` except at the production `p` of `R`, where it is lower and still
positive. -/
theorem recharge_prodChargeFun_div_lt (h2 : 2 ≤ G.n R) :
    G.prodChargeFun γ' (G.chargedLfp γ' m) R p
        / G.prodChargeFun γ (G.chargedLfp γ m) R p <
      G.chargedLfp γ' m R / G.chargedLfp γ m R := by
  have hγ' := isPositiveCharge_recharge hγ hoff hp0
  have hWpos := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr) R
  have hW'pos := chargedLfp_pos_of_fixedPoint hγ' hm.isClosedShare
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm.1 hpr) R
  have hw := G.prodChargeFun_pos_of_nonneg hγ (fun S =>
      (chargedLfp_pos_of_fixedPoint hγ
    hm.isClosedShare (ChargedLfp.isNonnegFixedPoint_chargedLfp
        hγ hm.1 hpr) S).le) R p
  obtain ⟨q, hq⟩ := Fintype.exists_ne_of_one_lt_card (lt_of_lt_of_le one_lt_two h2) p
  have hqp : (⟨R, q⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ :=
    fun h => hq (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hcore := (recharge_ratio_min hpr hγ hm hoff hp0 hplt).2
  by_contra hcon
  have hle : G.chargedLfp γ' m R / G.chargedLfp γ m R
      * G.prodChargeFun γ (G.chargedLfp γ m) R p ≤
      G.prodChargeFun γ' (G.chargedLfp γ' m) R p := (le_div_iff₀ hw).1 (not_lt.1 hcon)
  have h :=
      mul_chargedLfp_lt_of_prodChargeFun hpr hγ hγ' hm (div_pos hW'pos hWpos) R
    (fun r => by
      by_cases hr : r = p
      · subst hr; exact hle
      · exact (hcore R r fun h => hr (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).le)
    ⟨q, hcore R q hqp⟩
  rw [div_mul_cancel₀ _ hWpos.ne'] at h
  exact lt_irrefl _ h

/-- **Monotonicity in its own charge.** When the re-charged rule has at least two productions,
lowering the charge of `p` strictly raises its pricing output `P(p|R)`. Here `G` is productive, `γ`
is a positive charge, `m` is a share vector and `γ'` differs from `γ` only at `p`, where it is still
positive. -/
theorem recharge_chart_lt (h2 : 2 ≤ G.n R) : G.chart γ m R p < G.chart γ' m R p := by
  have hγ' := isPositiveCharge_recharge hγ hoff hp0
  have hP := (isShareAccounted_prodChargeFun G hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr))
  have hP' := (isShareAccounted_prodChargeFun G hγ' hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm.1 hpr))
  have hchart : 0 < G.chart γ m R p := by
    have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
    rw [chart_eq, pricingOutput_apply]
    exact div_pos (mul_pos (hm.1 R p) (hP.solvedCharge_pos R)) (mul_pos hn
        (hP.prodSolvedCharge_pos R p))
  have hr := recharge_chart_div hpr hγ hm hoff hp0 p
  have hlt := recharge_prodChargeFun_div_lt hpr hγ hm hoff hp0 hplt h2
  have heta : 0 < G.prodChargeFun γ' (G.chargedLfp γ' m) R p /
      G.prodChargeFun γ (G.chargedLfp γ m) R p :=
    div_pos (hP'.prodSolvedCharge_pos R p) (hP.prodSolvedCharge_pos R p)
  have h1 : 1 < G.chart γ' m R p / G.chart γ m R p := by
    rw [hr]; exact (one_lt_div heta).2 hlt
  exact (one_lt_div hchart).1 h1

/-- **Every rival loses.** Lowering the charge of `p` strictly lowers the pricing output of every
other production of its rule. Here `G` is productive, `γ` is a positive charge, `m` is a share
vector and `γ'` differs from `γ` only at `p`, where it is still positive. -/
theorem recharge_chart_rival_lt (q : G.Production R) (hq : q ≠ p) :
    G.chart γ' m R q < G.chart γ m R q := by
  have hγ' := isPositiveCharge_recharge hγ hoff hp0
  have hP := (isShareAccounted_prodChargeFun G hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr))
  have hchart : 0 < G.chart γ m R q := by
    have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
    rw [chart_eq, pricingOutput_apply]
    exact div_pos (mul_pos (hm.1 R q) (hP.solvedCharge_pos R)) (mul_pos hn
        (hP.prodSolvedCharge_pos R q))
  have hr := recharge_chart_div hpr hγ hm hoff hp0 q
  have hlt := recharge_ratio_lt_prodChargeFun_div hpr hγ hm hoff hp0 hplt R q
    (fun h => hq (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  have hθ : 0 < G.chargedLfp γ' m R / G.chargedLfp γ m R :=
    div_pos ((isShareAccounted_prodChargeFun G hγ' hm
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm.1
          hpr)).solvedCharge_pos R)
      (hP.solvedCharge_pos R)
  have h1 : G.chart γ' m R q / G.chart γ m R q < 1 := by
    rw [hr]; exact (div_lt_one (hθ.trans hlt)).2 hlt
  exact (div_lt_one hchart).1 h1

omit hplt in
/-- **One production, no change.** When the re-charged rule has a single production, its pricing
output is `1` at both charges. Here `G` is productive, `γ` a positive charge, `m` a share vector,
and `γ'` agrees with `γ` off the production `p`, where it is positive. -/
theorem recharge_chart_single (h1 : G.n R = 1) :
    G.chart γ' m R p = 1 ∧ G.chart γ m R p = 1 :=
  ⟨chart_eq_one_of_n_eq_one hpr (isPositiveCharge_recharge hγ hoff hp0) hm.1 h1 p,
    chart_eq_one_of_n_eq_one hpr hγ hm.1 h1 p⟩

omit hpr hγ hm hp0 hplt in
/-- **Rules that cannot reach the re-charged rule keep their solved charge.** Here the two charges
agree at every production other than one production of the re-charged rule, and the shares are the
same. -/
theorem recharge_chargedLfp_eq_of_not_reach (T : V) (hT : ¬ G.Reach T R) :
    G.chargedLfp γ' m T = G.chargedLfp γ m T := by
  refine chargedLfp_congr_reach (fun U hU q => ?_) (fun _ _ _ => rfl)
  refine hoff U q fun h => hT ?_
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp h
  exact hU

/-- A production referencing a rule whose solved charge falls strictly has a strictly smaller solved
charge through it after the re-charge. Here the skeleton is productive, the charge is positive, `m`
is a share vector and the re-charge lowers the charge of one production (`0 < γ′(p) < γ(p)`). -/
theorem recharge_prodChargeFun_lt_of_mult (T : V) (q : G.Production T) {U : V} (hU :
    G.mult T q U ≠ 0)
    (hlt : G.chargedLfp γ' m U < G.chargedLfp γ m U) :
    G.prodChargeFun γ' (G.chargedLfp γ' m) T q
        < G.prodChargeFun γ (G.chargedLfp γ m) T q := by
  have hW := (recharge_chargedLfp_le hpr hγ hm hoff hp0 hplt).1
  rw [prodChargeFun_apply, prodChargeFun_apply]
  refine add_lt_add_of_le_of_lt (recharge_le hoff hplt T q) (Finset.sum_lt_sum
    (fun S _ => mul_le_mul_of_nonneg_left (hW S) (Nat.cast_nonneg _))
    ⟨U, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt ?_⟩)
  exact_mod_cast Nat.pos_of_ne_zero hU

/-- **Rules reaching the re-charged rule lose solved charge strictly.** Here `G` is productive, `γ`
a positive charge, `m` a share vector, and `γ'` is `γ` with the charge of one production `p` of `R`
lowered to a positive value. -/
theorem recharge_chargedLfp_lt_of_reach (T : V) (hT : G.Reach T R) :
    G.chargedLfp γ' m T < G.chargedLfp γ m T := by
  have hγ' := isPositiveCharge_recharge hγ hoff hp0
  have step : ∀ T U : V, Condensation.Refs G T U →
      G.chargedLfp γ' m U < G.chargedLfp γ m U → G.chargedLfp γ' m T
          < G.chargedLfp γ m T := by
    rintro T U ⟨q, hq⟩ hU
    have h :=
        mul_chargedLfp_lt_of_prodChargeFun hpr hγ' hγ hm one_pos T (fun r => by
        rw [one_mul]; exact (recharge_chargedLfp_le hpr hγ hm hoff hp0 hplt).2 T r)
      ⟨q, by
        rw [one_mul]; exact recharge_prodChargeFun_lt_of_mult hpr hγ hm hoff hp0
            hplt T q hq hU⟩
    rwa [one_mul] at h
  have hR := recharge_chargedLfp_lt_self hpr hγ hm hoff hp0 hplt
  rcases (G.reach_iff_eq_or_reach).1 hT with h | h
  · subst h; exact hR
  · clear hT
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact step _ _ h hR
    | head h _ ih => exact step _ _ h ih

/-- **Where the rule solved charges fall.** `Γ̄′(T) < Γ̄(T)` exactly when `T` reaches the re-charged
rule (itself included), and `Γ̄′(T) = Γ̄(T)` otherwise; on a productive skeleton, at a positive
charge and a share vector, with the charge of one production lowered (`0 < γ′(p) < γ(p)`) and every
other kept. Here `Γ̄` and `Γ̄′` are the solved charges before and after the change, and the
production is one of the re-charged rule. -/
theorem recharge_chargedLfp_lt_iff (T : V) :
    (G.chargedLfp γ' m T < G.chargedLfp γ m T ↔ G.Reach T R) ∧
      (¬ G.Reach T R → G.chargedLfp γ' m T = G.chargedLfp γ m T) := by
  refine ⟨⟨fun h => ?_, recharge_chargedLfp_lt_of_reach hpr hγ hm hoff hp0 hplt T⟩,
    recharge_chargedLfp_eq_of_not_reach hoff T⟩
  by_contra hT
  rw [recharge_chargedLfp_eq_of_not_reach hoff T hT] at h
  exact lt_irrefl _ h

/-- **Where the solved charges through the productions fall.** `Γ̄′(q) < Γ̄(q)` exactly at the
re-charged production and at the productions referencing a rule that reaches the re-charged rule.
Here `G` is productive, `γ` a positive charge, `m` a share vector, and `γ'` is `γ` with the charge
of one production `p` of `R` lowered to a positive value. `Γ̄` and `Γ̄′` are the solved charges
through the productions at `γ` and at `γ'`. -/
theorem recharge_prodChargeFun_lt_iff (T : V) (q : G.Production T) :
    G.prodChargeFun γ' (G.chargedLfp γ' m) T q
        < G.prodChargeFun γ (G.chargedLfp γ m) T q ↔
      ((⟨T, q⟩ : (T : V) × G.Production T) = ⟨R, p⟩ ∨ ∃ U, G.mult T q U ≠ 0 ∧ G.Reach U R) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hcon
    simp only [not_or, not_exists, not_and] at hcon
    obtain ⟨hne, hU⟩ := hcon
    have heq : G.prodChargeFun γ' (G.chargedLfp γ' m) T q =
        G.prodChargeFun γ (G.chargedLfp γ m) T q := by
      rw [prodChargeFun_apply, prodChargeFun_apply, hoff T q hne]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : G.mult T q S = 0
      · simp [hS]
      · rw [recharge_chargedLfp_eq_of_not_reach hoff S (hU S hS)]
    exact lt_irrefl _ (heq ▸ h)
  · rcases h with h | ⟨U, hU, hreach⟩
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
      cases h2
      exact recharge_prodChargeFun_lt_self hpr hγ hm hoff hp0 hplt
    · exact recharge_prodChargeFun_lt_of_mult hpr hγ hm hoff hp0 hplt T q hU
        (recharge_chargedLfp_lt_of_reach hpr hγ hm hoff hp0 hplt U hreach)

end Recharge

end Skeleton

/-! ### Witness: the gain is bounded -/

namespace ProductionChargeMonotonicityWitness

open Skeleton Filter Topology

/-- **The self-pair skeleton** `R → ⟨S⟩ | ⟨R⟩⟨R⟩`, `S → ε` on `Fin 2`: rule `0` is `R`, whose
production `0` references `S` once and production `1` references `R` twice; rule `1` is `S`,
with one terminal production. -/
abbrev selfPair : Skeleton (Fin 2) where
  Production := fun R => Fin (if R = 0 then 2 else 1)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 ∧ p.val = 0 ∧ S = 1 then 1
    else if R = 0 ∧ p.val = 1 ∧ S = 0 then 2
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **The witness charge** on the self-pair: `a` on the self-referencing production `R → ⟨R⟩⟨R⟩` and
`1` on the other two. -/
noncomputable abbrev selfPairCharge (a : ℝ) : selfPair.ProdFun :=
  fun R p => if R = 0 ∧ p.val = 1 then a else 1

/-- Production counts of the self-pair. -/
theorem selfPair_n (R : Fin 2) : selfPair.n R = if R = 0 then 2 else 1 := by
  simp [Skeleton.n]

/-- The production charge of `R → ⟨S⟩` in the self-pair. -/
theorem prodCharge_zero_zero (γ : selfPair.ProdFun) (x : Fin 2 → ℝ) :
    selfPair.prodCharge γ x (R := 0) (0 : Fin 2) = γ 0 (0 : Fin 2) + x 1 := by
  simp [prodCharge]

/-- The production charge of `R → ⟨R⟩⟨R⟩` in the self-pair. -/
theorem prodCharge_zero_one (γ : selfPair.ProdFun) (x : Fin 2 → ℝ) :
    selfPair.prodCharge γ x (R := 0) (1 : Fin 2) = γ 0 (1 : Fin 2) + 2 * x 0 := by
  simp [prodCharge]

/-- The production charge of the terminal production of `S` in the self-pair. -/
theorem prodCharge_one (γ : selfPair.ProdFun) (x : Fin 2 → ℝ) (q : selfPair.Production 1) :
    selfPair.prodCharge γ x q = γ 1 q := by
  simp [prodCharge]

/-- The charged operator of the self-pair at `R` and equal shares. -/
theorem chargedPhiAtShares_zero (γ : selfPair.ProdFun) (x : Fin 2 → ℝ) :
    selfPair.chargedPhiAtShares γ selfPair.equalShares x 0 =
      2 / ((γ 0 (0 : Fin 2) + x 1)⁻¹ + (γ 0 (1 : Fin 2) + 2 * x 0)⁻¹) := by
  rw [chargedPhiAtShares, selfPair_n]
  simp only [equalShares, unitCharge, one_mul]
  change ((2 : ℕ) : ℝ) / ∑ q : Fin 2, (selfPair.prodCharge γ x (R := 0) q)⁻¹ = _
  rw [Fin.sum_univ_two, prodCharge_zero_zero, prodCharge_zero_one]
  norm_num

/-- The charged operator of the self-pair at `S` and equal shares. -/
theorem chargedPhiAtShares_one (γ : selfPair.ProdFun) (x : Fin 2 → ℝ) :
    selfPair.chargedPhiAtShares γ selfPair.equalShares x 1 = 1 / (γ 1 (0 : Fin 1))⁻¹ := by
  rw [chargedPhiAtShares, selfPair_n]
  simp only [equalShares, unitCharge, one_mul]
  change ((1 : ℕ) : ℝ) / ∑ q : Fin 1, (selfPair.prodCharge γ x (R := 1) q)⁻¹ = _
  rw [Fin.sum_univ_one, prodCharge_one]
  norm_num

/-- Every rule of the self-pair is productive. -/
theorem selfPair_productive : selfPair.Productive := by
  have h1 : selfPair.IsProductive 1 :=
    IsProductive.step (R := 1) (0 : Fin 1) fun S hS => absurd (by simp) hS
  intro R
  fin_cases R
  · exact IsProductive.step (R := 0) (0 : Fin 2) fun S hS => by
      fin_cases S
      · exact absurd (by simp) hS
      · exact h1
  · exact h1

/-- Every rule of the self-pair is reachable from `R`. -/
theorem selfPair_isPreconditioned : selfPair.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact reach_of_reach_of_mult_ne_zero selfPair (R := 0) CountFlow.UsedReaches.refl (0 : Fin 2)
      (by simp)

/-- The witness charge on the self-pair is positive when `a` is. -/
theorem selfPairCharge_pos {a : ℝ} (ha : 0 < a) :
    selfPair.IsPositiveCharge (selfPairCharge a) := fun R p => by
  by_cases h : R = 0 ∧ (p : ℕ) = 1
  · rw [show selfPairCharge a R p = a from if_pos h]; exact ha
  · rw [show selfPairCharge a R p = 1 from if_neg h]; exact one_pos

/-- The self-pair is an admissible grammar at `R` and the witness charge, for `a > 0`. -/
theorem selfPair_isAdmissibleGrammar {a : ℝ} (ha : 0 < a) :
    selfPair.IsAdmissibleGrammar 0 (selfPairCharge a) where
  preconditioned := selfPair_isPreconditioned
  productive := selfPair_productive
  activeCharge := fun R _ p => selfPairCharge_pos ha R p

/-- The closed form `((6 − a) + √((a+2)(a+18)))/4` is positive. -/
theorem rootSolvedCharge_pos (a : ℝ) :
    0 < ((6 - a) + Real.sqrt ((a + 2) * (a + 18))) / 4 := by
  have hD : a - 6 < Real.sqrt ((a + 2) * (a + 18)) := by
    rcases lt_or_ge (a - 6) 0 with h | h
    · exact h.trans_le (Real.sqrt_nonneg _)
    · exact (Real.lt_sqrt h).2 (by nlinarith)
  linarith

/-- The closed form `((6 − a) + √((a+2)(a+18)))/4` is a root of `2x² + (a − 6)x − 4a`, for `a > 0`.
-/
theorem rootSolvedCharge_sq (a : ℝ) (ha : 0 < a) :
    2 * (((6 - a) + Real.sqrt ((a + 2) * (a + 18))) / 4) ^ 2 +
      (a - 6) * (((6 - a) + Real.sqrt ((a + 2) * (a + 18))) / 4) - 4 * a = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ (a + 2) * (a + 18) by nlinarith [ha])
  nlinarith

/-- **The solved charges of the self-pair** at the witness charge and equal shares:
`Γ̄(R) = ((6 − a) + √((a+2)(a+18)))/4` and `Γ̄(S) = 1`, for `a > 0`. -/
theorem chargedLfp_selfPair {a : ℝ} (ha : 0 < a) :
    selfPair.chargedLfp (selfPairCharge a) selfPair.equalShares =
      ![((6 - a) + Real.sqrt ((a + 2) * (a + 18))) / 4, 1] := by
  have hX := rootSolvedCharge_pos a
  have hq := rootSolvedCharge_sq a ha
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      (selfPairCharge_pos ha)
    (isShareVector_equalShares (G := selfPair)).1 ⟨Fin.forall_fin_two.2 ⟨hX.le, by simp⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [chargedPhiAtShares_zero]
    simp only [selfPairCharge]
    norm_num
    generalize ((6 - a) + Real.sqrt ((a + 2) * (a + 18))) / 4 = X at hX hq ⊢
    have h1 : 0 < a + 2 * X := by linarith
    field_simp
    nlinarith
  · rw [chargedPhiAtShares_one]
    simp [selfPairCharge]

/-- **The closed forms of the self-pair.** For `a > 0` the self-pair with the witness charge is
admissible at `R`, and at equal shares `Γ̄(S) = 1`, `Γ̄(R → ⟨S⟩) = 2`,
`Γ̄(R) = ((6 − a) + √((a+2)(a+18)))/4`, and the pricing output of `R → ⟨R⟩⟨R⟩` is
`Γ̄(R)/(2(a + 2Γ̄(R)))`. -/
theorem selfPair_formula :
    ∀ a : ℝ, 0 < a →
      selfPair.IsAdmissibleGrammar 0 (selfPairCharge a) ∧
      selfPair.chargedLfp (selfPairCharge a) selfPair.equalShares 1 = 1 ∧
      selfPair.prodChargeFun (selfPairCharge a)
        (selfPair.chargedLfp (selfPairCharge a) selfPair.equalShares) 0
        (0 : Fin 2) = 2 ∧
      selfPair.chargedLfp (selfPairCharge a) selfPair.equalShares 0 =
        ((6 - a) + Real.sqrt ((a + 2) * (a + 18))) / 4 ∧
      selfPair.chart (selfPairCharge a) selfPair.equalShares 0 (1 : Fin 2) =
        selfPair.chargedLfp (selfPairCharge a) selfPair.equalShares 0 /
          (2 * (a + 2 * selfPair.chargedLfp (selfPairCharge a)
            selfPair.equalShares 0)) := by
  intro a ha
  have hW := chargedLfp_selfPair ha
  refine ⟨selfPair_isAdmissibleGrammar ha, by rw [hW]; rfl, ?_, by rw [hW]; rfl, ?_⟩
  · change selfPair.prodCharge _ _ (R := 0) (0 : Fin 2) = 2
    rw [prodCharge_zero_zero, hW]
    simp [selfPairCharge]
    norm_num
  · rw [chart_eq, pricingOutput_apply, selfPair_n]
    rw [prodCharge_zero_one]
    simp [equalShares, unitCharge, selfPairCharge]

/-- **Two exact points** of the self-pair at the witness charge and equal shares, with `P` the
pricing output of `R → ⟨R⟩⟨R⟩`. At `a = 7`: `Γ̄(R) = 7/2`, `P = 1/8`; at `a = 13/6`: `Γ̄(R) = 13/4`,
`P = 3/16`. -/
theorem selfPair_values :
    selfPair.chargedLfp (selfPairCharge 7) selfPair.equalShares 0 = 7 / 2 ∧
    selfPair.chart (selfPairCharge 7) selfPair.equalShares 0 (1 : Fin 2) = 1 / 8 ∧
    selfPair.chargedLfp (selfPairCharge (13 / 6)) selfPair.equalShares 0 =
      13 / 4 ∧
    selfPair.chart (selfPairCharge (13 / 6)) selfPair.equalShares 0 (1 : Fin 2) =
      3 / 16 := by
  obtain ⟨-, -, -, h7, c7⟩ := selfPair_formula 7 (by norm_num)
  obtain ⟨-, -, -, h13, c13⟩ := selfPair_formula (13 / 6) (by norm_num)
  have s7 : Real.sqrt (((7 : ℝ) + 2) * (7 + 18)) = 15 := by
    rw [show ((7 : ℝ) + 2) * (7 + 18) = 15 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have s13 : Real.sqrt (((13 / 6 : ℝ) + 2) * (13 / 6 + 18)) = 55 / 6 := by
    rw [show ((13 / 6 : ℝ) + 2) * (13 / 6 + 18) = (55 / 6) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [s7] at h7
  rw [s13] at h13
  refine ⟨by rw [h7]; norm_num, by rw [c7, h7]; norm_num, by rw [h13]; norm_num,
    by rw [c13, h13]; norm_num⟩

/-- **The pricing output of the self-referencing production stays below one in four.** For every
`a > 0` its pricing output is below `1/4`, and as `a ↓ 0` it tends to `1/4` while `Γ̄(R)` tends to
`3`. Here the grammar is the self-pair, with the witness charge and equal shares. -/
theorem selfPair_bound :
    (∀ a : ℝ, 0 < a →
      selfPair.chart (selfPairCharge a) selfPair.equalShares 0 (1 : Fin 2) < 1 / 4) ∧
    Tendsto (fun a : ℝ =>
        selfPair.chart (selfPairCharge a) selfPair.equalShares 0 (1 : Fin 2))
      (𝓝[>] 0) (𝓝 (1 / 4)) ∧
    Tendsto (fun a : ℝ =>
        selfPair.chargedLfp (selfPairCharge a) selfPair.equalShares 0)
      (𝓝[>] 0) (𝓝 3) := by
  set X : ℝ → ℝ := fun a => ((6 - a) + Real.sqrt ((a + 2) * (a + 18))) / 4 with hXdef
  have hXc : Continuous X := by
    simp only [hXdef]; fun_prop
  have hX0 : X 0 = 3 := by
    simp only [hXdef]
    rw [show ((0 : ℝ) + 2) * (0 + 18) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hW : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      X a = selfPair.chargedLfp (selfPairCharge a) selfPair.equalShares 0 :=
    eventually_nhdsWithin_of_forall fun a ha => ((selfPair_formula a ha).2.2.2.1).symm
  have hC : ∀ᶠ a in 𝓝[>] (0 : ℝ), X a / (2 * (a + 2 * X a)) =
      selfPair.chart (selfPairCharge a) selfPair.equalShares 0 (1 : Fin 2) :=
    eventually_nhdsWithin_of_forall fun a ha => by
      rw [(selfPair_formula a ha).2.2.2.2, (selfPair_formula a ha).2.2.2.1]
  have hXt : Tendsto X (𝓝[>] 0) (𝓝 3) := by
    rw [← hX0]; exact hXc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨fun a ha => ?_, ?_, hXt.congr' hW⟩
  · obtain ⟨-, -, -, hX, hc⟩ := selfPair_formula a ha
    have hp := rootSolvedCharge_pos a
    rw [hc, hX, div_lt_iff₀ (by positivity)]
    linarith
  · refine Tendsto.congr' hC ?_
    have h2 : Tendsto (fun a : ℝ => 2 * (a + 2 * X a)) (𝓝[>] 0) (𝓝 (2 * (0 + 2 * 3))) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add (hXt.const_mul 2)).const_mul 2
    have := hXt.div h2 (by norm_num)
    rw [show (3 : ℝ) / (2 * (0 + 2 * 3)) = 1 / 4 by norm_num] at this
    exact this
end ProductionChargeMonotonicityWitness

/-- **Monotonicity read on the reach.** On a productive skeleton, at positive charges and positive
unnormalised shares, if `γ₁ ≤ γ₂` on every production of every rule reachable from `T`, then the
from-zero solve at `T` is no larger at `γ₁` than at `γ₂`. -/
theorem Skeleton.chargedLfp_le_of_le_on_reach {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hpr : G.Productive) {γ₁ γ₂ m : G.ProdFun}
    (hγ₁ : G.IsPositiveCharge γ₁) (hγ₂ : G.IsPositiveCharge γ₂) (hm : G.IsUnnormalizedShares m) {T :
        V}
    (h : ∀ (U : V), G.Reach T U → ∀ (q : G.Production U), γ₁ U q ≤ γ₂ U q) : G.chargedLfp
        γ₁ m T
    ≤ G.chargedLfp γ₂ m T := by
  classical
  let γh : G.ProdFun := fun U q => if G.Reach T U then γ₁ U q else γ₂ U q
  have hγh : G.IsPositiveCharge γh := fun U q => by
    by_cases hU : G.Reach T U
    · simp only [γh, if_pos hU]; exact hγ₁ U q
    · simp only [γh, if_neg hU]; exact hγ₂ U q
  have hle : ∀ U (q : G.Production U), γh U q ≤ γ₂ U q := fun U q => by
    by_cases hU : G.Reach T U
    · simp only [γh, if_pos hU]; exact h U hU q
    · simp only [γh, if_neg hU]; exact le_rfl
  have hcongr : G.chargedLfp γ₁ m T = G.chargedLfp γh m T :=
    chargedLfp_congr_reach (fun U hU q => by simp only [γh, if_pos hU])
      (fun _ _ _ => rfl)
  rw [hcongr]
  exact SolveSensitivity.chargedLfp_mono_charge hpr hγh hγ₂ hm hle T

/-- **A raised charge below a rule raises its solved charge strictly.** On a productive
skeleton, at positive charges `γ ≤ γ'` and a share vector, if `T` reaches a rule
`U` with a production `q` where `γ(q) < γ'(q)`, then `Γ̄(T) < Γ̄′(T)`. -/
theorem Skeleton.chargedLfp_lt_of_reach_raised {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hpr : G.Productive)
    {γ γ' m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ')
    (hm : G.IsShareVector m) (hup : ∀ (U : V) (q : G.Production U), γ U q ≤ γ' U q) {T U : V}
    (hTU : G.Reach T U) (q : G.Production U) (hq : γ U q < γ' U q) : G.chargedLfp γ m T <
    G.chargedLfp γ' m T := by
  classical
  let γ₀ : G.ProdFun := fun T' q' =>
    if (⟨T', q'⟩ : (T : V) × G.Production T) = ⟨U, q⟩ then γ T' q' else γ' T' q'
  have hγ₀ : G.IsPositiveCharge γ₀ := fun T' q' => by
    by_cases hx : (⟨T', q'⟩ : (T : V) × G.Production T) = ⟨U, q⟩
    · simp only [γ₀, if_pos hx]; exact hγ T' q'
    · simp only [γ₀, if_neg hx]; exact hγ' T' q'
  have hle : ∀ T' (q' : G.Production T'), γ T' q' ≤ γ₀ T' q' := fun T' q' => by
    by_cases hx : (⟨T', q'⟩ : (T : V) × G.Production T) = ⟨U, q⟩
    · simp only [γ₀, if_pos hx]; exact le_rfl
    · simp only [γ₀, if_neg hx]; exact hup T' q'
  have hoff : ∀ T' (q' : G.Production T'), (⟨T', q'⟩ : (T : V) × G.Production T) ≠ ⟨U, q⟩ →
      γ₀ T' q' = γ' T' q' := fun T' q' hx => by simp only [γ₀, if_neg hx]
  have hUq : γ₀ U q = γ U q := by simp only [γ₀, if_pos rfl]
  have hlt := recharge_chargedLfp_lt_of_reach hpr hγ' hm hoff
    (by rw [hUq]; exact hγ U q) (by rw [hUq]; exact hq) T hTU
  exact (SolveSensitivity.chargedLfp_mono_charge hpr hγ hγ₀ hm.1 hle T).trans_lt hlt

/-- **Two share vectors that agree on a row: a strict scaled comparison.** On a productive skeleton,
at a positive charge `γ` and share vectors `m₁`, `m₂` equal on the row of a rule `T`, if every
production of `T` has `c·Γ̄₁(r) ≤ Γ̄₂(r)` for a `c > 0`, strictly at one, then `c·Γ̄₁(T) < Γ̄₂(T)`,
with `Γ̄ᵢ` the pricing at `(γ, mᵢ)`. -/
theorem Skeleton.mul_chargedLfp_lt_of_shareRow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun} (hpr : G.Productive)
    {m₁ m₂ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm₁ : G.IsShareVector m₁)
    (hm₂ : G.IsShareVector m₂) {c : ℝ} (hc : (0 : ℝ) < c) (T : V)
    (hrow : ∀ (r : G.Production T), m₁ T r = m₂ T r)
    (hle : ∀ (r : G.Production T), c * G.prodChargeFun γ (G.chargedLfp γ m₁) T r ≤
      G.prodChargeFun γ (G.chargedLfp γ m₂) T r)
    (hlt : ∃ r, c * G.prodChargeFun γ (G.chargedLfp γ m₁) T r <
      G.prodChargeFun γ (G.chargedLfp γ m₂) T r) :
    c * G.chargedLfp γ m₁ T < G.chargedLfp γ m₂ T := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm₁
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm₁.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ hm₂
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm₂.1 hpr)
  have hs : ∑ r, m₂ T r / G.prodChargeFun γ (G.chargedLfp γ m₂) T r =
      ∑ r, m₁ T r / G.prodChargeFun γ (G.chargedLfp γ m₂) T r :=
    Finset.sum_congr rfl fun r _ => by rw [hrow r]
  rw [h₁.harmonic T, h₂.harmonic T, hs]
  have hn : (0 : ℝ) < G.n T := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero T)
  exact mul_div_sum_div_lt hn hc (fun r => hm₁.1 T r) (fun r => h₁.prodSolvedCharge_pos T r)
    hle hlt

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Skeleton.ComponentStructure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.NegMulLogBounds
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.Diversity.DiversityDecoupling
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# No share vector maximises diversity along a once-referencing cycle

On a productive skeleton, let `C` be a cyclic component, `R` a rule, and `Q₀ → Q₁ → … → Q_k = Q₀` a
cycle of `C` through an entry rule `Q₀` of `C` from `R`, whose chosen production `z(Q_i)` has
exactly one reference occurrence in `C`, namely `Q_{i+1}`. Price the skeleton at the charge of the
Diversity export vector and the share mixture `(1 − t)·π_z + t·𝟙` on the rules of the cycle (`π_z`
putting the whole production count on `z`), the shares of a share vector `m₀` elsewhere. As
`t → 0⁺`:

1. the solved charges diverge on the cycle: the harmonic-mean identity gives
   `1/Γ̄(Q_i) ≤ 1/(γ(z(Q_i)) + Γ̄(Q_{i+1})) + t·K`, and at a rule of least solved charge this
   forces `γ/(Γ̄(γ + Γ̄)) ≤ t·K`;
2. the cycle continuation `P(z(Q_i)|Q_i)` tends to one: the product of these probabilities around
   the cycle telescopes to `Π((1 − t)n + t)/n · Π Γ̄(Q_{i+1})/(γ + Γ̄(Q_{i+1}))`;
3. the derivation entropy from `R` diverges: with `Θ` the product of the continuation probabilities
   and `s = Σ(1 − P(z(Q_i)|Q_i))`, the visits and row entropies give `Θ·b·(−log s) ≤ k·H(R)`, where
   `b > 0` bounds the entry of the visits into the cycle uniformly in `t` (the rows outside `C` do
   not move).

So the diversity `eff(R)` at the Diversity export vector is unbounded over share vectors that agree
with any given share vector outside `C`.

## Main results

* `DiversityDivergence.prod_mul_mul_neg_log_le_derivationEntropy` — the entropy along a cycle, from
  below, for any proper subcritical law whose visits enter the cycle by at least some `b > 0`, when
  the probabilities `1 − P` of not continuing sum to at most one along the cycle.
* `DiversityDivergence.tendsto_diversityChargedLfp_atTop` — the solved charges diverge on the
  cycle.
* `DiversityDivergence.tendsto_diversityRows_choice` — the cycle continuation tends to one.
* `DiversityDivergence.tendsto_exportMap_atTop` — `eff(R) → +∞` along the mixture.
* `DiversityDivergence.exists_isShareVector_lt_exportMap` — `eff(R)` is unbounded over share vectors
  held at `m₀` outside `C`.

## Modeling decisions

* **Pricing coordinates only.** The path moves share vectors (a mixture of share vectors, never of
  rows); the charge is the fixed charge of the Diversity export vector; every probability is the
  output of the pricing.
* **The cycle as data.** The cycle is a `k`-periodic sequence of rules with a production choice
  read at the rules of the cycle, so a rule met twice uses one production.
* **Any positive export vector.** The intermediate bounds hold at the charge of every positive
  export vector; the end statements are made at the Diversity export vector.

## Scope

The divergence is proved along the linear arm: a cycle whose chosen productions reference the
component once each (every linear cyclic component that `R` reaches has one,
`DiversityDivergence.exists_linear_cycle`). Whether the diversity is unbounded on every branching
component is not addressed here.

## Tags

diversity, cyclic component, share vector, divergence, entropy, visits
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace DiversityDivergence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Elementary bounds -/

/-- A real inequality behind the divergence of the solved charges: `1/x ≤ 1/(c + x) + e` with
`c, x > 0` forces `c/(x(c + x)) ≤ e`. -/
theorem div_mul_add_le {c x e : ℝ} (hc : 0 < c) (hx : 0 < x) (h : x⁻¹ ≤ (c + x)⁻¹ + e) :
    c / (x * (c + x)) ≤ e := by
  have hcx : 0 < c + x := by linarith
  have : c / (x * (c + x)) = x⁻¹ - (c + x)⁻¹ := by field_simp; ring
  linarith

/-- The values of a `k`-periodic sequence, `k > 0`, are its values on `[0, k)`. -/
theorem mem_image_range_of_periodic {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    {Q : ℕ → α} (hper : ∀ i, Q (i + k) = Q i) (i : ℕ) :
    Q i ∈ (Finset.range k).image Q :=
  Finset.mem_image.mpr ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hk),
    Function.Periodic.map_mod_nat hper i⟩

/-! ### Visits along references -/

section Visits

variable {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
include hQ

omit [DecidableEq V] in
/-- **The row entropy away from one production**: the row entropy of `R` is at least `(1 −
Q(z|R))·(−log s)`. Here `Q` is proper and `1 − Q(z|R) ≤ s`. -/
theorem one_sub_mul_neg_log_le_ruleEntropy {R : V} (z : G.Production R) {s : ℝ}
    (hs : 1 - Q R z ≤ s) :
    (1 - Q R z) * -Real.log s ≤ DerivationLaw.ruleEntropy G Q R := by
  classical
  have hsum := hQ.2 R
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hsum
  rw [DerivationLaw.ruleEntropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hrest : 1 - Q R z = ∑ p ∈ Finset.univ.erase z, Q R p := by linarith
  have hle : ∀ p ∈ Finset.univ.erase z, Q R p ≤ s := fun p hp => by
    have := Finset.single_le_sum (f := fun q => Q R q) (fun q _ => hQ.1 R q) hp
    linarith
  calc (1 - Q R z) * -Real.log s = ∑ p ∈ Finset.univ.erase z, Q R p * -Real.log s := by
        rw [hrest, Finset.sum_mul]
    _ ≤ ∑ p ∈ Finset.univ.erase z, Real.negMulLog (Q R p) :=
        Finset.sum_le_sum fun p hp => Real.mul_neg_log_le_negMulLog (hQ.1 R p) (hle p hp)
    _ ≤ _ := le_add_of_nonneg_left
        (Real.negMulLog_nonneg (hQ.1 R z) (PoweredComponent.apply_le_one hQ z))

variable (hsub : G.IsSubcriticalLaw Q)
include hsub

/-- The renewal sum is bounded below by any sub-family of its terms: the root's term (one if
`S = s`, zero otherwise) and the terms `M(T,S)·visits(s,T)`, for `T` in any set of rules, sum to at
most `visits(s,S)`, with `M` the mean matrix of the law `Q`. Here `Q` is proper and subcritical. -/
theorem sum_le_visits (s S : V) (F : Finset V) :
    (if S = s then 1 else 0) + ∑ T ∈ F, G.meanMatrix Q T S * CriticalVisits.visits G Q s T ≤
      CriticalVisits.visits G Q s S := by
  rw [CriticalVisits.visits_renewal hQ.1 hQ.2 hsub s S]
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
    (f := fun T => G.meanMatrix Q T S * CriticalVisits.visits G Q s T) fun T _ _ => mul_nonneg
    (Finset.sum_nonneg fun q _ => mul_nonneg (hQ.1 T q) (Nat.cast_nonneg _))
    (CriticalVisits.visits_nonneg G Q s T)
  linarith

/-- A rule is visited at least once from itself, in expected number. Here the visits are those of a
proper and subcritical law `Q`. -/
theorem one_le_visits_self (s : V) : 1 ≤ CriticalVisits.visits G Q s s := by
  have := sum_le_visits hQ hsub s s ∅
  simpa using this

/-- **Visits propagate along a reference**: `Q(p|T)·visits(s,T) ≤ visits(s,S)` when `p ∈ out(T)` has
`S` among its references. Here `Q` is proper and subcritical. -/
theorem mul_visits_le {s T S : V} (p : G.Production T) (hp : 1 ≤ G.mult T p S) :
    Q T p * CriticalVisits.visits G Q s T ≤ CriticalVisits.visits G Q s S := by
  have h := sum_le_visits hQ hsub s S {T}
  rw [Finset.sum_singleton] at h
  have h0 : (0 : ℝ) ≤ if S = s then 1 else 0 := by split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right (le_meanMatrix hQ p hp)
    (CriticalVisits.visits_nonneg G Q s T)
  linarith

/-- **The entropy along a cycle, from below.** Let `C₀ → C₁ → …` be a path whose step `i` uses the
production `z(C_i)` with `C_{i+1}` among its references, `P_i = Q(z(C_i)|C_i)`, `Θ = Π_{i<k} P_i`
and `s = Σ_{i<k} (1 − P_i) ≤ 1`. If the visits from `R` enter the cycle with `b + P_{k−1}·visits(R,
C_{k−1}) ≤ visits(R, C_0)`, `b > 0`, then `s > 0` and `Θ·b·(−log s) ≤ k·H(R)`, `H` the derivation
entropy of `Q`. Here `Q` is proper and subcritical and `k` is positive. -/
theorem prod_mul_mul_neg_log_le_derivationEntropy {k : ℕ} (hk : 0 < k) (C : ℕ → V)
    (z : ∀ S : V, G.Production S) (hstep : ∀ i, 1 ≤ G.mult (C i) (z (C i)) (C (i + 1)))
    (R : V) {b : ℝ} (hb : 0 < b)
    (hentry : b + Q (C (k - 1)) (z (C (k - 1))) * CriticalVisits.visits G Q R (C (k - 1)) ≤
      CriticalVisits.visits G Q R (C 0))
    (hs : ∑ i ∈ Finset.range k, (1 - Q (C i) (z (C i))) ≤ 1) :
    0 < ∑ i ∈ Finset.range k, (1 - Q (C i) (z (C i))) ∧
    (∏ i ∈ Finset.range k, Q (C i) (z (C i))) * b *
        -Real.log (∑ i ∈ Finset.range k, (1 - Q (C i) (z (C i)))) ≤
      k * G.derivationEntropy Q R := by
  set P : ℕ → ℝ := fun i => Q (C i) (z (C i)) with hPdef
  set a : ℕ → ℝ := fun i => CriticalVisits.visits G Q R (C i) with hadef
  set s := ∑ i ∈ Finset.range k, (1 - P i) with hsdef
  set Θ := ∏ i ∈ Finset.range k, P i with hΘdef
  have hP0 : ∀ i, 0 ≤ P i := fun i => hQ.1 _ _
  have hP1 : ∀ i, P i ≤ 1 := fun i => PoweredComponent.apply_le_one hQ _
  have ha0 : ∀ i, 0 ≤ a i := fun i => CriticalVisits.visits_nonneg G Q R _
  -- visits propagate along the cycle
  have hprop : ∀ i, P i * a i ≤ a (i + 1) := fun i => mul_visits_le hQ hsub _ (hstep i)
  have hchain : ∀ i, (∏ j ∈ Finset.range i, P j) * a 0 ≤ a i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.prod_range_succ]
      calc (∏ j ∈ Finset.range i, P j) * P i * a 0
            = P i * ((∏ j ∈ Finset.range i, P j) * a 0) := by ring
        _ ≤ P i * a i := mul_le_mul_of_nonneg_left ih (hP0 i)
        _ ≤ a (i + 1) := hprop i
  have hΘle : ∀ i ≤ k, Θ ≤ ∏ j ∈ Finset.range i, P j := by
    intro i hi
    rw [hΘdef, ← Finset.prod_range_mul_prod_Ico P hi]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => hP0 j)
      (Finset.prod_le_one (fun j _ => hP0 j) fun j _ => hP1 j)
  have hΘ0 : 0 ≤ Θ := Finset.prod_nonneg fun j _ => hP0 j
  -- the renewal inequality at the entry
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hrenew : b + Θ * a 0 ≤ a 0 := by
    have hent : b + P j * a j ≤ a 0 := by simpa using hentry
    have : Θ * a 0 ≤ P j * a j := by
      rw [hΘdef, Finset.prod_range_succ]
      calc (∏ i ∈ Finset.range j, P i) * P j * a 0 = P j * ((∏ i ∈ Finset.range j, P i) * a 0) :=
            by ring
        _ ≤ P j * a j := mul_le_mul_of_nonneg_left (hchain j) (hP0 j)
    linarith
  -- every visit count on the cycle is at least `Θ·a₀`
  have hvis : ∀ i ∈ Finset.range (j + 1), Θ * a 0 ≤ a i := fun i hi =>
    (mul_le_mul_of_nonneg_right (hΘle i (Finset.mem_range.mp hi).le) (ha0 0)).trans (hchain i)
  -- the derivation entropy dominates every term of the ledger
  have hH : ∀ i, a i * DerivationLaw.ruleEntropy G Q (C i) ≤ G.derivationEntropy Q R := by
    intro i
    rw [EntropyLedger.derivationEntropy_eq_sum_visits_mul G hQ hsub R]
    exact Finset.single_le_sum (f := fun S => CriticalVisits.visits G Q R S *
      DerivationLaw.ruleEntropy G Q S)
      (fun S _ => mul_nonneg (CriticalVisits.visits_nonneg G Q R S)
        (DerivationLaw.ruleEntropy_nonneg G Q hQ.1 hQ.2 S))
      (Finset.mem_univ _)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hP1 i)
  have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0 hs)
  -- the row entropies along the cycle
  have hrow : ∀ i ∈ Finset.range (j + 1),
      (1 - P i) * -Real.log s ≤ DerivationLaw.ruleEntropy G Q (C i) := by
    intro i hi
    refine one_sub_mul_neg_log_le_ruleEntropy hQ (z (C i)) ?_
    exact Finset.single_le_sum (f := fun i => 1 - P i) (fun i _ => sub_nonneg.mpr (hP1 i)) hi
  have hsum :
      s * -Real.log s ≤ ∑ i ∈ Finset.range (j + 1), DerivationLaw.ruleEntropy G Q (C i) := by
    rw [hsdef, Finset.sum_mul]
    exact Finset.sum_le_sum hrow
  have hunion : 1 - Θ ≤ s := by
    have := Finset.one_sub_sum_le_prod (Finset.range (j + 1)) (b := P)
      (fun i _ => hP0 i) (fun i _ => hP1 i)
    linarith
  -- assemble
  have hkH : Θ * a 0 * ∑ i ∈ Finset.range (j + 1), DerivationLaw.ruleEntropy G Q (C i) ≤
      ((j + 1 : ℕ) : ℝ) * G.derivationEntropy Q R := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.range (j + 1), Θ * a 0 * DerivationLaw.ruleEntropy G Q (C i)
        ≤ ∑ i ∈ Finset.range (j + 1), G.derivationEntropy Q R := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (mul_le_mul_of_nonneg_right (hvis i hi)
            (DerivationLaw.ruleEntropy_nonneg G Q hQ.1 hQ.2 _)).trans (hH i)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hba : b ≤ a 0 * s := by nlinarith [mul_le_mul_of_nonneg_left hunion (ha0 0)]
  refine ⟨?_, ?_⟩
  · rcases hs0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hba; linarith
    · exact h
  calc Θ * b * -Real.log s ≤ Θ * (a 0 * s) * -Real.log s := by
        gcongr
    _ = Θ * a 0 * (s * -Real.log s) := by ring
    _ ≤ Θ * a 0 * ∑ i ∈ Finset.range (j + 1), DerivationLaw.ruleEntropy G Q (C i) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hΘ0 (ha0 0))
    _ ≤ _ := hkH

end Visits

/-! ### The share mixture toward a once-referencing cycle -/

section Mixture

omit [DecidableEq V]

variable (G)

open Classical in
/-- **The share mixture toward a production choice on a cycle**: at the rules of the range of `Q`,
`(1 − t)·π_z + t·𝟙`, `π_z` putting the whole production count on `z`; elsewhere the shares `m₀`. -/
noncomputable def cycleMix (Q : ℕ → V) (z : ∀ S : V, G.Production S) (m₀ : G.ProdFun) (t : ℝ) :
    G.ProdFun :=
  fun S q => if S ∈ Set.range Q then (1 - t) * (if q = z S then (G.n S : ℝ) else 0) + t
    else m₀ S q

variable {G}

open Classical in
/-- Unfolding the mixture. -/
theorem cycleMix_apply (Q : ℕ → V) (z : ∀ S : V, G.Production S) (m₀ : G.ProdFun) (t : ℝ) (S : V)
    (q : G.Production S) :
    cycleMix G Q z m₀ t S q = if S ∈ Set.range Q then
      (1 - t) * (if q = z S then (G.n S : ℝ) else 0) + t else m₀ S q := rfl

/-- The mixture at a rule of the cycle, on the chosen production. -/
theorem cycleMix_of_mem_self (Q : ℕ → V) (z : ∀ S : V, G.Production S) (m₀ : G.ProdFun) (t : ℝ)
    (i : ℕ) : cycleMix G Q z m₀ t (Q i) (z (Q i)) = (1 - t) * G.n (Q i) + t := by
  classical
  rw [cycleMix_apply, if_pos ⟨i, rfl⟩, if_pos rfl]

/-- The mixture at a rule of the cycle, summed against a function of the productions. -/
theorem sum_cycleMix_mul (Q : ℕ → V) (z : ∀ S : V, G.Production S) (m₀ : G.ProdFun) (t : ℝ)
    (i : ℕ) (f : G.Production (Q i) → ℝ) :
    ∑ q, cycleMix G Q z m₀ t (Q i) q * f q =
      (1 - t) * G.n (Q i) * f (z (Q i)) + t * ∑ q, f q := by
  classical
  have hmem : Q i ∈ Set.range Q := ⟨i, rfl⟩
  simp only [cycleMix_apply, hmem, if_true, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]

/-- The mixture is the shares `m₀` off the range of `Q`. -/
theorem cycleMix_of_notMem (Q : ℕ → V) (z : ∀ S : V, G.Production S) (m₀ : G.ProdFun) (t : ℝ) {S :
    V}
    (hS : S ∉ Set.range Q) (q : G.Production S) : cycleMix G Q z m₀ t S q = m₀ S q := by
  classical
  rw [cycleMix_apply, if_neg hS]

/-- **The mixture is a share vector** for `t ∈ (0, 1)`. Here the shares `m₀` held off the cycle are
a share vector. -/
theorem isShareVector_cycleMix (Q : ℕ → V) (z : ∀ S : V, G.Production S) {m₀ : G.ProdFun}
    (hm₀ : G.IsShareVector m₀) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    G.IsShareVector (cycleMix G Q z m₀ t) := by
  classical
  refine ⟨fun S q => ?_, fun S => ?_⟩
  · rw [cycleMix_apply]
    split_ifs
    · nlinarith [(Nat.cast_nonneg (G.n S) : (0 : ℝ) ≤ G.n S)]
    · linarith
    · exact hm₀.1 S q
  · by_cases hSQ : S ∈ Set.range Q
    · obtain ⟨i, rfl⟩ := hSQ
      have := sum_cycleMix_mul Q z m₀ t i (fun _ => 1)
      simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rw [this]
      simp only [Skeleton.n]
      ring
    · simp only [cycleMix_apply, if_neg hSQ]
      exact hm₀.2 S

end Mixture

/-! ### The solved charges along a once-referencing cycle -/

section Cycle

variable {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {Q : ℕ → V}
  {z : ∀ S : V, G.Production S} (hQC : ∀ i, Q i ∈ C)

variable (hstep : ∀ i, G.mult (Q i) (z (Q i)) (Q (i + 1)) = 1)
  (honce : ∀ i, ∑ S ∈ C, G.mult (Q i) (z (Q i)) S = 1)

omit [DecidableEq V] in
include hQC hstep honce in
/-- The chosen production of a rule of the cycle has no other reference in `C`. -/
theorem mult_eq_zero_of_ne (i : ℕ) {S : V} (hS : S ∈ C) (hne : S ≠ Q (i + 1)) :
    G.mult (Q i) (z (Q i)) S = 0 := by
  classical
  have h := honce i
  rw [← Finset.add_sum_erase _ _ (hQC (i + 1)), hstep i, add_eq_left,
    Finset.sum_eq_zero_iff] at h
  exact h S (Finset.mem_erase.mpr ⟨hne, hS⟩)

include hC hQC hstep honce in
/-- **At the from-zero solve, the production charge of the chosen production** of a rule of the
cycle is its charge plus the from-zero solve at the next rule:
`Γ̄(z(Q_i)) = γ(z(Q_i)) + Γ̄(Q_{i+1})`. Here every rule `Q_i` lies in the cyclic component `C`, and
its chosen production `z(Q_i)` references `C` exactly once, at `Q_{i+1}`. -/
theorem diversityProdCharge_choice (pool : V → ℝ) (m : G.ProdFun) (i : ℕ) :
    G.diversityProdCharge pool m (Q i) (z (Q i)) =
      Condensation.charge G pool (Q i) (z (Q i)) + G.diversityChargedLfp pool m (Q (i + 1))
          := by
  rw [Skeleton.diversityProdCharge_eq_charge_add_inSum,
    Skeleton.diversityInSum_apply, CensusShape.component_eq_of_mem_cycComponents hC
        (hQC i),
    Finset.sum_eq_single_of_mem (Q (i + 1)) (hQC (i + 1))]
  · rw [hstep i, Nat.cast_one, one_mul]
  · intro S hS hne
    rw [mult_eq_zero_of_ne hQC hstep honce i hS hne, Nat.cast_zero, zero_mul]

variable (hG : G.Productive) {pool : V → ℝ} (hpool : ∀ S, 0 < pool S)
  {m₀ : G.ProdFun} (hm₀ : G.IsShareVector m₀)

include hC hQC hstep honce hG hpool hm₀ in
/-- **The harmonic-mean bound around the cycle**: along the mixture at `t ∈ (0, 1)`, `1/Γ̄(Q_i) ≤
1/(γ(z(Q_i)) + Γ̄(Q_{i+1})) + t·Σ_p 1/γ(p)`, the sum over the productions of `Q_i`. Here `G` is
productive, `pool` is strictly positive, `m₀` is a share vector, and the chosen production `z(Q_i)`
of each rule `Q_i` of the cyclic component `C` references `C` exactly once, at `Q_{i+1}`. -/
theorem inv_diversityChargedLfp_le (i : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (G.diversityChargedLfp pool (cycleMix G Q z m₀ t) (Q i))⁻¹ ≤
      (Condensation.charge G pool (Q i) (z (Q i)) +
          G.diversityChargedLfp pool (cycleMix G Q z m₀ t) (Q (i + 1)))⁻¹ +
        t * ∑ p, (Condensation.charge G pool (Q i) p)⁻¹ := by
  set m := cycleMix G Q z m₀ t with hmdef
  have hm : G.IsShareVector m := isShareVector_cycleMix Q z hm₀ ht0 ht1
  obtain ⟨hΓ, hΓpos⟩ :=
      G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1
  have hγ := Condensation.charge_pos G pool hpool
  set Γ := G.diversityChargedLfp pool m with hΓdef
  set Γp := G.diversityProdCharge pool m with hΓpdef
  have hwγ : ∀ R (p : G.Production R), Condensation.charge G pool R p ≤ Γp R p := by
    intro R p
    rw [hΓpdef, Skeleton.diversityProdCharge_eq_charge_add_inSum,
      Skeleton.diversityInSum_apply]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ =>
      mul_nonneg (Nat.cast_nonneg _) (hΓpos S).le)
  have hΓppos : ∀ R (p : G.Production R), 0 < Γp R p := fun R p => (hγ R p).trans_le (hwγ R p)
  have hn0 : G.n (Q i) ≠ 0 := G.n_ne_zero (Q i)
  have hn1 : (1 : ℝ) ≤ G.n (Q i) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  -- the fixed-point identity at `Q i`
  have hfix := hΓ.2 (Q i)
  unfold Skeleton.chargedPhiAtShares at hfix
  change (G.n (Q i) : ℝ) / ∑ p : G.Production (Q i), m (Q i) p * (Γp (Q i) p)⁻¹ = Γ (Q i) at hfix
  rw [sum_cycleMix_mul Q z m₀ t i] at hfix
  have hΓi := hΓpos (Q i)
  set wz := Γp (Q i) (z (Q i))
  have hwz : wz = Condensation.charge G pool (Q i) (z (Q i)) + Γ (Q (i + 1)) :=
    diversityProdCharge_choice hC hQC hstep honce pool m i
  rw [← hwz]
  set K := ∑ p, (Condensation.charge G pool (Q i) p)⁻¹
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun p _ => (inv_pos.mpr (hγ _ p)).le
  have hsumw : ∑ p, (Γp (Q i) p)⁻¹ ≤ K :=
    Finset.sum_le_sum fun p _ => inv_anti₀ (hγ _ p) (hwγ _ p)
  have hwz0 : 0 < wz⁻¹ := inv_pos.mpr (hΓppos _ _)
  set D := (1 - t) * G.n (Q i) * wz⁻¹ + t * ∑ p, (Γp (Q i) p)⁻¹
  have hD0 : 0 < D := by
    have : 0 ≤ ∑ p, (Γp (Q i) p)⁻¹ := Finset.sum_nonneg fun p _ => (inv_pos.mpr (hΓppos _ p)).le
    have : 0 < (1 - t) * G.n (Q i) * wz⁻¹ := by
      have : (0 : ℝ) < 1 - t := by linarith
      positivity
    positivity
  -- `1/Γ = D/n`
  have hinv : (Γ (Q i))⁻¹ = D / G.n (Q i) := by
    rw [← hfix]; field_simp
  rw [hinv, div_le_iff₀ (by linarith)]
  have h1 : (1 - t) * G.n (Q i) * wz⁻¹ ≤ wz⁻¹ * G.n (Q i) := by
    have := mul_nonneg (mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ G.n (Q i))) hwz0.le
    nlinarith
  have h2 : t * ∑ p, (Γp (Q i) p)⁻¹ ≤ t * K * G.n (Q i) := by
    have := mul_le_mul_of_nonneg_left hsumw ht0.le
    nlinarith [mul_nonneg ht0.le hK0]
  nlinarith

include hC hQC hstep honce hG hpool hm₀ in
/-- **The solved charges diverge on the cycle**: along the mixture, `Γ̄(Q_i) → ∞` as `t → 0⁺`, at
every rule of the cycle. Here `G` is productive, `m₀` is a share vector and `pool` is strictly
positive. `Q` is a `k`-periodic cycle, `k > 0`, in the cyclic component `C`, and its chosen
production `z(Q_i)` references `C` exactly once, at `Q_{i+1}`. -/
theorem tendsto_diversityChargedLfp_atTop {k : ℕ} (hk : 0 < k) (hper : ∀ i, Q (i + k) = Q i)
    (i : ℕ) :
    Tendsto (fun t =>
        G.diversityChargedLfp pool (cycleMix G Q z m₀ t) (Q i)) (𝓝[>] 0) atTop := by
  set img := (Finset.range k).image Q with himg
  have hmem : ∀ j, Q j ∈ img := mem_image_range_of_periodic hk hper
  have hne : img.Nonempty := ⟨Q 0, hmem 0⟩
  have hγ := Condensation.charge_pos G pool hpool
  set c := img.inf' hne (fun S => Condensation.charge G pool S (z S)) with hc
  have hc0 : 0 < c := by
    rw [hc, Finset.lt_inf'_iff]; exact fun S _ => hγ S (z S)
  have hcle : ∀ j, c ≤ Condensation.charge G pool (Q j) (z (Q j)) := fun j =>
    Finset.inf'_le _ (hmem j)
  set K := ∑ S ∈ img, ∑ p, (Condensation.charge G pool S p)⁻¹ with hK
  have hKle : ∀ j, ∑ p, (Condensation.charge G pool (Q j) p)⁻¹ ≤ K := fun j =>
    Finset.single_le_sum (f := fun S => ∑ p, (Condensation.charge G pool S p)⁻¹)
      (fun S _ => Finset.sum_nonneg fun p _ => (inv_pos.mpr (hγ S p)).le) (hmem j)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun S _ =>
    Finset.sum_nonneg fun p _ => (inv_pos.mpr (hγ S p)).le
  rw [tendsto_atTop]
  intro B
  set B' := max B 1 with hB'
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ := min 1 (c / (B' * (c + B')) / (K + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ0] with t ht
  obtain ⟨ht0, htδ⟩ := ht
  have ht1 : t < 1 := htδ.trans_le (min_le_left _ _)
  have htc : t * (K + 1) < c / (B' * (c + B')) := by
    have := htδ.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by linarith)] at this
  set Γ := G.diversityChargedLfp pool (cycleMix G Q z m₀ t) with hΓdef
  have hΓpos : ∀ S, 0 < Γ S :=
      (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool
    (isShareVector_cycleMix Q z hm₀ ht0 ht1).1).2
  obtain ⟨S, hS, hmin⟩ := img.exists_min_image Γ hne
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hS
  have hbound := inv_diversityChargedLfp_le hC hQC hstep honce hG hpool hm₀ j ht0 ht1
  have hnext : Γ (Q j) ≤ Γ (Q (j + 1)) := hmin _ (hmem (j + 1))
  have h2 : (Condensation.charge G pool (Q j) (z (Q j)) + Γ (Q (j + 1)))⁻¹ ≤ (c + Γ (Q j))⁻¹ :=
    inv_anti₀ (by linarith [hΓpos (Q j)]) (add_le_add (hcle j) hnext)
  have h3 : t * ∑ p, (Condensation.charge G pool (Q j) p)⁻¹ ≤ t * (K + 1) :=
    mul_le_mul_of_nonneg_left ((hKle j).trans (by linarith)) ht0.le
  have hkey := div_mul_add_le hc0 (hΓpos (Q j)) (hbound.trans (add_le_add h2 h3))
  have hΓB : B' ≤ Γ (Q j) := by
    by_contra hlt
    rw [not_le] at hlt
    have hΓj := hΓpos (Q j)
    have : c / (B' * (c + B')) ≤ c / (Γ (Q j) * (c + Γ (Q j))) := by
      apply div_le_div_of_nonneg_left hc0.le (by positivity)
      exact mul_le_mul hlt.le (by linarith) (by linarith) hB'0.le
    linarith
  calc B ≤ B' := le_max_left _ _
    _ ≤ Γ (Q j) := hΓB
    _ ≤ Γ (Q i) := hmin _ (hmem i)

include hC hQC hstep honce in
/-- The probability of the chosen production along the mixture:
`P(z(Q_i)|Q_i) = ((1 − t)n + t)/n · Γ̄(Q_i)/(γ(z(Q_i)) + Γ̄(Q_{i+1}))`, `n` the production count of
`Q_i`. Here every rule `Q_i` lies in the cyclic component `C`, and its chosen production `z(Q_i)`
references `C` exactly once, at `Q_{i+1}`. -/
theorem diversityRows_choice (t : ℝ) (i : ℕ) :
    G.diversityRows pool (cycleMix G Q z m₀ t) (Q i) (z (Q i)) =
      ((1 - t) * G.n (Q i) + t) / G.n (Q i) *
        (G.diversityChargedLfp pool (cycleMix G Q z m₀ t) (Q i) /
          (Condensation.charge G pool (Q i) (z (Q i)) +
            G.diversityChargedLfp pool (cycleMix G Q z m₀ t) (Q (i + 1)))) := by
  rw [Skeleton.diversityRows_apply, diversityProdCharge_choice hC hQC hstep honce,
    cycleMix_of_mem_self, div_mul_div_comm]

include hC hQC hstep honce hG hpool hm₀ in
/-- **The cycle continuation tends to one**: along the mixture, the probability of the chosen
production of every rule of the cycle tends to `1` as `t → 0⁺`. Here `G` is productive, `m₀` is a
share vector and `pool` is strictly positive. `Q` is a `k`-periodic cycle, `k > 0`, in the cyclic
component `C`, and its chosen production `z(Q_i)` references `C` exactly once, at `Q_{i+1}`. -/
theorem tendsto_diversityRows_choice {k : ℕ} (hk : 0 < k) (hper : ∀ i, Q (i + k) = Q i)
    (i : ℕ) :
    Tendsto (fun t => G.diversityRows pool (cycleMix G Q z m₀ t) (Q i) (z (Q i))) (𝓝[>] 0)
      (𝓝 1) := by
  set P : ℝ → ℕ → ℝ := fun t j => G.diversityRows pool (cycleMix G Q z m₀ t) (Q j) (z (Q j))
    with hPdef
  set y : ℝ → V → ℝ := fun t => G.diversityChargedLfp pool (cycleMix G Q z m₀ t) with hydef
  set γ : ℕ → ℝ := fun j => Condensation.charge G pool (Q j) (z (Q j)) with hγdef
  have hγ0 : ∀ j, 0 < γ j := fun j => Condensation.charge_pos G pool hpool _ _
  have hn0 : ∀ j, (G.n (Q j) : ℝ) ≠ 0 := fun j => by exact_mod_cast G.n_ne_zero (Q j)
  -- the telescoped form of the product of the continuation probabilities
  set F : ℝ → ℝ := fun t =>
    (∏ j ∈ Finset.range k, (((1 - t) * G.n (Q j) + t) / G.n (Q j))) *
      ∏ j ∈ Finset.range k, (y t (Q (j + 1)) / (γ j + y t (Q (j + 1)))) with hFdef
  have hEq : ∀ t, 0 < t → t < 1 → ∏ j ∈ Finset.range k, P t j = F t := by
    intro t ht0 ht1
    have hypos : ∀ S, 0 < y t S :=
        (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool
      (isShareVector_cycleMix Q z hm₀ ht0 ht1).1).2
    have hrow : ∀ j, P t j = ((1 - t) * G.n (Q j) + t) / G.n (Q j) *
        (y t (Q j) / (γ j + y t (Q (j + 1)))) := fun j =>
      diversityRows_choice hC hQC hstep honce t j
    simp only [hrow, Finset.prod_mul_distrib, hFdef]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    congr 1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hQk : Q (k' + 1) = Q 0 := by simpa using hper 0
    rw [Finset.prod_range_succ' (fun j => y t (Q j)),
      Finset.prod_range_succ (fun j => y t (Q (j + 1))), hQk]
  -- `F → 1`
  have hF : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have hone : (1 : ℝ) = (∏ j ∈ Finset.range k, (1 : ℝ)) * ∏ j ∈ Finset.range k, (1 : ℝ) := by
      simp
    rw [hone]
    refine Tendsto.mul (tendsto_finsetProd _ fun j _ => ?_) (tendsto_finsetProd _ fun j _ => ?_)
    · have hc : Continuous fun t : ℝ => ((1 - t) * G.n (Q j) + t) / G.n (Q j) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [hn0 j] using this
    · have hdiv : Tendsto (fun t => γ j / (γ j + y t (Q (j + 1)))) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
          (tendsto_diversityChargedLfp_atTop hC hQC hstep honce hG hpool hm₀ hk
              hper (j + 1)))
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have hypos : 0 < y t (Q (j + 1)) :=
          (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG
        hpool (isShareVector_cycleMix Q z hm₀ ht.1 ht.2).1).2 _
      have := hγ0 j
      field_simp
      ring
  -- squeeze the chosen probability between the product and one
  have hlow : ∀ t, 0 < t → t < 1 → F t ≤ P t i := by
    intro t ht0 ht1
    have hm := isShareVector_cycleMix Q z hm₀ ht0 ht1
    have hP := (G.diversityRows_isProperLaw_and_summable hG hpool hm).1
    have hP0 : ∀ j, 0 ≤ P t j := fun j => hP.1 _ _
    have hP1 : ∀ j, P t j ≤ 1 := fun j => PoweredComponent.apply_le_one hP _
    rw [← hEq t ht0 ht1]
    have hi : i % k ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt i hk)
    have hQi : Q (i % k) = Q i := Function.Periodic.map_mod_nat hper i
    rw [← Finset.mul_prod_erase _ _ hi]
    have : P t (i % k) = P t i := by simp only [hPdef]; rw [hQi]
    rw [this]
    exact mul_le_of_le_one_right (hP0 i)
      (Finset.prod_le_one (fun j _ => hP0 j) fun j _ => hP1 j)
  have hup : ∀ t, 0 < t → t < 1 → P t i ≤ 1 := fun t ht0 ht1 =>
    PoweredComponent.apply_le_one (G.diversityRows_isProperLaw_and_summable hG hpool
      (isShareVector_cycleMix Q z hm₀ ht0 ht1)).1 _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hF tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using hlow t ht.1 ht.2
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using hup t ht.1 ht.2

include hC hQC in
/-- **The rows off the cycle's component do not move** along the mixture: at a rule outside `C` the
Diversity rows at `t` and at `t'` agree. Here `C` is a cyclic component and holds every rule of the
cycle. -/
theorem diversityRows_cycleMix_of_notMem {U : V} (hU : U ∉ C) (t t' : ℝ) (p : G.Production U) :
    G.diversityRows pool (cycleMix G Q z m₀ t) U p =
      G.diversityRows pool (cycleMix G Q z m₀ t') U p := by
  obtain ⟨R₀, -, rfl⟩ := (Condensation.mem_cycComponents G C).mp hC
  refine (G.diversityPricing_congr_on_component (fun _ _ _ => rfl) ?_).2.1 U
    (Condensation.mem_component_self G U) p
  intro S hS q
  have hSQ : S ∉ Set.range Q := by
    rintro ⟨i, rfl⟩
    apply hU
    have h1 := Condensation.component_eq_of_mem G hS
    have h2 := Condensation.component_eq_of_mem G (hQC i)
    rw [← h2, h1]
    exact Condensation.mem_component_self G U
  rw [cycleMix_of_notMem Q z m₀ t hSQ, cycleMix_of_notMem Q z m₀ t' hSQ]

include hC hQC hG hpool hm₀ in
/-- **Uniform visits on the way into the component**: every rule `T ∉ C` reached from `R` and
reaching `C` is visited from `R`, along the mixture at every `t ∈ (0, 1)`, at least a fixed `c > 0`.
Here `G` is productive, `m₀` is a share vector, `pool` is strictly positive, `C` is a cyclic
component and every `Q_i` is a rule of `C`. -/
theorem exists_pos_le_visits (R : V) {T : V} (hRT : Relation.ReflTransGen (Condensation.Refs G) R T)
    (hT : T ∉ C) (hTC : ∃ Q' ∈ C, Condensation.ReachByStep G T Q') :
    ∃ c > 0, ∀ t, 0 < t → t < 1 →
      c ≤ CriticalVisits.visits G (G.diversityRows pool (cycleMix G Q z m₀ t)) R T := by
  have hlaw : ∀ t, 0 < t → t < 1 →
      G.IsProperLaw (G.diversityRows pool (cycleMix G Q z m₀ t)) ∧
      G.IsSubcriticalLaw (G.diversityRows pool (cycleMix G Q z m₀ t)) := fun t ht0 ht1 => by
    obtain ⟨h1, -, h3, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool
      (isShareVector_cycleMix Q z hm₀ ht0 ht1)
    exact ⟨h1, h3⟩
  have hhalf := (G.diversityRows_isProperLaw_and_summable hG hpool
      (isShareVector_cycleMix Q z hm₀ (t := 1 / 2) (by norm_num) (by norm_num))).2.1
  obtain ⟨R₀, -, rfl⟩ := (Condensation.mem_cycComponents G C).mp hC
  induction hRT with
  | refl =>
    exact ⟨1, one_pos, fun t ht0 ht1 =>
      one_le_visits_self (hlaw t ht0 ht1).1 (hlaw t ht0 ht1).2 R⟩
  | tail hRT' hT'T ih =>
    rename_i T' T
    obtain ⟨Q', hQ', hTQ'⟩ := hTC
    have hT' : T' ∉ Condensation.component G R₀ := by
      intro hT'C
      exact hT (Condensation.mem_component_of_reach_of_reach G hT'C hQ'
        (Relation.TransGen.single hT'T) hTQ')
    obtain ⟨c, hc, hcle⟩ := ih hT' ⟨Q', hQ', (Relation.TransGen.single hT'T).trans hTQ'⟩
    obtain ⟨p, hp⟩ := hT'T
    refine ⟨G.diversityRows pool (cycleMix G Q z m₀ (1 / 2)) T' p * c,
      mul_pos (hhalf T' p) hc, fun t ht0 ht1 => ?_⟩
    have hmv := mul_visits_le (hlaw t ht0 ht1).1 (hlaw t ht0 ht1).2 (s := R) p
      (Nat.one_le_iff_ne_zero.mpr hp)
    rw [diversityRows_cycleMix_of_notMem hC hQC hT' t (1 / 2)] at hmv
    exact (mul_le_mul_of_nonneg_left (hcle t ht0 ht1) (hhalf T' p).le).trans hmv

include hC hQC hstep hG hpool hm₀ in
/-- **The entry into the cycle**: if `Q₀` is an entry rule of `C` from `R`, there is `b > 0` with `b
+ P(z(Q_{k−1})|Q_{k−1})·visits(R, Q_{k−1}) ≤ visits(R, Q₀)` along the mixture at every `t ∈ (0, 1)`.
Here `G` is productive, `m₀` is a share vector and `pool` is strictly positive. `Q` is a
`k`-periodic sequence of rules of the cyclic component `C`, `k > 0`, and each chosen production
`z(Q_i)` references `Q_{i+1}` exactly once. -/
theorem exists_entry_bound {k : ℕ} (hk : 0 < k) (hper : ∀ i, Q (i + k) = Q i) (R : V)
    (hentry : Q 0 ∈ Condensation.entryRules G C R) :
    ∃ b > 0, ∀ t, 0 < t → t < 1 →
      b + G.diversityRows pool (cycleMix G Q z m₀ t) (Q (k - 1)) (z (Q (k - 1))) *
          CriticalVisits.visits G (G.diversityRows pool (cycleMix G Q z m₀ t)) R (Q (k - 1)) ≤
        CriticalVisits.visits G (G.diversityRows pool (cycleMix G Q z m₀ t)) R (Q 0) := by
  have hlaw : ∀ t, 0 < t → t < 1 →
      G.IsProperLaw (G.diversityRows pool (cycleMix G Q z m₀ t)) ∧
      G.IsSubcriticalLaw (G.diversityRows pool (cycleMix G Q z m₀ t)) := fun t ht0 ht1 => by
    obtain ⟨h1, -, h3, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool
      (isShareVector_cycleMix Q z hm₀ ht0 ht1)
    exact ⟨h1, h3⟩
  have hlast : G.mult (Q (k - 1)) (z (Q (k - 1))) (Q 0) = 1 := by
    have := hstep (k - 1)
    have hk0 : Q k = Q 0 := by simpa using hper 0
    rwa [Nat.sub_add_cancel hk, hk0] at this
  have hlast1 : 1 ≤ G.mult (Q (k - 1)) (z (Q (k - 1))) (Q 0) := hlast.ge
  by_cases hR : R ∈ C
  · rw [Condensation.entryRules_of_mem G hR, Finset.mem_singleton] at hentry
    refine ⟨1, one_pos, fun t ht0 ht1 => ?_⟩
    have h := sum_le_visits (hlaw t ht0 ht1).1 (hlaw t ht0 ht1).2 R (Q 0) {Q (k - 1)}
    rw [if_pos hentry, Finset.sum_singleton] at h
    have hM := le_meanMatrix (hlaw t ht0 ht1).1 (z (Q (k - 1))) hlast1
    have hv := CriticalVisits.visits_nonneg G (G.diversityRows pool (cycleMix G Q z m₀ t)) R
      (Q (k - 1))
    have := mul_le_mul_of_nonneg_right hM hv
    linarith
  · obtain ⟨-, T, hTR, hTC, p, hp⟩ :=
      (Condensation.mem_entryRules_of_notMem G hR (Q 0)).mp hentry
    have hRT : Relation.ReflTransGen (Condensation.Refs G) R T := by
      rcases (Condensation.mem_downClosure G R T).mp hTR with rfl | h
      · exact Relation.ReflTransGen.refl
      · exact h.to_reflTransGen
    obtain ⟨c, hc, hcle⟩ := exists_pos_le_visits hC hQC hG hpool hm₀ R hRT hTC
      ⟨Q 0, hQC 0, Relation.TransGen.single ⟨p, hp⟩⟩
    have hhalf := (G.diversityRows_isProperLaw_and_summable hG hpool
      (isShareVector_cycleMix Q z hm₀ (t := 1 / 2) (by norm_num) (by norm_num))).2.1
    refine ⟨G.diversityRows pool (cycleMix G Q z m₀ (1 / 2)) T p * c,
      mul_pos (hhalf T p) hc, fun t ht0 ht1 => ?_⟩
    have hne : T ≠ Q (k - 1) := fun h => hTC (h ▸ hQC (k - 1))
    have h := sum_le_visits (hlaw t ht0 ht1).1 (hlaw t ht0 ht1).2 R (Q 0) {T, Q (k - 1)}
    rw [Finset.sum_pair hne] at h
    have h0 : (0 : ℝ) ≤ if Q 0 = R then 1 else 0 := by split_ifs <;> norm_num
    have hM1 := le_meanMatrix (hlaw t ht0 ht1).1 p (Nat.one_le_iff_ne_zero.mpr hp)
    rw [diversityRows_cycleMix_of_notMem hC hQC hTC t (1 / 2)] at hM1
    have hM2 := le_meanMatrix (hlaw t ht0 ht1).1 (z (Q (k - 1))) hlast1
    have hv1 := hcle t ht0 ht1
    have hv2 := CriticalVisits.visits_nonneg G (G.diversityRows pool (cycleMix G Q z m₀ t)) R
      (Q (k - 1))
    have hP0 := (hhalf T p).le
    have e1 := mul_le_mul hM1 hv1 hc.le ((hhalf T p).le.trans hM1)
    have e2 := mul_le_mul_of_nonneg_right hM2 hv2
    generalize G.diversityRows pool (cycleMix G Q z m₀ (1 / 2)) T p = a at e1 ⊢
    linarith

end Cycle

/-! ### The divergence of the diversity -/

open Classical in
/-- **No maximum of the diversity along a once-referencing cycle.** Let `Q` be a `k`-periodic cycle
of the cyclic component `C` through an entry rule `Q₀` of `C` from `R`, whose chosen production
`z(Q_i)` references `C` exactly once, at `Q_{i+1}`. Along the share mixture that puts `(1 − t)·π_z +
t·𝟙` on the rules of the cycle and holds `m₀` elsewhere, the diversity `eff(R)` at the Diversity
export vector tends to `+∞` as `t → 0⁺`. Here `G` is productive, `m₀` is a share vector and the
period `k` is positive. -/
theorem tendsto_exportMap_atTop (hG : G.Productive) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (R : V) {m₀ : G.ProdFun} (hm₀ : G.IsShareVector m₀)
    {k : ℕ} (hk : 0 < k) {Q : ℕ → V} {z : ∀ S : V, G.Production S} (hper : ∀ i, Q (i + k) = Q i)
    (hQC : ∀ i, Q i ∈ C) (hentry : Q 0 ∈ Condensation.entryRules G C R)
    (hstep : ∀ i, G.mult (Q i) (z (Q i)) (Q (i + 1)) = 1)
    (honce : ∀ i, ∑ S ∈ C, G.mult (Q i) (z (Q i)) S = 1) :
    Tendsto
      (fun t : ℝ => G.exportMap
        (fun S q => if S ∈ Set.range Q then
            (1 - t) * (if q = z S then (G.n S : ℝ) else 0) + t
          else m₀ S q)
        G.diversityExportVector R)
      (𝓝[>] 0) atTop := by
  change Tendsto (fun t : ℝ => G.exportMap (cycleMix G Q z m₀ t) G.diversityExportVector R) _ _
  set pool := G.diversityExportVector with hpooldef
  have hpool : ∀ S, 0 < pool S := G.diversityExportVector_pos
  set P : ℝ → ℕ → ℝ := fun t i => G.diversityRows pool (cycleMix G Q z m₀ t) (Q i) (z (Q i))
    with hPdef
  set Θ : ℝ → ℝ := fun t => ∏ i ∈ Finset.range k, P t i with hΘdef
  set s : ℝ → ℝ := fun t => ∑ i ∈ Finset.range k, (1 - P t i) with hsdef
  set H : ℝ → ℝ := fun t => G.derivationEntropy (G.diversityRows pool (cycleMix G Q z m₀ t)) R
    with hHdef
  obtain ⟨b, hb, hentry'⟩ := exists_entry_bound hC hQC hstep hG hpool hm₀ hk hper R hentry
  have hPlim : ∀ i, Tendsto (fun t => P t i) (𝓝[>] 0) (𝓝 1) := fun i =>
    tendsto_diversityRows_choice hC hQC hstep honce hG hpool hm₀ hk hper i
  have hΘlim : Tendsto Θ (𝓝[>] 0) (𝓝 1) := by
    have := tendsto_finsetProd (Finset.range k) fun i _ => hPlim i
    simpa using this
  have hslim : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range k) fun i _ => (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hPlim i)
    simp only [sub_self, Finset.sum_const_zero] at this
    exact this
  -- the bound along the mixture, for `t ∈ (0, 1)` with `s ≤ 1`
  have hbound : ∀ t, 0 < t → t < 1 → s t ≤ 1 →
      0 < s t ∧ Θ t * b * -Real.log (s t) ≤ k * H t := by
    intro t ht0 ht1 hs1
    obtain ⟨hP, -, hsub, -⟩ := G.diversityRows_isProperLaw_and_summable hG hpool
      (isShareVector_cycleMix Q z hm₀ ht0 ht1)
    exact prod_mul_mul_neg_log_le_derivationEntropy hP hsub hk Q z (fun i => (hstep i).ge) R hb
      (hentry' t ht0 ht1) hs1
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 ∧ s t ≤ 1 := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t ≤ 1 :=
      hslim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [Ioo_mem_nhdsGT one_pos, h1] with t ht hs1 using ⟨ht.1, ht.2, hs1⟩
  -- `s → 0⁺`, so `−log s → ∞`
  have hspos : Tendsto s (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hslim, ?_⟩
    filter_upwards [hev] with t ht using (hbound t ht.1 ht.2.1 ht.2.2).1
  have hlog : Tendsto (fun t => -Real.log (s t)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hspos)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : Tendsto (fun t => Θ t * b / k * -Real.log (s t)) (𝓝[>] 0) atTop := by
    refine Tendsto.pos_mul_atTop (C := b / k) (by positivity) ?_ hlog
    have := (hΘlim.mul_const b).div_const (k : ℝ)
    simpa using this
  have hH : Tendsto H (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [hev] with t ht
    have := (hbound t ht.1 ht.2.1 ht.2.2).2
    rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
    linarith
  refine (Real.tendsto_exp_atTop.comp hH).congr' ?_
  filter_upwards with t
  simp [hHdef, Skeleton.exportMap_apply, Skeleton.derivationDiversity_eq]

/-- **The diversity is unbounded over share vectors held outside the component of a once-referencing
cycle**: on a productive skeleton, let a cycle of the cyclic component `C` pass through an entry
rule of `C` from `R`, and let the chosen production of each of its rules reference `C` exactly once,
at the next rule. Then, `m₀` being a share vector, for every `B` some share vector agreeing with
`m₀` off `C` gives `B < eff(R)` at the Diversity export vector. -/
theorem exists_isShareVector_lt_exportMap (hG : G.Productive)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) (R : V) {m₀ : G.ProdFun}
    (hm₀ : G.IsShareVector m₀) {k : ℕ} (hk : 0 < k) {Q : ℕ → V} {z : ∀ S : V, G.Production S}
    (hper : ∀ i, Q (i + k) = Q i) (hQC : ∀ i, Q i ∈ C)
    (hentry : Q 0 ∈ Condensation.entryRules G C R)
    (hstep : ∀ i, G.mult (Q i) (z (Q i)) (Q (i + 1)) = 1)
    (honce : ∀ i, ∑ S ∈ C, G.mult (Q i) (z (Q i)) S = 1) :
    ∀ B : ℝ, ∃ m : G.ProdFun, G.IsShareVector m ∧ (∀ S ∉ C, ∀ q : G.Production S, m S q = m₀ S q) ∧
      B < G.exportMap m G.diversityExportVector R := by
  intro B
  have hlim := tendsto_exportMap_atTop hG hC R hm₀ hk hper hQC hentry hstep honce
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 < t ∧ t < 1) ∧
      B < G.exportMap (cycleMix G Q z m₀ t) G.diversityExportVector R :=
    Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) (hlim.eventually_gt_atTop B)
  obtain ⟨t, ⟨ht0, ht1⟩, hB⟩ := hev.exists
  refine ⟨cycleMix G Q z m₀ t, isShareVector_cycleMix Q z hm₀ ht0 ht1, fun S hS q => ?_, hB⟩
  refine cycleMix_of_notMem Q z m₀ t ?_ q
  rintro ⟨i, rfl⟩
  exact hS (hQC i)

end DiversityDivergence

end PricedGrammars

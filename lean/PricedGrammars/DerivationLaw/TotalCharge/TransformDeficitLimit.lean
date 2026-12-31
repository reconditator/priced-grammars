/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.CriticalHeightRecursion
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.Analysis.PowerScales
import PricedGrammars.Classical.Analysis.ProductExpansionNearOne
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.Topology.ClusterPoint
import PricedGrammars.DerivationLaw.Census.CriticalSizeSeries

/-!
# The limit of the transform deficits of a total charge near zero

Let `𝔉` be a polynomial system that finishes, with a nonnegative charge `γ_k` at every monomial. A
transform deficit at `t > 0` is one minus the Laplace transform of the total charge; as a vector on
the rules it solves `δ_R = Σ_k p_k (1 − e^{−t γ_k} Π_S (1 − δ_S) ^ {a_S})`. Let `δ_R(t)` solve these
equations with `0 ≤ δ_R(t) ≤ 1` and `δ_R(t) = O(t ^ {2^{−h(R)}})`, `h(R)` the critical height of the
rule. Then `δ_R(t) / t ^ {2^{−h(R)}}` tends to the charge constant as `t ↓ 0`. The limit is found by
compactness: every limit point solves the recursion along the critical heights, and the recursion
has one solution.

## Main definitions

* `PricedGrammars.DepthTail.IsTransformDeficit` — a vector solves the equations of the transform
  deficits.
* `PricedGrammars.DepthTail.slotExponent` — the exponents of a monomial with one slot more, for the
  factor `e^{−t γ_k}` of its charge.
* `PricedGrammars.DepthTail.classSlots` — the slots of the rules of a class among these.

## Main results

* `PricedGrammars.DepthTail.tendsto_div_rpow_of_isChargeConstant` — the limit of the transform
  deficits.
* `PricedGrammars.DepthTail.tendsto_transformDeficit_first_order`,
  `PricedGrammars.DepthTail.tendsto_transformDeficit_second_order` — the first order of the
  equations at a rule, and the second at a rule of a critical class.

## Modeling decisions

* The transform deficits are arbitrary solutions of their equations along a filter; the order of
  magnitude is a hypothesis, not derived.
* Zero charges are allowed. The first order at a rule asks no sign of the charges and no bounds on
  the transform deficits; the second order and the limit ask `γ ≥ 0` and `0 ≤ δ ≤ 1`.

## Scope

* No existence of a solution of the equations is claimed, and no rate of convergence is given.

## Tags

Laplace transform, critical class, critical height, asymptotic expansion
-/

@[expose] public section

open Filter Topology Matrix

noncomputable section

namespace PricedGrammars.DepthTail

/-! ### Sums over the slots of a monomial with one slot more -/

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The slots of a class `C`: its rules, in the index type of the rules and one slot more, `none`,
that carries the charge of a monomial. -/
def classSlots (C : Set V) : Finset (Option V) :=
  (Finset.univ.filter (· ∈ C)).map Function.Embedding.some

omit [DecidableEq V] in
/-- A rule is a slot of a class exactly when it lies in the class. -/
theorem some_mem_classSlots {C : Set V} {S : V} : some S ∈ classSlots C ↔ S ∈ C := by
  simp [classSlots]

omit [DecidableEq V] in
/-- The slot of the charge belongs to no class. -/
theorem none_notMem_classSlots {C : Set V} : (none : Option V) ∉ classSlots C := by
  simp [classSlots]

omit [DecidableEq V] in
open scoped Classical in
/-- A sum over the slots of a class is a sum over its rules. -/
theorem sum_classSlots (C : Set V) (f : Option V → ℝ) :
    ∑ i ∈ classSlots C, f i = ∑ S, if S ∈ C then f (some S) else 0 := by
  rw [classSlots, Finset.sum_map, Finset.sum_filter]
  rfl

open scoped Classical in
/-- A sum over the other slots is the term of the slot of the charge plus the sum over the rules
outside the class. -/
theorem sum_compl_classSlots (C : Set V) (f : Option V → ℝ) :
    ∑ i ∈ (classSlots C)ᶜ, f i = f none + ∑ S, if S ∉ C then f (some S) else 0 := by
  have h1 := Finset.sum_add_sum_compl (classSlots C) f
  rw [Fintype.sum_option, sum_classSlots] at h1
  have h2 : (∑ S, if S ∈ C then f (some S) else 0) + (∑ S, if S ∉ C then f (some S) else 0) =
      ∑ S, f (some S) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by by_cases hS : S ∈ C <;> simp [hS]
  linarith

/-- The exponents of a monomial with one slot more, `none`, of exponent one. -/
def slotExponent (m : V → ℕ) : Option V → ℕ := fun i => i.elim 1 m

omit [Fintype V] [DecidableEq V] in
/-- The slot of the charge has exponent one. -/
theorem slotExponent_none (m : V → ℕ) : slotExponent m none = 1 := rfl

omit [Fintype V] [DecidableEq V] in
/-- A rule's slot has the exponent of the rule. -/
theorem slotExponent_some (m : V → ℕ) (S : V) : slotExponent m (some S) = m S := rfl

/-! ### The limit of the transform deficits -/

variable {F : MonotonePolySystem V} {α : Type*}

/-- `δ` is a **transform deficit** of the total charge `γ` at `t`: it solves the equations
`δ_R = Σ_k p_k (1 − e^{−t γ_k} Π_S (1 − δ_S) ^ {a_S})` of one minus the Laplace transform of the
total charge. -/
def IsTransformDeficit (F : MonotonePolySystem V) (γ : ∀ R, F.Monomial R → ℝ) (t : ℝ)
    (δ : V → ℝ) : Prop :=
  ∀ R, δ R = ∑ k, F.coeff R k *
    (1 - Real.exp (-(t * γ R k)) * ∏ S, (1 - δ S) ^ F.exponent R k S)

/-- A rule referenced by a monomial of positive coefficient has at most the critical height of the
rule that refers to it. -/
theorem ruleHeight_le_of_exponent_pos {R S : V} {k : F.Monomial R} (hk : 0 < F.coeff R k)
    (hS : 0 < F.exponent R k S) : ruleHeight F.meanMatrix S ≤ ruleHeight F.meanMatrix R :=
  ruleHeight_le_of_reachable F.meanMatrix_nonneg
    (Matrix.reachable_of_apply_pos ((F.meanMatrix_pos_iff _ _).2 ⟨_, hk, hS⟩))

omit [DecidableEq V] in
/-- Summing a restricted sum over the references of the monomials gives the restricted row of the
mean matrix. -/
theorem sum_coeff_mul_sum_ite (R : V) (p : V → Prop) [DecidablePred p] (x : V → ℝ) :
    ∑ k, F.coeff R k * (∑ S, if p S then (F.exponent R k S : ℝ) * x S else 0) =
      ∑ S, if p S then F.meanMatrix R S * x S else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · simp only [MonotonePolySystem.meanMatrix, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp

section Limit

variable {l : Filter α} {t : α → ℝ} {δ : α → V → ℝ} {γ : ∀ R, F.Monomial R → ℝ} {L : V → ℝ}

omit [DecidableEq V] in
/-- The product of a monomial with the factor of its charge, as one product over one slot more. -/
theorem exp_mul_prod_eq (s : ℝ) (y : V → ℝ) (m : V → ℕ) :
    Real.exp (-s) * ∏ S, (1 - y S) ^ m S =
      ∏ i : Option V, (1 - i.elim (1 - Real.exp (-s)) y) ^ slotExponent m i := by
  rw [Fintype.prod_option]
  simp [slotExponent]

open scoped Classical in
/-- **The first order of the transform deficits at a rule.** If `δ_R / t ^ {2^{−h(R)}} → L_R` at
every rule, then `δ_R / t ^ {2^{−h(R)}}` also tends to
`[h(R) = 0] Σ_k p_k γ_k + Σ_{h(S) = h(R)} M(R, S) L_S`: the limit solves the linear equation of the
recursion at every rule. Here `δ` are transform deficits of the charge `γ` along `t → 0+`. -/
theorem tendsto_transformDeficit_first_order (ht : Tendsto t l (𝓝[>] 0))
    (heq : ∀ᶠ x in l, IsTransformDeficit F γ (t x) (δ x))
    (hL : ∀ R, Tendsto (fun x => δ x R / t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) l
      (𝓝 (L R))) (R : V) :
    Tendsto (fun x => δ x R / t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) l
      (𝓝 ((if ruleHeight F.meanMatrix R = 0 then ∑ k, F.coeff R k * γ R k else 0) +
        ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
          F.meanMatrix R S * L S else 0)) := by
  set b := ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by simpa using Real.inv_two_pow_le (Nat.zero_le (ruleHeight F.meanMatrix R))
  have hb1' : (1 : ℝ) = b ↔ ruleHeight F.meanMatrix R = 0 := by
    rw [hb, eq_comm, ← Real.inv_two_pow_inj (n := 0)]
    simp
  have hpos : ∀ᶠ x in l, 0 < t x := ht.eventually self_mem_nhdsWithin
  have hσ : Tendsto (fun x => t x ^ b) l (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 b (Or.inr hb0.le)).tendsto).comp
      (ht.mono_right nhdsWithin_le_nhds)
    rwa [Real.zero_rpow hb0.ne'] at this
  have hterm : ∀ k, Tendsto (fun x => F.coeff R k *
      ((1 - Real.exp (-(t x * γ R k)) * ∏ S, (1 - δ x S) ^ F.exponent R k S) / t x ^ b)) l
      (𝓝 (F.coeff R k * ((if ruleHeight F.meanMatrix R = 0 then γ R k else 0) +
        ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
          (F.exponent R k S : ℝ) * L S else 0))) := by
    intro k
    rcases (F.coeff_nonneg R k).eq_or_lt with hk | hk
    · simpa [← hk] using tendsto_const_nhds
    refine Tendsto.const_mul _ ?_
    have hdiv : ∀ i : Option V, 0 < slotExponent (F.exponent R k) i →
        Tendsto (fun x => i.elim (1 - Real.exp (-(t x * γ R k))) (δ x) / t x ^ b) l
          (𝓝 (i.elim (if (1 : ℝ) = b then γ R k else 0)
            fun S => if ((2 : ℝ) ^ ruleHeight F.meanMatrix S)⁻¹ = b then L S else 0)) := by
      rintro (_ | S) hi
      · exact Real.tendsto_div_rpow_of_le ht hb1 (Real.tendsto_one_sub_exp_div_rpow_one ht _)
      · exact Real.tendsto_div_rpow_of_le ht
          (Real.inv_two_pow_le (ruleHeight_le_of_exponent_pos hk hi)) (hL S)
    have key := Finset.tendsto_one_sub_prod_pow_div (l := l) (s := fun x => t x ^ b) Finset.univ
      (y := fun (i : Option V) x => 1 - i.elim (1 - Real.exp (-(t x * γ R k))) (δ x))
      (g := fun i => i.elim (if (1 : ℝ) = b then γ R k else 0)
        fun S => if ((2 : ℝ) ^ ruleHeight F.meanMatrix S)⁻¹ = b then L S else 0)
      (slotExponent (F.exponent R k)) (fun i _ hi => ?_)
      fun i _ hi => by simpa only [sub_sub_cancel] using hdiv i (Nat.pos_of_ne_zero hi)
    · refine Tendsto.congr_limit (key.congr fun x => by rw [exp_mul_prod_eq]) ?_
      rw [Fintype.sum_option]
      simp only [slotExponent_none, slotExponent_some, Option.elim_none, Option.elim_some,
        Nat.cast_one, one_mul, hb1']
      simp only [hb, Real.inv_two_pow_inj, mul_ite, mul_zero]
    · have h2 := ((hdiv i (Nat.pos_of_ne_zero hi)).mul hσ).congr' (hpos.mono fun x hx =>
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx b).ne')
      simpa using h2.const_sub 1
  have hsum := tendsto_finsetSum (Finset.univ : Finset (F.Monomial R)) fun k _ => hterm k
  have hlim : ∑ k, F.coeff R k * ((if ruleHeight F.meanMatrix R = 0 then γ R k else 0) +
        ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
          (F.exponent R k S : ℝ) * L S else 0) =
      (if ruleHeight F.meanMatrix R = 0 then ∑ k, F.coeff R k * γ R k else 0) +
        ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
          F.meanMatrix R S * L S else 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_coeff_mul_sum_ite R (fun S => ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R)]
    congr 1
    split_ifs <;> simp
  rw [hlim] at hsum
  refine hsum.congr' (heq.mono fun x hx => ?_)
  dsimp only
  conv_rhs => rw [hx R]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => (mul_div_assoc _ _ _).symm

open scoped Classical in
/-- **The second order of the transform deficits at a rule of a critical class** `C` of height `k`.
For charges `γ ≥ 0` and `0 ≤ δ ≤ 1`, if `δ_R / t ^ {2^{−h(R)}} → L_R` at every rule, then at `R ∈ C`
the difference `δ_R − Σ_{S ∈ C} M(R, S) δ_S`, over `t ^ {2 · 2^{−k}}`, tends to the charge forcing
of `L` minus half the second derivative of `𝔉_R` at `𝟙` in the direction of `L` on `C`. Here `δ` are
transform deficits of the charge `γ` along `t → 0+`. -/
theorem tendsto_transformDeficit_second_order (ht : Tendsto t l (𝓝[>] 0)) (hγ : ∀ R k, 0 ≤ γ R k)
    (h0 : ∀ᶠ x in l, ∀ R, 0 ≤ δ x R) (h1 : ∀ᶠ x in l, ∀ R, δ x R ≤ 1)
    (heq : ∀ᶠ x in l, IsTransformDeficit F γ (t x) (δ x))
    (hL : ∀ R, Tendsto (fun x => δ x R / t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) l
      (𝓝 (L R))) {C : Set V} (hC : IsCriticalClass F.meanMatrix C) {R : V} (hR : R ∈ C) :
    Tendsto (fun x => (δ x R - ∑ S, if S ∈ C then F.meanMatrix R S * δ x S else 0) /
        (t x ^ ((2 : ℝ) ^ classHeight F.meanMatrix C)⁻¹) ^ 2) l
      (𝓝 (chargeForcing F C (fun R => ∑ k, F.coeff R k * γ R k) L R -
        F.hessianOne (C.indicator L) R / 2)) := by
  set K := classHeight F.meanMatrix C with hK
  have hK1 : 1 ≤ K := one_le_classHeight F.meanMatrix_nonneg hC
  have hRK : ruleHeight F.meanMatrix R = K := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hR
  set b := ((2 : ℝ) ^ K)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have h2b : ((2 : ℝ) ^ (K - 1))⁻¹ = 2 * b := by
    obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    rw [hb, hj, Nat.add_sub_cancel, pow_succ]
    field_simp
  have h2b1 : 2 * b ≤ 1 := by
    rw [← h2b]; simpa using Real.inv_two_pow_le (Nat.zero_le (K - 1))
  have hone : (1 : ℝ) = 2 * b ↔ K = 1 := by
    rw [← h2b, eq_comm, show (1 : ℝ) = ((2 : ℝ) ^ 0)⁻¹ by simp, Real.inv_two_pow_inj]
    omega
  have hpos : ∀ᶠ x in l, 0 < t x := ht.eventually self_mem_nhdsWithin
  have hσ : Tendsto (fun x => t x ^ b) l (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 b (Or.inr hb0.le)).tendsto).comp
      (ht.mono_right nhdsWithin_le_nhds)
    rwa [Real.zero_rpow hb0.ne'] at this
  have hsq : ∀ f : α → ℝ, ∀ L' : ℝ, Tendsto (fun x => f x / t x ^ (2 * b)) l (𝓝 L') →
      Tendsto (fun x => f x / (t x ^ b) ^ 2) l (𝓝 L') := fun f L' h =>
    h.congr' (hpos.mono fun x hx => by
      dsimp only
      rw [← Real.rpow_natCast (t x ^ b), ← Real.rpow_mul hx.le, Nat.cast_two, mul_comm b])
  have hterm : ∀ k, Tendsto (fun x => F.coeff R k *
      ((1 - Real.exp (-(t x * γ R k)) * ∏ S, (1 - δ x S) ^ F.exponent R k S -
        ∑ S, if S ∈ C then (F.exponent R k S : ℝ) * δ x S else 0) / (t x ^ b) ^ 2)) l
      (𝓝 (F.coeff R k * ((if K = 1 then γ R k else 0) +
        (∑ S, if S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = K then
          (F.exponent R k S : ℝ) * L S else 0) -
        ((∑ S, (F.exponent R k S : ℝ) * C.indicator L S) ^ 2 -
          ∑ S, (F.exponent R k S : ℝ) * C.indicator L S ^ 2) / 2))) := by
    intro k
    rcases (F.coeff_nonneg R k).eq_or_lt with hk | hk
    · simpa [← hk] using tendsto_const_nhds
    refine Tendsto.const_mul _ ?_
    have key := Finset.tendsto_one_sub_prod_sub_div_sq (l := l) (σ := fun x => t x ^ b)
      (classSlots C)
      (δ := fun (i : Option V) x => i.elim (1 - Real.exp (-(t x * γ R k))) (δ x))
      (e := slotExponent (F.exponent R k)) (ℓ := fun i => i.elim 0 L)
      (m := fun i => i.elim (if (1 : ℝ) = 2 * b then γ R k else 0)
        fun S => if ((2 : ℝ) ^ ruleHeight F.meanMatrix S)⁻¹ = 2 * b then L S else 0) ?_ ?_ hσ
      (hpos.mono fun x hx => Real.rpow_pos_of_pos hx b) ?_ ?_
    · refine Tendsto.congr_limit (key.congr fun x => by
        rw [exp_mul_prod_eq, sum_classSlots]; rfl) ?_
      rw [sum_compl_classSlots, sum_classSlots, sum_classSlots]
      simp only [slotExponent_none, slotExponent_some, Option.elim_none, Option.elim_some,
        Nat.cast_one, one_mul, hone]
      simp only [← h2b, Real.inv_two_pow_inj]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        have : ruleHeight F.meanMatrix S = K - 1 ↔ ruleHeight F.meanMatrix S + 1 = K := by omega
        by_cases h2 : S ∈ C <;> simp [h2, this]
      · congr 2
        · congr 2
          funext S
          by_cases h2 : S ∈ C <;> simp [h2]
        · refine Finset.sum_congr rfl fun S _ => ?_
          by_cases h2 : S ∈ C <;> simp [h2]
    · rintro (_ | S)
      · filter_upwards [hpos] with x hx
        simpa using mul_nonneg hx.le (hγ R k)
      · exact h0.mono fun x hx => hx S
    · rintro (_ | S)
      · exact Eventually.of_forall fun x => by simpa using (Real.exp_pos _).le
      · exact h1.mono fun x hx => hx S
    · rintro (_ | S) hi he
      · exact absurd hi none_notMem_classSlots
      · have := hL S
        rwa [ruleHeight_eq_classHeight F.meanMatrix_nonneg hC (some_mem_classSlots.1 hi)] at this
    · rintro (_ | S) hi he
      · exact hsq _ _ (Real.tendsto_div_rpow_of_le ht h2b1
          (Real.tendsto_one_sub_exp_div_rpow_one ht _))
      · refine hsq _ _ (Real.tendsto_div_rpow_of_le ht ?_ (hL S))
        have := ruleHeight_add_one_le_classHeight_of_exit F.meanMatrix_nonneg hC hR
          (fun h => hi (some_mem_classSlots.2 h)) ((F.meanMatrix_pos_iff _ _).2 ⟨_, hk, he⟩)
        rw [← h2b]
        exact Real.inv_two_pow_le (by omega)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (F.Monomial R)) fun k _ => hterm k
  have hlim : ∑ k, F.coeff R k * ((if K = 1 then γ R k else 0) +
        (∑ S, if S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = K then
          (F.exponent R k S : ℝ) * L S else 0) -
        ((∑ S, (F.exponent R k S : ℝ) * C.indicator L S) ^ 2 -
          ∑ S, (F.exponent R k S : ℝ) * C.indicator L S ^ 2) / 2) =
      chargeForcing F C (fun R => ∑ k, F.coeff R k * γ R k) L R -
        F.hessianOne (C.indicator L) R / 2 := by
    simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_coeff_mul_sum_ite R (fun S => S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = K)]
    unfold chargeForcing MonotonePolySystem.hessianOne
    rw [← hK, Finset.sum_div]
    congr 1
    · congr 1
      split_ifs <;> simp
    · exact Finset.sum_congr rfl fun k _ => by ring
  rw [hlim] at hsum
  refine hsum.congr' (heq.mono fun x hx => ?_)
  have e1 := sum_coeff_mul_sum_ite (F := F) R (fun S => S ∈ C) (δ x)
  dsimp only
  conv_rhs => rw [hx R, ← e1]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

end Limit

/-! ### Pairing with the left Perron vector -/

omit [DecidableEq V] in
open scoped Classical in
/-- A left Perron vector of a class pairs to zero with `y − M_C y`, `M_C` the block of the class. -/
theorem sum_mul_sub_sum_ite_eq_zero {M : Matrix V V ℝ} {C : Set V} {u v : V → ℝ}
    (huv : IsClassPerronPair M C u v) (y : V → ℝ) :
    ∑ R, u R * (y R - ∑ S, if S ∈ C then M R S * y S else 0) = 0 := by
  have h1 : ∀ S, (if S ∈ C then ∑ R, u R * M R S else 0) = u S := fun S => by
    by_cases hS : S ∈ C
    · rw [if_pos hS]
      conv_rhs => rw [← huv.2.2.1]
      refine Finset.sum_congr rfl fun R _ => ?_
      dsimp only
      by_cases hR : R ∈ C
      · rw [blockOn_of_mem hR hS]
      · rw [(huv.2.1 R hR).1, zero_mul, zero_mul]
    · rw [if_neg hS, (huv.2.1 S hS).1]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, sub_eq_zero]
  refine Finset.sum_congr rfl fun S _ => ?_
  conv_lhs => rw [← h1 S]
  split_ifs
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun R _ => by ring
  · simp

open scoped Classical in
/-- If `W_R = Σ_{h(S) = h(R)} M(R, S) W_S` at the rules of a critical class, then the restriction of
`W` to the class is fixed by the block of the class. -/
theorem blockOn_mulVec_indicator_of_level {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {W : V → ℝ} (hW : ∀ R ∈ C, W R = ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R
      then F.meanMatrix R S * W S else 0) :
    blockOn F.meanMatrix C *ᵥ C.indicator W = C.indicator W := by
  funext R
  by_cases hR : R ∈ C
  · rw [Set.indicator_of_mem hR, hW R hR, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hRK := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hR
    by_cases hS : S ∈ C
    · rw [blockOn_of_mem hR hS, Set.indicator_of_mem hS,
        if_pos ((ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hS).trans hRK.symm)]
    · rw [blockOn_of_notMem_right hS, zero_mul]
      split_ifs with h
      · rcases (F.meanMatrix_nonneg R S).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        · have := ruleHeight_add_one_le_classHeight_of_exit F.meanMatrix_nonneg hC hR hS h0
          omega
      · rfl
  · rw [Set.indicator_of_notMem hR, mulVec, dotProduct]
    exact Finset.sum_eq_zero fun S _ => by rw [blockOn_of_notMem_left hR, zero_mul]

/-- **The limit of the transform deficits.** In a system that finishes, with nonnegative charges `γ`
on the monomials, let `δ` be transform deficits along `t → 0+` with `0 ≤ δ ≤ 1` and
`δ_R = O(t ^ {2^{−h(R)}})`. Then `δ_R / t ^ {2^{−h(R)}}` tends to the charge constant of the charge
source `Σ_k p_k γ_k`. -/
theorem tendsto_div_rpow_of_isChargeConstant (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {γ : ∀ R, F.Monomial R → ℝ} (hγ : ∀ R k, 0 ≤ γ R k)
    {c : V → ℝ} (hc : IsChargeConstant F u v (fun R => ∑ k, F.coeff R k * γ R k) c)
    {l : Filter α} {t : α → ℝ} (ht : Tendsto t l (𝓝[>] 0)) {δ : α → V → ℝ}
    (h0 : ∀ᶠ x in l, ∀ R, 0 ≤ δ x R) (h1 : ∀ᶠ x in l, ∀ R, δ x R ≤ 1)
    (heq : ∀ᶠ x in l, IsTransformDeficit F γ (t x) (δ x)) {K : ℝ}
    (hK : ∀ᶠ x in l, ∀ R, δ x R ≤ K * t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) (R : V) :
    Tendsto (fun x => δ x R / t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) l (𝓝 (c R)) := by
  classical
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun g hg => ?_
  replace ht := ht.mono_left hg
  replace h0 := hg h0
  replace h1 := hg h1
  replace heq := hg heq
  replace hK := hg hK
  have hpos : ∀ᶠ x in (g : Filter α), 0 < t x := ht.eventually self_mem_nhdsWithin
  have hex : ∀ R, ∃ L, 0 ≤ L ∧ Tendsto (fun x => δ x R /
      t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) g (𝓝 L) := fun R => by
    refine Ultrafilter.exists_tendsto_of_mem_Icc (K := K) ?_
    filter_upwards [hpos, h0, hK] with x hx hx0 hxK
    have := Real.rpow_pos_of_pos hx ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹
    exact ⟨div_nonneg (hx0 R) this.le, (div_le_iff₀ this).2 (hxK R)⟩
  choose L hL0 hL using hex
  have hd : ∀ R, 0 ≤ ∑ k, F.coeff R k * γ R k := fun R =>
    Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k) (hγ R k)
  have hfirst := fun R => tendsto_nhds_unique (hL R)
      (tendsto_transformDeficit_first_order ht heq hL R)
  obtain ⟨c₀, -, -, huniq⟩ := existsUnique_isChargeConstant hF huv hd
  suffices hLc : IsChargeConstant F u v (fun R => ∑ k, F.coeff R k * γ R k) L by
    rw [show c = L from (huniq c hc).trans (huniq L hLc).symm]
    exact hL R
  refine ⟨fun C hC R hR => ?_, fun R _ => hfirst R⟩
  have hP := huv C hC
  have hB := classConstant_pos_of_leastSolution_eq_one hF hC hP
  have hk1 := one_le_classHeight F.meanMatrix_nonneg hC
  have hw := eq_smul_of_blockOn_class_fixed F.meanMatrix_nonneg hC.1 hP
    (blockOn_mulVec_indicator_of_level hC (W := L) fun R hR => by
      have := hfirst R
      rwa [if_neg (by rw [ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hR]; omega),
        zero_add] at this)
  set a := u C ⬝ᵥ C.indicator L with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun S _ => mul_nonneg (hP.left_nonneg S)
    (Set.indicator_nonneg (fun S _ => hL0 S) S)
  have hsum : Tendsto (fun x => ∑ R, u C R *
      ((δ x R - ∑ S, if S ∈ C then F.meanMatrix R S * δ x S else 0) /
        (t x ^ ((2 : ℝ) ^ classHeight F.meanMatrix C)⁻¹) ^ 2)) g
      (𝓝 (∑ R, u C R * (chargeForcing F C (fun R => ∑ k, F.coeff R k * γ R k) L R -
        F.hessianOne (C.indicator L) R / 2))) := by
    refine tendsto_finsetSum _ fun S _ => ?_
    by_cases hS : S ∈ C
    · exact (tendsto_transformDeficit_second_order ht hγ h0 h1 heq hL hC hS).const_mul _
    · simp [(hP.2.1 S hS).1]
  have hzero : ∑ R, u C R * (chargeForcing F C (fun R => ∑ k, F.coeff R k * γ R k) L R -
      F.hessianOne (C.indicator L) R / 2) = 0 := by
    refine tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun x => ?_)
    have := sum_mul_sub_sum_ite_eq_zero hP (δ x)
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [this, zero_div]
  have hform : u C ⬝ᵥ chargeForcing F C (fun R => ∑ k, F.coeff R k * γ R k) L =
      a ^ 2 * classConstant F (u C) (v C) := by
    rw [hw, F.hessianOne_smul] at hzero
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hzero
    rw [dotProduct, hzero, classConstant, dotProduct, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have hLR : L R = v C R * a := by
    have := congrFun hw R
    rwa [Set.indicator_of_mem hR, Pi.smul_apply, smul_eq_mul, mul_comm] at this
  rw [hform, mul_div_assoc, div_self hB.ne', mul_one, Real.sqrt_sq ha0, hLR]

end PricedGrammars.DepthTail

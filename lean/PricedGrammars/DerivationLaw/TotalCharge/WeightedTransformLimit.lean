/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.TransformDeficitLimit
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.Analysis.PowerScales
import PricedGrammars.Classical.Analysis.ProductExpansionNearOne
import PricedGrammars.Classical.Topology.ClusterPoint
import PricedGrammars.DerivationLaw.Census.CriticalSizeSeries

/-!
# The limit of the weighted transforms of a total charge near zero

Let `𝔉` be a polynomial system that finishes, with two charges `γ` and `η` at every monomial,
`η ≥ 0`. The weighted transform at `t > 0` is the sum of `e^{−t Γ^γ} Γ^η`, `Γ^γ` and `Γ^η` the two
total charges, against the probabilities; as a vector on the rules it solves linear equations over
the transform deficits `δ_R(t)` of `γ`. Let `h(R)` be the critical height of the rule `R`, and `c` a
positive charge constant with `δ_R(t) / t ^ {2^{−h(R)}} → c_R` as `t ↓ 0`. For every nonnegative
solution `E(t)` of these equations with `t ^ {1 − 2^{−h(R)}} E_R(t)` bounded,
`t ^ {1 − 2^{−h(R)}} E_R(t)` tends to the solved-charge amplitude of `η` over `c`. The limit is
found by compactness: every limit point solves the recursion along the critical heights, which has
one solution.

## Main definitions

* `PricedGrammars.DepthTail.IsWeightedTransform` — a vector solves the equations of the weighted
  transform.

## Main results

* `PricedGrammars.DepthTail.tendsto_rpow_mul_of_isSolvedChargeAmplitude` — the limit of the weighted
  transforms.
* `PricedGrammars.DepthTail.tendsto_weightedTransform_first_order`,
  `PricedGrammars.DepthTail.tendsto_weightedTransform_second_order` — the first order of the
  equations at a rule, and the second at a rule of a critical class.

## Modeling decisions

* The weighted transforms are arbitrary solutions of their equations along a filter and the
  transform deficits arbitrary vectors; the limit of the deficits and the order of magnitude of the
  weighted transforms are hypotheses.
* No sign is asked of `γ` and no bounds of the transform deficits. The charge `γ` enters through the
  equations and through the limit `c` of the transform deficits, which is asked to be a charge
  constant, of some charge source, positive at every rule.
* The factor `e^{−t γ_k}` of a monomial is one more factor of its product, on `Option V`, as in
  `PricedGrammars.DepthTail.slotExponent`.

## Scope

* No existence of a solution of the equations is claimed, and no rate of convergence is given.

## Tags

Laplace transform, weighted transform, critical class, critical height, solved-charge amplitude
-/

@[expose] public section

open Filter Topology Matrix

noncomputable section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {α : Type*}

/-! ### The limit of the weighted transforms -/

/-- `E` is a **weighted transform** of the total charges `γ` and `η` at `t`, over the transform
deficits `δ` of `γ`: it solves the equations
`E_R = Σ_k p_k e^{−t γ_k} Π_S (1 − δ_S) ^ {a_S} (η_k + Σ_S a_S E_S / (1 − δ_S))` of the sum of
`e^{−t Γ^γ} Γ^η` against the probabilities. Here `p_k`, `γ_k`, `η_k` and `a_S` are the coefficient,
the two charges and the exponent of `Y_S` of the monomial `k` of `𝔉_R`. -/
def IsWeightedTransform (F : MonotonePolySystem V) (γ η : ∀ R, F.Monomial R → ℝ) (t : ℝ)
    (δ E : V → ℝ) : Prop :=
  ∀ R, E R = ∑ k, F.coeff R k *
    (Real.exp (-(t * γ R k)) * (∏ S, (1 - δ S) ^ F.exponent R k S) *
      (η R k + ∑ S, (F.exponent R k S : ℝ) * (E S / (1 - δ S))))

section Weighted

variable {l : Filter α} {t : α → ℝ} {δ E : α → V → ℝ} {γ η : ∀ R, F.Monomial R → ℝ}
  {L W : V → ℝ}

omit [DecidableEq V] in
/-- The term of a monomial in the equations of the weighted transform, as one logarithmic derivative
sum over one slot more. -/
theorem exp_mul_prod_mul_eq (s h : ℝ) (y z : V → ℝ) (m : V → ℕ) :
    Real.exp (-s) * (∏ S, (1 - y S) ^ m S) * (h + ∑ S, (m S : ℝ) * (z S / (1 - y S))) =
      (∏ i : Option V, (1 - i.elim (1 - Real.exp (-s)) y) ^ slotExponent m i) *
        ∑ i : Option V, (slotExponent m i : ℝ) *
          (i.elim (h * Real.exp (-s)) z / (1 - i.elim (1 - Real.exp (-s)) y)) := by
  rw [exp_mul_prod_eq, Fintype.sum_option]
  simp [slotExponent, (Real.exp_pos (-s)).ne']

/-- `h e^{−t g} → h` as `t` tends to zero from above; the statement carries the factor `t ^ 0 = 1`.
-/
theorem tendsto_mul_exp (ht : Tendsto t l (𝓝[>] 0)) (h g : ℝ) :
    Tendsto (fun x => t x ^ (0 : ℝ) * (h * Real.exp (-(t x * g)))) l (𝓝 h) := by
  have h1 : Tendsto (fun x => h * Real.exp (-(t x * g))) l (𝓝 (h * Real.exp (-(0 * g)))) :=
    ((Real.continuous_exp.tendsto _).comp
      ((ht.mono_right nhdsWithin_le_nhds).mul_const g).neg).const_mul h
  simpa using h1

/-- If `δ_R / t ^ {2^{−h(R)}}` has a limit as `t ↓ 0` at every rule, `h(R)` the critical height of
`R`, then `δ_R → 0`. -/
theorem tendsto_zero_of_tendsto_div_rpow (ht : Tendsto t l (𝓝[>] 0))
    (hL : ∀ R, Tendsto (fun x => δ x R / t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) l
      (𝓝 (L R))) (R : V) : Tendsto (fun x => δ x R) l (𝓝 0) := by
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ := by positivity
  have := Tendsto.congr_limit (Real.tendsto_div_rpow_of_le ht h2.le (hL R)) (if_neg h2.ne')
  simpa using this

open scoped Classical in
/-- **The first order of the weighted transforms at a rule.** If `δ_R / t ^ {2^{−h(R)}} → L_R` and
`t ^ {1 − 2^{−h(R)}} E_R → W_R` at every rule, then `t ^ {1 − 2^{−h(R)}} E_R` also tends to
`[h(R) = 0] Σ_k p_k η_k + Σ_{h(S) = h(R)} M(R, S) W_S`: the limit solves the linear equation of the
recursion at every rule. Here `E` are weighted transforms of the charges `γ` and `η` over `δ` as
`t ↓ 0`, `h(R)` is the critical height of `R`, `M` the mean matrix of `𝔉` and `p_k` the coefficient
of the monomial `k` of `𝔉_R`. -/
theorem tendsto_weightedTransform_first_order (ht : Tendsto t l (𝓝[>] 0))
    (hL : ∀ R, Tendsto (fun x => δ x R / t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) l
      (𝓝 (L R)))
    (heq : ∀ᶠ x in l, IsWeightedTransform F γ η (t x) (δ x) (E x))
    (hW : ∀ R, Tendsto (fun x => t x ^ (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) * E x R) l
      (𝓝 (W R))) (R : V) :
    Tendsto (fun x => t x ^ (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) * E x R) l
      (𝓝 ((if ruleHeight F.meanMatrix R = 0 then ∑ k, F.coeff R k * η R k else 0) +
        ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
          F.meanMatrix R S * W S else 0)) := by
  set b := ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ with hb
  have hb1 : b ≤ 1 := by simpa using Real.inv_two_pow_le (Nat.zero_le (ruleHeight F.meanMatrix R))
  have hb1' : (0 : ℝ) = 1 - b ↔ ruleHeight F.meanMatrix R = 0 := by
    rw [eq_comm, sub_eq_zero, eq_comm, hb, ← Real.inv_two_pow_inj (n := 0)]
    simp
  have hδ := tendsto_zero_of_tendsto_div_rpow ht hL
  have hterm : ∀ k, Tendsto (fun x => F.coeff R k * (t x ^ (1 - b) *
      (Real.exp (-(t x * γ R k)) * (∏ S, (1 - δ x S) ^ F.exponent R k S) *
        (η R k + ∑ S, (F.exponent R k S : ℝ) * (E x S / (1 - δ x S)))))) l
      (𝓝 (F.coeff R k * ((if ruleHeight F.meanMatrix R = 0 then η R k else 0) +
        ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
          (F.exponent R k S : ℝ) * W S else 0))) := by
    intro k
    rcases (F.coeff_nonneg R k).eq_or_lt with hk | hk
    · simpa [← hk] using tendsto_const_nhds
    refine Tendsto.const_mul _ ?_
    have key := Finset.tendsto_mul_prod_mul_sum (l := l) (ρ := fun x => t x ^ (1 - b))
      (δ := fun (i : Option V) x => i.elim (1 - Real.exp (-(t x * γ R k))) (δ x))
      (E := fun (i : Option V) x => i.elim (η R k * Real.exp (-(t x * γ R k))) (E x))
      (e := slotExponent (F.exponent R k))
      (w := fun i => i.elim (if (0 : ℝ) = 1 - b then η R k else 0)
        fun S => if 1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix S)⁻¹ = 1 - b then W S else 0) ?_ ?_
    · refine Tendsto.congr_limit (key.congr fun x => by rw [exp_mul_prod_mul_eq]) ?_
      rw [Fintype.sum_option]
      simp only [slotExponent_none, slotExponent_some, Option.elim_none, Option.elim_some,
        Nat.cast_one, one_mul, hb1']
      simp only [hb, sub_right_inj, Real.inv_two_pow_inj, mul_ite, mul_zero]
    · rintro (_ | S) hi
      · simpa using (((Real.continuous_exp.tendsto _).comp
          ((ht.mono_right nhdsWithin_le_nhds).mul_const (γ R k)).neg)).const_sub 1
      · exact hδ S
    · rintro (_ | S) hi
      · exact Real.tendsto_rpow_mul_of_le ht (sub_nonneg.2 hb1) (tendsto_mul_exp ht _ _)
      · exact Real.tendsto_rpow_mul_of_le ht (sub_le_sub_left
          (Real.inv_two_pow_le (ruleHeight_le_of_exponent_pos hk hi)) 1) (hW S)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (F.Monomial R)) fun k _ => hterm k
  have hlim : ∑ k, F.coeff R k * ((if ruleHeight F.meanMatrix R = 0 then η R k else 0) +
        ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
          (F.exponent R k S : ℝ) * W S else 0) =
      (if ruleHeight F.meanMatrix R = 0 then ∑ k, F.coeff R k * η R k else 0) +
        ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
          F.meanMatrix R S * W S else 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_coeff_mul_sum_ite R (fun S => ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R)]
    congr 1
    split_ifs <;> simp
  rw [hlim] at hsum
  refine hsum.congr' (heq.mono fun x hx => ?_)
  dsimp only
  conv_rhs => rw [hx R]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq V] in
/-- The symmetric form of the second derivative of `𝔉_R` at `𝟙`, taken at the multiples `w y` and
`a y` of one vector, is `w a` times its value `hessianOne` at `y`. -/
theorem sum_coeff_polar_smul (R : V) (y : V → ℝ) (a w : ℝ) :
    ∑ k, F.coeff R k * ((∑ S, (F.exponent R k S : ℝ) * (w • y) S) *
        (∑ S, (F.exponent R k S : ℝ) * (a • y) S) -
      ∑ S, (F.exponent R k S : ℝ) * ((w • y) S * (a • y) S)) = w * a * F.hessianOne y R := by
  rw [MonotonePolySystem.hessianOne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ s : ℝ, ∑ S, (F.exponent R k S : ℝ) * (s • y) S =
      s * ∑ S, (F.exponent R k S : ℝ) * y S := fun s => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : ∑ S, (F.exponent R k S : ℝ) * ((w • y) S * (a • y) S) =
      w * a * ∑ S, (F.exponent R k S : ℝ) * y S ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h1, h2]
  ring

open scoped Classical in
/-- **The second order of the weighted transforms at a rule of a critical class** `C` of height `k`.
If `δ_R / t ^ {2^{−h(R)}} → L_R` and `t ^ {1 − 2^{−h(R)}} E_R → W_R` at every rule, then at `R ∈ C`
`t ^ {1 − 2 · 2^{−k}} (E_R − Σ_{S ∈ C} M(R, S) E_S)` tends to the charge forcing of `W` minus the
symmetric form of the second derivative of `𝔉_R` at `𝟙`, taken at `W` and `L` on `C`. No sign of the
charges and no bounds on `δ` are asked. Here `E` are weighted transforms of the charges `γ` and `η`
over `δ` as `t ↓ 0`, `h(R)` is the critical height of `R`, `M` the mean matrix of `𝔉`, and the
charge forcing is at the charge source `Σ_k p_k η_k`, `p_k` the coefficient of the monomial `k` of
`𝔉_R`. -/
theorem tendsto_weightedTransform_second_order (ht : Tendsto t l (𝓝[>] 0))
    (hL : ∀ R, Tendsto (fun x => δ x R / t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) l
      (𝓝 (L R)))
    (heq : ∀ᶠ x in l, IsWeightedTransform F γ η (t x) (δ x) (E x))
    (hW : ∀ R, Tendsto (fun x => t x ^ (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) * E x R) l
      (𝓝 (W R))) {C : Set V} (hC : IsCriticalClass F.meanMatrix C) {R : V} (hR : R ∈ C) :
    Tendsto (fun x => t x ^ (1 - 2 * ((2 : ℝ) ^ classHeight F.meanMatrix C)⁻¹) *
        (E x R - ∑ S, if S ∈ C then F.meanMatrix R S * E x S else 0)) l
      (𝓝 (chargeForcing F C (fun R => ∑ k, F.coeff R k * η R k) W R -
        ∑ k, F.coeff R k * ((∑ S, (F.exponent R k S : ℝ) * C.indicator W S) *
          (∑ S, (F.exponent R k S : ℝ) * C.indicator L S) -
            ∑ S, (F.exponent R k S : ℝ) * (C.indicator W S * C.indicator L S)))) := by
  set K := classHeight F.meanMatrix C with hK
  have hK1 : 1 ≤ K := one_le_classHeight F.meanMatrix_nonneg hC
  set b := ((2 : ℝ) ^ K)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have h2b : ((2 : ℝ) ^ (K - 1))⁻¹ = 2 * b := by
    obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    rw [hb, hj, Nat.add_sub_cancel, pow_succ]
    field_simp
  have h2b1 : 2 * b ≤ 1 := by
    rw [← h2b]; simpa using Real.inv_two_pow_le (Nat.zero_le (K - 1))
  have hone : (0 : ℝ) = 1 - 2 * b ↔ K = 1 := by
    rw [eq_comm, sub_eq_zero, ← h2b, show (1 : ℝ) = ((2 : ℝ) ^ 0)⁻¹ by simp, Real.inv_two_pow_inj]
    omega
  have hpos : ∀ᶠ x in l, 0 < t x := ht.eventually self_mem_nhdsWithin
  have hσ : Tendsto (fun x => t x ^ b) l (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 b (Or.inr hb0.le)).tendsto).comp
      (ht.mono_right nhdsWithin_le_nhds)
    rwa [Real.zero_rpow hb0.ne'] at this
  have hexit : ∀ S, S ∉ C → ∀ k, 0 < F.coeff R k → 0 < F.exponent R k S →
      ruleHeight F.meanMatrix S + 1 ≤ K := fun S hS k hk he =>
    ruleHeight_add_one_le_classHeight_of_exit F.meanMatrix_nonneg hC hR hS
      ((F.meanMatrix_pos_iff _ _).2 ⟨_, hk, he⟩)
  have hterm : ∀ k, Tendsto (fun x => F.coeff R k * (t x ^ (1 - 2 * b) *
      (Real.exp (-(t x * γ R k)) * (∏ S, (1 - δ x S) ^ F.exponent R k S) *
        (η R k + ∑ S, (F.exponent R k S : ℝ) * (E x S / (1 - δ x S))) -
        ∑ S, if S ∈ C then (F.exponent R k S : ℝ) * E x S else 0))) l
      (𝓝 (F.coeff R k * ((if K = 1 then η R k else 0) +
        (∑ S, if S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = K then
          (F.exponent R k S : ℝ) * W S else 0) -
        ((∑ S, (F.exponent R k S : ℝ) * C.indicator W S) *
          (∑ S, (F.exponent R k S : ℝ) * C.indicator L S) -
            ∑ S, (F.exponent R k S : ℝ) * (C.indicator W S * C.indicator L S))))) := by
    intro k
    rcases (F.coeff_nonneg R k).eq_or_lt with hk | hk
    · simpa [← hk] using tendsto_const_nhds
    refine Tendsto.const_mul _ ?_
    have key := Finset.tendsto_mul_prod_mul_sum_sub (l := l) (σ := fun x => t x ^ b)
      (ρ := fun x => t x ^ (1 - 2 * b)) (classSlots C)
      (δ := fun (i : Option V) x => i.elim (1 - Real.exp (-(t x * γ R k))) (δ x))
      (E := fun (i : Option V) x => i.elim (η R k * Real.exp (-(t x * γ R k))) (E x))
      (e := slotExponent (F.exponent R k)) (ℓ := fun i => i.elim 0 L) (w := fun i => i.elim 0 W)
      (m := fun i => i.elim (if (0 : ℝ) = 1 - 2 * b then η R k else 0)
        fun S => if 1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix S)⁻¹ = 1 - 2 * b then W S else 0)
      hσ (hpos.mono fun x hx => Real.rpow_pos_of_pos hx b) ?_ ?_ ?_ ?_
    · refine Tendsto.congr_limit (key.congr fun x => by
        rw [exp_mul_prod_mul_eq, sum_classSlots]; rfl) ?_
      rw [sum_compl_classSlots, sum_classSlots, sum_classSlots, sum_classSlots]
      simp only [slotExponent_none, slotExponent_some, Option.elim_none, Option.elim_some,
        Nat.cast_one, one_mul, hone]
      simp only [sub_right_inj, ← h2b, Real.inv_two_pow_inj]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        have : ruleHeight F.meanMatrix S = K - 1 ↔ ruleHeight F.meanMatrix S + 1 = K := by omega
        by_cases h2 : S ∈ C <;> simp [h2, this]
      · congr 1
        · congr 1 <;>
          · refine Finset.sum_congr rfl fun S _ => ?_
            by_cases h2 : S ∈ C <;> simp [h2]
        · refine Finset.sum_congr rfl fun S _ => ?_
          by_cases h2 : S ∈ C <;> simp [h2]
    · rintro (_ | S) hi he
      · exact absurd hi none_notMem_classSlots
      · have := hL S
        rwa [ruleHeight_eq_classHeight F.meanMatrix_nonneg hC (some_mem_classSlots.1 hi)] at this
    · rintro (_ | S) hi he
      · exact Tendsto.congr_limit (Real.tendsto_div_rpow_of_le ht (by linarith : b ≤ 1)
          (Real.tendsto_one_sub_exp_div_rpow_one ht (γ R k))) (if_neg (by linarith))
      · have h2 := hexit S (fun h => hi (some_mem_classSlots.2 h)) k hk he
        have h3 : 2 * b ≤ ((2 : ℝ) ^ ruleHeight F.meanMatrix S)⁻¹ := by
          rw [← h2b]; exact Real.inv_two_pow_le (by omega)
        exact Tendsto.congr_limit (Real.tendsto_div_rpow_of_le ht (by linarith) (hL S))
          (if_neg (by linarith))
    · rintro (_ | S) hi he
      · exact absurd hi none_notMem_classSlots
      · have := hW S
        rw [ruleHeight_eq_classHeight F.meanMatrix_nonneg hC (some_mem_classSlots.1 hi)] at this
        refine this.congr' (hpos.mono fun x hx => ?_)
        dsimp only [Option.elim_some]
        rw [← Real.rpow_add hx]
        congr 2
        ring
    · rintro (_ | S) hi he
      · exact Real.tendsto_rpow_mul_of_le ht (by linarith) (tendsto_mul_exp ht _ _)
      · refine Real.tendsto_rpow_mul_of_le ht ?_ (hW S)
        have h2 := hexit S (fun h => hi (some_mem_classSlots.2 h)) k hk he
        rw [← h2b]
        exact sub_le_sub_left (Real.inv_two_pow_le (by omega)) 1
  have hsum := tendsto_finsetSum (Finset.univ : Finset (F.Monomial R)) fun k _ => hterm k
  have hlim : ∑ k, F.coeff R k * ((if K = 1 then η R k else 0) +
        (∑ S, if S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = K then
          (F.exponent R k S : ℝ) * W S else 0) -
        ((∑ S, (F.exponent R k S : ℝ) * C.indicator W S) *
          (∑ S, (F.exponent R k S : ℝ) * C.indicator L S) -
            ∑ S, (F.exponent R k S : ℝ) * (C.indicator W S * C.indicator L S))) =
      chargeForcing F C (fun R => ∑ k, F.coeff R k * η R k) W R -
        ∑ k, F.coeff R k * ((∑ S, (F.exponent R k S : ℝ) * C.indicator W S) *
          (∑ S, (F.exponent R k S : ℝ) * C.indicator L S) -
            ∑ S, (F.exponent R k S : ℝ) * (C.indicator W S * C.indicator L S)) := by
    simp only [mul_sub (F.coeff R _), mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_coeff_mul_sum_ite R (fun S => S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = K)]
    unfold chargeForcing
    rw [← hK]
    congr 2
    split_ifs <;> simp
  rw [hlim] at hsum
  refine hsum.congr' (heq.mono fun x hx => ?_)
  have e1 := sum_coeff_mul_sum_ite (F := F) R (fun S => S ∈ C) (E x)
  dsimp only
  conv_rhs => rw [hx R, ← e1]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end Weighted

/-- **The limit of the weighted transforms.** In a system that finishes let `δ_R / t ^ {2^{−h(R)}}`
tend to `c_R` as `t ↓ 0`, `h(R)` the critical height of `R` and `c` a positive charge constant at a
family of Perron pairs of the critical classes, and let `E ≥ 0` be weighted transforms over `δ` at a
charge `η ≥ 0`, with `E_R = O(t ^ {2^{−h(R)} − 1})`. Then `t ^ {1 − 2^{−h(R)}} E_R` tends to the
solved-charge amplitude of the charge source `Σ_k p_k η_k` over `c`, `p_k` the coefficient of the
monomial `k` of `𝔉_R`. -/
theorem tendsto_rpow_mul_of_isSolvedChargeAmplitude (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {γ η : ∀ R, F.Monomial R → ℝ}
    (hη : ∀ R k, 0 ≤ η R k) {d c β : V → ℝ} (hc : IsChargeConstant F u v d c) (hc0 : ∀ R, 0 < c R)
    (hβ : IsSolvedChargeAmplitude F u v c (fun R => ∑ k, F.coeff R k * η R k) β)
    {l : Filter α} {t : α → ℝ} (ht : Tendsto t l (𝓝[>] 0)) {δ E : α → V → ℝ}
    (hδ : ∀ R, Tendsto (fun x => δ x R / t x ^ ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) l
      (𝓝 (c R)))
    (heq : ∀ᶠ x in l, IsWeightedTransform F γ η (t x) (δ x) (E x))
    (hE0 : ∀ᶠ x in l, ∀ R, 0 ≤ E x R) {K : ℝ}
    (hK : ∀ᶠ x in l, ∀ R, t x ^ (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) * E x R ≤ K)
    (R : V) :
    Tendsto (fun x => t x ^ (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) * E x R) l
      (𝓝 (β R)) := by
  classical
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun g hg => ?_
  replace ht := ht.mono_left hg
  replace heq := hg heq
  replace hK := hg hK
  replace hE0 := hg hE0
  replace hδ := fun R => (hδ R).mono_left hg
  have hpos : ∀ᶠ x in (g : Filter α), 0 < t x := ht.eventually self_mem_nhdsWithin
  have hex : ∀ R, ∃ W, 0 ≤ W ∧ Tendsto (fun x =>
      t x ^ (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹) * E x R) g (𝓝 W) := fun R => by
    refine Ultrafilter.exists_tendsto_of_mem_Icc (K := K) ?_
    filter_upwards [hpos, hE0, hK] with x hx hx0 hxK
    exact ⟨mul_nonneg (Real.rpow_nonneg hx.le _) (hx0 R), hxK R⟩
  choose W hW0 hW using hex
  have hd : ∀ R, 0 ≤ ∑ k, F.coeff R k * η R k := fun R =>
    Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k) (hη R k)
  have hfirst := fun R => tendsto_nhds_unique (hW R)
    (tendsto_weightedTransform_first_order ht hδ heq hW R)
  obtain ⟨β₀, -, -, huniq⟩ := existsUnique_isSolvedChargeAmplitude hF huv (fun R => (hc0 R).le) hd
  suffices hWβ : IsSolvedChargeAmplitude F u v c (fun R => ∑ k, F.coeff R k * η R k) W by
    rw [show β = W from (huniq β hβ).trans (huniq W hWβ).symm]
    exact hW R
  refine ⟨fun C hC R hR => ?_, fun R _ => hfirst R⟩
  have hP := huv C hC
  have hB := classConstant_pos_of_leastSolution_eq_one hF hC hP
  have hk1 := one_le_classHeight F.meanMatrix_nonneg hC
  have hw := eq_smul_of_blockOn_class_fixed F.meanMatrix_nonneg hC.1 hP
    (blockOn_mulVec_indicator_of_level hC (W := W) fun R hR => by
      have := hfirst R
      rwa [if_neg (by rw [ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hR]; omega),
        zero_add] at this)
  set w := u C ⬝ᵥ C.indicator W with hwdef
  obtain ⟨a, ha⟩ : ∃ a, a = u C ⬝ᵥ c := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact Finset.sum_pos' (fun S _ => mul_nonneg (hP.left_nonneg S) (hc0 S).le)
      ⟨R, Finset.mem_univ R, mul_pos (hP.1 R hR).1 (hc0 R)⟩
  have hcv : C.indicator c = a • v C := by
    obtain ⟨s, hs⟩ : ∃ s, ∀ S ∈ C, c S = v C S * s := ⟨_, fun S hS => hc.on_class C hC S hS⟩
    have h2 : C.indicator c = s • v C := by
      funext S
      by_cases hS : S ∈ C
      · rw [Set.indicator_of_mem hS, hs S hS, Pi.smul_apply, smul_eq_mul, mul_comm]
      · rw [Set.indicator_of_notMem hS, Pi.smul_apply, (hP.2.1 S hS).2, smul_zero]
    have h3 : a = u C ⬝ᵥ C.indicator c := by
      rw [ha]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ C
      · rw [Set.indicator_of_mem hS]
      · rw [(hP.2.1 S hS).1, zero_mul, zero_mul]
    rw [h2, dotProduct_smul, hP.2.2.2.2, smul_eq_mul, mul_one] at h3
    rw [h2, h3]
  have hsum : Tendsto (fun x => ∑ R, u C R *
      (t x ^ (1 - 2 * ((2 : ℝ) ^ classHeight F.meanMatrix C)⁻¹) *
        (E x R - ∑ S, if S ∈ C then F.meanMatrix R S * E x S else 0))) g
      (𝓝 (∑ R, u C R * (chargeForcing F C (fun R => ∑ k, F.coeff R k * η R k) W R -
        w * a * F.hessianOne (v C) R))) := by
    refine tendsto_finsetSum _ fun S _ => ?_
    by_cases hS : S ∈ C
    · have := tendsto_weightedTransform_second_order ht hδ heq hW hC hS
      rw [hw, hcv, sum_coeff_polar_smul] at this
      exact this.const_mul _
    · simp [(hP.2.1 S hS).1]
  have hzero : ∑ R, u C R * (chargeForcing F C (fun R => ∑ k, F.coeff R k * η R k) W R -
      w * a * F.hessianOne (v C) R) = 0 := by
    refine tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun x => ?_)
    have h2 := sum_mul_sub_sum_ite_eq_zero hP (E x)
    simp only [mul_left_comm (u C _), ← Finset.mul_sum]
    rw [h2, mul_zero]
  have hform : u C ⬝ᵥ chargeForcing F C (fun R => ∑ k, F.coeff R k * η R k) W =
      w * (2 * a * classConstant F (u C) (v C)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hzero
    rw [dotProduct, hzero, classConstant, dotProduct, Finset.sum_div, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hWR : W R = v C R * w := by
    have := congrFun hw R
    rwa [Set.indicator_of_mem hR, Pi.smul_apply, smul_eq_mul, mul_comm] at this
  rw [hform, ← ha, mul_div_assoc, div_self (by positivity), mul_one, hWR]

end PricedGrammars.DepthTail

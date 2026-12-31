/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Pricing.SizeTiltLimitMiddle
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.ResolventSquareRoot
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CyclicBlockRadiusClass
import PricedGrammars.Pricing.WallDirectionLimits
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The expected charge of the size tilt on a critical component

On a critical component `C` of a critical proper strictly positive law `Q`, with left and right
Perron vectors `ℓ, v`, the expected charge `Γ_x` of the size tilt at `x < 1` blows up like
`1/√(1 − x)`: on an admissible grammar, with positive second moment `⟨ℓ,F''[v,v]⟩`, if the size
transform satisfies `(1 − Z_x(T))/√(1 − x) → a·v(T)` on `C` for an `a > 0`, and at the rules outside
`C` met from `C` both `(1 − Z_x)/√(1 − x) → 0` and `Γ_x → Γ_Q`, then
`√(1 − x)·Γ_x(S) → ⟨ℓ,d^γ⟩/(a·⟨ℓ,F''[v,v]⟩)·v(S)` on `C`.

## Main results

* `Skeleton.bordered_injective_of_isCriticalComponent` — a vector fixed by the block of `C` and
  orthogonal to `ℓ` is zero.
* `Skeleton.sum_mul_sum_curvature_eq` — `⟨ℓ, K v⟩ = a·⟨ℓ,F''[v,v]⟩` for
  `K(R,T) = Σ_p Q(p|R)·c_p(T)·(a·Σ_{U ∈ C} c_p(U)·v_U − a·v_R)`, with `ℓ`, `v` the left and right
  fixed vectors of the block.
* `Skeleton.tendsto_sub_sizeTiltRows_div_sqrt_of_tendsto` — the first-order change in `√(1 − x)`
  of a size-tilt row, from the amplitudes of the size transform at its rule and at the rules its
  production references.
* `Skeleton.tendsto_sqrt_mul_expectedCharge_of_amplitude` — the square-root law of the expected
  charge on `C`, from the amplitude of the size transform (an instance of
  `Matrix.tendsto_smul_of_resolvent`).
* `Skeleton.tendsto_one_sub_sizeTransform_div_sqrt_of_not_reachesCritical` — at a rule reaching no
  critical component, `(1 − Z_x(T))/√(1 − x) → 0`.

## Modeling decisions

* The block of `C` is read on the whole rule type through `Matrix.blockOn`, with `ℓ`, `v` and the
  expected charge cut to zero off `C`; no subtype is formed except for the irreducibility step.
* The second moment, the charge `d^γ` outside `C` and the amplitude enter as explicit sums.

## Scope

The resolvent step takes the square-root amplitude of the size transform on a critical component
as a hypothesis; the amplitude is not proved here.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The bordered map of a critical block is injective.** A vector fixed by the block of `M_Q` on a
critical component `C` and orthogonal to the left Perron vector on `C` is zero. Here `Q` is strictly
positive, and both the left Perron vector `ℓ` and a right Perron vector `v` of the block are
strictly positive on `C`. -/
theorem bordered_injective_of_isCriticalComponent {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : IsCriticalComponent G Q C) {ℓ v : V → ℝ}
    (hperron : ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R) :
    ∀ w : V → ℝ, w - (G.meanMatrix Q).blockOn (↑C : Set V) *ᵥ w = 0 →
      (fun R => if R ∈ C then ℓ R else 0) ⬝ᵥ w = 0 → w = 0 := by
  intro w hw hl
  have hfix : ∀ R, w R = ((G.meanMatrix Q).blockOn (↑C : Set V) *ᵥ w) R := fun R => by
    have := congrFun hw R
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    linarith
  have hoff : ∀ R ∉ C, w R = 0 := fun R hR => by
    rw [hfix R, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun S _ => by
      rw [Matrix.blockOn_of_notMem_left (fun h => hR (Finset.mem_coe.1 h)), zero_mul]
  obtain ⟨R₀, hR₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC.1
  have : Nonempty (↥C) := ⟨⟨R₀, hR₀⟩⟩
  have hirr := (isBlockClass_meanMatrix hQ hC.1).isIrreducible_submatrix
    (G.meanMatrix_nonneg fun R p => (hQ R p).le)
  have hsub : ∀ (f : V → ℝ) (i : ↥C), ((G.meanMatrix Q).submatrix ((↑) : ↥C → V) ((↑) : ↥C → V)
      *ᵥ fun j : ↥C => f j) i = ∑ S ∈ C, G.meanMatrix Q i S * f S := fun f i => by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_coe_sort C (fun S => G.meanMatrix Q i S * f S)
  obtain ⟨t, ht⟩ := Matrix.IsIrreducible.eq_smul hirr (z := fun j : ↥C => v j)
    (w := fun j : ↥C => w j) (r := 1) (fun i => (hperron i i.2).2.1)
    (fun i => by rw [hsub, (hperron i i.2).2.2.2, one_mul])
    (fun i => by
      rw [hsub, one_mul, hfix i, Matrix.blockOn_mulVec_apply_of_mem _ C _ i.2])
  have hlv : 0 < ∑ R ∈ C, ℓ R * v R :=
    Finset.sum_pos (fun R hR => mul_pos (hperron R hR).1 (hperron R hR).2.1) ⟨R₀, hR₀⟩
  have hl' : (fun R => if R ∈ C then ℓ R else 0) ⬝ᵥ w = t * ∑ R ∈ C, ℓ R * v R := by
    rw [dotProduct, Finset.mul_sum]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun R hR => by
      rw [show w R = t * v R from ht ⟨R, hR⟩]; ring
  have ht0 : t = 0 := by
    rw [hl] at hl'
    rcases mul_eq_zero.1 hl'.symm with h | h
    · exact h
    · exact absurd h hlv.ne'
  funext R
  by_cases hR : R ∈ C
  · rw [show w R = t * v R from ht ⟨R, hR⟩, ht0, zero_mul, Pi.zero_apply]
  · exact hoff R hR

/-- **The curvature of the tilt's block is the amplitude times the second moment.** With `ℓ` fixed
on the left and `v` fixed on the right by the block of `M_Q` on `C`, and any real `a`, the matrix
`K(R,T) = Σ_p Q(p|R)·c_p(T)·(a·Σ_{U ∈ C} c_p(U)·v_U − a·v_R)` has `⟨ℓ, K v⟩ = a·⟨ℓ, F''[v,v]⟩`. -/
theorem sum_mul_sum_curvature_eq (Q : G.ProdFun) (C : Finset V) {ℓ v : V → ℝ}
    (hleft : ∀ R ∈ C, ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R)
    (hright : ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * v S = v R) (a : ℝ) :
    ∑ R ∈ C, ℓ R * ∑ T ∈ C, (∑ p : G.Production R, Q R p * (G.mult R p T : ℝ) *
        (a * ∑ U ∈ C, (G.mult R p U : ℝ) * v U - a * v R)) * v T =
      a * ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, ∑ T ∈ C,
        (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T := by
  set m : ∀ R, G.Production R → ℝ := fun R p => ∑ U ∈ C, (G.mult R p U : ℝ) * v U with hm
  have hL : ∀ R, ∑ T ∈ C, (∑ p : G.Production R, Q R p * (G.mult R p T : ℝ) *
      (a * m R p - a * v R)) * v T = ∑ p : G.Production R, Q R p * (a * m R p - a * v R) * m R p :=
    fun R => by
      simp only [hm, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun T _ => by ring
  have hQd : ∀ R (p : G.Production R), ∑ S ∈ C, ∑ T ∈ C,
      (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T =
      m R p * m R p - ∑ S ∈ C, (G.mult R p S : ℝ) * v S * v S := fun R p => by
    simp only [hm, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
    · exact Finset.sum_congr rfl fun S hS => by simp [hS]
  have h3 : ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, (G.mult R p S : ℝ) * v S * v S =
      ∑ S ∈ C, ℓ S * v S * v S := by
    have : ∀ S ∈ C, ℓ S * v S * v S = ∑ R ∈ C, ℓ R * G.meanMatrix Q R S * v S * v S :=
      fun S hS => by
        rw [← hleft S hS, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl this]
    simp only [G.meanMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
  have h4 : ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * v R * m R p =
      ∑ R ∈ C, ℓ R * v R * v R := by
    refine Finset.sum_congr rfl fun R hR => ?_
    have hp : ∑ p : G.Production R, Q R p * m R p = v R := by
      rw [← hright R hR]
      simp only [hm, G.meanMatrix_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun p _ => by ring
    rw [show ∑ p : G.Production R, Q R p * v R * m R p =
        v R * ∑ p : G.Production R, Q R p * m R p by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring, hp]
    ring
  rw [Finset.sum_congr rfl fun R _ => by rw [hL R]]
  simp only [hQd]
  have e1 : ∀ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * (a * m R p - a * v R) * m R p -
      a * (ℓ R * ∑ p : G.Production R, Q R p * (m R p * m R p -
        ∑ S ∈ C, (G.mult R p S : ℝ) * v S * v S)) =
      a * (ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, (G.mult R p S : ℝ) * v S * v S) -
      a * (ℓ R * ∑ p : G.Production R, Q R p * v R * m R p) := fun R _ => by
    simp only [Finset.mul_sum (s := (Finset.univ : Finset (G.Production R))),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have := Finset.sum_congr rfl e1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h3, h4] at this
  linarith

omit [DecidableEq V] in
/-- A sum over every rule of a function vanishing off `C` is the sum over `C`. -/
theorem sum_univ_eq_sum_of_eq_zero (C : Finset V) {f h : V → ℝ} (hf : ∀ T ∈ C, f T = h T)
    (hz : ∀ T ∉ C, f T = 0) : ∑ T, f T = ∑ T ∈ C, h T := by
  rw [← Finset.sum_subset (Finset.subset_univ C) fun T _ hT => hz T hT]
  exact Finset.sum_congr rfl hf

/-- The production-weighted charge outside `C` splits into the charge per node and the mean
matrix outside `C`. -/
theorem sum_mul_charge_add_outside (γ P : G.ProdFun) (C : Finset V) (f : V → ℝ) (R : V) :
    ∑ p : G.Production R, P R p * (γ R p +
        ∑ T ∈ Finset.univ.filter (· ∉ C), (G.mult R p T : ℝ) * f T) =
      G.chargePerNode γ P R + ∑ T ∈ Finset.univ.filter (· ∉ C), G.meanMatrix P R T * f T := by
  simp only [chargePerNode_apply, G.meanMatrix_apply, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter (· ∉ C))]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun T _ =>
    Finset.sum_congr rfl fun p _ => by ring)

omit [DecidableEq V] in
/-- **The first-order change of the size-tilt rows.** Let `Q` be a production function of `G`, `p` a
production of the rule `R`, `c_p(U)` the number of references of `p` to `U`, `Z_x(U)` the real value
of the size transform of `Q` at `x` and `U`, and `g` a real function of the rules. If
`(1 − Z_x(U))/√(1 − x) → g(U)` as `x ↑ 1` at `U = R` and at every `U` that `p` references, then
`(Q(p|R) − Q^(x)(p|R))/√(1 − x) → Q(p|R)·(∑_U c_p(U)·g(U) − g(R))`, where `Q^(x)` are the rows of
the size tilt of `Q` at `x`. -/
theorem tendsto_sub_sizeTiltRows_div_sqrt_of_tendsto (Q : G.ProdFun) {R : V}
    (p : G.Production R) (g : V → ℝ)
    (hR : Tendsto (fun x => (1 - (BranchingGap.sizeTransform G Q x R).toReal) / Real.sqrt (1 - x))
      (𝓝[<] 1) (𝓝 (g R)))
    (href : ∀ U, G.mult R p U ≠ 0 →
      Tendsto (fun x => (1 - (BranchingGap.sizeTransform G Q x U).toReal) / Real.sqrt (1 - x))
        (𝓝[<] 1) (𝓝 (g U))) :
    Tendsto (fun x => (Q R p - G.sizeTiltRows Q x R p) / Real.sqrt (1 - x)) (𝓝[<] 1)
      (𝓝 (Q R p * (∑ U, (G.mult R p U : ℝ) * g U - g R))) := by
  set z : ℝ → V → ℝ := fun x T => (BranchingGap.sizeTransform G Q x T).toReal with hzdef
  set sq : ℝ → ℝ := fun x => Real.sqrt (1 - x) with hsq
  have hs0 : Tendsto sq (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝 1) (𝓝 (Real.sqrt (1 - 1))) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto 1)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hspos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < sq x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.2 (sub_pos.2 hx)
  have hz1 : ∀ T, Tendsto (fun x => (1 - z x T) / sq x) (𝓝[<] 1) (𝓝 (g T)) →
      Tendsto (fun x => z x T) (𝓝[<] 1) (𝓝 1) := fun T hT => by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hT.mul hs0)
    rw [mul_zero, sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hspos] with x hx
    rw [div_mul_cancel₀ _ hx.ne', sub_sub_cancel]
  have hprod := Finset.tendsto_one_sub_prod_pow_div Finset.univ (y := fun U x => z x U) (s := sq)
    (g := g) (G.mult R p) (fun U _ hc => hz1 U (href U hc)) (fun U _ hc => href U hc)
  have hxs : Tendsto (fun x => (1 - x) / sq x) (𝓝[<] 1) (𝓝 0) := by
    refine hs0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Real.div_sqrt).symm
  have hx1 : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := tendsto_const_nhds (x := Q R p) |>.mul
    (((hxs.add (hx1.mul hprod)).sub hR).div (hz1 R hR) one_ne_zero)
  simp only [zero_add, one_mul, div_one] at h
  refine h.congr' ?_
  filter_upwards [hspos, (hz1 R hR).eventually (eventually_gt_nhds zero_lt_one)] with x hs hz
  change Q R p * (((1 - x) / sq x + x * ((1 - ∏ U, z x U ^ G.mult R p U) / sq x) -
    (1 - z x R) / Real.sqrt (1 - x)) / z x R) = _
  rw [sizeTiltRows_apply]
  simp only [hzdef, hsq] at hz hs ⊢
  field_simp
  ring

/-- **The square-root law of the expected charge on a critical component, from the amplitude.** If,
on a critical component `C` with Perron vectors `ℓ, v`, `(1 − Z_x(T))/√(1 − x) → a·v(T)` at the
rules of `C` (`Z_x` the size transform), and at every rule `T` outside `C` met by a production at a
rule of `C` both `(1 − Z_x(T))/√(1 − x) → 0` and `Γ_x(T) → Γ_Q(T)`, then `√(1 − x)·Γ_x(S) →
⟨ℓ,d^γ⟩/(a·⟨ℓ,F''[v,v]⟩)·v(S)` at every rule `S` of `C`. Here `G` is admissible from `s` at the
charge `γ`, `Q` is proper and strictly positive with a mean matrix of spectral radius one, and both
`a` and `⟨ℓ,F''[v,v]⟩` are positive. -/
theorem tendsto_sqrt_mul_expectedCharge_of_amplitude {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1)
    {ℓ v : V → ℝ} {C : Finset V} (hC : IsCriticalComponent G Q C)
    (hperron : ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
      ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R)
    {a : ℝ} (ha : 0 < a)
    (hH : 0 < ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, ∑ T ∈ C,
        (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T)
    (hamp : ∀ T ∈ C, Tendsto (fun x => (1 - (BranchingGap.sizeTransform G Q x T).toReal) /
        Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 (a * v T)))
    (hout : ∀ R ∈ C, ∀ p : G.Production R, ∀ T ∉ C, G.mult R p T ≠ 0 →
      Tendsto (fun x => (1 - (BranchingGap.sizeTransform G Q x T).toReal) /
        Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x => G.expectedCharge γ (G.sizeTiltRows Q x) T) (𝓝[<] 1)
        (𝓝 (G.expectedCharge γ Q T)))
    {S : V} (hS : S ∈ C) :
    Tendsto (fun x => Real.sqrt (1 - x) * G.expectedCharge γ (G.sizeTiltRows Q x) S) (𝓝[<] 1)
      (𝓝 ((∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * (γ R p +
          ∑ T ∈ Finset.univ.filter (· ∉ C), (G.mult R p T : ℝ) * G.expectedCharge γ Q T)) /
        (a * ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, ∑ T ∈ C,
          (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T) *
        v S)) := by
  classical
  set H := ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * ∑ S ∈ C, ∑ T ∈ C,
    (G.mult R p S : ℝ) * ((G.mult R p T : ℝ) - if S = T then 1 else 0) * v S * v T with hHdef
  set P : ℝ → G.ProdFun := G.sizeTiltRows Q with hPdef
  set sq : ℝ → ℝ := fun x => Real.sqrt (1 - x) with hsq
  have hlim := tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le
  have hPQ : ∀ R (p : G.Production R), Tendsto (fun x => P x R p) (𝓝[<] 1) (𝓝 (Q R p)) :=
    fun R p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim R) p
  have hs0 : Tendsto sq (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝 1) (𝓝 (Real.sqrt (1 - 1))) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto 1)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hspos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < sq x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.2 (sub_pos.2 hx)
  have hsafe : ∀ᶠ x in 𝓝[<] (1 : ℝ), G.IsSubcriticalLaw (P x) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact (sizeTiltRows_safe_of_realRadius_le_one hadm.productive hQp hQ hcrit.le hx.1 hx.2).2.2
  set ℓC : V → ℝ := fun R => if R ∈ C then ℓ R else 0 with hℓC
  set vC : V → ℝ := fun R => if R ∈ C then v R else 0 with hvC
  set M : Matrix V V ℝ := (G.meanMatrix Q).blockOn (↑C : Set V) with hM
  set A : ℝ → Matrix V V ℝ := fun x => (G.meanMatrix (P x)).blockOn (↑C : Set V) with hA
  set E : ℝ → V → ℝ := fun x R => if R ∈ C then G.expectedCharge γ (P x) R else 0 with hEdef
  set b : ℝ → V → ℝ := fun x R => if R ∈ C then ∑ p : G.Production R, P x R p * (γ R p +
    ∑ T ∈ Finset.univ.filter (· ∉ C), (G.mult R p T : ℝ) * G.expectedCharge γ (P x) T)
    else 0 with hbdef
  set b₀ : V → ℝ := fun R => if R ∈ C then ∑ p : G.Production R, Q R p * (γ R p +
    ∑ T ∈ Finset.univ.filter (· ∉ C), (G.mult R p T : ℝ) * G.expectedCharge γ Q T)
    else 0 with hb₀
  set K : Matrix V V ℝ := Matrix.of fun R T => if R ∈ C ∧ T ∈ C then
    ∑ p : G.Production R, Q R p * (G.mult R p T : ℝ) *
      (a * ∑ U ∈ C, (G.mult R p U : ℝ) * v U - a * v R) else 0 with hK
  -- the Perron data on the padded block
  have hℓM : ℓC ᵥ* M = ℓC :=
    Matrix.vecMul_blockOn_ite_eq_self _ C fun S hS => (hperron S hS).2.2.1
  have hMv : M *ᵥ vC = vC :=
    Matrix.mulVec_blockOn_ite_eq_self _ C fun R hR => (hperron R hR).2.2.2
  have hinj := bordered_injective_of_isCriticalComponent hQ hC hperron
  obtain ⟨R₀, hR₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC.1
  have hℓv : ℓC ⬝ᵥ vC = ∑ R ∈ C, ℓ R * v R :=
    sum_univ_eq_sum_of_eq_zero C (fun R hR => by simp [hℓC, hvC, hR])
      (fun R hR => by simp [hℓC, hR])
  have hℓvpos : 0 < ∑ R ∈ C, ℓ R * v R :=
    Finset.sum_pos (fun R hR => mul_pos (hperron R hR).1 (hperron R hR).2.1) ⟨R₀, hR₀⟩
  -- the curvature
  have hκ : ℓC ⬝ᵥ (K *ᵥ vC) = a * H := by
    rw [hHdef, ← sum_mul_sum_curvature_eq Q C (fun R hR => (hperron R hR).2.2.1)
      (fun R hR => (hperron R hR).2.2.2) a, dotProduct]
    refine sum_univ_eq_sum_of_eq_zero C (fun R hR => ?_) (fun R hR => by simp [hℓC, hR])
    simp only [hℓC, if_pos hR, Matrix.mulVec, dotProduct]
    congr 1
    exact sum_univ_eq_sum_of_eq_zero C (fun T hT => by simp [hK, hvC, hR, hT])
      (fun T hT => by simp [hvC, hT])
  -- the source
  have hE : ∀ᶠ x in 𝓝[<] (1 : ℝ), E x - A x *ᵥ E x = b x := by
    filter_upwards [hsafe] with x hx
    funext R
    have haff := congrFun (ChargedChartBijection.expectedCharge_eq_affine hx γ) R
    rw [Pi.add_apply, Matrix.mulVec, dotProduct] at haff
    rw [Pi.sub_apply]
    by_cases hR : R ∈ C
    · rw [hA, Matrix.blockOn_mulVec_apply_of_mem _ C _ hR]
      simp only [hEdef, hbdef, if_pos hR]
      rw [Finset.sum_congr rfl fun T hT => by rw [if_pos hT], sum_mul_charge_add_outside, haff,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C), Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      ring
    · simp only [hEdef, hbdef, hR, if_false, zero_sub, neg_eq_zero]
      simp only [hA, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun T _ => by
        rw [Matrix.blockOn_of_notMem_left (fun h => hR (Finset.mem_coe.1 h)), zero_mul]
  have hb : Tendsto b (𝓝[<] 1) (𝓝 b₀) := by
    refine tendsto_pi_nhds.2 fun R => ?_
    by_cases hR : R ∈ C
    · simp only [hbdef, hb₀, if_pos hR]
      refine tendsto_finsetSum _ fun p _ => (hPQ R p).mul (tendsto_const_nhds.add
        (tendsto_finsetSum _ fun T hT => ?_))
      by_cases hc : G.mult R p T = 0
      · simp only [hc, Nat.cast_zero, zero_mul]
        exact tendsto_const_nhds
      · exact tendsto_const_nhds.mul
          (hout R hR p T (Finset.mem_filter.1 hT).2 hc).2
    · simp only [hbdef, hb₀, hR, if_false]
      exact tendsto_const_nhds
  -- the tilt's rows, scaled
  have hQP : ∀ R ∈ C, ∀ p : G.Production R, Tendsto (fun x => (Q R p - P x R p) / sq x)
      (𝓝[<] 1) (𝓝 (Q R p * (a * ∑ U ∈ C, (G.mult R p U : ℝ) * v U - a * v R))) := by
    intro R hR p
    have hg : ∑ U, (G.mult R p U : ℝ) * (if U ∈ C then a * v U else 0) =
        a * ∑ U ∈ C, (G.mult R p U : ℝ) * v U := by
      rw [Finset.mul_sum]
      exact sum_univ_eq_sum_of_eq_zero C (fun U hU => by simp [hU]; ring)
        (fun U hU => by simp [hU])
    have h := tendsto_sub_sizeTiltRows_div_sqrt_of_tendsto Q p
      (fun U => if U ∈ C then a * v U else 0) (by simpa only [if_pos hR] using hamp R hR)
      (fun U hc => by
        by_cases hU : U ∈ C
        · simp only [if_pos hU]; exact hamp U hU
        · simp only [if_neg hU]; exact (hout R hR p U hU hc).1)
    rw [hg, if_pos hR] at h
    exact h
  have hKt : Tendsto (fun x => (sq x)⁻¹ • (M - A x)) (𝓝[<] 1) (𝓝 K) := by
    refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun T => ?_
    by_cases h : R ∈ C ∧ T ∈ C
    · have hlimit := tendsto_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) =>
        (hQP R h.1 p).mul_const (G.mult R p T : ℝ)
      have hK' : K R T = ∑ p : G.Production R, Q R p *
          (a * ∑ U ∈ C, (G.mult R p U : ℝ) * v U - a * v R) * (G.mult R p T : ℝ) := by
        simp only [hK, Matrix.of_apply, if_pos h]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hK']
      refine hlimit.congr fun x => ?_
      simp only [Matrix.smul_apply, Matrix.sub_apply, hM, hA,
        Matrix.blockOn_of_mem (Finset.mem_coe.2 h.1) (Finset.mem_coe.2 h.2), smul_eq_mul,
        G.meanMatrix_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · have h0 : ∀ N : Matrix V V ℝ, N.blockOn (↑C : Set V) R T = 0 := fun N => by
        simp only [Matrix.blockOn, Matrix.of_apply, Finset.mem_coe]
        exact if_neg h
      simp only [Matrix.smul_apply, Matrix.sub_apply, hM, hA, h0, sub_zero, smul_zero, hK,
        Matrix.of_apply, if_neg h]
      exact tendsto_const_nhds
  have key := Matrix.tendsto_smul_of_resolvent hℓM hMv hinj (by rw [hℓv]; exact hℓvpos.ne')
    hspos hs0 hKt (by rw [hκ]; exact (mul_pos ha hH).ne') hE hb
  have h1 := tendsto_pi_nhds.1 key S
  have hlb : ℓC ⬝ᵥ b₀ = ∑ R ∈ C, ℓ R * ∑ p : G.Production R, Q R p * (γ R p +
      ∑ T ∈ Finset.univ.filter (· ∉ C), (G.mult R p T : ℝ) * G.expectedCharge γ Q T) :=
    sum_univ_eq_sum_of_eq_zero C (fun R hR => by simp [hℓC, hb₀, hR])
      (fun R hR => by simp [hℓC, hR])
  rw [hκ, hlb] at h1
  simp only [Pi.smul_apply, smul_eq_mul, hEdef, hvC, if_pos hS] at h1
  exact h1

/-- **`1 − Z_x(T)` is `o(√(1 − x))` as `x ↑ 1`** at a proper, strictly positive, subcritical law:
`(1 − Z_x(T))/√(1 − x) → 0`, from `0 ≤ 1 − Z_x(T) ≤ (1 − x)·E|τ|`. Here `G` is productive. -/
theorem tendsto_one_sub_sizeTransform_div_sqrt_of_isSubcriticalLaw (hprod : G.Productive)
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hsub : G.IsSubcriticalLaw P) (T : V) :
    Tendsto (fun x => (1 - (BranchingGap.sizeTransform G P x T).toReal) / Real.sqrt (1 - x))
      (𝓝[<] 1) (𝓝 0) := by
  have hρ : (G.meanMatrix P).realRadius ≤ 1 := ((Matrix.realRadius_lt_one_iff _).2 hsub).le
  have hone := sizeTransform_one_eq_one_of_realRadius_le_one hprod hPp hPpos hρ T
  set E : ℝ≥0∞ := ∑' τ : G.Derivation T,
    (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob P) with hEdef
  have hE : E = ENNReal.ofReal (G.expectedCharge G.unitCharge P T) :=
    tsum_nodeCount_mul_ofReal_prob_eq_expectedCharge hPp hsub T
  have hEne : E ≠ ⊤ := by rw [hE]; exact ENNReal.ofReal_ne_top
  have hone' : ∑' τ : G.Derivation T, ENNReal.ofReal (τ.prob P) = 1 := by
    rw [← hone, BranchingGap.sizeTransform_one]
  have hbound : ∀ x : ℝ, 0 < x → x < 1 →
      1 ≤ BranchingGap.sizeTransform G P x T + ENNReal.ofReal (1 - x) * E := by
    intro x hx0 hx1
    have hterm : ∀ τ : G.Derivation T, ENNReal.ofReal (τ.prob P) ≤
        ENNReal.ofReal x ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob P) +
          ENNReal.ofReal (1 - x) *
            ((DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob P)) := by
      intro τ
      set n := DerivationLaw.nodeCount τ
      have hb : (1 : ℝ) ≤ x ^ n + (1 - x) * n := by
        have := one_add_mul_le_pow (a := x - 1) (by linarith) n
        rw [add_sub_cancel] at this
        nlinarith
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal x ^ n + ENNReal.ofReal (1 - x) * n := by
        rw [← ENNReal.ofReal_pow hx0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
          (by linarith), ← ENNReal.ofReal_add (by positivity) (by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith)]
        exact ENNReal.one_le_ofReal.2 hb
      calc ENNReal.ofReal (τ.prob P) = 1 * ENNReal.ofReal (τ.prob P) := (one_mul _).symm
        _ ≤ (ENNReal.ofReal x ^ n + ENNReal.ofReal (1 - x) * n) * ENNReal.ofReal (τ.prob P) :=
          mul_le_mul_left h1 _
        _ = _ := by ring
    calc (1 : ℝ≥0∞) = ∑' τ : G.Derivation T, ENNReal.ofReal (τ.prob P) := hone'.symm
      _ ≤ ∑' τ : G.Derivation T,
          (ENNReal.ofReal x ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob P) +
            ENNReal.ofReal (1 - x) *
              ((DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob P))) :=
        ENNReal.tsum_le_tsum hterm
      _ = BranchingGap.sizeTransform G P x T + ENNReal.ofReal (1 - x) * E := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
        rfl
  have hle : ∀ x : ℝ, 0 < x → x < 1 →
      0 ≤ 1 - (BranchingGap.sizeTransform G P x T).toReal ∧
        1 - (BranchingGap.sizeTransform G P x T).toReal ≤ (1 - x) * E.toReal := by
    intro x hx0 hx1
    have hZ1 : BranchingGap.sizeTransform G P x T ≤ 1 := by
      rw [← hone]; exact BranchingGap.sizeTransform_mono G P hx1.le T
    have hZne : BranchingGap.sizeTransform G P x T ≠ ⊤ := ne_top_of_le_ne_top
      ENNReal.one_ne_top hZ1
    refine ⟨?_, ?_⟩
    · have := ENNReal.toReal_mono ENNReal.one_ne_top hZ1
      simpa using this
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hZne, ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top hEne⟩) (hbound x hx0 hx1)
      rw [ENNReal.toReal_add hZne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
      simp only [ENNReal.toReal_one] at h
      linarith
  have hup : Tendsto (fun x : ℝ => Real.sqrt (1 - x) * E.toReal) (𝓝[<] 1) (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
        (tendsto_const_nhds.sub tendsto_id)
      simpa using this.mono_left nhdsWithin_le_nhds
    have := ((Real.continuous_sqrt.tendsto 0).comp hc).mul_const E.toReal
    simpa using this
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact div_nonneg (hle x hx.1 hx.2).1 (Real.sqrt_nonneg _)
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have h1 : 0 < 1 - x := by linarith [hx.2]
    calc (1 - (BranchingGap.sizeTransform G P x T).toReal) / Real.sqrt (1 - x)
        ≤ (1 - x) * E.toReal / Real.sqrt (1 - x) :=
          div_le_div_of_nonneg_right (hle x hx.1 hx.2).2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - x) * E.toReal := by
        rw [mul_div_right_comm, Real.div_sqrt]

/-- **`1 − Z_x(T)` is `o(√(1 − x))` as `x ↑ 1` below the critical components**: at a rule reaching
no critical component, `(1 − Z_x(T))/√(1 − x) → 0`. Here `G` is productive, `Q` is proper and
strictly positive and the mean matrix of `Q` has spectral radius one. -/
theorem tendsto_one_sub_sizeTransform_div_sqrt_of_not_reachesCritical (hprod : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius = 1) {T : V} (hT : ¬ G.ReachesCritical Q T) :
    Tendsto (fun x => (1 - (BranchingGap.sizeTransform G Q x T).toReal) / Real.sqrt (1 - x))
      (𝓝[<] 1) (𝓝 0) := by
  classical
  have hV : Nonempty V := ⟨T⟩
  set D := Condensation.downClosure G T with hDdef
  have hTD : T ∈ D := (Condensation.mem_downClosure G T T).2 (Or.inl rfl)
  have hrad : ∀ S ∈ D, (G.meanMatrix Q).componentRadius (Condensation.component G S) < 1 := by
    intro S hS
    rcases componentRadius_lt_one_or_isCriticalComponent (fun R p => (hQ R p).le) hcrit.le S with
      h | h
    · exact h
    · exfalso
      refine hT ⟨_, h, S, (Condensation.mem_component_iff _ _ _).2 (Or.inl rfl), ?_⟩
      rcases (Condensation.mem_downClosure G T S).1 hS with rfl | hr
      · exact Relation.ReflTransGen.refl
      · exact Relation.reflTransGen_iff_eq_or_transGen.2 (Or.inr hr)
  obtain ⟨hWp, hW, hWs⟩ := sizeTiltRows_safe_of_realRadius_le_one hprod hQp hQ hcrit.le
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  set W := G.sizeTiltRows Q (1 / 2) with hWdef
  set f : G.ProdFun → G.ProdFun := fun X T q => if T ∈ D then X T q else W T q with hfdef
  have hfp : G.IsProperLaw (f Q) :=
    ⟨fun R q => by
      by_cases hR : R ∈ D
      · simp only [hfdef, if_pos hR]; exact hQp.1 R q
      · simp only [hfdef, if_neg hR]; exact hWp.1 R q,
     fun R => by
      by_cases hR : R ∈ D
      · simp only [hfdef, if_pos hR]; exact hQp.2 R
      · simp only [hfdef, if_neg hR]; exact hWp.2 R⟩
  have hfQ : G.IsPositiveLaw (f Q) := fun T q => by
    by_cases hT : T ∈ D
    · simp only [hfdef, if_pos hT]; exact hQ T q
    · simp only [hfdef, if_neg hT]; exact hW T q
  have hMrow : ∀ T ∈ D, ∀ S, G.meanMatrix (f Q) T S = G.meanMatrix Q T S := fun T hT S => by
    simp only [meanMatrix_apply, hfdef, if_pos hT]
  have hMrowW : ∀ T ∉ D, ∀ S, G.meanMatrix (f Q) T S = G.meanMatrix W T S := fun T hT S => by
    simp only [meanMatrix_apply, hfdef, if_neg hT]
  have hblock : ∀ A : Finset V, A ⊆ D →
      (G.meanMatrix (f Q)).blockOn (A : Set V) = (G.meanMatrix Q).blockOn (A : Set V) := by
    intro A hA
    ext i j
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj),
          Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj), hMrow i (hA hi)]
      · rw [Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h')),
          Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h'))]
    · rw [Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h')),
        Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h'))]
  have hnn : ∀ i j, 0 ≤ G.meanMatrix (f Q) i j := G.meanMatrix_nonneg fun T q => (hfQ T q).le
  have hDrad : (G.meanMatrix (f Q)).componentRadius D < 1 := by
    have h := PoweredDivergence.componentRadius_downClosure_lt_one (β := 1) (s := T) hfQ
      (fun C hC ⟨T', hTC, hTD'⟩ => by
        rw [poweredMatrix_one]
        have hCD : C ⊆ D := fun S hS => mem_downClosure_of_mem_cycComponents hC hTC hTD' hS
        rw [Matrix.componentRadius_eq, hblock C hCD, ← Matrix.componentRadius_eq,
          ← CensusShape.component_eq_of_mem_cycComponents hC hTC]
        exact hrad T' hTD')
    rwa [poweredMatrix_one] at h
  have hfwd : (G.meanMatrix (f Q)).ForwardClosed (D : Set V) := by
    intro i hi j hij
    rw [meanMatrix_apply] at hij
    obtain ⟨q, hq⟩ : ∃ q : G.Production i, G.mult i q j ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hij
    exact PoweredDivergence.mem_downClosure_of_mult (Finset.mem_coe.1 hi) hq
  have hsub : G.IsSubcriticalLaw (f Q) := by
    unfold IsSubcriticalLaw
    rw [Matrix.spectralRadius_eq_max_of_forwardClosed hnn hfwd]
    refine max_lt ((Matrix.realRadius_lt_one_iff _).1 hDrad) ?_
    have hc : (G.meanMatrix (f Q)).blockOn (D : Set V)ᶜ =
        (G.meanMatrix W).blockOn (D : Set V)ᶜ := by
      ext i j
      by_cases hi : i ∈ (D : Set V)ᶜ
      · by_cases hj : j ∈ (D : Set V)ᶜ
        · rw [Matrix.blockOn_of_mem hi hj, Matrix.blockOn_of_mem hi hj,
            hMrowW i (fun h => hi (Finset.mem_coe.2 h))]
        · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj]
      · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi]
    rw [hc]
    exact lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le
      (G.meanMatrix_nonneg fun T q => (hW T q).le) _) hWs
  have hsz : ∀ x : ℝ, BranchingGap.sizeTransform G Q x T =
      BranchingGap.sizeTransform G (f Q) x T := fun x => by
    unfold BranchingGap.sizeTransform
    refine tsum_congr fun τ => ?_
    rw [Skeleton.prob_congr_of_reachClosed (D := D) (Q' := f Q)
      (fun T' hT' p S hS => PoweredDivergence.mem_downClosure_of_mult hT' (p := p) hS)
      (fun T' hT' p => by simp only [hfdef, if_pos hT']) τ hTD]
  simp only [hsz]
  exact tendsto_one_sub_sizeTransform_div_sqrt_of_isSubcriticalLaw hprod hfp hfQ hsub T

end Skeleton

end PricedGrammars

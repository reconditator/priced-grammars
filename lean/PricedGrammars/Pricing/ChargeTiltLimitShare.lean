/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.TotalCharge.SolvedChargeAmplitude
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.Analysis.PowerScales
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# The limit share along the tilt by a charge

Let `Q` be a proper law and `ζ` a charge positive on the productions of positive probability. For
`t > 0` the charge tilt weights `Q(p|R) e^{−t ζ(p)}` name a law `Q_t`; at the unit charge it is the
size tilt of `Q` at `x = e^{−t}`. As `t ↓ 0` the rows of `Q_t` tend to the rows `Q̂` of `Q`
conditioned on finishing, at every rule that may finish. At a second charge `η`, positive on the
productions of positive probability, the share the chart reads off `Q_t` for a production `p` of `R`
tends to

`n_R Q̂(p|R) ([h(R) = 0] η(p) + Σ_{h(S) = h(R)} c_p(S) β_S) / β_R`,

`h` the critical height and `β` the solved-charge amplitude: at a rule of positive critical height a
production keeps, of its solved charge, only the references of the critical height of the rule. The
limit belongs to this path: along other laws that tend to the same law the shares can have another
limit, as at the rule `S` of `PricedGrammars.PathSplitWitness.chartInv_limit_depends_on_path`.

## Main results

* `PricedGrammars.Skeleton.tendsto_chartInv_namedRows_chargeTiltWeights` — the limit share along the
  tilt by a charge `ζ`, at nonnegative charges `ζ` and `η` positive on the productions of positive
  probability.
* `PricedGrammars.Skeleton.tendsto_chartInv_sizeTiltRows` — the limit share along the size tilt.
* `PricedGrammars.Skeleton.tendsto_namedRows_chargeTiltWeights` — the rows of the named laws tend to
  the rows conditioned on finishing, at every nonnegative charge `ζ`.
* `PricedGrammars.Skeleton.criticalHeight_le_of_extinctionDualRows_pos` — a rule referenced by a
  production of positive probability under the conditioned rows has at most the critical height of
  the rule that refers to it.

## Modeling decisions

* The laws along a tilt are named laws, `PricedGrammars.Skeleton.namedRows` of the charge tilt
  weights; their shares at a charge are read off by the chart, `PricedGrammars.Skeleton.chartInv`.
* The limits are stated at the rules that may finish. At a rule that never finishes the rows of the
  named law are zero.

## Scope

* The law is any proper law on a finite grammar, with any number of critical classes in any order.
* Nothing is stated here on the limit along any other path, and no rate of convergence is given.

## Tags

share vector, charge tilt, size tilt, critical height, solved-charge amplitude
-/

@[expose] public section

open Filter Matrix Topology PricedGrammars.DepthTail PricedGrammars.DerivationLaw

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}
variable (hQ : G.IsProperLaw Q)
include hQ

omit [DecidableEq V] in
/-- The rows of the law named by the charge tilt weights are
`Q(p|R) e^{−t ζ(p)} Π_S φ_S(t) ^ {c_p(S)} / φ_R(t)`, `φ` the charge transform. Here `Q` is a proper
law. -/
theorem namedRows_chargeTiltWeights_apply {ζ : G.ProdFun} (t : ℝ) (R : V) (p : G.Production R) :
    G.namedRows (G.chargeTiltWeights Q ζ t) R p = Q R p * Real.exp (-(t * ζ R p)) *
      (∏ S, G.chargeTransform Q ζ t S ^ G.mult R p S) / G.chargeTransform Q ζ t R := by
  rw [namedRows_apply]
  simp only [chargeTransform_eq_toReal hQ.1,
    NamedLaw.treeTotal_eq_sizeTransform _ (chargeTiltWeights_nonneg hQ.1 t), chargeTiltWeights]

omit [DecidableEq V] in
/-- **The laws along the tilt by a charge approach the law conditioned on finishing**: at every
nonnegative charge and every rule that may finish, the rows tend to the rows conditioned on
finishing as `t ↓ 0`. Here `Q` is a proper law. -/
theorem tendsto_namedRows_chargeTiltWeights {ζ : G.ProdFun} (hζ : ∀ R p, 0 ≤ ζ R p) {R : V}
    (hR : 0 < G.extinctionVector Q R) (p : G.Production R) :
    Tendsto (fun t => G.namedRows (G.chargeTiltWeights Q ζ t) R p) (𝓝[>] 0)
      (𝓝 (G.extinctionDualRows Q R p)) := by
  simp only [namedRows_chargeTiltWeights_apply hQ]
  have h1 : Tendsto (fun t => Real.exp (-(t * ζ R p))) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun t : ℝ => Real.exp (-(t * ζ R p))) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have h := (((h1.const_mul (Q R p)).mul (tendsto_finsetProd Finset.univ fun S _ =>
    (tendsto_chargeTransform hQ hζ S).pow (G.mult R p S))).div (tendsto_chargeTransform hQ hζ R)
      hR.ne')
  rwa [mul_one] at h

/-- A rule referenced by a production of positive probability under the law conditioned on finishing
has at most the critical height of the rule that refers to it. Here `Q` is a proper law. -/
theorem criticalHeight_le_of_extinctionDualRows_pos {R S : V} {p : G.Production R}
    (hp : 0 < G.extinctionDualRows Q R p) (hS : G.mult R p S ≠ 0) :
    G.criticalHeight Q S ≤ G.criticalHeight Q R := by
  rw [← ruleHeight_conditionedSystem hQ S 0, ← ruleHeight_conditionedSystem hQ R 0]
  let k : (G.conditionedSystem Q hQ).Monomial (R, 0) := some ⟨⟨p, fun _ => 0⟩, Subsingleton.elim _
      _⟩
  refine ruleHeight_le_of_exponent_pos (F := G.conditionedSystem Q hQ) (k := k) ?_ ?_
  · exact hp.trans_eq (coeff_conditionedSystem hQ R p (fun _ => 0) 0 (Subsingleton.elim _ _)).symm
  · exact (Nat.pos_of_ne_zero hS).trans_eq (exponent_conditionedSystem hQ R 0
      ⟨⟨p, fun _ => 0⟩, Subsingleton.elim _ _⟩ S 0).symm

/-- **The limit share along the tilt by a charge.** Let `ζ` and `η` be nonnegative charges positive
on the productions of positive probability of a proper law `Q`, and `Q_t` the law named by the
weights `Q(p|R) e^{−t ζ(p)}`. As `t ↓ 0`, at every rule `R` that may finish, the share the chart at
`η` reads off `Q_t` for `p` tends to
`n_R Q̂(p|R) ([h(R) = 0] η(p) + Σ_{h(S) = h(R)} c_p(S) β_S) / β_R`, `β` the solved-charge amplitude
of `η` along this tilt, `Q̂` the rows of `Q` conditioned on finishing and `h` the critical height.
-/
theorem tendsto_chartInv_namedRows_chargeTiltWeights {ζ η : G.ProdFun} (hζ0 : ∀ R p, 0 ≤ ζ R p)
    (hζ : ∀ R p, 0 < Q R p → 0 < ζ R p) (hη0 : ∀ R p, 0 ≤ η R p)
    (hη : ∀ R p, 0 < Q R p → 0 < η R p) {R : V} (hR : 0 < G.extinctionVector Q R)
    (p : G.Production R) :
    Tendsto (fun t => G.chartInv η (G.namedRows (G.chargeTiltWeights Q ζ t)) R p) (𝓝[>] 0)
      (𝓝 ((G.n R : ℝ) * G.extinctionDualRows Q R p *
        ((if G.criticalHeight Q R = 0 then η R p else 0) +
          ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
            (G.mult R p S : ℝ) * G.solvedChargeAmplitude Q hQ ζ η S else 0) /
        G.solvedChargeAmplitude Q hQ ζ η R)) := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hβ := solvedChargeAmplitude_pos hQ hζ0 hζ hη0 hη R
  rcases (extinctionDualRows_nonneg hQ R p).eq_or_lt with hp | hp
  · have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        G.chartInv η (G.namedRows (G.chargeTiltWeights Q ζ t)) R p = 0 := by
      filter_upwards [hpos] with t ht
      have h1 : G.namedRows (G.chargeTiltWeights Q ζ t) R p = 0 := by
        rw [extinctionDualRows_apply, eq_comm, div_eq_zero_iff, or_iff_left hR.ne',
          mul_eq_zero, Finset.prod_eq_zero_iff] at hp
        rw [namedRows_chargeTiltWeights_apply hQ]
        rcases hp with hp | ⟨S, -, hS⟩
        · simp [hp]
        · have hS1 : G.extinctionVector Q S = 0 := eq_zero_of_pow_eq_zero hS
          have hS2 : G.mult R p S ≠ 0 := fun h' => by
            rw [h', pow_zero] at hS
            exact one_ne_zero hS
          rw [Finset.prod_eq_zero (Finset.mem_univ S) (by
            rw [← extinctionVector_mul_one_sub_transformDeficit hQ hζ0 ht.le S 0, hS1, zero_mul,
              zero_pow hS2]), mul_zero, zero_div]
      rw [chartInv_apply, h1, mul_zero, zero_mul, zero_div]
    rw [← hp, mul_zero, zero_mul, zero_div]
    exact tendsto_const_nhds.congr' (h0.mono fun t ht => ht.symm)
  set a : V → ℝ := fun S => ((2 : ℝ) ^ G.criticalHeight Q S)⁻¹ with ha
  have hnum : Tendsto (fun t => t ^ (1 - a R) * η R p + ∑ S, (G.mult R p S : ℝ) *
      (t ^ (1 - a R) * G.expectedCharge η (G.namedRows (G.chargeTiltWeights Q ζ t)) S)) (𝓝[>] 0)
      (𝓝 ((if G.criticalHeight Q R = 0 then η R p else 0) +
          ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
            (G.mult R p S : ℝ) * G.solvedChargeAmplitude Q hQ ζ η S else 0)) := by
    refine Tendsto.add ?_ (tendsto_finsetSum _ fun S _ => ?_)
    · have h1 := Real.tendsto_rpow_mul_of_le (p := 0) (q := 1 - a R) (f := fun _ => η R p)
        tendsto_id (sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
        (L := η R p) (by simp)
      refine Tendsto.congr_limit h1 (if_congr ?_ rfl rfl)
      rw [eq_comm, sub_eq_zero, eq_comm, ha]
      simpa using Real.inv_two_pow_inj (m := G.criticalHeight Q R) (n := 0)
    · by_cases hS : G.mult R p S = 0
      · simp [hS]
      have hqS : 0 < G.extinctionVector Q S := extinctionVector_pos_of_mult_ne_zero hQ hp hS
      have hle := criticalHeight_le_of_extinctionDualRows_pos hQ hp hS
      have h1 := (Real.tendsto_rpow_mul_of_le tendsto_id
        (sub_le_sub_left (Real.inv_two_pow_le hle) 1)
        (tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights hQ hζ0 hζ hη0 hqS)).const_mul
            (G.mult R p S : ℝ)
      refine Tendsto.congr_limit h1 ?_
      rw [mul_ite, mul_zero]
      refine if_congr ?_ rfl rfl
      rw [sub_right_inj, Real.inv_two_pow_inj]
  have h := ((((tendsto_namedRows_chargeTiltWeights hQ hζ0 hR p).const_mul (G.n R : ℝ)).mul
      hnum).div
    (tendsto_rpow_mul_expectedCharge_namedRows_chargeTiltWeights hQ hζ0 hζ hη0 hR) hβ.ne')
  refine h.congr' ?_
  filter_upwards [hpos] with t ht
  have ht1 : 0 < t ^ (1 - a R) := Real.rpow_pos_of_pos ht _
  rw [chartInv_apply, prodChargeAtExpected_apply, Pi.div_apply]
  have h2 : t ^ (1 - a R) * η R p + ∑ S, (G.mult R p S : ℝ) *
      (t ^ (1 - a R) * G.expectedCharge η (G.namedRows (G.chargeTiltWeights Q ζ t)) S) =
      t ^ (1 - a R) * (η R p + ∑ S, (G.mult R p S : ℝ) *
        G.expectedCharge η (G.namedRows (G.chargeTiltWeights Q ζ t)) S) := by
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun S _ => by ring)
  rw [h2, mul_left_comm, mul_div_mul_left _ _ ht1.ne']

/-! ### The size tilt -/

/-- **The limit share along the size tilt.** At a proper law `Q` and a nonnegative charge `η`
positive on the productions of positive probability, at every rule `R` that may finish, the share
the chart at `η` reads off the size tilt of `Q` at `x` for the production `p` tends, as `x ↑ 1`, to
`n_R Q̂(p|R) ([h(R) = 0] η(p) + Σ_{h(S) = h(R)} c_p(S) β_S) / β_R`, `β` the solved-charge amplitude
of `η` along the tilt by the unit charge, `Q̂` the rows of `Q` conditioned on finishing and `h` the
critical height. -/
theorem tendsto_chartInv_sizeTiltRows {η : G.ProdFun} (hη0 : ∀ R p, 0 ≤ η R p)
    (hη : ∀ R p, 0 < Q R p → 0 < η R p) {R : V} (hR : 0 < G.extinctionVector Q R)
    (p : G.Production R) :
    Tendsto (fun x => G.chartInv η (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
      (𝓝 ((G.n R : ℝ) * G.extinctionDualRows Q R p *
        ((if G.criticalHeight Q R = 0 then η R p else 0) +
          ∑ S, if G.criticalHeight Q S = G.criticalHeight Q R then
            (G.mult R p S : ℝ) * G.solvedChargeAmplitude Q hQ G.unitCharge η S else 0) /
        G.solvedChargeAmplitude Q hQ G.unitCharge η R)) := by
  refine ((tendsto_chartInv_namedRows_chargeTiltWeights hQ (ζ := G.unitCharge) (fun _ _ =>
      zero_le_one)
    (fun _ _ _ => one_pos) hη0 hη hR p).comp Real.tendsto_neg_log_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have h := sizeTiltRows_exp_eq Q (-Real.log x)
  rw [neg_neg, Real.exp_log hx.1] at h
  rw [h]
  rfl

end PricedGrammars.Skeleton

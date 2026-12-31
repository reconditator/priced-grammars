/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedLfp
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Order.EngelCauchySchwarz
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Pricing.ThomsonEquality

/-!
# Dirichlet's principle for the solved charge

A policy gives every production a vector of probabilities, summing to one, over "stop at the
production's own charge" and "descend to one of its reference occurrences". Its conductance is the
least solution of `C(R) = Σ_p w_p·(θ_{p,0}²/γ(p) + Σ_i θ_{p,i}²·C(S_i))` in `[0, ∞]^V`, with
`w_p = m_p/n_R`. The reciprocal of the solved charge is at most the conductance of every policy,
with equality at the policy that stops at a production with probability `γ(p)/Γ̄(p)` and descends to
occurrence `i` with probability `Γ̄(S_i)/Γ̄(p)`.

## Main definitions

* `Skeleton.ConductancePolicy` — a policy on the skeleton.
* `Skeleton.conductanceStep`, `Skeleton.conductance` — the conductance system of a policy and its
  least solution in `ℝ≥0∞`.
* `Skeleton.solvedPolicy` — the policy `θ*` built from a fixed point.

## Main results

Throughout, the skeleton is productive, the charge `γ` is positive and `m` are unnormalised
shares (positive).

* `Skeleton.conductance_ne_zero_of_conductanceStep_le` — on a productive skeleton every
  pre-solution of the conductance system is nonzero at every rule.
* `Skeleton.ofReal_inv_chargedLfp_le_conductance` — Dirichlet's inequality
  `1/Γ̄ ≤ C_θ` for every policy.
* `Skeleton.conductance_solvedPolicy` — equality at `θ*`.

## Modeling decisions

* The references of a production are the pairs `Σ S, Fin (c_p(S))`; a policy may treat two
  references to the same rule differently.
* Shares are unnormalised and positive and the normalised share is `m_p/n_R`.
* Values are in `ℝ≥0∞`; coefficients enter through `ENNReal.ofReal`.

## Scope

Uniqueness of the optimal policy is not treated here, and neither is the matrix of the conductance
system at `θ*`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- A **policy**: for every production, nonnegative probabilities, summing to one, of stopping at
its
own charge and of descending to each of its reference occurrences. -/
structure ConductancePolicy where
  /-- The probability `θ_{p,0}` of stopping at the production's own charge. -/
  stop : ∀ R, G.Production R → ℝ
  /-- The probability `θ_{p,i}` of descending to the reference occurrence `i`. -/
  step : ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ
  stop_nonneg : ∀ R p, 0 ≤ stop R p
  step_nonneg : ∀ R p o, 0 ≤ step R p o
  sum_eq_one : ∀ R (p : G.Production R), stop R p + ∑ o, step R p o = 1

variable {G} {γ m : G.ProdFun}

/-- **The conductance system** of a policy:
`C ↦ (R ↦ Σ_p (m_p/n_R)·(θ_{p,0}²/γ(p) + Σ_i θ_{p,i}²·C(S_i)))` in `ℝ≥0∞`. JUNK VALUE: a stop term
with `γ(p) ≤ 0` enters as `0`, and so does a production with `m_p ≤ 0`. -/
noncomputable def conductanceStep (θ : G.ConductancePolicy) (γ m : G.ProdFun) (C : V → ℝ≥0∞) :
    V → ℝ≥0∞ := fun R =>
  ∑ p : G.Production R, ENNReal.ofReal (m R p / (G.n R : ℝ)) *
    (ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (θ.step R p o ^ 2) * C o.1)

lemma conductanceStep_mono (θ : G.ConductancePolicy) : Monotone (G.conductanceStep θ γ m) :=
  fun _ _ h R => by
    unfold conductanceStep
    gcongr with p o
    exact h o.1

variable (G γ m) in
/-- The conductance map as a monotone map of the complete lattice `V → ℝ≥0∞`. -/
noncomputable def conductanceHom (θ : G.ConductancePolicy) : (V → ℝ≥0∞) →o (V → ℝ≥0∞) :=
  ⟨G.conductanceStep θ γ m, conductanceStep_mono θ⟩

variable (G γ m) in
/-- **The conductance** `C_θ` of a policy: the least solution of its system in `[0, ∞]^V`. -/
noncomputable def conductance (θ : G.ConductancePolicy) : V → ℝ≥0∞ :=
  OrderHom.lfp (G.conductanceHom γ m θ)

lemma conductanceStep_conductance (θ : G.ConductancePolicy) :
    G.conductanceStep θ γ m (G.conductance γ m θ) = G.conductance γ m θ :=
  (G.conductanceHom γ m θ).map_lfp

lemma conductance_le_of_conductanceStep_le (θ : G.ConductancePolicy) {C : V → ℝ≥0∞}
    (hC : G.conductanceStep θ γ m C ≤ C) : G.conductance γ m θ ≤ C :=
  OrderHom.lfp_le _ hC

section Dirichlet

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (θ : G.ConductancePolicy)

include hγ hm in
/-- **Positivity of the conductance** (productivity): every pre-solution of the conductance system
of a policy is nonzero at every rule of a productive skeleton. Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem conductance_ne_zero_of_conductanceStep_le (hG : G.Productive) {C : V → ℝ≥0∞}
    (hC : G.conductanceStep θ γ m C ≤ C) (R : V) : C R ≠ 0 := by
  have key : ∀ R, G.IsProductive R → C R ≠ 0 := by
    intro R hR
    induction hR with
    | @step R p h ih =>
      intro h0
      have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
      have hle : ENNReal.ofReal (m R p / (G.n R : ℝ)) *
          (ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) +
          ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (θ.step R p o ^ 2) * C o.1) ≤ 0 :=
        ((Finset.single_le_sum (f := fun p : G.Production R => ENNReal.ofReal (m R p / (G.n R : ℝ))
          * (ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) +
          ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (θ.step R p o ^ 2) * C o.1))
          (fun _ _ => zero_le) (Finset.mem_univ p)).trans (hC R)).trans h0.le
      have hwpos : ENNReal.ofReal (m R p / (G.n R : ℝ)) ≠ 0 := by
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact div_pos (hm R p) hn
      have hsum0 := (mul_eq_zero.1 (le_antisymm hle zero_le)).resolve_left hwpos
      have h1 := (add_eq_zero.1 hsum0).1
      have h2 := (Finset.sum_eq_zero_iff.1 (add_eq_zero.1 hsum0).2)
      have hstop : θ.stop R p = 0 := by
        simp only [ENNReal.ofReal_eq_zero] at h1
        have h3 := (div_le_iff₀ (hγ R p)).1 h1
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
      have hstep : ∀ o, θ.step R p o = 0 := by
        intro o
        have := h2 o (Finset.mem_univ o)
        rcases mul_eq_zero.1 this with h | h
        · simp only [ENNReal.ofReal_eq_zero] at h
          exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
        · have hmult : G.mult R p o.1 ≠ 0 := by
            have := o.2.pos
            omega
          exact absurd h (ih o.1 hmult)
      have := θ.sum_eq_one R p
      simp [hstop, hstep] at this
  exact key R (hG R)

end Dirichlet

section Subsolution

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive)
  (θ : G.ConductancePolicy) {C : V → ℝ≥0∞} (hC : G.conductanceStep θ γ m C ≤ C)

include hm hC in
/-- Where a pre-solution `C` of the conductance system is finite at a rule, every reference taken
with positive probability at a production of that rule descends to a rule where `C` is finite. Here
`m` are unnormalised shares. -/
lemma conductance_ne_top_of_step_ne_zero {R : V} (hCR : C R ≠ ⊤) (p : G.Production R)
    (o : Σ S : V, Fin (G.mult R p S)) (ho : θ.step R p o ≠ 0) : C o.1 ≠ ⊤ := by
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  intro hCo
  have hwpos : ENNReal.ofReal (m R p / (G.n R : ℝ)) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (hm R p) hn
  have h1 : ENNReal.ofReal (θ.step R p o ^ 2) * C o.1 = ⊤ := by
    rw [hCo, ENNReal.mul_top]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (lt_of_le_of_ne (θ.step_nonneg R p o) (Ne.symm ho)) 2
  have h2 : ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (θ.step R p o ^ 2) * C o.1 = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← h1]
    exact (Finset.single_le_sum (f := fun o : (Σ S : V, Fin (G.mult R p S)) =>
      ENNReal.ofReal (θ.step R p o ^ 2) * C o.1) (fun _ _ => zero_le) (Finset.mem_univ o)).trans
      le_add_self
  have h3 := (Finset.single_le_sum (f := fun p : G.Production R =>
      ENNReal.ofReal (m R p / (G.n R : ℝ)) *
      (ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (θ.step R p o ^ 2) * C o.1))
      (fun _ _ => zero_le) (Finset.mem_univ p)).trans (hC R)
  rw [h2, ENNReal.mul_top hwpos] at h3
  exact hCR (top_le_iff.1 h3)

include hγ hm hG hC in
/-- The per-production Dirichlet inequality: `1 ≤ γ_x(p)·(θ_{p,0}²/γ(p) + Σ_i θ_{p,i}²·C(S_i))` for
`x = 1/C`, at a rule of finite conductance. Here `G` is productive, `γ` is a positive charge, `m` is
unnormalised shares and `C` is a pre-solution of the conductance system of the policy `θ`. -/
lemma one_le_prodCharge_mul_cost {R : V} (hCR : C R ≠ ⊤) (p : G.Production R) :
    1 ≤ G.prodCharge γ (fun S => ((C S)⁻¹).toReal) p *
      (θ.stop R p ^ 2 / γ R p +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * (C o.1).toReal) := by
  have hC0 := conductance_ne_zero_of_conductanceStep_le hγ hm θ hG hC
  set x : V → ℝ := fun S => ((C S)⁻¹).toReal with hx
  let b : Option (Σ S : V, Fin (G.mult R p S)) → ℝ := fun i => i.elim (γ R p) fun o => x o.1
  let u : Option (Σ S : V, Fin (G.mult R p S)) → ℝ :=
    fun i => i.elim (θ.stop R p) fun o => θ.step R p o
  have hbsum : ∑ i, b i = G.prodCharge γ x p := by
    rw [Fintype.sum_option]
    simp only [b, Option.elim_none, Option.elim_some, prodCharge]
    rw [Finset.sum_sigma_eq_sum_nsmul _ x]
  have husum : ∑ i, u i = 1 := by
    rw [Fintype.sum_option]
    simpa [u] using θ.sum_eq_one R p
  have hxpos : ∀ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ≠ 0 → 0 < x o.1 := by
    intro o ho
    simp only [hx]
    refine ENNReal.toReal_pos ?_ ?_
    · exact ENNReal.inv_ne_zero.2 (conductance_ne_top_of_step_ne_zero hm θ hC hCR p o ho)
    · exact ENNReal.inv_ne_top.2 (hC0 o.1)
  have hxnn : ∀ S, 0 ≤ x S := fun S => ENNReal.toReal_nonneg
  have hengel := Finset.sq_sum_le_sum_mul_sum_div Finset.univ b u
    (fun i _ => by
      rcases i with _ | o
      · exact (hγ R p).le
      · exact hxnn _)
    (fun i _ hb => by
      rcases i with _ | o
      · exact absurd hb (hγ R p).ne'
      · by_contra hne
        exact (hxpos o hne).ne' hb)
  rw [husum, hbsum, one_pow] at hengel
  refine hengel.trans (le_of_eq (congrArg _ ?_))
  rw [Fintype.sum_option]
  simp only [u, b, Option.elim_none, Option.elim_some]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases ho : θ.step R p o = 0
  · simp [ho]
  · have hCo := conductance_ne_top_of_step_ne_zero hm θ hC hCR p o ho
    have : x o.1 = ((C o.1).toReal)⁻¹ := by simp only [hx]; rw [ENNReal.toReal_inv]
    rw [this, div_inv_eq_mul]

end Subsolution

section Inequality

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive)
  (θ : G.ConductancePolicy) {C : V → ℝ≥0∞} (hC : G.conductanceStep θ γ m C ≤ C)

include hγ hm hG hC in
/-- The reciprocal of a pre-solution of the conductance system is a subsolution of the charged
operator. Here `G` is productive, `γ` a positive charge and `m` positive unnormalised shares. -/
lemma isSubsolution_inv_of_conductanceStep_le :
    G.IsSubsolution γ m (fun S => ((C S)⁻¹).toReal) := by
  have hC0 := conductance_ne_zero_of_conductanceStep_le hγ hm θ hG hC
  set x : V → ℝ := fun S => ((C S)⁻¹).toReal with hx
  have hxnn : ∀ S, 0 ≤ x S := fun S => ENNReal.toReal_nonneg
  refine ⟨hxnn, fun R => ?_⟩
  by_cases hCR : C R = ⊤
  · have : x R = 0 := by simp [hx, hCR]
    rw [this]
    exact chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hγ R p).le) hxnn R
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  set c : V → ℝ := fun S => (C S).toReal with hc
  set B : G.Production R → ℝ := fun p => θ.stop R p ^ 2 / γ R p +
    ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * c o.1 with hB
  have hBnn : ∀ p, 0 ≤ B p := fun p => add_nonneg (div_nonneg (sq_nonneg _) (hγ R p).le)
    (Finset.sum_nonneg fun o _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
  -- the step value as a real sum
  have hterm : ∀ p : G.Production R, ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (θ.step R p o ^ 2) * C o.1
      = ENNReal.ofReal (B p) := by
    intro p
    change _ = ENNReal.ofReal (θ.stop R p ^ 2 / γ R p +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * (C o.1).toReal)
    rw [ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (hγ R p).le)
      (Finset.sum_nonneg fun o _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg fun o _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : θ.step R p o = 0
    · simp [ho]
    · rw [ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      exact (ENNReal.ofReal_toReal (conductance_ne_top_of_step_ne_zero hm θ hC hCR p o ho)).symm
  have hwnn : ∀ p : G.Production R, 0 ≤ m R p / (G.n R : ℝ) := fun p =>
    div_nonneg (hm R p).le hn.le
  have hstep : ENNReal.ofReal (∑ p, m R p / (G.n R : ℝ) * B p) ≤ C R := by
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hwnn p) (hBnn p)]
    have hEq : ∑ p, ENNReal.ofReal (m R p / (G.n R : ℝ) * B p) =
        G.conductanceStep θ γ m C R := by
      unfold conductanceStep
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hterm p, ENNReal.ofReal_mul (hwnn p)]
    exact hEq.le.trans (hC R)
  have hstepR : ∑ p, m R p / (G.n R : ℝ) * B p ≤ c R :=
    (ENNReal.ofReal_le_iff_le_toReal hCR).1 hstep
  have hcpos : 0 < c R := ENNReal.toReal_pos (hC0 R) hCR
  have hpcpos : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    prodCharge_pos_of_pos_charge hγ hxnn p
  have hD := sum_mul_inv_prodCharge_pos hm (x := x) hpcpos
  have hDle : ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ ≤ (G.n R : ℝ) * c R := by
    have h1 : ∀ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ ≤ (G.n R : ℝ) *
        (m R p / (G.n R : ℝ) * B p) := fun p => by
      have h2 : 1 ≤ G.prodCharge γ x p * B p := one_le_prodCharge_mul_cost hγ hm hG θ hC hCR p
      have h3 : (G.prodCharge γ x p)⁻¹ ≤ B p := by
        have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hpcpos p).le)
        rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ (hpcpos p).ne', one_mul] at this
      have h4 : (G.n R : ℝ) * (m R p / (G.n R : ℝ) * B p) = m R p * B p := by
        field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left h3 (hm R p).le
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hstepR hn.le
  have hxR : x R = (c R)⁻¹ := by
    simp only [hx, hc]
    rw [ENNReal.toReal_inv]
  rw [chargedPhiAtShares_apply, hxR, le_div_iff₀ hD]
  calc (c R)⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      ≤ (c R)⁻¹ * ((G.n R : ℝ) * c R) := mul_le_mul_of_nonneg_left hDle (inv_nonneg.2 hcpos.le)
    _ = G.n R := by field_simp

end Inequality

section Equality

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive)

include hγ hm hG in
/-- **Dirichlet's inequality against any pre-solution.** The reciprocal of the solved charge is at
most every pre-solution `C` of the conductance system of a policy `θ` (`conductanceStep θ γ m C ≤
C`). Here `G` is productive, `γ` a positive charge and `m` unnormalised shares. -/
theorem ofReal_inv_chargedLfp_le_of_conductanceStep_le (θ : G.ConductancePolicy)
    {C : V → ℝ≥0∞} (hC : G.conductanceStep θ γ m C ≤ C) (R : V) :
    ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) ≤ C R := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hsub := isSubsolution_inv_of_conductanceStep_le hγ hm hG θ hC
  have hle := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hsub
    hΓ.isSupersolution R
  by_cases hCR : C R = ⊤
  · rw [hCR]; exact le_top
  have hC0 := conductance_ne_zero_of_conductanceStep_le hγ hm θ hG hC R
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hcpos : 0 < (C R).toReal := ENNReal.toReal_pos hC0 hCR
  have hx : ((C R)⁻¹).toReal = ((C R).toReal)⁻¹ := ENNReal.toReal_inv _
  simp only [hx] at hle
  have : (G.chargedLfp γ m R)⁻¹ ≤ (C R).toReal := (inv_le_comm₀ hΓR hcpos).2 hle
  exact (ENNReal.ofReal_le_ofReal this).trans (le_of_eq (ENNReal.ofReal_toReal hCR))

include hγ hm hG in
/-- **Dirichlet's inequality** `1/Γ̄ ≤ C_θ` for every policy, at every rule. Here `G` is productive,
`γ` a positive charge and `m` unnormalised shares. -/
theorem ofReal_inv_chargedLfp_le_conductance (θ : G.ConductancePolicy) (R : V) :
    ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) ≤ G.conductance γ m θ R :=
  ofReal_inv_chargedLfp_le_of_conductanceStep_le hγ hm hG θ
    (le_of_eq (conductanceStep_conductance θ)) R

variable {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)

include hγ hΓ in
/-- The solved production charge is positive. Here `γ` is a positive charge and `Γ` is a nonnegative
fixed point of the charged operator at `γ` and shares `m`. -/
lemma solved_prodCharge_pos {R : V} (p : G.Production R) : 0 < G.prodCharge γ Γ p :=
  prodCharge_pos_of_pos_charge hγ hΓ.1 p

variable (γ) in
/-- **The solved policy** `θ*`: stop at the production `p` with probability `γ(p)/Γ̄(p)` and descend
to the occurrence `i` with probability `Γ̄(S_i)/Γ̄(p)`, with `Γ̄(p) = γ(p) + Σ_i Γ̄(S_i)` the
production charge at the state `Γ`. Here `γ` is a positive charge and `Γ` is a nonnegative fixed
point of the charged operator at `γ` and `m`. -/
noncomputable def solvedPolicy (hγ : G.IsPositiveCharge γ) (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    G.ConductancePolicy where
  stop R p := γ R p / G.prodCharge γ Γ p
  step R p o := Γ o.1 / G.prodCharge γ Γ p
  stop_nonneg R p := div_nonneg (hγ R p).le (solved_prodCharge_pos hγ hΓ p).le
  step_nonneg R p o := div_nonneg (hΓ.1 _) (solved_prodCharge_pos hγ hΓ p).le
  sum_eq_one R p := by
    have hp := (solved_prodCharge_pos hγ hΓ p).ne'
    rw [← Finset.sum_div, Finset.sum_sigma_eq_sum_nsmul _ Γ, ← add_div]
    exact div_self hp

include hγ hm hΓ in
/-- The reciprocal of the solved charge solves the conductance system of the solved policy. Here `γ`
is a positive charge, `m` are unnormalised shares and `Γ` is a nonnegative fixed point of the
charged operator at `γ` and `m`. -/
lemma conductanceStep_solvedPolicy (R : V) :
    G.conductanceStep (solvedPolicy γ hγ hΓ) γ m (fun S => ENNReal.ofReal ((Γ S)⁻¹)) R
      = ENNReal.ofReal ((Γ R)⁻¹) := by
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hpos : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p => solved_prodCharge_pos hγ hΓ p
  have hΓpos : ∀ S, 0 < Γ S := fun S => UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ S
  have hwnn : ∀ p : G.Production R, 0 ≤ m R p / (G.n R : ℝ) := fun p =>
    div_nonneg (hm R p).le hn.le
  have hterm : ∀ p : G.Production R,
      ENNReal.ofReal (m R p / (G.n R : ℝ)) *
        (ENNReal.ofReal ((solvedPolicy γ hγ hΓ).stop R p ^ 2 / γ R p) +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal ((solvedPolicy γ hγ hΓ).step R p o ^ 2)
          * ENNReal.ofReal ((Γ o.1)⁻¹)) =
      ENNReal.ofReal (m R p / (G.n R : ℝ) * (G.prodCharge γ Γ p)⁻¹) := by
    intro p
    have hnn : ∀ o : (Σ S : V, Fin (G.mult R p S)),
        0 ≤ (solvedPolicy γ hγ hΓ).step R p o ^ 2 * (Γ o.1)⁻¹ := fun o =>
      mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hΓ.1 _))
    simp only [← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => hnn o, ← ENNReal.ofReal_add
      (div_nonneg (sq_nonneg _) (hγ R p).le) (Finset.sum_nonneg fun o _ => hnn o),
      ← ENNReal.ofReal_mul (hwnn p)]
    congr 2
    have hGp := (hpos p).ne'
    have hγp := (hγ R p).ne'
    have hsum : ∑ o : (Σ S : V, Fin (G.mult R p S)),
        (solvedPolicy γ hγ hΓ).step R p o ^ 2 * (Γ o.1)⁻¹ =
        (∑ S, (G.mult R p S : ℝ) * Γ S) / G.prodCharge γ Γ p ^ 2 := by
      have : ∀ o : (Σ S : V, Fin (G.mult R p S)),
          (solvedPolicy γ hγ hΓ).step R p o ^ 2 * (Γ o.1)⁻¹ = Γ o.1 / G.prodCharge γ Γ p ^ 2 :=
        fun o => by
          have := (hΓpos o.1).ne'
          simp only [solvedPolicy]
          field_simp
      rw [Finset.sum_congr rfl fun o _ => this o, ← Finset.sum_div, Finset.sum_sigma_eq_sum_nsmul _
        Γ]
    rw [hsum]
    simp only [solvedPolicy]
    have hdef : G.prodCharge γ Γ p = γ R p + ∑ S, (G.mult R p S : ℝ) * Γ S := rfl
    generalize G.prodCharge γ Γ p = g at hdef hGp ⊢
    generalize (∑ S, (G.mult R p S : ℝ) * Γ S) = t at hdef ⊢
    have ht : t = g - γ R p := by linarith
    rw [ht]
    field_simp
    ring
  unfold conductanceStep
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← ENNReal.ofReal_sum_of_nonneg fun p _ =>
    mul_nonneg (hwnn p) (inv_nonneg.2 (hpos p).le)]
  congr 1
  have h1 := sum_mul_inv_prodCharge_fixed hΓ R
  have : ∀ p : G.Production R, m R p / (G.n R : ℝ) * (G.prodCharge γ Γ p)⁻¹ =
      (m R p * (G.prodCharge γ Γ p)⁻¹) / (G.n R : ℝ) := fun p => by ring
  rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.sum_div, h1]
  field_simp

include hγ hm hG in
/-- **Dirichlet's equality case.** The conductance of the solved policy is the reciprocal of the
solved charge, at every rule. Here `G` is productive, `γ` a positive charge and `m` unnormalised
shares. -/
theorem conductance_solvedPolicy (R : V) :
    G.conductance γ m (solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)) R
      = ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  refine le_antisymm ?_ (ofReal_inv_chargedLfp_le_conductance hγ hm hG _ R)
  exact conductance_le_of_conductanceStep_le _
    (le_of_eq (funext (conductanceStep_solvedPolicy hγ hm hΓ))) R

end Equality

end Skeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NaturalDomain
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Pricing.NaturalDomainInterior
import PricedGrammars.Pricing.SizeTargetReading

/-!
# The gauge of the natural domain

A rule potential `c` (a real number at every rule) shifts a log-weight table by
`θ(p) + c(R) − Σ_S c_p(S)·c(S)` at a production `p` of `R`, where `c_p(S)` is the number of
occurrences of `S` in `p` (`NaturalDomain.potentialShift`); along every derivation the shift
telescopes, so the shifted table names the same law. This module proves the converse on a productive
skeleton preconditioned at the start: two tables of the natural domain `D_s` that name one law from
`s` differ by such a potential. It also measures the gauge: the shifts of the zero table form a
subspace, the rule potentials act freely on a productive skeleton, and the quotient of the
log-weight tables by the gauge has dimension `Σ_R (n_R − 1)`, the dimension of the share simplices,
with `n_R` the number of productions of `R`; and `D_s` has nonempty interior.

## Main definitions

* `NaturalDomain.potentialShiftZero` — the linear map `c ↦ potentialShift c 0`.

## Main results

* `PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw`'s `NaturalDomain.exists_plug` — on a
  productive skeleton, when `s` reaches `R`, a map from the derivations from `R` into those from
  `s` that keeps every score difference.
* `NaturalDomain.differByPotential_of_logLinearLaw_eq`,
  `NaturalDomain.logLinearLaw_eq_iff_differByPotential` — productive, preconditioned at `s`, both
  tables in `D_s`: the tables name one law from `s` exactly when they differ by a rule potential.
* `NaturalDomain.injective_potentialShiftZero` — productive: the rule potentials act freely.
* `NaturalDomain.natDomain_gauge_dim` — productive: `D_s` is a union of gauge orbits, the gauge
  relation is membership of the difference in the span of the shifts of the zero table, the
  quotient by that span has dimension `Σ_R (n_R − 1)` (natural subtraction),
  and `D_s` has nonempty interior.

## Modeling decisions

* **Potentials.** A rule potential is a real number at every rule.
* **The converse reads scores only.** Equal laws from `s` make the score difference constant on the
  derivations from `s`; plugging the derivations of any rule into a fixed context from `s`
  (preconditioning) makes it constant on every rule, and that constant is the potential.
* **Dimension.** The quotient is `G.ProdFun ⧸ span` and its dimension `Module.finrank`; the count
  `Σ_R n_R` of the tables is `Module.finrank_pi_fintype`.
* **The interior point** is a uniform table `(log x − 1)·𝟙` with `x` below the size wall of the
  all-ones weight table; it exists on every skeleton.

## Scope

* The converse of the gauge needs preconditioning: a production of a rule `s` does not reach can be
  changed without changing the law from `s`.
* Strict convexity of `log Z_s` modulo the gauge is not proved.

## Tags

natural domain, gauge, rule potential, dimension, log-weights
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NaturalDomain

open Skeleton DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Equal laws differ by a rule potential**: on a productive skeleton preconditioned at `s`,
two tables of `D_s` that name one law from `s` differ by a rule potential. -/
theorem differByPotential_of_logLinearLaw_eq (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {θ θ' : G.ProdFun} (hθ : θ ∈ natDomain s)
    (hθ' : θ' ∈ natDomain s) (h : logLinearLaw θ' s = logLinearLaw θ s) :
    DifferByPotential θ θ' := by
  classical
  set f : G.ProdFun := fun T p => θ' T p - θ T p with hf
  have hZ : ∀ η ∈ natDomain (G := G) s, 0 < (treeTotal η s).toReal := fun η hη =>
    ENNReal.toReal_pos (treeTotal_ne_zero hG η s) hη
  have key : ∀ τ : G.Derivation s, τ.pathStat f =
      Real.log (treeTotal θ' s).toReal - Real.log (treeTotal θ s).toReal := by
    intro τ
    have h1 := congrFun h τ
    simp only [logLinearLaw] at h1
    rw [div_eq_div_iff (hZ θ' hθ').ne' (hZ θ hθ).ne'] at h1
    have h2 := congrArg Real.log h1
    rw [Real.log_mul (Real.exp_pos _).ne' (hZ θ hθ).ne',
      Real.log_mul (Real.exp_pos _).ne' (hZ θ' hθ').ne', Real.log_exp, Real.log_exp] at h2
    rw [hf, pathStat_sub]
    linarith
  have d : ∀ U, G.Derivation U := fun U =>
    Classical.choice (G.nonempty_derivation_of_isProductive (hG U))
  have ha : ∀ U (τ : G.Derivation U), τ.pathStat f = (d U).pathStat f := by
    intro U τ
    obtain ⟨plug, hplug⟩ := exists_plug hG (hpre U)
    have h3 := hplug f τ (d U)
    rw [key (plug τ), key (plug (d U)), sub_self] at h3
    linarith
  refine ⟨fun U => (d U).pathStat f, ?_⟩
  funext R p
  have h4 := ha R (Derivation.node p (fun U _ => d U))
  rw [Derivation.pathStat_node, Fintype.sum_sigma] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have hfp : f R p = θ' R p - θ R p := rfl
  simp only [potentialShift]
  linarith

/-- **The gauge**: on a productive skeleton preconditioned at `s`, two tables of `D_s` name one
law from `s` exactly when they differ by a rule potential. -/
theorem logLinearLaw_eq_iff_differByPotential (G : Skeleton V) (hG : G.Productive) (s : V)
    (hpre : G.IsPreconditioned s) {θ θ' : G.ProdFun} (hθ : θ ∈ natDomain s)
    (hθ' : θ' ∈ natDomain s) :
    logLinearLaw θ' s = logLinearLaw θ s ↔ DifferByPotential θ θ' :=
  ⟨differByPotential_of_logLinearLaw_eq hG hpre hθ hθ', fun h => h.logLinearLaw_eq s⟩

/-! ### The space of rule potentials -/

/-- The **shift of the zero table by a rule potential**, a linear map from the potentials to the
log-weight tables. -/
def potentialShiftZero (G : Skeleton V) : (V → ℝ) →ₗ[ℝ] G.ProdFun where
  toFun c := potentialShift c 0
  map_add' c c' := by
    funext R p
    simp only [potentialShift, Pi.add_apply, Pi.zero_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a c := by
    funext R p
    simp only [potentialShift, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, RingHom.id_apply,
      zero_add, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- A potential moves every table by the shift of the zero table. -/
theorem potentialShift_sub_self (c : V → ℝ) (θ : G.ProdFun) :
    potentialShift c θ - θ = potentialShift c 0 := by
  funext R p
  simp [potentialShift]
  ring

/-- The shifts of the zero table by the rule potentials are the image subspace. -/
theorem coe_range_potentialShiftZero :
    (↑(LinearMap.range (potentialShiftZero G)) : Set G.ProdFun) =
      {η : G.ProdFun | ∃ c : V → ℝ, η = potentialShift c 0} := by
  ext η
  simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

/-- On a productive skeleton the rule potentials act freely. -/
theorem injective_potentialShiftZero (hG : G.Productive) :
    Function.Injective (potentialShiftZero G) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c h0
  ext R
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive (hG R)
  have h1 := pathStat_potentialShift (c := c) (0 : G.ProdFun) τ
  have h2 : potentialShift c (0 : G.ProdFun) = 0 := h0
  rw [h2] at h1
  simpa using h1

/-- **The gauge and the dimension of the quotient.** For a productive skeleton: a potential
keeps a table in, or out of, `D_s`; two tables differ by such a potential
exactly when their difference lies in the span of the shifts of the zero table; the quotient of
the log-weight tables by that span has dimension `Σ_R (n_R − 1)`; and `D_s` has nonempty
interior. -/
theorem natDomain_gauge_dim (G : Skeleton V) (hG : G.Productive) (s : V) :
    (∀ (c : V → ℝ) (θ : G.ProdFun),
      (potentialShift c θ ∈ natDomain s ↔ θ ∈ natDomain s)) ∧
    (∀ θ θ' : G.ProdFun, DifferByPotential θ θ' ↔
      θ' - θ ∈ Submodule.span ℝ {η : G.ProdFun | ∃ c : V → ℝ,
        η = potentialShift c 0}) ∧
    Module.finrank ℝ (G.ProdFun ⧸ Submodule.span ℝ {η : G.ProdFun | ∃ c : V → ℝ,
        η = potentialShift c 0}) = ∑ R, (G.n R - 1) ∧
    (interior (natDomain (G := G) s)).Nonempty := by
  classical
  have hspan : Submodule.span ℝ {η : G.ProdFun | ∃ c : V → ℝ, η = potentialShift c 0} =
      LinearMap.range (potentialShiftZero G) := by
    rw [← coe_range_potentialShiftZero, Submodule.span_eq]
  refine ⟨fun c θ => potentialShift_mem_natDomain_iff, fun θ θ' => ?_, ?_, ?_⟩
  · rw [hspan, ← SetLike.mem_coe, coe_range_potentialShiftZero]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, potentialShift_sub_self c θ⟩
    · rintro ⟨c, h⟩
      refine ⟨c, ?_⟩
      rw [← potentialShift_sub_self c θ] at h
      exact sub_left_injective h
  · rw [hspan]
    have hq := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (potentialShiftZero G))
    have hP : Module.finrank ℝ (LinearMap.range (potentialShiftZero G)) =
        Fintype.card V := by
      have h1 := LinearMap.finrank_range_of_inj (injective_potentialShiftZero hG)
      rw [h1, Module.finrank_fintype_fun_eq_card ℝ]
    have hT : Module.finrank ℝ G.ProdFun = ∑ R, G.n R := by
      rw [Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun R _ => Module.finrank_fintype_fun_eq_card ℝ
    rw [hP, hT] at hq
    have hsum : ∑ R, G.n R = ∑ R, (G.n R - 1) + Fintype.card V := by
      rw [Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun R _ => ?_
      have : G.n R ≠ 0 := Fintype.card_ne_zero
      omega
    omega
  · obtain ⟨x, -, hx0, hxw⟩ := ENNReal.lt_iff_exists_real_btwn.1
      (sizeWall_pos (G := G) (fun T p => (expTable_pos (0 : G.ProdFun) T p).le) s)
    have hx : 0 < x := ENNReal.ofReal_pos.1 hx0
    refine ⟨(Real.log x - 1) • (1 : G.ProdFun), mem_interior_natDomain_iff.2 ⟨1, one_pos, ?_⟩⟩
    have he : (Real.log x - 1) • (1 : G.ProdFun) + (1 : ℝ) • (1 : G.ProdFun) =
        (0 : G.ProdFun) + Real.log x • (1 : G.ProdFun) := by
      rw [zero_add, ← add_smul]
      congr 1
      ring
    rw [he, mem_natDomain, treeTotal_add_smul_one, Real.exp_log hx]
    exact sizeTransform_ne_top_of_lt_sizeWall hxw

end NaturalDomain

end PricedGrammars

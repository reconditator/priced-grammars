/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.Charge.ExportCharge


/-!
# The gauge of the charged base's export vector

How the charge of the charged base responds to rescaling its export vector. Rescaling the whole
export vector by `c` multiplies the charge of a production by `c^{-r}`, with `r` the number of the
production's references outside its rule's component, counted with multiplicity (`outRefs`,
`charge_smul_pool`). For a strictly positive export vector and `c > 0`, `c ≠ 1`, that is a *common*
factor across the productions of a rule `R` exactly when `r` is constant across them
(`charge_smul_pool_iff_outRefs_const`). So the normalization of the export vector is a gauge only
under that syntactic condition, and is not one in general.

## Main definitions

* `outRefs` — the number of a production's references outside its rule's component, with
  multiplicity.

## Main results

* `charge_smul_pool`, `charge_smul_pool_zpow` — rescaling the export vector by `c` multiplies
  a production's charge by `c` to minus its outside reference count.
* `charge_smul_pool_iff_outRefs_const`, `charge_smul_pool_iff_sum_compl_const` (with
  `outRefs_eq_sum_compl`) — for a positive export vector, `c > 0` and `c ≠ 1`, the rescaling is a
  common factor on a rule's row exactly when the outside reference count is constant on it.

## Modeling decisions

* **The charge is the charged base's.** It is read off an export vector `pool`;
  `outRefs` counts a production's references outside its rule's component, with multiplicity.
* **A common factor** on a rule's row means one real `k` with
  `charge (c • pool) R p = k · charge pool R p` for every production `p` of `R`.

## Scope

The gauge results concern only a common rescaling of the whole export vector by one scalar `c`;
rescaling different rules' exports by different factors is not treated. The characterization of
a common factor needs a strictly positive export vector, `c > 0` and `c ≠ 1`; `charge_smul_pool`
itself holds for every real `c` and export vector. Nothing here is about the charged base's pricing
output (`Condensation.baseAssign`).

## Tags

skeleton, grammar, charged base, gauge, export vector
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The gauge of the export vector -/

/-- The number of **outside references** of a production: its references outside its rule's
own component, counted with multiplicity. -/
noncomputable def outRefs (G : Skeleton V) (R : V) (p : G.Production R) : ℕ :=
  ∑ S ∈ Finset.univ.filter (fun S => S ∉ component G R), G.mult R p S

/-- Rescaling the whole export vector by `c` multiplies the count below a production by
`c` raised to the production's number of outside references. -/
lemma below_smul_pool (G : Skeleton V) (pool : V → ℝ) (c : ℝ) (R : V) (p : G.Production R) :
    below G (fun S => c * pool S) R p = c ^ outRefs G R p * below G pool R p := by
  classical
  rw [below, below, outRefs, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun S _ => mul_pow c (pool S) (G.mult R p S)

/-- **Rescaling the export vector rescales a charge.** Rescaling the whole export vector by `c`
multiplies the charge of a production by `c^{-r}`, with `r` the production's number of outside
references. -/
theorem charge_smul_pool (G : Skeleton V) (pool : V → ℝ) (c : ℝ) (R : V) (p : G.Production R)
    :
    charge G (fun S => c * pool S) R p = (c ^ outRefs G R p)⁻¹ * charge G pool R p := by
  rw [charge, charge, below_smul_pool, mul_inv]

/-- A positive base other than `1` separates its powers. -/
lemma pow_inj_of_pos_of_ne_one {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) {m k : ℕ}
    (h : c ^ m = c ^ k) : m = k := by
  have hlog : Real.log c ≠ 0 := by
    intro h0
    exact hc1 (by rw [← Real.exp_log hc, h0, Real.exp_zero])
  have := congrArg Real.log h
  rw [Real.log_pow, Real.log_pow] at this
  exact_mod_cast mul_right_cancel₀ hlog this

/-- **The rescaling is a common factor at a rule exactly when the outside-reference count is
constant across the rule's productions.** Here `pool` is strictly positive, and the factor `c` is
positive and not `1`. -/
theorem charge_smul_pool_iff_outRefs_const (G : Skeleton V) (pool : V → ℝ)
    (hpool : ∀ S, 0 < pool S) {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) (R : V) :
    (∃ k : ℝ, ∀ p : G.Production R,
        charge G (fun S => c * pool S) R p = k * charge G pool R p)
      ↔ ∀ p q : G.Production R, outRefs G R p = outRefs G R q := by
  constructor
  · rintro ⟨k, hk⟩ p q
    have hkey : ∀ t : G.Production R, (c ^ outRefs G R t)⁻¹ = k := by
      intro t
      have h := hk t
      rw [charge_smul_pool] at h
      exact mul_right_cancel₀ (charge_pos G pool hpool R t).ne' h
    have h : c ^ outRefs G R p = c ^ outRefs G R q := by
      rw [← inv_inv (c ^ outRefs G R p), ← inv_inv (c ^ outRefs G R q), hkey p, hkey q]
    exact pow_inj_of_pos_of_ne_one hc hc1 h
  · intro hconst
    obtain ⟨p₀⟩ : Nonempty (G.Production R) := inferInstance
    refine ⟨(c ^ outRefs G R p₀)⁻¹, fun p => ?_⟩
    rw [charge_smul_pool, hconst p p₀]

/-! ### The outside reference count over the component complement -/

section Canonicity

open Matrix

open scoped Matrix.Norms.Operator

/-- The outside reference count of a production, summed over the complement of the component. -/
theorem outRefs_eq_sum_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (R : V) (p : G.Production R) :
    PricedGrammars.Condensation.outRefs G R p = ∑ S ∈
    (PricedGrammars.Condensation.component G R)ᶜ, G.mult R p S := by
  unfold outRefs
  exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl

/-- **Rescaling the exports is a common factor on a row iff the outside reference count is constant
on it**, for a strictly positive export vector and a factor `c > 0`, `c ≠ 1`. -/
theorem charge_smul_pool_iff_sum_compl_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (pool : V → ℝ)
    (hpool : ∀ (S : V), (0 : ℝ) < pool S) {c : ℝ} (hc : (0 : ℝ) < c) (hc1 : c ≠ (1 : ℝ)) (R : V) :
    (∃ lam, ∀ (p : G.Production R), PricedGrammars.Condensation.charge G (fun S ↦ c * pool
        S) R p
    = lam * PricedGrammars.Condensation.charge G pool R p) ↔ ∀ (p p' : G.Production R), ∑ S
        ∈
    (PricedGrammars.Condensation.component G R)ᶜ, G.mult R p S = ∑ S ∈
    (PricedGrammars.Condensation.component G R)ᶜ, G.mult R p' S := by
  rw [charge_smul_pool_iff_outRefs_const G pool hpool hc hc1 R]
  simp only [outRefs_eq_sum_compl]

end Canonicity

/-- **Rescaling the exports rescales a charge by an integer power**: multiplying every export by `c`
multiplies the charge of a production by `c` to minus its outside reference count. -/
theorem charge_smul_pool_zpow (G : Skeleton V) (pool : V → ℝ) (c : ℝ) (R : V)
    (p : G.Production R) :
    charge G (fun S => c * pool S) R p =
      c ^ (-∑ S ∈ (component G R)ᶜ, (G.mult R p S : ℤ)) * charge G pool R p := by
  rw [charge_smul_pool, outRefs_eq_sum_compl, zpow_neg, ← Nat.cast_sum, zpow_natCast]

end Condensation

end PricedGrammars

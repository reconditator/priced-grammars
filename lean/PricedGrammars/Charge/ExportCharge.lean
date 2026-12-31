/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.ChargedOperator.ChargedWellPosed
public import PricedGrammars.Skeleton.ReferenceComponents

/-!
# The export-vector charge

Fix an export vector `pool : V → ℝ`: `pool S` is what the rule `S` exports upward. The
export-vector charge of a production is the reciprocal of the count below it,
`Condensation.below G pool R p = ∏_{S ∉ component G R} pool S ^ c_p(S)`, so a production is
charged the reciprocal of what its off-component references export. This module defines the
charge and shows that it is a charge in the sense the charged layer needs: positive at a
positive export vector, and with no charge-free derivation on the cut skeleton of a grammar.

## Main definitions

* `Condensation.charge` — the charge of a production: the reciprocal of the count below it.

## Main results

* `Condensation.charge_pos`, `Condensation.charge_nonneg` — at a strictly positive export vector
  the charge is positive.
* `Condensation.noFreeDerivation_charge` — at a strictly positive export vector,
  no rule of the cut skeleton has a charge-free complete derivation.
* `Condensation.charge_pos_and_le_one`, `Condensation.charge_eq_one_iff` — when every rule a
  production references outside its component exports at least one, its charge lies in `(0, 1]`,
  and is one exactly when each of those exports is one.
* `Skeleton.log_charge_eq_neg_sum` — at a positive export vector,
  `ln charge = −Σ_{S ∉ component G R} c_p(S)·ln pool S`.

## Modeling decisions

* **The charge is defined on the grammar, not recomputed on the cut.** `charge G pool` is defined
  from the grammar's multiplicities and `pool`; on the cut skeleton it is carried across
  unchanged.
* **`pool` is a free export vector.** Only its values off a production's own component are read;
  whether `pool` is consistent with any solve is not a hypothesis of anything here.

## Scope

* Positivity and the absence of charge-free derivations need a strictly positive export vector; the
  bounds `(0, 1]` need every off-component export the production reads to be at least one. Nothing
  is claimed at other export vectors.
* The charged base priced at this charge, its fixed point and its exits are in
  `PricedGrammars.Pricing.Condensation`; this module proves only that the charge is positive and
  leaves no charge-free derivation on the cut skeleton.

## Tags

charge, export vector, count below, dependency graph
-/

@[expose] public section

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
variable (pool : V → ℝ)

/-- The **charge of a production**: the reciprocal of the count below it. This
is the normalization under which the reciprocal of the production charge of an exit is what the
space below it exports rather than a multiple of it. JUNK VALUE: `0` where the count below is `0`.
-/
noncomputable def charge (R : V) (p : G.Production R) : ℝ := (below G pool R p)⁻¹

/-- The charge of a production is positive when the exports are. -/
lemma charge_pos (hpool : ∀ S, 0 < pool S) (R : V) (p : G.Production R) :
    0 < charge G pool R p := inv_pos.mpr (below_pos G pool hpool R p)

/-- The charge is nonnegative when the exports are positive. -/
lemma charge_nonneg (hpool : ∀ S, 0 < pool S) (R : V) (p : G.Production R) :
    0 ≤ charge G pool R p := (charge_pos G pool hpool R p).le

/-- **No charge-free derivation on the cut skeleton**: at the export-vector charge of a strictly
positive export vector, no rule of the cut admits a charge-free complete derivation, because every
charge is positive. -/
lemma noFreeDerivation_charge (hpool : ∀ S, 0 < pool S)
    :
    (cutGraph G).NoFreeDerivation (charge G pool) :=
  (Skeleton.noFreeDerivation_iff (G := cutGraph G) (charge G pool)).mpr
    fun R p _ => (charge_pos G pool hpool R p).ne'

end Condensation

/-- **The charge of a production lies in `(0,1]`** when every rule it references outside its
component exports at least one. -/
theorem Condensation.charge_pos_and_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {pool : V → ℝ} {R : V} {p : G.Production R}
    (h : ∀ S ∉ PricedGrammars.Condensation.component G R, G.mult R p S ≠ (0 : ℕ) → (1 : ℝ)
        ≤
      pool S) :
    (0 : ℝ) < PricedGrammars.Condensation.charge G pool R p ∧
    PricedGrammars.Condensation.charge G pool R p ≤ (1 : ℝ) := by
  have hb := one_le_below G h
  exact ⟨inv_pos.mpr (one_pos.trans_le hb), inv_le_one_of_one_le₀ hb⟩

/-- **A charge is one exactly when every rule it references outside its component exports one**,
when those exports are at least one. -/
theorem Condensation.charge_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {pool : V → ℝ} {R : V} {p : G.Production R}
    (h : ∀ S ∉ PricedGrammars.Condensation.component G R, G.mult R p S ≠ (0 : ℕ) → (1 : ℝ)
        ≤
      pool S) :
    PricedGrammars.Condensation.charge G pool R p = (1 : ℝ) ↔ ∀ S ∉
    PricedGrammars.Condensation.component G R, G.mult R p S ≠ (0 : ℕ) → pool S = (1 : ℝ)
        := by
  rw [charge, inv_eq_one, below]
  constructor
  · intro hb S hS hp
    by_contra hne
    have h1 : 1 < pool S := lt_of_le_of_ne (h S hS hp) (Ne.symm hne)
    have hmem : S ∈ Finset.univ.filter (fun S => S ∉ component G R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
    rw [← Finset.mul_prod_erase _ _ hmem] at hb
    have hrest : 1 ≤ ∏ T ∈ (Finset.univ.filter (fun S => S ∉ component G R)).erase S,
        pool T ^ G.mult R p T := by
      calc (1 : ℝ) = ∏ _T ∈ (Finset.univ.filter (fun S => S ∉ component G R)).erase S, (1 : ℝ) :=
            Finset.prod_const_one.symm
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun T hT => by
            by_cases hm : G.mult R p T = 0
            · rw [hm, pow_zero]
            · exact one_le_pow₀
                (h T (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT)).2 hm)
    have hlt : 1 < pool S ^ G.mult R p S := one_lt_pow₀ h1 hp
    have := one_lt_mul_of_lt_of_le hlt hrest
    rw [hb] at this
    exact lt_irrefl _ this
  · intro h'
    refine Finset.prod_eq_one fun S hS => ?_
    by_cases hp : G.mult R p S = 0
    · rw [hp, pow_zero]
    · rw [h' S (Finset.mem_filter.mp hS).2 hp, one_pow]

/-- **The logarithm of the charge at an export vector** positive at every rule: `ln γ_pool(p) =
−Σ_{S ∉ C(R)} c_p(S)·ln pool(S)`, over the rules outside the component of `R`. -/
theorem Skeleton.log_charge_eq_neg_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {pool : V → ℝ}
    (hpool : ∀ (S : V), (0 : ℝ) < pool S) (R : V) (p : G.Production R) : Real.log
    (PricedGrammars.Condensation.charge G pool R p) = -∑ S ∈
    (PricedGrammars.Condensation.component G R)ᶜ, (↑(G.mult R p S) : ℝ) * Real.log (pool S)
        := by
  rw [Condensation.charge, Real.log_inv, Condensation.below, Real.log_prod]
  · rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun S _ => ?_)
    rw [Real.log_pow]
  · exact fun S _ => (pow_pos (hpool S) _).ne'

end PricedGrammars

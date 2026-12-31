/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw

/-!
# The mass of the finite derivations with a given root production

For a row function `Q` on a countable skeleton, the finite derivations from `R` whose root
production is `p` carry the mass `Q(p|R)·Π_S q(S)^{c_p(S)}`, and those of them of height at most
`n + 1` carry `Q(p|R)·Π_S (T_Q^n(0)(S))^{c_p(S)}`: the root production is drawn, then each
reference carries an independent sub-derivation. For a law these are the masses of the events
"the root production is `p` and the derivation finishes" and "the root production is `p` and no
node lies at depth `n + 1`"; their complements in `Q(p|R)` are the masses of "root production `p`
and the derivation does not finish" and "root production `p` and a node at depth `n + 1`".

## Main results

* `CountableSkeleton.tsum_indicator_root_height_le_derivMass` — the mass of the derivations from
  `R` with root production `p` and height at most `n + 1` is `Q(p|R)·Π_S (T_Q^n(0)(S))^{c_p(S)}`;
  any row function.
* `CountableSkeleton.tsum_indicator_root_derivMass` — the mass of the finite derivations from `R`
  with root production `p` is `Q(p|R)·Π_S q(S)^{c_p(S)}`; any row function.

## Modeling decisions

* **The root production** of a derivation is the first component of
  `CountableSkeleton.derivationEquiv`; the events are read through the indicator of a set of finite
  derivations inside the series over them.
* **Heights.** A derivation of one node has height one, so "height at most `n + 1`" is "no node at
  depth `n + 1`" (the root at depth `0`).

## Scope

* Only finite derivations are summed; the masses of the complementary events ("a node at depth
  `n + 1`", "does not finish") are read as differences from `Q(p|R)`, and no law on infinite
  derivations is built here.

## Tags

countable skeleton, derivation, root production, height, tree system, tree total
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The mass of the derivations with root production `p` and height at most `n + 1`** is
`Q(p|R)·Π_S (T_Q^n(0)(S))^{c_p(S)}`, for every row function. -/
theorem tsum_indicator_root_height_le_derivMass (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ)
    {R : V} (p : G.Production R) :
    ∑' τ : G.Derivation R,
        {τ : G.Derivation R | (G.derivationEquiv R τ).1 = p ∧ τ.height ≤ n + 1}.indicator
          (G.derivMass Q) τ =
      Q R p * (G.mult R p).prod fun S k => ((G.generatingMap Q)^[n] 0 S) ^ k := by
  classical
  rw [tsum_derivation_eq, tsum_eq_single p ?_]
  swap
  · intro p' hp'
    exact ENNReal.tsum_eq_zero.mpr fun c => Set.indicator_of_notMem (fun h => hp' h.1) _
  have hterm : ∀ c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
      G.Derivation x.1.1),
      {τ : G.Derivation R | (G.derivationEquiv R τ).1 = p ∧ τ.height ≤ n + 1}.indicator
          (G.derivMass Q) (.node p ((G.childrenEquiv p).symm c)) =
        Q R p * ∏ x, (if (c x).height ≤ n then G.derivMass Q (c x) else 0) := by
    intro c
    by_cases h : ∀ x, (c x).height ≤ n
    · have hm : Derivation.node p ((G.childrenEquiv p).symm c) ∈
          {τ : G.Derivation R | (G.derivationEquiv R τ).1 = p ∧ τ.height ≤ n + 1} :=
        ⟨rfl, (height_node_le_succ_iff p _ n).mpr (by simpa using h)⟩
      rw [Set.indicator_of_mem hm, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
      exact congrArg _ (Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm)
    · obtain ⟨x, hx⟩ := not_forall.mp h
      rw [Set.indicator_of_notMem fun hle => hx (by
          simpa using (height_node_le_succ_iff p _ n).mp hle.2 x),
        Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), mul_zero]
  simp only [hterm]
  rw [ENNReal.tsum_mul_left,
    tsum_prod_ref p fun S τ => if τ.height ≤ n then G.derivMass Q τ else 0]
  simp only [tsum_ite_height_le_derivMass]

/-- **The mass of the finite derivations with root production `p`** is
`Q(p|R)·Π_S q(S)^{c_p(S)}`, for every row function. -/
theorem tsum_indicator_root_derivMass (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    ∑' τ : G.Derivation R,
        {τ : G.Derivation R | (G.derivationEquiv R τ).1 = p}.indicator (G.derivMass Q) τ =
      Q R p * (G.mult R p).prod fun S k => (G.extinctionVector Q S) ^ k := by
  rw [tsum_derivation_eq, tsum_eq_single p ?_]
  swap
  · intro p' hp'
    exact ENNReal.tsum_eq_zero.mpr fun c =>
      Set.indicator_of_notMem (show _ ∉ {τ : G.Derivation R | _} from hp') _
  have hterm : ∀ c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
      G.Derivation x.1.1),
      {τ : G.Derivation R | (G.derivationEquiv R τ).1 = p}.indicator (G.derivMass Q)
          (.node p ((G.childrenEquiv p).symm c)) =
        Q R p * ∏ x, G.derivMass Q (c x) := fun c => by
    have hm : Derivation.node p ((G.childrenEquiv p).symm c) ∈
        {τ : G.Derivation R | (G.derivationEquiv R τ).1 = p} := rfl
    rw [Set.indicator_of_mem hm, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
  simp only [hterm]
  rw [ENNReal.tsum_mul_left, tsum_prod_ref p fun S τ => G.derivMass Q τ]
  simp only [tsum_derivMass]

end CountableSkeleton

end PricedGrammars

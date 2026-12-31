/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationConstructors

/-!
# Derivations from a production with at most two references: recognition and mass

A derivation whose first production has no reference, one reference or two is the derivation put
together from that production and its subderivations. Its mass under a table on the productions is
the entry of the table at the production times the masses of the subderivations.

## Main results

* `CountableSkeleton.Derivation.node_eq_leafNode`,
  `CountableSkeleton.Derivation.node_eq_singleNode`,
  `CountableSkeleton.Derivation.node_eq_pairNode` — a derivation is recognised by the references of
  its first production.
* `CountableSkeleton.derivMass_leafNode`, `CountableSkeleton.derivMass_singleNode`,
  `CountableSkeleton.derivMass_pairNode` — the mass of each.

## Modeling decisions

* The references of the production are given as an equation of `G.mult R p` with `0`, a unit vector
  or a sum of two. The two rules referenced may be the same: the first subderivation is then the one
  at the first of the two references, and the second the one at the last.
* The table takes values in `[0, ∞]` and need not be a law.

## Scope

Any countable skeleton; productions with three references or more are not treated here.

## Tags

countable skeleton, derivation, mass, weight table
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u w

variable {V : Type u} {G : CountableSkeleton.{u, w} V}

namespace Derivation

theorem node_eq_leafNode {R : V} (p : G.Production R) (hp : G.mult R p = 0)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) : node p ch = leafNode p hp :=
  congrArg (node p) (funext fun S => funext fun i => (i.cast (DFunLike.congr_fun hp S)).elim0)

theorem node_eq_singleNode {R a : V} (p : G.Production R) (hp : G.mult R p = Finsupp.single a 1)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    node p ch = singleNode p hp (ch a ⟨0, by rw [hp, Finsupp.single_eq_same]; exact one_pos⟩) := by
  refine congrArg (node p) (funext fun S => funext fun i => ?_)
  by_cases h : a = S
  · subst h
    rw [dif_pos rfl]
    exact congrArg _ (Fin.ext (Nat.lt_one_iff.1
      (i.2.trans_eq (by rw [hp, Finsupp.single_eq_same]))))
  · exact (i.cast ((DFunLike.congr_fun hp S).trans
      (Finsupp.single_eq_of_ne (Ne.symm h)))).elim0

theorem node_eq_pairNode {R a b : V} (p : G.Production R)
    (hp : G.mult R p = Finsupp.single a 1 + Finsupp.single b 1)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    node p ch = pairNode p hp
      (ch a ⟨0, by
        rw [hp, Finsupp.add_apply, Finsupp.single_eq_same]; exact Nat.add_pos_left one_pos _⟩)
      (ch b ⟨G.mult R p b - 1, Nat.sub_lt
        (by rw [hp, Finsupp.add_apply, Finsupp.single_eq_same]; exact Nat.succ_pos _)
        one_pos⟩) := by
  classical
  refine congrArg (node p) (funext fun S => funext fun i => ?_)
  by_cases h : a = S ∧ i.1 = 0
  · obtain ⟨rfl, h0⟩ := h
    rw [dif_pos ⟨rfl, h0⟩]
    exact congrArg _ (Fin.ext h0)
  · rw [dif_neg h]
    by_cases h2 : b = S
    · subst h2
      rw [dif_pos rfl]
      refine congrArg _ (Fin.ext ?_)
      have hi := i.2
      have hm : G.mult R p b = (if a = b then 1 else 0) + 1 := by
        rw [hp, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_eq_same]
      change i.1 = G.mult R p b - 1
      by_cases h3 : a = b
      · rw [if_pos h3] at hm
        have : i.1 ≠ 0 := fun h0 => h ⟨h3, h0⟩
        omega
      · rw [if_neg h3] at hm
        omega
    · exact (false_of_lt_pair hp i.2 h h2).elim

end Derivation

/-- The mass of a derivation from a production without references is the entry of the table at that
production. -/
theorem derivMass_leafNode (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (p : G.Production R)
    (hp : G.mult R p = 0) : G.derivMass Q (.leafNode p hp) = Q R p := by
  rw [Derivation.leafNode, derivMass_node, Finset.prod_eq_one, mul_one]
  exact fun S hS => absurd (DFunLike.congr_fun hp S) (Finsupp.mem_support_iff.1 hS)

/-- The mass of a derivation from a production with one reference is the entry of the table at the
production times the mass of the subderivation. -/
theorem derivMass_singleNode (Q : ∀ R, G.Production R → ℝ≥0∞) {R a : V} (p : G.Production R)
    (hp : G.mult R p = Finsupp.single a 1) (τ : G.Derivation a) :
    G.derivMass Q (.singleNode p hp τ) = Q R p * G.derivMass Q τ := by
  classical
  rw [Derivation.singleNode, derivMass_node]
  congr 1
  rw [Finset.prod_eq_single a]
  · refine (Finset.prod_congr rfl fun i _ => ?_ : _ = ∏ _i : Fin _, G.derivMass Q τ).trans ?_
    · rw [dif_pos rfl]
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp, Finsupp.single_eq_same,
        pow_one]
  · intro S hS hne
    exact absurd ((DFunLike.congr_fun hp S).trans (Finsupp.single_eq_of_ne hne))
      (Finsupp.mem_support_iff.1 hS)
  · intro h
    rw [hp] at h
    simp at h

/-- The mass of a derivation from a production with two references is the entry of the table at the
production times the masses of the two subderivations. -/
theorem derivMass_pairNode (Q : ∀ R, G.Production R → ℝ≥0∞) {R a b : V} (p : G.Production R)
    (hp : G.mult R p = Finsupp.single a 1 + Finsupp.single b 1) (τ₁ : G.Derivation a)
    (τ₂ : G.Derivation b) :
    G.derivMass Q (.pairNode p hp τ₁ τ₂) = Q R p * (G.derivMass Q τ₁ * G.derivMass Q τ₂) := by
  classical
  rw [Derivation.pairNode, derivMass_node]
  congr 1
  let g : V → ℕ → ℝ≥0∞ := fun S k =>
    if a = S ∧ k = 0 then G.derivMass Q τ₁ else if b = S then G.derivMass Q τ₂ else 1
  have hg : ∀ S, ∏ k ∈ Finset.range (G.mult R p S), g S k =
      (if S = a then G.derivMass Q τ₁ else 1) * if S = b then G.derivMass Q τ₂ else 1 := by
    intro S
    rw [hp, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : a = S <;> by_cases h2 : b = S
    · subst h1
      subst h2
      simp [g, Finset.prod_range_succ]
    · subst h1
      rw [if_neg h2, if_pos rfl, if_neg (Ne.symm h2), add_zero, mul_one, Finset.prod_range_one]
      simp [g]
    · subst h2
      simp [g, h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have ha : a ∈ (G.mult R p).support := by rw [hp]; simp
  have hb : b ∈ (G.mult R p).support := by rw [hp]; simp
  refine (Finset.prod_congr rfl fun S _ => ?_).trans ((Finset.prod_congr rfl fun S _ => hg S).trans
    ?_)
  · refine Eq.trans ?_ (Fin.prod_univ_eq_prod_range (g S) (G.mult R p S))
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [g]
    split_ifs with h1 h2
    · obtain ⟨rfl, h1⟩ := h1
      rfl
    · subst h2
      rfl
    · exact (Derivation.false_of_lt_pair hp i.2 h1 h2).elim
  · rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' _ a, Finset.prod_ite_eq' _ b, if_pos ha,
      if_pos hb]

end CountableSkeleton

end PricedGrammars

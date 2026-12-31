/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.Skeleton.FragmentCut
public import PricedGrammars.StructureChange.ReplicatingLaw
import PricedGrammars.StructureChange.UniqueRunDrawLaw

/-!
# Fibre masses decay exponentially in the size of the derivation

Let `ν` be a nonnegative weight table on the replicating duplication of a grammar `G` by finite sets
of values, and suppose that every copy has a finite tree total. The fibre mass `F(τ, j)` of a
derivation `τ` of `G` at a value `j` sums the likelihoods of all the annotations of `τ` that start
at `j`. This module bounds it: there are `C ≥ 0` and `ρ < 1` with `F(τ, j) ≤ C·ρ^{|τ|}` for every
derivation of every rule, `|τ|` the number of nodes. The named law of the table may be critical, so
that the expected number of nodes is infinite: the bound is on one derivation at a time.

## Main results

* `ReplicatingAnnotation.exists_fiberMass_le_mul_pow` — `ν ≥ 0`, every tree total finite: one
  `C ≥ 0` and one `ρ` with `0 < ρ < 1` bound every fibre mass by `C·ρ^{|τ|}`.
* `ReplicatingAnnotation.exists_fiberMass_le_mul_sum` — the step behind it: for every `ε > 0`, a
  derivation of at least `n₀` nodes has fibre masses at most `ε` times a sum of those of finitely
  many derivations, each smaller by at least one and at most `B` nodes, at every value at once.
* `ReplicatingAnnotation.fiberMass_node_replaceChild` — the fibre mass of a node is linear in the
  fibre masses of each child (any real table).
* `ReplicatingAnnotation.nodeCount_node_replaceChild_add` — the number of nodes after a replacement.

## Modeling decisions

* The table is any nonnegative function on the productions of the duplication; its rows need not
  sum to one. The tree totals are `NamedLaw.treeTotal`, in `[0, ∞]`, and are assumed finite at
  every copy, the unreached ones included. Where a copy may have an infinite total, the bound is
  applied to the named law of the table, whose fibre masses are those of the table up to the total
  (`ReplicatingAnnotation.fiberMass_namedRows_mul`).
* The size of a derivation is its number of nodes `DerivationLaw.nodeCount`.
* A child is replaced through `Skeleton.replaceChild`.

## Scope

* The constants are not computed, and `ρ` is not identified with any spectral quantity.
* Nothing is claimed about the total likelihood of all derivations of one size, only about each
  derivation.
* For a table without annotations, `Skeleton.exists_prob_le_mul_pow_nodeCount` gives the bound on a
  productive skeleton at proper, strictly positive rows, with no hypothesis on the totals; that
  statement is not derived here.

## Tags

fibre mass, replicating duplication, tree total, exponential decay, annotation
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace ReplicatingAnnotation

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
  {ν : (replicateGraph G Φ).ProdFun}

/-- Replacing one child of a node changes the number of nodes by the difference of the two
subtrees' numbers. -/
theorem nodeCount_node_replaceChild_add {R : V} {p : G.Production R}
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (o : Σ S, Fin (G.mult R p S))
    (σ : G.Derivation o.1) :
    DerivationLaw.nodeCount (.node p (replaceChild ch o.2 σ)) +
        DerivationLaw.nodeCount (ch o.1 o.2) =
      DerivationLaw.nodeCount (.node p ch) + DerivationLaw.nodeCount σ := by
  have h : ∀ x : (Σ S, Fin (G.mult R p S)), x ≠ o →
      replaceChild ch o.2 σ x.1 x.2 = ch x.1 x.2 := fun x hx => replaceChild_of_ne ch o.2 σ hx
  rw [DerivationLaw.nodeCount_node, DerivationLaw.nodeCount_node,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ o),
    ← Finset.add_sum_erase _ (fun x : (Σ S, Fin (G.mult R p S)) =>
      DerivationLaw.nodeCount (ch x.1 x.2)) (Finset.mem_univ o), replaceChild_self,
    Finset.sum_congr rfl fun x hx => by rw [h x (Finset.ne_of_mem_erase hx)]]
  omega

/-- **The fibre mass of a node is linear in the fibre masses of each child**: with the child at the
occurrence `o` replaced by a derivation `σ`, it is a sum over the value tuples of a coefficient free
of `σ` times the fibre mass of `σ`. -/
theorem fiberMass_node_replaceChild (μ : (replicateGraph G Φ).ProdFun) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (o : Σ S, Fin (G.mult R p S)) (σ : G.Derivation o.1) (j : Φ R) :
    fiberMass μ (.node p (replaceChild ch o.2 σ)) j = ∑ c : ValueTuple G Φ p,
      (μ ⟨R, j⟩ ⟨p, c⟩ * ∏ x ∈ Finset.univ.erase o, fiberMass μ (ch x.1 x.2) (c x)) *
        fiberMass μ σ (c o) := by
  have h : ∀ x : (Σ S, Fin (G.mult R p S)), x ≠ o →
      replaceChild ch o.2 σ x.1 x.2 = ch x.1 x.2 := fun x hx => replaceChild_of_ne ch o.2 σ hx
  rw [fiberMass.eq_1]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o), replaceChild_self,
    Finset.prod_congr rfl fun x hx => by rw [h x (Finset.ne_of_mem_erase hx)]]
  ring

/-- **A large derivation is dominated by smaller ones.** Let `ν ≥ 0` be a table of the duplication
with a finite tree total at every copy. For every `ε > 0` there are a size `n₀` and a number `B`
such that every derivation `τ` with at least `n₀` nodes has finitely many smaller derivations `g i`
from the same rule, indexed by the values of one rule, each at most `B` nodes smaller, whose fibre
masses at every value dominate that of `τ`: `F(τ, j) ≤ ε · Σ_i F(g i, j)`. In the proof the `g i`
replace one subtree of `τ` of bounded size by a fixed small one. -/
theorem exists_fiberMass_le_mul_sum (hν : ∀ x e, 0 ≤ ν x e)
    (hZ : ∀ x, NamedLaw.treeTotal ν x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ B : ℕ, ∀ {R : V} (τ : G.Derivation R), n₀ ≤ DerivationLaw.nodeCount τ →
      ∃ x : V, ∃ g : Φ x → G.Derivation R,
        (∀ i, DerivationLaw.nodeCount (g i) < DerivationLaw.nodeCount τ ∧
          DerivationLaw.nodeCount τ ≤ DerivationLaw.nodeCount (g i) + B) ∧
        ∀ j, fiberMass ν τ j ≤ ε * ∑ i, fiberMass ν (g i) j := by
  classical
  -- one copy at a time
  have hone : ∀ x : (Σ R, Φ R), ∃ n : ℕ, ∀ σ : G.Derivation x.1, n ≤ DerivationLaw.nodeCount σ →
      ∃ σ₀ : G.Derivation x.1, DerivationLaw.nodeCount σ₀ < DerivationLaw.nodeCount σ ∧
        fiberMass ν σ x.2 ≤ ε * fiberMass ν σ₀ x.2 := by
    rintro ⟨R, j⟩
    by_cases h0 : ∃ σ₁ : G.Derivation R, 0 < fiberMass ν σ₁ j
    · obtain ⟨σ₁, hσ₁⟩ := h0
      have hsum : ∑' τ : G.Derivation R, ENNReal.ofReal (fiberMass ν τ j) ≠ ⊤ := by
        rw [tsum_ofReal_fiberMass hν]; exact hZ _
      have hfin := ENNReal.finite_const_le_of_tsum_ne_top hsum
        (ENNReal.ofReal_pos.2 (mul_pos hε hσ₁)).ne'
      obtain ⟨N, hN⟩ := (hfin.image DerivationLaw.nodeCount).bddAbove
      refine ⟨max N (DerivationLaw.nodeCount σ₁) + 1, fun σ hσ => ⟨σ₁, by
        have := le_max_right N (DerivationLaw.nodeCount σ₁); omega, ?_⟩⟩
      by_contra hlt
      have := hN ⟨σ, ENNReal.ofReal_le_ofReal (not_le.1 hlt).le, rfl⟩
      have := le_max_left N (DerivationLaw.nodeCount σ₁)
      omega
    · push Not at h0
      have hz : ∀ σ : G.Derivation R, fiberMass ν σ j = 0 := fun σ =>
        le_antisymm (h0 σ) (fiberMass_nonneg hν _ _)
      by_cases hne : Nonempty (G.Derivation R)
      · obtain ⟨σ₁⟩ := hne
        exact ⟨DerivationLaw.nodeCount σ₁ + 1, fun σ hσ => ⟨σ₁, hσ, by simp [hz]⟩⟩
      · exact ⟨0, fun σ => absurd ⟨σ⟩ hne⟩
  choose n hn using hone
  set n₀ := Finset.univ.sup n
  let w : ℕ := Finset.univ.sup fun x : (Σ R, G.Production R) =>
    Fintype.card (Σ S, Fin (G.mult x.1 x.2 S))
  refine ⟨n₀, 1 + w * n₀, fun {R} τ => ?_⟩
  induction τ with
  | @node R p ch ih =>
    intro hτ
    by_cases hbig : ∃ o : (Σ S, Fin (G.mult R p S)), n₀ ≤ DerivationLaw.nodeCount (ch o.1 o.2)
    · obtain ⟨o, ho⟩ := hbig
      obtain ⟨x, g, hg, hle⟩ := ih o.1 o.2 ho
      refine ⟨x, fun i => .node p (replaceChild ch o.2 (g i)), fun i => ?_, fun j => ?_⟩
      · have h1 := nodeCount_node_replaceChild_add ch o (g i)
        have h2 := hg i
        dsimp only
        omega
      · have hself : replaceChild ch o.2 (ch o.1 o.2) = ch := by
          funext S k
          by_cases hk : (⟨S, k⟩ : Σ S, Fin (G.mult R p S)) = o
          · subst hk; exact replaceChild_self _ _ _
          · exact replaceChild_of_ne _ _ _ hk
        calc fiberMass ν (.node p ch) j
            = fiberMass ν (.node p (replaceChild ch o.2 (ch o.1 o.2))) j := by rw [hself]
          _ ≤ ∑ c : ValueTuple G Φ p, (ν ⟨R, j⟩ ⟨p, c⟩ *
                ∏ x ∈ Finset.univ.erase o, fiberMass ν (ch x.1 x.2) (c x)) *
                (ε * ∑ i, fiberMass ν (g i) (c o)) := by
              rw [fiberMass_node_replaceChild]
              exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hle _)
                (mul_nonneg (hν _ _) (Finset.prod_nonneg fun x _ => fiberMass_nonneg hν _ _))
          _ = ε * ∑ i, fiberMass ν (.node p (replaceChild ch o.2 (g i))) j := by
              simp_rw [fiberMass_node_replaceChild, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    · push Not at hbig
      have hge : ∀ j : Φ R, n ⟨R, j⟩ ≤ DerivationLaw.nodeCount (.node p ch) := fun j =>
        (Finset.le_sup (f := n) (Finset.mem_univ _)).trans hτ
      choose g hg hgle using fun j => hn ⟨R, j⟩ (.node p ch) (hge j)
      have hsize : DerivationLaw.nodeCount (.node p ch) ≤ 1 + w * n₀ := by
        rw [DerivationLaw.nodeCount_node]
        refine Nat.add_le_add_left ((Finset.sum_le_card_nsmul _ _ n₀ fun o _ =>
          (hbig o).le).trans ?_) 1
        rw [smul_eq_mul, Finset.card_univ]
        exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun x : (Σ R, G.Production R) =>
          Fintype.card (Σ S, Fin (G.mult x.1 x.2 S))) (Finset.mem_univ ⟨R, p⟩))
      refine ⟨R, g, fun i => ⟨hg i, by omega⟩, fun j => (hgle j).trans
        (mul_le_mul_of_nonneg_left ?_ hε.le)⟩
      exact Finset.single_le_sum (f := fun i => fiberMass ν (g i) j)
        (fun i _ => fiberMass_nonneg hν _ _) (Finset.mem_univ j)

/-- **Fibre masses decay exponentially in the number of nodes.** For a nonnegative table of the
duplication with a finite tree total at every copy there are `C ≥ 0` and `0 < ρ < 1` with
`F(τ, j) ≤ C·ρ^{|τ|}` at every derivation `τ` from every rule and every value `j`, with `F(τ, j)`
the fibre mass and `|τ|` the number of nodes. The number of annotations of `τ` may grow
exponentially in `|τ|`; their total likelihood does not. -/
theorem exists_fiberMass_le_mul_pow (hν : ∀ x e, 0 ≤ ν x e)
    (hZ : ∀ x, NamedLaw.treeTotal ν x ≠ ⊤) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ {R : V} (τ : G.Derivation R) (j : Φ R),
      fiberMass ν τ j ≤ C * ρ ^ DerivationLaw.nodeCount τ := by
  classical
  set N : ℕ := Finset.univ.sup fun x : V => Fintype.card (Φ x)
  obtain ⟨n₀, B, hB⟩ := exists_fiberMass_le_mul_sum (G := G) hν hZ
    (ε := 1 / (2 * (N + 1))) (by positivity)
  -- a base with `ρ ^ B ≥ 1 / 2`
  set ρ : ℝ := 1 - 1 / (2 * (B + 1)) with hρ
  have hx : (0 : ℝ) < 1 / (2 * (B + 1)) := by positivity
  have hx1 : (1 : ℝ) / (2 * (B + 1)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le <;> [norm_num; (have : (0 : ℝ) ≤ B := B.cast_nonneg; linarith)]
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hρB : 1 / 2 ≤ ρ ^ B := by
    have h1 := one_add_mul_le_pow (a := -(1 / (2 * ((B : ℝ) + 1)))) (by linarith) B
    have h2 : (B : ℝ) * (1 / (2 * (B + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 : 1 + -(1 / (2 * ((B : ℝ) + 1))) = ρ := by rw [hρ]; ring
    rw [h3] at h1
    linarith
  -- the bound at small sizes
  set T : ℝ := ∑ x : (Σ R, Φ R), (NamedLaw.treeTotal ν x).toReal
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ => ENNReal.toReal_nonneg
  have hT : ∀ {R : V} (τ : G.Derivation R) (j : Φ R), fiberMass ν τ j ≤ T := fun {R} τ j => by
    have h1 : ENNReal.ofReal (fiberMass ν τ j) ≤ NamedLaw.treeTotal ν ⟨R, j⟩ := by
      have := ENNReal.le_tsum (f := fun τ : G.Derivation R => ENNReal.ofReal (fiberMass ν τ j)) τ
      rwa [tsum_ofReal_fiberMass hν] at this
    exact ((ENNReal.ofReal_le_iff_le_toReal (hZ _)).1 h1).trans
      (Finset.single_le_sum (f := fun x => (NamedLaw.treeTotal ν x).toReal)
        (fun x _ => ENNReal.toReal_nonneg) (Finset.mem_univ (⟨R, j⟩ : Σ R, Φ R)))
  have hC0 : 0 ≤ T / ρ ^ n₀ := by positivity
  refine ⟨T / ρ ^ n₀, ρ, hC0, hρ0, hρ1, ?_⟩
  suffices h : ∀ n : ℕ, ∀ {R : V} (τ : G.Derivation R) (j : Φ R),
      DerivationLaw.nodeCount τ = n → fiberMass ν τ j ≤ T / ρ ^ n₀ * ρ ^ n from
    fun {_} τ j => h _ τ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R τ j hn
    by_cases hsmall : n < n₀
    · refine (hT τ j).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le hsmall.le) hT0
    · obtain ⟨x, g, hg, hle⟩ := hB τ (by omega)
      refine (hle j).trans ?_
      have hterm : ∀ i, fiberMass ν (g i) j ≤ T / ρ ^ n₀ * (2 * ρ ^ n) := fun i => by
        obtain ⟨h1, h2⟩ := hg i
        refine (ih _ (by omega) (g i) j rfl).trans (mul_le_mul_of_nonneg_left ?_ hC0)
        have h3 : ρ ^ (DerivationLaw.nodeCount (g i) + B) ≤ ρ ^ n :=
          pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
        have h4 : 0 ≤ ρ ^ DerivationLaw.nodeCount (g i) := by positivity
        rw [pow_add] at h3
        nlinarith [mul_le_mul_of_nonneg_left hρB h4]
      have hcard : (Fintype.card (Φ x) : ℝ) ≤ N := by
        exact_mod_cast Finset.le_sup (f := fun x : V => Fintype.card (Φ x)) (Finset.mem_univ x)
      have hK : 0 ≤ T / ρ ^ n₀ * ρ ^ n := by positivity
      calc 1 / (2 * ((N : ℝ) + 1)) * ∑ i, fiberMass ν (g i) j
          ≤ 1 / (2 * ((N : ℝ) + 1)) * (Fintype.card (Φ x) * (T / ρ ^ n₀ * (2 * ρ ^ n))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hterm i).trans ?_
            rw [nsmul_eq_mul, Finset.card_univ]
        _ = Fintype.card (Φ x) / ((N : ℝ) + 1) * (T / ρ ^ n₀ * ρ ^ n) := by field_simp
        _ ≤ 1 * (T / ρ ^ n₀ * ρ ^ n) := by
            refine mul_le_mul_of_nonneg_right ?_ hK
            rw [div_le_one (by positivity)]
            linarith
        _ = _ := one_mul _

end ReplicatingAnnotation

end PricedGrammars

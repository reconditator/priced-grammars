/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.ProductionGrouping
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.StructureChange.UnionMixtureLaw

/-!
# The carried law of a grouping is a safe law with the same derivation likelihoods

Grouping a set `K` of productions of a rule `R` under a fresh rule `X` (a `Grouping`) carries a law
`Q` of `G` to the grouped skeleton (`Grouping.carriedLaw`): at `R` the old row with the grouped mass
`Q(K | R)` on `R → ⟨X⟩`, at `X` the member rows `Q(x | R) / Q(K | R)`. This file shows that, when
the grouped mass is nonzero, the carried law gives the image of every derivation under the tree map
the likelihood the old law gives the derivation, that it is positive when `Q` is, and that it is
subcritical when `Q` is proper, positive and subcritical.

## Main results

* `Grouping.prob_embed_carriedLaw` — the likelihood identity `P'(embed τ) = P(τ)` along the tree
  map, whenever the grouped mass is nonzero.
* `Grouping.isPositiveLaw_carriedLaw` — the carried law of a positive law is positive.
* `Grouping.isSubcriticalLaw_carriedLaw` — the carried law of a proper, positive, subcritical law
  is subcritical, through the carried certificate `Grouping.carriedCertificate`.
* `Grouping.sum_graph_production_none`, `Grouping.groupedMass_le_one` — a sum over the productions
  of the fresh rule is a sum over the grouped productions; the grouped mass of a proper law is at
  most one.

## Modeling decisions

* **Subcriticality by a certificate.** Subcriticality is read through the affine certificate
  (`isSubcriticalLaw_iff_exists_one_add_mulVec_le`): a nonnegative `x` with `1 + M_Q x ≤ x` for the
  old law is carried to `x'(some S) = 2 x(S)` and
  `x'(X) = 1 + (2 / Q(K|R)) Σ_{k ∈ K} Q(k|R) Σ_S c_k(S) x(S)` on the grouped skeleton (each grouped
  node gains at most one node, so doubling the old bound suffices).

## Scope

Positivity, subcriticality and the likelihood identity of the carried law. Which share vector
prices it on the grouped skeleton is read off the chart bijection by the caller.

## Tags

structure change, grouping, carried law, likelihood, subcritical, certificate
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Grouping

variable {V : Type} [Fintype V] {G : Skeleton V} (g : G.Grouping)

/-- A product over a type of references with one element. -/
private theorem prod_fin_of_eq_one {n : ℕ} (φ : Fin n → ℝ) (hn : n = 1) :
    ∏ k, φ k = φ ⟨0, hn ▸ Nat.one_pos⟩ := by
  subst hn
  rw [Fin.prod_univ_one]
  rfl

/-- **The carried law keeps every likelihood**: when the grouped mass of `Q` is nonzero, the
image of a derivation under the tree map has, under the carried law, the likelihood the
derivation has under `Q`. -/
theorem prob_embed_carriedLaw (Q : G.ProdFun) (hQ : g.groupedMass Q ≠ 0) :
    ∀ {R : V} (τ : G.Derivation R), (g.embed τ).prob (g.carriedLaw Q) = τ.prob Q := by
  intro R τ
  induction τ with
  | @node R q ch ih =>
    classical
    rw [Derivation.prob_node]
    by_cases h : g.IsGrouped R q
    · rw [g.embed_node_of_isGrouped q h, Derivation.prob_node, Fintype.prod_sigma,
        Fintype.prod_option, prod_fin_of_eq_one _ (g.graph_mult_groupProductionOf_none _),
        Derivation.prob_node, Fintype.prod_sigma, Fintype.prod_option,
        prod_fin_eq_one_of_eq_zero (g.graph_mult_copy_none _) _]
      have hs' : ∀ S : V, ∏ k : Fin (g.graph.mult (some R)
          (g.groupProductionOf (g.rule_eq_of_mem h)) (some S)), Derivation.prob (g.carriedLaw Q)
            ((fun k : Fin 0 => (k.elim0 : g.graph.Derivation (some S))) k) = 1 :=
        fun S => prod_fin_eq_one_of_eq_zero rfl _
      simp only [hs', Finset.prod_const_one, mul_one, one_mul]
      rw [Fintype.prod_sigma]
      change g.groupedMass Q * (Q R q / g.groupedMass Q *
        ∏ S : V, ∏ k : Fin (G.mult R q S), (g.embed (ch S k)).prob (g.carriedLaw Q)) = _
      simp only [ih]
      field_simp
    · rw [g.embed_node_of_not_isGrouped q h, Derivation.prob_node, Fintype.prod_sigma,
        Fintype.prod_option, prod_fin_eq_one_of_eq_zero (g.graph_mult_kept_none q h) _, one_mul,
        Fintype.prod_sigma]
      change Q R q * ∏ S : V, ∏ k : Fin (G.mult R q S),
        (g.embed (ch S k)).prob (g.carriedLaw Q) = _
      simp only [ih]

/-- **The carried law of a positive law is positive.** -/
theorem isPositiveLaw_carriedLaw {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) :
    g.graph.IsPositiveLaw (g.carriedLaw Q)
  | none, _ => div_pos (hQ _ _) (g.groupedMass_pos hQ)
  | some R, .inl q => hQ R q.1
  | some _, .inr _ => g.groupedMass_pos hQ


/-- A sum over the productions of the fresh rule is a sum over the grouped productions. -/
theorem sum_graph_production_none (f : (Σ R, G.Production R) → ℝ) :
    ∑ e : g.graph.Production none, f e.1 = ∑ k ∈ g.members, f ⟨g.rule, k⟩ := by
  change ∑ e : {e : Σ R, G.Production R // e ∈ g.memberSet}, f e.1 = _
  rw [Finset.sum_coe_sort g.memberSet f, memberSet, Finset.sum_map]
  rfl

/-- The grouped mass of a proper law is at most one. -/
theorem groupedMass_le_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) : g.groupedMass Q ≤ 1 := by
  rw [← hQ.2 g.rule, groupedMass]
  exact Finset.sum_le_univ_sum_of_nonneg fun p => hQ.1 _ p

/-- The **carried certificate** of a vector `x` on the rules of `G`, for rows `Q` of `G` and the
grouping of a set `K` of productions of a rule `R`: `2 x(S)` at an old rule `S` and
`1 + (2 / Q(K|R)) Σ_{k ∈ K} Q(k|R) Σ_S c_k(S) x(S)` at the fresh rule, `c_k(S)` the multiplicity of
`S` in `k`. JUNK VALUE: `1` at the fresh rule where `Q(K|R) = 0`. -/
noncomputable def carriedCertificate (Q : G.ProdFun) (x : V → ℝ) : Option V → ℝ
  | none => 1 + 2 / g.groupedMass Q *
      ∑ k ∈ g.members, Q g.rule k * ∑ S, (G.mult g.rule k S : ℝ) * x S
  | some S => 2 * x S

/-- The carried certificate of a nonnegative vector is nonnegative. Here the rows `Q` of `G` are
proper and strictly positive. -/
theorem carriedCertificate_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {x : V → ℝ} (hx0 : 0 ≤ x) : 0 ≤ g.carriedCertificate Q x
  | none => by
    have hm := g.groupedMass_pos hpos
    have : 0 ≤ ∑ k ∈ g.members, Q g.rule k * ∑ S, (G.mult g.rule k S : ℝ) * x S :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hQ.1 _ k)
        (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx0 S))
    change 0 ≤ 1 + 2 / g.groupedMass Q * _
    positivity
  | some S => mul_nonneg zero_le_two (hx0 S)

/-- **The certificate carries over**: if `1 + Σ_q Q(q|R) Σ_S c_q(S) x(S) ≤ x(R)` at every rule of
`G`, the carried certificate satisfies the same inequality for the carried law at every rule of the
grouped skeleton. Here `Q` is proper and strictly positive. -/
theorem carriedCertificate_le {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    {x : V → ℝ} (hx : ∀ R, 1 + ∑ q : G.Production R, Q R q * ∑ S, (G.mult R q S : ℝ) * x S ≤ x R)
    (r : Option V) :
    1 + ∑ p : g.graph.Production r, g.carriedLaw Q r p *
      ∑ S, (g.graph.mult r p S : ℝ) * g.carriedCertificate Q x S ≤ g.carriedCertificate Q x r := by
  classical
  have hm := g.groupedMass_pos hpos
  have hm1 := g.groupedMass_le_one hQ
  set m := g.groupedMass Q with hmdef
  set A : ∀ R, G.Production R → ℝ := fun R q => ∑ S, (G.mult R q S : ℝ) * x S with hA
  set y : ℝ := g.carriedCertificate Q x none with hy
  have hsomeSum : ∀ (R : Option V) (p : g.graph.Production R),
      ∑ S, (g.graph.mult R p S : ℝ) * g.carriedCertificate Q x S =
        (g.graph.mult R p none : ℝ) * y + 2 * ∑ S : V, (g.graph.mult R p (some S) : ℝ) * x S := by
    intro R p
    rw [Fintype.sum_option, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by simp only [carriedCertificate]; ring
  simp only [hsomeSum]
  cases r with
  | none =>
    have : ∀ e : g.graph.Production none, g.carriedLaw Q none e *
        ((g.graph.mult none e none : ℝ) * y +
          2 * ∑ S : V, (g.graph.mult none e (some S) : ℝ) * x S) =
        2 / m * (Q e.1.1 e.1.2 * A e.1.1 e.1.2) := fun e => by
      rw [carriedLaw_copy, graph_mult_copy_none, ← hmdef]
      simp only [graph_mult_copy, hA, Nat.cast_zero, zero_mul, zero_add]
      field_simp
    simp only [this]
    rw [sum_graph_production_none g (fun e => 2 / m * (Q e.1 e.2 * A e.1 e.2)), ← Finset.mul_sum]
    exact le_rfl
  | some R =>
    change 1 + ∑ p : {q : G.Production R // ¬ g.IsGrouped R q} ⊕ {_u : Unit // R = g.rule}, _ ≤ _
    rw [Fintype.sum_sum_type]
    have hkept : ∑ q : {q : G.Production R // ¬ g.IsGrouped R q},
        g.carriedLaw Q (some R) (Sum.inl q) *
          ((g.graph.mult (some R) (Sum.inl q) none : ℝ) * y +
            2 * ∑ S : V, (g.graph.mult (some R) (Sum.inl q) (some S) : ℝ) * x S) =
        2 * ∑ q ∈ Finset.univ.filter (fun q => ¬ g.IsGrouped R q), Q R q * A R q := by
      rw [Finset.mul_sum]
      refine ((Finset.sum_subtype (p := fun q => ¬ g.IsGrouped R q) (F := inferInstance)
        (Finset.univ.filter fun q => ¬ g.IsGrouped R q) (fun q => by simp)
        (fun q => 2 * (Q R q * A R q))).trans ?_).symm
      refine Finset.sum_congr rfl fun q _ => ?_
      change 2 * (Q R q.1 * A R q.1) = Q R q.1 * (((0 : ℕ) : ℝ) * y + 2 * ∑ S : V,
        (G.mult R q.1 S : ℝ) * x S)
      simp only [hA, Nat.cast_zero, zero_mul, zero_add]
      ring
    rw [hkept]
    have hfull := hx R
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => g.IsGrouped R q)] at hfull
    change 1 + (∑ q ∈ Finset.univ.filter (fun q => g.IsGrouped R q), Q R q * A R q +
      ∑ q ∈ Finset.univ.filter (fun q => ¬ g.IsGrouped R q), Q R q * A R q) ≤ x R at hfull
    change _ ≤ 2 * x R
    by_cases hR : R = g.rule
    · subst hR
      have hgr : ∑ q ∈ Finset.univ.filter (fun q => g.IsGrouped g.rule q),
          Q g.rule q * A g.rule q = ∑ k ∈ g.members, Q g.rule k * A g.rule k := by
        congr 1
        ext q
        simp [g.isGrouped_rule_iff]
      have hu : ∑ u : {_u : Unit // g.rule = g.rule}, g.carriedLaw Q (some g.rule) (Sum.inr u) *
          ((g.graph.mult (some g.rule) (Sum.inr u) none : ℝ) * y +
            2 * ∑ S : V, (g.graph.mult (some g.rule) (Sum.inr u) (some S) : ℝ) * x S) =
          m * y := by
        rw [Finset.sum_eq_single ⟨(), rfl⟩ (fun b _ hb => absurd (Subsingleton.elim b _) hb)
          (fun h => absurd (Finset.mem_univ _) h)]
        change m * (((1 : ℕ) : ℝ) * y + 2 * ∑ S : V, ((0 : ℕ) : ℝ) * x S) = _
        simp
      rw [hu, hy]
      rw [hgr] at hfull
      have hmy : m * g.carriedCertificate Q x none =
          m + 2 * ∑ k ∈ g.members, Q g.rule k * A g.rule k := by
        simp only [carriedCertificate, ← hmdef, hA]
        field_simp
      rw [hmy]
      linarith
    · have hu : ∑ u : {_u : Unit // R = g.rule}, g.carriedLaw Q (some R) (Sum.inr u) *
          ((g.graph.mult (some R) (Sum.inr u) none : ℝ) * y +
            2 * ∑ S : V, (g.graph.mult (some R) (Sum.inr u) (some S) : ℝ) * x S) = 0 :=
        Finset.sum_eq_zero fun u _ => absurd u.2 hR
      have hgr : ∑ q ∈ Finset.univ.filter (fun q => g.IsGrouped R q), Q R q * A R q = 0 :=
        Finset.sum_eq_zero fun q hq => absurd (g.rule_eq_of_mem (Finset.mem_filter.1 hq).2) hR
      rw [hu]
      rw [hgr] at hfull
      linarith

/-- **The carried law of a proper, positive, subcritical law is subcritical.** A certificate
`x ≥ 0`, `1 + M_Q x ≤ x` of `Q` is carried to the certificate `carriedCertificate`. -/
theorem isSubcriticalLaw_carriedLaw [DecidableEq V] {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    g.graph.IsSubcriticalLaw (g.carriedLaw Q) := by
  obtain ⟨x, hx0, hx⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ.1).1 hsub
  refine (g.graph.isSubcriticalLaw_iff_exists_one_add_mulVec_le
    (g.carriedLaw_nonneg Q hQ.1)).2
      ⟨g.carriedCertificate Q x, g.carriedCertificate_nonneg hQ hpos hx0, fun r => ?_⟩
  rw [Skeleton.mulVec_meanMatrix_apply]
  exact g.carriedCertificate_le hQ hpos
    (fun R => by rw [← Skeleton.mulVec_meanMatrix_apply]; exact hx R) r

end Grouping

end Skeleton

end PricedGrammars

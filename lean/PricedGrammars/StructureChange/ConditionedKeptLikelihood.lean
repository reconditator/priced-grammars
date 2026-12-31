/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.StructureChange.DepthLimitDerivations
import PricedGrammars.StructureChange.UnionMixtureLaw

/-!
# The conditioned rows give every kept derivation its conditioned probability

Keeping productions (the restriction along a kept family `K` at a start that derives within `K`)
or bounding the height of a derivation (the depth-limited skeleton at a bound `K`) keeps a subset
of the derivations of `G`; the conditioned rows of a law
`Q` are its Doob transform by the probability `z` of finishing inside the subset,
`Q'(p | R) = Q(p | R) · Π_S z(S)^{c_p(S)} / z(R)`. Along a derivation the factors `z` telescope:
every child's `z` in the numerator of its parent's row cancels the denominator of the child's own
row. So a kept derivation has, under the conditioned rows, its probability under `Q` divided by `z`
at its root — the law of `Q` conditioned on the kept subset.

## Main results

* `Skeleton.prob_keptConditionedRows` — on the restriction along a kept family, a
  derivation from `R` whose reading in `G` is `τ` has probability `τ.prob Q / z(R)` under the
  conditioned rows, and `z(R)` is positive.
* `Skeleton.prob_maskConditionedRowsAt_of_maskForget` — the same for a derivation from the
  start.
* `Skeleton.prob_depthConditionedRows_forget` — on the depth-limited skeleton, a derivation
  from the copy `(R, d)` has the probability of its image in `G` divided by the mass of height at
  most `K - d` at `R`, and that mass is positive.

## Modeling decisions

* **Strictly positive laws.** The telescoping needs `z` nonzero along the derivation; under a
  strictly positive proper law this is proved alongside the identity, by the same induction: the
  root's `z` is at least the term of the production the derivation applies.
* **Pricing coordinates.** The conditioned rows only name the target law; nothing here installs
  or edits a probability row.

## Scope

The kept identities are stated for a strictly positive proper law `Q` of `G` (every pricing of an
admissible grammar at a share vector is one, `ChargedChartBijection.chart_mem`), on the restriction
along a kept family, formed only at a start that derives within the family (no claim at a refused
start). The depth identity is stated for a strictly positive `Q` and a depth limit that is not
refused (the start at depth `0` derives, so the depth-limited skeleton is formed).

## Tags

conditioned law, Doob transform, kept set, depth limit, likelihood, telescoping
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

section Kept

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The conditioned rows of a kept family give a kept derivation its conditioned probability**:
on the restriction along a kept family `K` at a start that derives within `K`, a derivation from a
rule `R` has, under the conditioned rows, the probability of its reading in `G` under `Q` divided
by `z(R)`, `z` the kept probability, and `z(R)` is positive, for a strictly positive proper law
`Q`. -/
theorem prob_keptConditionedRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (K : ∀ R, Finset (G.Production R)) {s : V}
    (hs : G.IsMaskProductive K s) :
    ∀ {R : {R : V // R ∈ G.keptReachSet K s hs}} (t : (G.restrictToKept K s hs).Derivation R),
      t.prob (G.keptConditionedRows Q K s hs) =
          ((G.restrictToKeptCoarsening K s hs).forget R t).prob Q /
            (G.keptProb Q K R.1).toReal ∧
        0 < (G.keptProb Q K R.1).toReal := by
  have hz : ∀ R : {R : V // R ∈ G.keptReachSet K s hs}, 0 < (G.keptProb Q K R.1).toReal :=
    fun R => ENNReal.toReal_pos
      (keptProb_ne_zero_of_isMaskProductive (fun T p _ => hpos T p)
        (G.isMaskProductive_of_mem_keptReachSet K hs R.2))
      (keptProb_ne_top hQ K R.1)
  intro R t
  induction t with
  | @node x q ch' ih =>
    refine ⟨?_, hz x⟩
    erw [GrammarCoarsening.Coarsening.forget_node]
    set c := G.restrictToKeptCoarsening K s hs with hc
    have hchild : ∀ z : Σ S : V, Fin (G.mult x.1 (c.emap x q) S),
        Derivation.prob (G.keptConditionedRows Q K s hs)
            (ch' (c.ref x q z).1 (c.ref x q z).2) =
          Derivation.prob Q (GrammarCoarsening.relabel (c.ref_fst x q z)
            (c.forget (c.ref x q z).1 (ch' (c.ref x q z).1 (c.ref x q z).2))) /
            (G.keptProb Q K z.1).toReal := by
      intro z
      rw [prob_relabel]
      exact (ih (c.ref x q z).1 (c.ref x q z).2).1
    have hP : 0 < ∏ S : V, (G.keptProb Q K S).toReal ^ G.mult x.1 (c.emap x q) S := by
      refine Finset.prod_pos fun S _ => ?_
      by_cases hm : G.mult x.1 (c.emap x q) S = 0
      · rw [hm, pow_zero]; exact one_pos
      · exact pow_pos (hz (c.ref x q ⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩).1) _
    have hden : ∏ z : Σ S : V, Fin (G.mult x.1 (c.emap x q) S), (G.keptProb Q K z.1).toReal =
        ∏ S : V, (G.keptProb Q K S).toReal ^ G.mult x.1 (c.emap x q) S := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun S _ => ?_
      change ∏ _y : Fin (G.mult x.1 (c.emap x q) S), (G.keptProb Q K S).toReal = _
      exact Fin.prod_const _ _
    have hprod : ∏ c' : Σ S', Fin ((G.restrictToKept K s hs).mult x q S'),
        Derivation.prob (G.keptConditionedRows Q K s hs) (ch' c'.1 c'.2) =
          (∏ z : Σ S : V, Fin (G.mult x.1 (c.emap x q) S),
            Derivation.prob Q (GrammarCoarsening.relabel (c.ref_fst x q z)
              (c.forget (c.ref x q z).1 (ch' (c.ref x q z).1 (c.ref x q z).2)))) /
          ∏ S : V, (G.keptProb Q K S).toReal ^ G.mult x.1 (c.emap x q) S := by
      refine (Fintype.prod_equiv (c.ref x q)
        (fun z => Derivation.prob (G.keptConditionedRows Q K s hs)
          (ch' (c.ref x q z).1 (c.ref x q z).2)) _ fun z => rfl).symm.trans ?_
      refine (Finset.prod_congr rfl fun z _ => hchild z).trans ?_
      refine (Finset.prod_div_distrib (f := fun _ => _) (g := fun _ => _)).trans ?_
      exact congrArg _ hden
    rw [Derivation.prob_node, Derivation.prob_node]
    change Q x.1 (c.emap x q) *
      (∏ S : V, (G.keptProb Q K S).toReal ^ G.mult x.1 (c.emap x q) S) /
        (G.keptProb Q K x.1).toReal * _ = _
    rw [hprod]
    have h1 := hP.ne'
    have h2 := (hz x).ne'
    field_simp
    rfl

/-- **The conditioned rows on the restriction along a kept family, from the start**: a derivation of
the restriction from the start whose reading in `G` is `τ` has probability `τ.prob Q` divided by the
kept probability of the start. Here `Q` is proper and strictly positive, and the start `s` has a
complete derivation by the kept productions. -/
theorem prob_maskConditionedRowsAt_of_maskForget {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s)
    (τ' : (G.restrictToKept K s hs).Derivation (G.keptStart K s hs)) (τ : G.Derivation s)
    (h : (G.restrictToKeptCoarsening K s hs).forget (G.keptStart K s hs) τ' = τ) :
    τ'.prob (G.maskConditionedRowsAt s Q K hs) = τ.prob Q / (G.keptProb Q K s).toReal := by
  rw [maskConditionedRowsAt, ← h]
  exact (prob_keptConditionedRows hQ hpos K hs τ').1

end Kept

section Depth

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {K : ℕ}
  [NeZero K]

/-- **The conditioned rows of a depth limit give a derivation its conditioned probability**: a
derivation of the depth-limited skeleton from the copy `(R, d)` has the probability of its image in
`G` divided by the mass of height at most `K - d` at `R`, and that mass is positive, for a strictly
positive law `Q` of `G` and a depth limit `K` that is not refused at the start. -/
theorem prob_depthConditionedRows_forget {Q : G.ProdFun}
    (hpos : G.IsPositiveLaw Q) (hr : ¬ G.IsGrowRefused s K) :
    ∀ {x : G.GrowRule s K hr} (τ' : (G.growGrammar s K hr).Derivation x),
      τ'.prob (G.depthConditionedRows s K hr Q) =
        ((G.growForget s K hr).forget x τ').prob Q /
          G.heightMass Q (K - x.1.2) x.1.1 ∧ 0 < G.heightMass Q (K - x.1.2) x.1.1 := by
  intro x τ'
  induction τ' with
  | @node x q ch' ih =>
    erw [GrammarCoarsening.Coarsening.forget_node]
    set c := G.growForget s K hr with hc
    have hd := x.1.2.isLt
    have hK : K - (x.1.2 : ℕ) = (K - x.1.2 - 1) + 1 := by omega
    have hmass : ∀ z : Σ S : V, Fin (G.mult x.1.1 (c.emap x q) S),
        G.heightMass Q (K - ((c.ref x q z).1.1.2 : ℕ)) (c.ref x q z).1.1.1 =
          G.heightMass Q (K - x.1.2 - 1) z.1 := by
      intro z
      have h1 : (c.ref x q z).1.1.1 = z.1 := c.ref_fst x q z
      have h2 : ((c.ref x q z).1.1.2 : ℕ) = x.1.2 + 1 :=
        growGrammar_child_depth x q (c.ref x q z)
      rw [h1, h2, Nat.sub_add_eq]
    have hchild : ∀ z : Σ S : V, Fin (G.mult x.1.1 (c.emap x q) S),
        Derivation.prob (G.depthConditionedRows s K hr Q)
            (ch' (c.ref x q z).1 (c.ref x q z).2) =
          Derivation.prob Q (GrammarCoarsening.relabel (c.ref_fst x q z)
            (c.forget (c.ref x q z).1 (ch' (c.ref x q z).1 (c.ref x q z).2))) /
            G.heightMass Q (K - x.1.2 - 1) z.1 ∧ 0 < G.heightMass Q (K - x.1.2 - 1) z.1 := by
      intro z
      obtain ⟨h1, h2⟩ := ih (c.ref x q z).1 (c.ref x q z).2
      rw [hmass z] at h1 h2
      rw [prob_relabel]
      exact ⟨h1, h2⟩
    have hP : 0 < ∏ S : V, G.heightMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (c.emap x q) S := by
      refine Finset.prod_pos fun S _ => ?_
      by_cases hm : G.mult x.1.1 (c.emap x q) S = 0
      · rw [hm, pow_zero]; exact one_pos
      · exact pow_pos (hchild ⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩).2 _
    have hnn : ∀ n S, 0 ≤ G.heightMass Q n S :=
      fun n S => heightMass_nonneg (fun R p => (hpos R p).le) n S
    have hH : 0 < G.heightMass Q (K - x.1.2) x.1.1 := by
      rw [hK, heightMass_succ Q _]
      refine lt_of_lt_of_le (mul_pos (hpos _ (c.emap x q)) hP)
        (Finset.single_le_sum (f := fun p : G.Production x.1.1 =>
          Q x.1.1 p * ∏ S : V, G.heightMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 p S)
          (fun p _ => mul_nonneg (hpos _ p).le (Finset.prod_nonneg fun S _ =>
            pow_nonneg (hnn _ S) _)) (Finset.mem_univ _))
    refine ⟨?_, hH⟩
    have hden : ∏ z : Σ S : V, Fin (G.mult x.1.1 (c.emap x q) S),
        G.heightMass Q (K - x.1.2 - 1) z.1 =
          ∏ S : V, G.heightMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (c.emap x q) S := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun S _ => ?_
      change ∏ _y : Fin (G.mult x.1.1 (c.emap x q) S), G.heightMass Q (K - x.1.2 - 1) S = _
      exact Fin.prod_const _ _
    have hprod : ∏ c' : Σ S', Fin ((G.growGrammar s K hr).mult x q S'),
        Derivation.prob (G.depthConditionedRows s K hr Q) (ch' c'.1 c'.2) =
          (∏ z : Σ S : V, Fin (G.mult x.1.1 (c.emap x q) S),
            Derivation.prob Q (GrammarCoarsening.relabel (c.ref_fst x q z)
              (c.forget (c.ref x q z).1 (ch' (c.ref x q z).1 (c.ref x q z).2)))) /
          ∏ S : V, G.heightMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (c.emap x q) S := by
      refine (Fintype.prod_equiv (c.ref x q)
        (fun z => Derivation.prob (G.depthConditionedRows s K hr Q)
          (ch' (c.ref x q z).1 (c.ref x q z).2)) _ fun z => rfl).symm.trans ?_
      refine (Finset.prod_congr rfl fun z _ => (hchild z).1).trans ?_
      refine (Finset.prod_div_distrib (f := fun _ => _) (g := fun _ => _)).trans ?_
      exact congrArg _ hden
    rw [Derivation.prob_node, Derivation.prob_node]
    change Q x.1.1 (c.emap x q) *
      (∏ S : V, G.heightMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (c.emap x q) S) /
        G.heightMass Q (K - x.1.2) x.1.1 * _ = _
    rw [hprod]
    have h1 := hP.ne'
    have h2 := hH.ne'
    field_simp
    rfl

end Depth

end Skeleton

end PricedGrammars

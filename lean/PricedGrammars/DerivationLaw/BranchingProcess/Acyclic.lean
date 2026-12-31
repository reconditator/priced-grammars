/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Tail

/-!
# Acyclic skeletons: rank certificates and the node-count bound

A skeleton is *acyclic* when some rank function strictly decreases
along every production to every reference (`Skeleton.IsAcyclic`). This is
strictly stronger than productivity (`PricedGrammars.ChargedOperator.Productivity`), whose
depth
decreases along one *witness* production only: an acyclic skeleton admits no directed
cycle at all, and every complete derivation has boundedly many nodes.

## Main definitions

* `Skeleton.RankDecreasing`, `Skeleton.IsAcyclic` — the rank
  certificate and the acyclicity predicate it witnesses.
* `Skeleton.sizeBound` — the recursive derivation-size bound `B(R) = 1 + max_p Σ_S c_p(S)·B(S)`,
  `c_p(S)` the number of references of `p` to `S`, by well-founded recursion on the rank.

## Main results

* `PricedGrammars.DerivationLaw.nodeCount_le_sizeBound` — given a rank
  certificate, every complete derivation from `R` has at most `sizeBound _ R` nodes.
* `Skeleton.one_add_sum_mult_sizeBound_le` — the one-step inequality of the bound
  along any production.

## Modeling decisions

* Acyclicity is certified by an explicit rank function rather than defined as
  the absence of directed cycles; on a finite rule set the two are
  classically equivalent (that equivalence is not proved here), and the rank form is what
  every recursion below consumes. The certificate quantifies over every reference of every
  production — contrast `Skeleton.exists_witness_production`, which produces one decreasing
  production per rule and tolerates cycles elsewhere.
* `sizeBound` is a natural number, defined by
  recursion along the chosen rank certificate.
* The bound is a statement about the skeleton alone: no offspring law, charge or share
  vector enters it.

## Scope

* Every result assumes acyclicity in the rank form; skeletons with directed cycles are outside
  this file.
* No statement about an offspring law (subcriticality, generating functions) is made here;
  the module bounds derivation sizes only.
* `sizeBound` is an upper bound on node counts; it is not claimed to be attained or to be
  the least such bound.

## Tags

branching process, acyclic, rank function, node count
-/

@[expose] public section

open scoped ENNReal Matrix Topology
open PricedGrammars

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- A rank certificate: `rank` strictly decreases along every production, to every
reference it references. -/
def RankDecreasing (rank : V → ℕ) : Prop :=
  ∀ ⦃R : V⦄ (p : G.Production R) ⦃S : V⦄, G.mult R p S ≠ 0 → rank S < rank R

/-- An acyclic skeleton: some rank function strictly decreases along
every production. Equivalently (classically, on a finite rule set), the edge
relation admits no directed cycle. -/
def IsAcyclic : Prop := ∃ rank : V → ℕ, G.RankDecreasing rank

variable {G}

open Classical in
/-- The recursive derivation-size bound on an acyclic skeleton: `B(R) = 1 + max_p Σ_S c_p(S)·B(S)`,
`c_p(S)` the number of references of `p` to `S`, by well-founded recursion on the rank.
`nodeCount_le_sizeBound` shows it bounds the node count of every complete derivation. -/
noncomputable def sizeBound {rank : V → ℕ} (hrank : G.RankDecreasing rank)
    (R : V) : ℕ :=
  1 + Finset.univ.sup fun p : G.Production R =>
    ∑ S ∈ (Finset.univ.filter fun S => G.mult R p S ≠ 0).attach,
      G.mult R p S.1 * sizeBound hrank S.1
termination_by rank R
decreasing_by exact hrank p (Finset.mem_filter.mp S.2).2

open Classical in
/-- Unfolding `sizeBound`, with the zero-multiplicity terms restored (they vanish either way). Here
`rank` is a rank certificate of the skeleton. -/
lemma sizeBound_recursion {rank : V → ℕ} (hrank : G.RankDecreasing rank)
    {R : V} :
    sizeBound hrank R = 1 + Finset.univ.sup fun p : G.Production R =>
      ∑ S : V, G.mult R p S * sizeBound hrank S := by
  rw [sizeBound]
  congr 1
  refine Finset.sup_congr rfl fun p _ => ?_
  rw [Finset.sum_attach (Finset.univ.filter fun S => G.mult R p S ≠ 0)
    (fun S => G.mult R p S * sizeBound hrank S)]
  exact Finset.sum_filter_of_ne fun S _ h hm => h (by rw [hm, zero_mul])

/-- The one-step inequality of the bound: along any production, one node plus the
multiplicity-weighted bounds of the references stay within the bound at the source. Here `rank` is a
rank certificate of the skeleton. -/
lemma one_add_sum_mult_sizeBound_le {rank : V → ℕ}
    (hrank : G.RankDecreasing rank) {R : V} (p : G.Production R) :
    1 + ∑ S : V, G.mult R p S * sizeBound hrank S ≤ sizeBound hrank R := by
  rw [sizeBound_recursion hrank]
  exact Nat.add_le_add_left
    (Finset.le_sup
      (f := fun p : G.Production R => ∑ S : V, G.mult R p S * sizeBound hrank S)
      (Finset.mem_univ p)) 1

end Skeleton

end PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **Every complete derivation on an acyclic skeleton is boundedly small**: the node
count never exceeds the recursive bound `sizeBound`. -/
theorem nodeCount_le_sizeBound {rank : V → ℕ} (hrank : G.RankDecreasing rank) :
    ∀ {R : V} (w : G.Derivation R), nodeCount w ≤ G.sizeBound hrank R
  | R, .node p ch => by
      rw [nodeCount_node]
      refine le_trans (Nat.add_le_add_left ?_ 1)
        (Skeleton.one_add_sum_mult_sizeBound_le hrank p)
      calc ∑ c : Σ U : V, Fin (G.mult R p U), nodeCount (ch c.1 c.2)
          = ∑ U : V, ∑ i : Fin (G.mult R p U), nodeCount (ch U i) := by
            rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
        _ ≤ ∑ U : V, G.mult R p U * G.sizeBound hrank U :=
            Finset.sum_le_sum fun U _ =>
              le_trans
                (Finset.sum_le_sum fun i _ => nodeCount_le_sizeBound hrank (ch U i))
                (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      smul_eq_mul])

end PricedGrammars.DerivationLaw

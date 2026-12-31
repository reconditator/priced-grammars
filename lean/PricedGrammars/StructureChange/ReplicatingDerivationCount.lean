/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.StructureChange.ReplicatingDuplication
import PricedGrammars.DerivationLaw.Enumeration.DerivationCardinals
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize

/-!
# Shape and derivation counts of the replicating duplication

The replicating duplication `G^Φ` of a grammar `G` by nonempty finite value sets keeps the shape
of `G`: a copy references a copy of `S` only through a reference of its rule to `S`, and every
production has a replica. So `G^Φ` is productive, or is acyclic, whenever `G` is.

On the counting side, the number of complete derivations of a rule is the sum over its productions
of the products of the children's counts
(`PricedGrammars.DerivationLaw.Enumeration.DerivationCardinals`). On `G^Φ`, when every copy has
finitely many derivations and the copies of each rule `S` have one common count `N S`, a copy of `R`
has `Σ_p q(p) · ∏_S N S ^ mult R p S` derivations, `q(p)` the number of replicas of `p`; those
rooted at one replica number `∏_S N S ^ mult R p S`.

## Main results

* `Skeleton.isAcyclicBelow_of_isAcyclic` — a ranked productive grammar is acyclic below
  every rule.
* `ReplicatingDerivationCount.replicateGraph_mult_le` — a replica references no more than its base
  production.
* `ReplicatingDerivationCount.productive_replicate`,
  `ReplicatingDerivationCount.isAcyclic_replicate` — the shape carried onto `G^Φ`.
* `ReplicatingDerivationCount.natCard_rootedDeriv_replicate`,
  `ReplicatingDerivationCount.natCard_derivation_replicate` — derivation counts of `G^Φ`.

## Modeling decisions

* **Counts by `Nat.card`.** On a productive grammar the derivations from a rule are finitely many
  exactly when nothing below the rule lies on a cycle
  (`DerivationCount.finite_derivation_iff_acyclicBelow`); `natCard_derivation_replicate` takes
  finiteness of the derivation types as an instance, and every count is a `Nat.card`.

## Scope

`Nat.card` is `0` on an infinite type, so the counts say something on finite derivation types only;
no statement is made about growth rates on cyclic parts.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

variable [DecidableEq V]

/-- **A ranked productive grammar is acyclic below every rule.** -/
theorem isAcyclicBelow_of_isAcyclic (hG : G.IsAcyclic) (hP : G.Productive) (R : V) :
    Condensation.IsAcyclicBelow G R :=
  (Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R).mpr
    ((DerivationCount.finite_derivation_iff_acyclicBelow
      (fun S => (G.nonempty_derivation_iff S).mpr (hP S)) R).mp
      (DerivationCount.finite_derivation_of_isAcyclic G hG R))

end Skeleton

namespace ReplicatingDerivationCount

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **A replica references no more than its base production**: the multiplicity of a replica at
a copy of `S` is at most the multiplicity of `S` in the base production. -/
theorem replicateGraph_mult_le (x : Σ R : V, Φ R) (e : (replicateGraph G Φ).Production x)
    (y : Σ S : V, Φ S) : (replicateGraph G Φ).mult x e y ≤ G.mult x.1 e.1 y.1 :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)

/-- A replica referencing a copy of `S` has a base production referencing `S`. -/
theorem mult_ne_zero_of_replicate {x : Σ R : V, Φ R} {e : (replicateGraph G Φ).Production x}
    {y : Σ S : V, Φ S} (h : (replicateGraph G Φ).mult x e y ≠ 0) : G.mult x.1 e.1 y.1 ≠ 0 :=
  fun h0 => h (Nat.le_zero.mp (h0 ▸ replicateGraph_mult_le G Φ x e y))

/-- **Acyclicity is carried**: a rank of `G` read at the rule of each copy ranks `G^Φ`. -/
theorem isAcyclic_replicate (hG : G.IsAcyclic) : (replicateGraph G Φ).IsAcyclic := by
  obtain ⟨rank, hrank⟩ := hG
  exact ⟨fun y => rank y.1, fun x e y h => hrank e.1 (mult_ne_zero_of_replicate G Φ h)⟩

/-- Every copy of a productive rule is productive: a production whose children are productive
has a replica whose children are copies of them. -/
theorem isProductive_replicate {R : V} (h : G.IsProductive R) (j : Φ R) :
    (replicateGraph G Φ).IsProductive ⟨R, j⟩ := by
  induction h with
  | step p _ ih =>
    refine .step (⟨p, fun _ => Classical.arbitrary _⟩ : (replicateGraph G Φ).Production ⟨_, j⟩)
      fun y hy => ?_
    exact ih y.1 (mult_ne_zero_of_replicate G Φ hy) y.2

/-- **Productivity is carried.** Here `G` is productive. -/
theorem productive_replicate (hG : G.Productive) : (replicateGraph G Φ).Productive :=
  fun y => isProductive_replicate G Φ (hG y.1) y.2

/-- For numbers `N S`, one for each rule `S`, the product over all copies of the number of the
copy's rule raised to the replica's multiplicity there is the product over the rules `S` of `N S`
raised to the base production's multiplicity at `S`. -/
theorem prod_pow_replicateGraph_mult {R : V} (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p)
    (N : V → ℕ) :
    ∏ y : (Σ S : V, Φ S), N y.1 ^ (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y =
      ∏ S : V, N S ^ G.mult R p S := by
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun S _ => ?_
  change ∏ k : Φ S, N S ^ (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ ⟨S, k⟩ = _
  rw [Finset.prod_pow_eq_pow_sum, sum_replicateGraph_mult G Φ R j p c S]

/-- When the copies of every rule `S` that `R` references have `N S` derivations each, the product
over the copies of their derivation counts, raised to the multiplicities of a replica of a
production `p` of `R`, is `∏_S N S ^ mult R p S`. The count of an infinite set reads `0`. -/
theorem prod_natCard_pow_replicateGraph_mult
    (N : V → ℕ) {R : V} (hN : ∀ y : (Σ S : V, Φ S), (∃ p : G.Production R, G.mult R p y.1 ≠ 0) →
      Nat.card ((replicateGraph G Φ).Derivation y) = N y.1)
    (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p) :
    ∏ y : (Σ S : V, Φ S), Nat.card ((replicateGraph G Φ).Derivation y) ^
        (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y =
      ∏ S : V, N S ^ G.mult R p S := by
  rw [← prod_pow_replicateGraph_mult G Φ j p c N]
  refine Finset.prod_congr rfl fun y _ => ?_
  by_cases h : (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y = 0
  · rw [h, pow_zero, pow_zero]
  · rw [hN y ⟨p, mult_ne_zero_of_replicate G Φ h⟩]

/-- **Derivations of `G^Φ` rooted at a replica**: when the copies of every rule `S` that `R`
references have `N S` derivations each, the derivations of a copy of `R` rooted at a replica of `p`
number `∏_S N S ^ mult R p S`. The count of an infinite set reads `0`. -/
theorem natCard_rootedDeriv_replicate (N : V → ℕ) {R : V}
    (hN : ∀ y : (Σ S : V, Φ S), (∃ p : G.Production R, G.mult R p y.1 ≠ 0) →
      Nat.card ((replicateGraph G Φ).Derivation y) = N y.1)
    (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p) :
    Nat.card {τ : (replicateGraph G Φ).Derivation ⟨R, j⟩ //
        ∃ ch, τ = Derivation.node (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩) ch} =
      ∏ S : V, N S ^ G.mult R p S :=
  (natCard_rootedDeriv _ _).trans (prod_natCard_pow_replicateGraph_mult G Φ N hN j p c)

/-- **Derivations of `G^Φ`**: when the copies of every rule `S` that `R` references have `N S`
derivations each, a copy of `R` has `Σ_p q(p) · ∏_S N S ^ mult R p S` derivations, `q(p)` the number
of replicas of `p`. Here every copy has finitely many derivations. -/
theorem natCard_derivation_replicate [∀ y, Finite ((replicateGraph G Φ).Derivation y)]
    (N : V → ℕ) {R : V} (hN : ∀ y : (Σ S : V, Φ S), (∃ p : G.Production R, G.mult R p y.1 ≠ 0) →
      Nat.card ((replicateGraph G Φ).Derivation y) = N y.1)
    (j : Φ R) :
    Nat.card ((replicateGraph G Φ).Derivation ⟨R, j⟩) =
      ∑ p : G.Production R, (∏ S : V, Fintype.card (Φ S) ^ G.mult R p S) *
        ∏ S : V, N S ^ G.mult R p S := by
  rw [natCard_derivation _]
  change ∑ e : (Σ p : G.Production R, ValueTuple G Φ p), _ = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [prod_natCard_pow_replicateGraph_mult G Φ N hN j p]
  rw [Finset.sum_const, Finset.card_univ, card_valueTuple, smul_eq_mul]

end ReplicatingDerivationCount

open PricedGrammars.Skeleton PricedGrammars.ReplicatingDuplication
  PricedGrammars.ReplicatingDerivationCount
      in
/-- **Every copy is reached from the single start copy.** If every rule of `G` is reachable from
`s` and `s` has a single value `j`, then every copy of the replicating duplication is reachable
from `⟨s, j⟩`. -/
theorem DivergenceRigidity.replicate_isPreconditioned {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (s : V) (Φ : V → Type) [(R : V) → Fintype (Φ R)]
    [(R : V) → DecidableEq (Φ R)] [∀ (R : V), Nonempty (Φ R)] [Subsingleton (Φ s)] (j : Φ s)
    (hpre : G.IsPreconditioned s) : (PricedGrammars.ReplicatingDuplication.replicateGraph G
    Φ).IsPreconditioned (Sigma.mk s j) := by
  have key : ∀ R : V, G.Reach s R → ∀ jj : Φ R, (replicateGraph G Φ).Reach ⟨s, j⟩ ⟨R, jj⟩ := by
    intro R h
    induction h with
    | refl =>
      intro jj
      rw [Subsingleton.elim jj j]
      exact CountFlow.UsedReaches.refl
    | step _ q _ hm ih =>
      intro k
      obtain ⟨c, hc⟩ := exists_replica_mult_ne_zero G Φ (Classical.arbitrary _) q hm k
      exact CountFlow.UsedReaches.step (ih _) ⟨q, c⟩ trivial hc
  rintro ⟨R, jj⟩
  exact key R (hpre R) jj

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.CarriedTriple
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.ReplicatingPricing

/-!
# The law of the replicating duplication

Let `G^𝒱` be the replicating duplication of `G` by value sets `𝒱` (`Φ` in the statements), and let a
production function `Q'` of `G^𝒱` give every replica `⟨p, c⟩` of `p`, at every copy of its rule, the
value `Q(p) / n^𝒱_p`, with `n^𝒱_p = ∏ S, |𝒱(S)| ^ mult R p S` the number of replicas. This is
exactly what the pricing of `G^𝒱` produces at the pulled-back charge, the refined shares and the
matched solved charges (`ReplicatingPricing.pricingOutput_replicate`). Then:

* `Q'` is a proper, strictly positive or subcritical law whenever `Q` is, for subcriticality with
  `Q` nonnegative;
* the probability of a derivation of `G^𝒱` is the probability of its forgotten derivation times
  `∏ 1/n^𝒱_{p_u}` over the productions applied: given the base derivation, the values of the child
  occurrences are independent and uniform;
* for a proper `Q`, forgetting the values carries the derivation law of `G^𝒱` from any copy `⟨s, j⟩`
  onto the derivation law of `G` from `s`.

It also defines the *fiber mass* of a derivation `τ` of `G` at a root value, for any table on the
duplication, and identifies it, for a nonnegative table, with the total likelihood of the
derivations of the duplication forgetting to `τ`.

## Main definitions

* `ReplicatingAnnotation.fiberMass` — the fiber mass of a derivation at a root value under a
  table of the replicating duplication.

## Main results

* `ReplicatingAnnotation.prob_node_eq_mul_prod_occEquiv` — under any table of the duplication, the
  likelihood of a derivation is the value of its root production times the product of the
  likelihoods of its children, read occurrence by occurrence.

* `ReplicatingLaw.sum_replicaLaw_mul` — averaging a function of the base production against
  `Q'` over the productions of a copy is averaging it against `Q`.
* `ReplicatingLaw.isProperLaw_replica`, `ReplicatingLaw.isPositiveLaw_replica`,
  `ReplicatingLaw.isSubcriticalLaw_replica` — the law properties carried, subcriticality from a
  nonnegative `Q`.
* `ReplicatingLaw.isSubcritical_rowsLaw_replica_iff` — for proper `Q` and `Q'`, the offspring laws
  are subcritical together.
* `ReplicatingLaw.uses_eraseValues`, `ReplicatingLaw.prob_replica` — the applications of the
  forgotten derivation and the product formula.
* `ReplicatingLaw.tsum_fiber_weight` — for proper `Q` and `Q'`, the weights of the derivations of
  `G^𝒱` from one copy that forget to a derivation of `G` sum to its weight.
* `ReplicatingLaw.map_eraseValues_derivationMeasure` — the pushforward of the derivation law, for
  proper `Q` and `Q'`.
* `ReplicatingLaw.replicate_law` — the whole statement at a priced grammar.
* `ReplicatingAnnotation.tsum_fiber_eq_fiberMass` — for a nonnegative table, and value sets that
  are finite and nonempty: the derivations of the duplication from `⟨R, j⟩` forgetting to `τ`
  have total likelihood the fiber mass of `τ` at `j`.
* `ReplicatingAnnotation.tsum_eraseValues_mul` — for a nonnegative table and nonempty finite
  value sets: a sum over the derivations from `⟨R, j⟩` of a function of the forgotten derivation
  times the weight is the sum over the derivations `τ` of `G` of the function times the fiber
  mass of `τ` at `j`.
* `ReplicatingAnnotation.nodeCount_eraseValues` — forgetting the values keeps the number of
  nodes.

## Modeling decisions

* **The law is read, not built.** Every statement about `Q'` takes it arbitrary, with the hypothesis
  that it is `Q / n^𝒱` replica by replica; no production function on `G^𝒱` is constructed from
  probabilities.
* **Weights in `ℝ≥0∞`.** The fiber sum is a `tsum` of derivation weights in `ℝ≥0∞`, where sums over
  the countable derivation type need no summability side condition.
* **The fiber mass is a real recursion.** It is defined down the derivation for any table, and
  identified with a sum of likelihoods in `[0, ∞]` only for a nonnegative table; the
  identification needs nonempty value sets, as forgetting the values does.

## Scope

Only the value-erasing coarsening is treated. The pushforward identity covers the junk value of the
derivation measure too: the two offspring laws are subcritical together
(`ReplicatingLaw.isSubcritical_rowsLaw_replica_iff`), so both sides are the zero measure off
subcriticality (`Skeleton.derivationMeasure_of_not_isSubcritical`). The fiber mass is identified
with a likelihood sum only for nonnegative tables.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

namespace PricedGrammars

namespace ReplicatingLaw

open Skeleton ReplicatingDuplication ReplicatingAnnotation GrammarCoarsening
open DerivationLaw Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- The hypothesis that `Q'` is the **replica law** of `Q`, the base law: at every copy of a rule
`R`, every replica `⟨p, c⟩` of a production `p` of `R` has the value `Q(p) / n^Φ_p`, with
`n^Φ_p = ∏ S, |Φ S| ^ mult R p S` the number of replicas of `p`. -/
def IsReplicaLaw (G : Skeleton V) (Φ : V → Type) [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (Q : G.ProdFun)
    (Q' : (replicateGraph G Φ).ProdFun) : Prop :=
  ∀ (R : V) (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p),
    Q' ⟨R, j⟩ ⟨p, c⟩ = Q R p / ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ)

variable {Q : G.ProdFun} {Q' : (replicateGraph G Φ).ProdFun}

/-- **Averages against the replica law**: summing the replica law `Q'` against a function of the
base production over the productions of a copy is summing the base law `Q` against it over the base
productions. -/
theorem sum_replicaLaw_mul (hQ' : IsReplicaLaw G Φ Q Q') (R : V) (j : Φ R)
    (f : G.Production R → ℝ) :
    ∑ e : (replicateGraph G Φ).Production ⟨R, j⟩, Q' ⟨R, j⟩ e * f e.1 =
      ∑ p : G.Production R, Q R p * f p := by
  change ∑ e : (Σ p : G.Production R, ValueTuple G Φ p), Q' ⟨R, j⟩ e * f e.1 = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [hQ' R j p]
  rw [ReplicatingPricing.sum_replicas_const G Φ p,
    ← mul_assoc, mul_div_cancel₀ _ (ReplicatingPricing.replicaCount_pos G Φ p).ne']

/-- Averages against the replica law in `ℝ≥0∞`, the rows read through `ENNReal.ofReal`: summing the
replica law against a function of the base production over the productions of a copy is summing the
base law against it over the base productions. -/
theorem sum_ofReal_replicaLaw_mul (hQ' : IsReplicaLaw G Φ Q Q') (R : V) (j : Φ R)
    (f : G.Production R → ℝ≥0∞) :
    ∑ e : (replicateGraph G Φ).Production ⟨R, j⟩, ENNReal.ofReal (Q' ⟨R, j⟩ e) * f e.1 =
      ∑ p : G.Production R, ENNReal.ofReal (Q R p) * f p := by
  change ∑ e : (Σ p : G.Production R, ValueTuple G Φ p), ENNReal.ofReal (Q' ⟨R, j⟩ e) * f e.1 = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [hQ' R j p]
  rw [Finset.sum_const, Finset.card_univ, card_valueTuple, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hq := ReplicatingPricing.replicaCount_pos G Φ p
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne']

/-- **The replica law is proper** when the base law is. -/
theorem isProperLaw_replica (hQ' : IsReplicaLaw G Φ Q Q') (hQ : G.IsProperLaw Q) :
    (replicateGraph G Φ).IsProperLaw Q' := by
  refine ⟨fun x e => ?_, fun x => ?_⟩
  · obtain ⟨R, j⟩ := x
    obtain ⟨p, c⟩ := e
    rw [hQ' R j p c]
    exact div_nonneg (hQ.1 R p) (ReplicatingPricing.replicaCount_pos G Φ p).le
  · obtain ⟨R, j⟩ := x
    have h := sum_replicaLaw_mul hQ' R j (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hQ.2 R]

/-- **The replica law is strictly positive** when the base law is. -/
theorem isPositiveLaw_replica (hQ' : IsReplicaLaw G Φ Q Q') (hQ : G.IsPositiveLaw Q) :
    (replicateGraph G Φ).IsPositiveLaw Q' := by
  rintro ⟨R, j⟩ ⟨p, c⟩
  rw [hQ' R j p c]
  exact div_pos (hQ R p) (ReplicatingPricing.replicaCount_pos G Φ p)

/-- **The mean matrix of the replica law lumps**: applied to a pulled-back vector, it gives the
pulled-back value of the base law's mean matrix. -/
theorem meanMatrix_mulVec_replica (hQ' : IsReplicaLaw G Φ Q Q') (x : V → ℝ) (R : V) (j : Φ R) :
    ((replicateGraph G Φ).meanMatrix Q' *ᵥ fun y => x y.1) ⟨R, j⟩ = (G.meanMatrix Q *ᵥ x) R := by
  simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [← sum_replicaLaw_mul hQ' R j (fun p => ∑ S : V, (G.mult R p S : ℝ) * x S)]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨p, c⟩ := e
  rw [sum_replicateGraph_mult_mul j p c x]

/-- **The replica law is subcritical** when the base law is and its rows are nonnegative: a
supersolution of the affine map `y ↦ 1 + M_Q·y`, `M_Q` the mean matrix of the base law, pulls back
to one of the replica law's. -/
theorem isSubcriticalLaw_replica (hQ' : IsReplicaLaw G Φ Q Q') (hQ0 : ∀ R p, 0 ≤ Q R p)
    (hsub : G.IsSubcriticalLaw Q) : (replicateGraph G Φ).IsSubcriticalLaw Q' := by
  have hQ'0 : ∀ x (e : (replicateGraph G Φ).Production x), 0 ≤ Q' x e := by
    rintro ⟨R, j⟩ ⟨p, c⟩
    rw [hQ' R j p c]
    exact div_nonneg (hQ0 R p) (ReplicatingPricing.replicaCount_pos G Φ p).le
  obtain ⟨x, hx0, hx⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ0).mp hsub
  refine ((replicateGraph G Φ).isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ'0).mpr
    ⟨fun y => x y.1, fun y => hx0 y.1, ?_⟩
  rintro ⟨R, j⟩
  rw [meanMatrix_mulVec_replica hQ' x R j]
  exact hx R

/-- **The offspring mean matrix of the replica law lumps**: applied to a pulled-back vector, it
gives the pulled-back value of the base offspring mean matrix. Here the base law and the replica law
are proper. -/
theorem lawMeanMatrix_mulVec_replica (hQ' : IsReplicaLaw G Φ Q Q') (hQ : G.IsProperLaw Q)
    (hQp : (replicateGraph G Φ).IsProperLaw Q') (u : V → ℝ≥0∞) (R : V) (j : Φ R) :
    (lawMeanMatrix ((replicateGraph G Φ).rowsLaw Q' hQp) *ᵥ fun y => u y.1) ⟨R, j⟩ =
      (lawMeanMatrix (G.rowsLaw Q hQ) *ᵥ u) R := by
  simp only [Matrix.mulVec, dotProduct, lawMeanMatrix_apply _,
    rowsLaw_productionLaw_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [← sum_ofReal_replicaLaw_mul hQ' R j (fun p => ∑ S : V, (G.mult R p S : ℝ≥0∞) * u S)]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨p, c⟩ := e
  rw [sum_replicateGraph_mult_mul_ennreal j p c u]

/-- The generation-`n` expected population of the replica law from a copy is the base one from its
rule. Here the base law and the replica law are proper. -/
theorem pow_mulVec_one_replica (hQ' : IsReplicaLaw G Φ Q Q')
    (hQ : G.IsProperLaw Q) (hQp : (replicateGraph G Φ).IsProperLaw Q') (n : ℕ) :
    (lawMeanMatrix ((replicateGraph G Φ).rowsLaw Q' hQp) ^ n *ᵥ
        fun _ => (1 : ℝ≥0∞)) =
      fun y => (lawMeanMatrix (G.rowsLaw Q hQ) ^ n *ᵥ fun _ => (1 : ℝ≥0∞)) y.1 := by
  induction n with
  | zero =>
    funext y
    simp only [pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    funext y
    obtain ⟨R, j⟩ := y
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, lawMeanMatrix_mulVec_replica hQ' hQ hQp, pow_succ',
      ← Matrix.mulVec_mulVec]

/-- **The offspring laws are subcritical together**: the rows of the replica law die out in
expectation exactly when the base rows do. Here the base law and the replica law are proper. -/
theorem isSubcritical_rowsLaw_replica_iff (hQ' : IsReplicaLaw G Φ Q Q')
    (hQ : G.IsProperLaw Q) (hQp : (replicateGraph G Φ).IsProperLaw Q') :
    IsSubcritical ((replicateGraph G Φ).rowsLaw Q' hQp) ↔ IsSubcritical (G.rowsLaw Q hQ) := by
  unfold IsSubcritical
  have key : ∀ (n : ℕ) (y : Σ S : V, Φ S),
      (lawMeanMatrix ((replicateGraph G Φ).rowsLaw Q' hQp) ^ n *ᵥ fun _ => (1 : ℝ≥0∞)) y =
        (lawMeanMatrix (G.rowsLaw Q hQ) ^ n *ᵥ fun _ => (1 : ℝ≥0∞)) y.1 := by
    intro n y
    exact congrFun (pow_mulVec_one_replica hQ' hQ hQp n) y
  simp_rw [key]
  exact ⟨fun h R => h ⟨R, Classical.arbitrary _⟩, fun h y => h y.1⟩

/-- **The applications of the forgotten derivation** are the base productions of the
applications of the derivation. -/
theorem uses_eraseValues {y : Σ S : V, Φ S} (u : (replicateGraph G Φ).Derivation y) :
    (eraseValues u).uses = u.uses.map fun e => (⟨e.1.1, e.2.1⟩ : Σ T : V, G.Production T) := by
  induction u with
  | @node y e ch' ih =>
    change (⟨y.1, e.1⟩ : Σ T : V, G.Production T) ::ₘ ∑ o : Σ S : V, Fin (G.mult y.1 e.1 S),
        (eraseValues (ch' (occEquiv y.2 e.2 o).1 (occEquiv y.2 e.2 o).2)).uses =
      Multiset.map _ ((⟨y, e⟩ : Σ T : (Σ S : V, Φ S), (replicateGraph G Φ).Production T) ::ₘ
        ∑ z : Σ S : (Σ S : V, Φ S), Fin ((replicateGraph G Φ).mult y e S), (ch' z.1 z.2).uses)
    rw [Multiset.map_cons, Skeleton.multiset_map_finsetSum]
    congr 1
    exact Fintype.sum_equiv (occEquiv y.2 e.2) _ _ fun o => ih _ _

/-- **The product formula**: the probability of a derivation of the replicating duplication `G^Φ`
under the replica law is the probability of its forgotten derivation under the base law times the
product of `1/n^Φ_p` over the productions `p` that derivation applies, `n^Φ_p` the number of
replicas of `p`. -/
theorem prob_replica (hQ' : IsReplicaLaw G Φ Q Q') {y : Σ S : V, Φ S}
    (u : (replicateGraph G Φ).Derivation y) :
    u.prob Q' = (eraseValues u).prob Q *
      ((eraseValues u).uses.map fun e =>
        (((∏ S : V, Fintype.card (Φ S) ^ G.mult e.1 e.2 S : ℕ) : ℝ))⁻¹).prod := by
  rw [Derivation.prob_eq, Derivation.prob_eq, uses_eraseValues, Multiset.map_map,
    Multiset.map_map, ← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun e _ => ?_)
  obtain ⟨⟨R, j⟩, ⟨p, c⟩⟩ := e
  exact (hQ' R j p c).trans (div_eq_mul_inv _ _)

/-- The values of the replica law at the replicas of a production, at any copy of its rule, sum to
the base law's value at the production, in `ℝ≥0∞`. -/
theorem sum_ofReal_replicas (hQ' : IsReplicaLaw G Φ Q Q') (R : V) (j : Φ R) (p : G.Production R) :
    ∑ c : ValueTuple G Φ p, ENNReal.ofReal (Q' ⟨R, j⟩ ⟨p, c⟩) = ENNReal.ofReal (Q R p) := by
  simp_rw [hQ' R j p]
  rw [Finset.sum_const, Finset.card_univ, card_valueTuple, nsmul_eq_mul]
  have hq := ReplicatingPricing.replicaCount_pos G Φ p
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne']

omit [∀ R, Nonempty (Φ R)] in
/-- A guarded product: when every factor is guarded, the product is guarded by the conjunction. -/
theorem ite_forall_mul_prod {ι : Type*} [Fintype ι] (A : ι → Prop) [∀ i, Decidable (A i)]
    [Decidable (∀ i, A i)] (a : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    (if ∀ i, A i then a * ∏ i, f i else 0) = a * ∏ i, (if A i then f i else 0) := by
  by_cases h : ∀ i, A i
  · rw [if_pos h]
    exact congrArg (a * ·) (Finset.prod_congr rfl fun i _ => (if_pos (h i)).symm)
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]

open Classical in
/-- **The fiber of a base derivation carries its weight**: the derivation weights, under the replica
law, of the derivations of the replicating duplication `G^Φ` from a copy `⟨R, j⟩` whose forgotten
derivation is `w` sum to the derivation weight of `w` under the base law. Here the base law and the
replica law are proper. -/
theorem tsum_fiber_weight (hQ' : IsReplicaLaw G Φ Q Q') (hQ : G.IsProperLaw Q)
    (hQp : (replicateGraph G Φ).IsProperLaw Q') {R : V} (w : G.Derivation R) (j : Φ R) :
    ∑' u : (replicateGraph G Φ).Derivation ⟨R, j⟩,
        (if w = eraseValues u then derivMass ((replicateGraph G Φ).rowsLaw Q' hQp) u else 0) =
      derivMass (G.rowsLaw Q hQ) w := by
  induction w with
  | @node R p ch ih =>
    set L' := (replicateGraph G Φ).rowsLaw Q' hQp
    refine (tsum_derivation_offspring _
      (fun e x' => if Derivation.node p ch =
          eraseValues (Derivation.node e fun y k => x' ⟨y, k⟩)
        then derivMass L' (Derivation.node e fun y k => x' ⟨y, k⟩) else 0) fun _ _ => rfl).trans ?_
    have key : ∀ c : ValueTuple G Φ p,
        (∑' x' : (∀ z : (Σ U : (Σ S : V, Φ S),
            Fin ((replicateGraph G Φ).mult ⟨R, j⟩ (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩)
                U)),
            (replicateGraph G Φ).Derivation z.1),
          if Derivation.node p ch = eraseValues (Derivation.node
              (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩) fun y k => x' ⟨y, k⟩)
          then derivMass L' (Derivation.node
              (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩) fun y k => x' ⟨y, k⟩) else 0) =
        ENNReal.ofReal (Q' ⟨R, j⟩ ⟨p, c⟩) *
          ∏ o : Σ S : V, Fin (G.mult R p S), derivMass (G.rowsLaw Q hQ) (ch o.1 o.2) := by
      intro c
      let e := occEquiv j c
      let E := (Equiv.piCongrLeft (fun z : (Σ U : (Σ S : V, Φ S),
        Fin ((replicateGraph G Φ).mult ⟨R, j⟩ (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩) U))
            =>
          (replicateGraph G Φ).Derivation z.1) e).symm
      let g : (∀ o : Σ S : V, Fin (G.mult R p S), (replicateGraph G Φ).Derivation (e o).1) →
          ℝ≥0∞ := fun x => ENNReal.ofReal (Q' ⟨R, j⟩ ⟨p, c⟩) *
        ∏ o, (if ch o.1 o.2 = eraseValues (x o) then derivMass L' (x o) else 0)
      calc _ = ∑' x', g (E x') := tsum_congr fun x' => by
              simp only [g, E, Equiv.piCongrLeft_symm_apply]
              rw [← ite_forall_mul_prod]
              refine if_congr ?_ ?_ rfl
              · change Derivation.node p ch = Derivation.node p (fun S i =>
                  eraseValues (x' (e ⟨S, i⟩))) ↔ _
                constructor
                · intro h o
                  exact congrFun (congrFun (eq_of_heq (Derivation.node.inj h).2) o.1) o.2
                · intro h
                  exact congrArg (Derivation.node p)
                    (funext fun S => funext fun i => h ⟨S, i⟩)
              · change L'.productionLaw ⟨R, j⟩ ⟨p, c⟩ * ∏ z, derivMass L' (x' z) = _
                exact congrArg₂ (· * ·) (rowsLaw_productionLaw_apply _ Q' hQp _ _)
                  (Fintype.prod_equiv e _ _ fun _ => rfl).symm
        _ = ∑' x, g x := E.tsum_eq g
        _ = ENNReal.ofReal (Q' ⟨R, j⟩ ⟨p, c⟩) *
              ∏ o, ∑' u : (replicateGraph G Φ).Derivation (e o).1,
                (if ch o.1 o.2 = eraseValues u then derivMass L' u else 0) := by
            rw [ENNReal.tsum_mul_left]
            exact congrArg _ (ENNReal.tsum_pi_prod fun (o : Σ S : V, Fin (G.mult R p S))
              (u : (replicateGraph G Φ).Derivation (e o).1) =>
                if ch o.1 o.2 = eraseValues u then derivMass L' u else 0)
        _ = _ := congrArg _ (Finset.prod_congr rfl fun o _ => ih o.1 o.2 (c o))
    have hsplit : ∀ f : (replicateGraph G Φ).Production ⟨R, j⟩ → ℝ≥0∞,
        ∑ e, f e = ∑ p' : G.Production R, ∑ c : ValueTuple G Φ p', f ⟨p', c⟩ :=
      fun f => Fintype.sum_sigma f
    rw [hsplit, Finset.sum_eq_single p]
    · rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.sum_mul, sum_ofReal_replicas hQ' R j p]
      exact congrArg (· * _) (rowsLaw_productionLaw_apply _ Q hQ _ p).symm
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun c _ => ENNReal.tsum_eq_zero.mpr fun x' => if_neg ?_
      intro h
      exact hp' (Derivation.node.inj h).1.symm
    · intro h
      exact absurd (Finset.mem_univ p) h

/-- **Forgetting the values carries the derivation law**: the pushforward along `eraseValues` of the
derivation law of the replicating duplication `G^Φ` under the replica law, from any copy `⟨s, j⟩`,
is the derivation law of `G` under the base law from `s`. Off subcriticality both sides are the zero
measure (`Skeleton.derivationMeasure_of_not_isSubcritical`). Here the base law and the replica law
are proper. -/
theorem map_eraseValues_derivationMeasure (hQ' : IsReplicaLaw G Φ Q Q') (hQ : G.IsProperLaw Q)
    (hQp : (replicateGraph G Φ).IsProperLaw Q') (s : V) (j : Φ s) :
    Measure.map (fun u : (replicateGraph G Φ).Derivation ⟨s, j⟩ => eraseValues u)
        ((replicateGraph G Φ).derivationMeasure Q' hQp ⟨s, j⟩) =
      G.derivationMeasure Q hQ s := by
  by_cases hsub : IsSubcritical (G.rowsLaw Q hQ)
  · have hsub' := (isSubcritical_rowsLaw_replica_iff hQ' hQ hQp).mpr hsub
    rw [derivationMeasure_of_isSubcritical _ _ _ _ hsub',
      derivationMeasure_of_isSubcritical _ _ _ _ hsub, PMF.toMeasure_map _ _ Measurable.of_discrete]
    congr 1
    ext w
    rw [PMF.map_apply]
    exact tsum_fiber_weight hQ' hQ hQp w j
  · have hsub' : ¬ IsSubcritical ((replicateGraph G Φ).rowsLaw Q' hQp) :=
      fun h => hsub ((isSubcritical_rowsLaw_replica_iff hQ' hQ hQp).mp h)
    rw [derivationMeasure_of_not_isSubcritical _ _ _ _ hsub',
      derivationMeasure_of_not_isSubcritical _ _ _ _ hsub, Measure.map_zero]

/-- **The law of the replicating duplication at a priced grammar.** At the pulled-back charge, the
refined shares and the matched solved charges of a priced grammar `P` of `G`, the pricing output of
the replicating duplication `G^Φ` is a proper law; forgetting the values carries its derivation law
from any copy `⟨s, j⟩` onto the derivation law of `P` from `s`; and every derivation of `G^Φ` has
the probability of its forgotten derivation under `P` times the product of `1/n^Φ_p` over the
productions `p` that derivation applies, `n^Φ_p` the number of replicas of `p`. -/
theorem replicate_law (G : Skeleton V) (Φ : V → Type) [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (P : G.PricedGrammar) (s : V) (j : Φ s) :
    ∃ hQ : (replicateGraph G Φ).IsProperLaw
        ((replicateGraph G Φ).pricingOutput
          ((eraseCoarsening G Φ).pullProdFun P.charge)
          ((eraseCoarsening G Φ).tiedShareLift P.shares)
          ((eraseCoarsening G Φ).tiedState P.solvedCharge)),
      Measure.map ((eraseCoarsening G Φ).forget ⟨s, j⟩)
          ((replicateGraph G Φ).derivationMeasure _ hQ ⟨s, j⟩) =
        G.derivationMeasure P.output P.output_isProperLaw s ∧
      ∀ τ' : (replicateGraph G Φ).Derivation ⟨s, j⟩,
        τ'.prob ((replicateGraph G Φ).pricingOutput
            ((eraseCoarsening G Φ).pullProdFun P.charge)
            ((eraseCoarsening G Φ).tiedShareLift P.shares)
            ((eraseCoarsening G Φ).tiedState P.solvedCharge)) =
          ((eraseCoarsening G Φ).forget ⟨s, j⟩ τ').prob P.output *
            (((eraseCoarsening G Φ).forget ⟨s, j⟩ τ').uses.map
              fun e => (((∏ S : V, Fintype.card (Φ S) ^ G.mult e.1 e.2 S : ℕ) : ℝ))⁻¹).prod := by
  have hQ' : IsReplicaLaw G Φ P.output ((replicateGraph G Φ).pricingOutput
      ((eraseCoarsening G Φ).pullProdFun P.charge)
      ((eraseCoarsening G Φ).tiedShareLift P.shares)
      ((eraseCoarsening G Φ).tiedState P.solvedCharge)) := fun R j p c =>
    ReplicatingPricing.pricingOutput_replicate G Φ P.charge P.shares P.solvedCharge R j p c
  have hforget : (eraseCoarsening G Φ).forget ⟨s, j⟩ =
      fun u : (replicateGraph G Φ).Derivation ⟨s, j⟩ => eraseValues u :=
    funext fun u => forget_eraseCoarsening u
  refine ⟨isProperLaw_replica hQ' P.output_isProperLaw, ?_, fun τ' => ?_⟩
  · rw [hforget]
    exact map_eraseValues_derivationMeasure hQ' P.output_isProperLaw _ s j
  · rw [hforget]
    exact prob_replica hQ' τ'

end ReplicatingLaw

section

open PricedGrammars.ReplicatingAnnotation PricedGrammars.Skeleton
  PricedGrammars.ReplicatingDuplication
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]
variable [∀ R, Nonempty (Φ R)]

/-- Under any table of the replicating duplication, the likelihood of a derivation whose root
applies the replica `⟨p, c⟩` is the table's value there times the product of the likelihoods of its
children, read occurrence by occurrence of `p` (`occEquiv`). -/
theorem ReplicatingAnnotation.prob_node_eq_mul_prod_occEquiv (μ : (replicateGraph G Φ).ProdFun)
    {R : V} {j : Φ R} {p : G.Production R} (c : ValueTuple G Φ p)
    (c' : ∀ x : (Σ y, Fin ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y)),
      (replicateGraph G Φ).Derivation x.1) :
    (Derivation.node (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩)
        fun y k => c' ⟨y, k⟩).prob μ =
      μ ⟨R, j⟩ ⟨p, c⟩ * ∏ o : Σ S, Fin (G.mult R p S), (c' (occEquiv j c o)).prob μ := by
  refine (Derivation.prob_node _ _ _).trans ?_
  congr 1
  exact (Equiv.prod_comp (occEquiv j c) fun x => (c' x).prob μ).symm

end

noncomputable section

namespace ReplicatingAnnotation

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **The fiber mass** of a derivation `τ` of `G` from `R` at the root value `j`, under a table
`μ` of the replicating duplication by `Φ`: at a node applying `p` the sum over
the value tuples `c` of the row of `⟨p, c⟩` times the product of the children's fiber masses at
their values. For a nonnegative table it is the total likelihood of the derivations of the
duplication from `⟨R, j⟩` that forget to `τ` (`tsum_fiber_eq_fiberMass`). -/
def fiberMass (μ : (replicateGraph G Φ).ProdFun) : ∀ {R : V}, G.Derivation R → Φ R → ℝ
  | R, .node p ch, j => ∑ c : ValueTuple G Φ p,
      μ ⟨R, j⟩ ⟨p, c⟩ * ∏ o : (Σ S, Fin (G.mult R p S)), fiberMass μ (ch o.1 o.2) (c o)

theorem fiberMass_nonneg {μ : (replicateGraph G Φ).ProdFun}
    (hμ : ∀ x e, 0 ≤ μ x e) {R : V} (τ : G.Derivation R) (j : Φ R) :
    0 ≤ fiberMass μ τ j := by
  induction τ with
  | node p ch ih =>
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hμ _ _)
      (Finset.prod_nonneg fun o _ => ih o.1 o.2 _)

open Classical in
/-- **The fiber mass is the likelihood of the fiber**: for a nonnegative table `μ` of the
duplication, the derivations from `⟨R, j⟩` forgetting to `τ` have total likelihood the fiber mass
of `τ` at `j`. -/
theorem tsum_fiber_eq_fiberMass {μ : (replicateGraph G Φ).ProdFun} (hμ : ∀ x e, 0 ≤ μ x e)
    {R : V} (τ : G.Derivation R) (j : Φ R) :
    ∑' u : (replicateGraph G Φ).Derivation ⟨R, j⟩,
      (if (eraseValues u : G.Derivation R) = τ then ENNReal.ofReal (u.prob μ) else 0) =
      ENNReal.ofReal (fiberMass μ τ j) := by
  induction τ with
  | @node R p ch ih =>
    rw [DerivationLaw.tsum_derivation_offspring _
      (fun e c' => if (eraseValues (Derivation.node e fun y k => c' ⟨y, k⟩) :
          G.Derivation R) = Derivation.node p ch then
        ENNReal.ofReal ((Derivation.node e fun y k => c' ⟨y, k⟩).prob μ) else 0)
      (fun e ch' => rfl)]
    have hsplit : ∀ f : (replicateGraph G Φ).Production ⟨R, j⟩ → ℝ≥0∞, ∑ e, f e =
        ∑ p' : G.Production R, ∑ c : ValueTuple G Φ p', f ⟨p', c⟩ :=
      fun f => Fintype.sum_sigma f
    rw [hsplit, Finset.sum_eq_single p]
    · rw [fiberMass.eq_1]
      refine Eq.trans ?_ (ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg
        (hμ _ _) (Finset.prod_nonneg fun o _ => fiberMass_nonneg hμ _ _)).symm
      refine Finset.sum_congr rfl fun c _ => ?_
      set e := occEquiv j c with he
      have key : ∀ c' : (∀ x : (Σ y, Fin ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y)),
          (replicateGraph G Φ).Derivation x.1),
          (if (eraseValues (Derivation.node (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩)
              fun y k => c' ⟨y, k⟩) : G.Derivation R) = Derivation.node p ch then
            ENNReal.ofReal ((Derivation.node (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩)
              fun y k => c' ⟨y, k⟩).prob μ) else 0) =
          ENNReal.ofReal (μ ⟨R, j⟩ ⟨p, c⟩) * ∏ o : Σ S, Fin (G.mult R p S),
            (if eraseValues (c' (e o)) = ch o.1 o.2 then
              ENNReal.ofReal ((c' (e o)).prob μ) else 0) := by
        intro c'
        by_cases h : ∀ o : Σ S, Fin (G.mult R p S), eraseValues (c' (e o)) = ch o.1 o.2
        · rw [if_pos ((eraseValues_node_eq_node_iff c c' ch).mpr h)]
          refine (congrArg ENNReal.ofReal (prob_node_eq_mul_prod_occEquiv μ c c')).trans ?_
          refine (ENNReal.ofReal_mul (hμ _ _)).trans (congrArg _ ?_)
          refine (ENNReal.ofReal_prod_of_nonneg
            fun o _ => Derivation.prob_nonneg hμ _).trans ?_
          exact Finset.prod_congr rfl fun o _ => (if_pos (h o)).symm
        · rw [if_neg (mt (eraseValues_node_eq_node_iff c c' ch).mp h)]
          push Not at h
          obtain ⟨o, ho⟩ := h
          rw [Finset.prod_eq_zero (Finset.mem_univ o) (if_neg ho), mul_zero]
      refine (tsum_congr key).trans ?_
      rw [ENNReal.tsum_mul_left,
        ← (Equiv.piCongrLeft (fun x => (replicateGraph G Φ).Derivation x.1) e).tsum_eq]
      simp_rw [Equiv.piCongrLeft_apply_apply]
      refine (congrArg _ (ENNReal.tsum_pi_prod
        fun o (u : (replicateGraph G Φ).Derivation (e o).1) =>
          if eraseValues u = ch o.1 o.2 then ENNReal.ofReal (u.prob μ) else 0)).trans ?_
      refine Eq.trans ?_ (ENNReal.ofReal_mul (hμ _ _)).symm
      refine congrArg _ (Eq.trans ?_ (ENNReal.ofReal_prod_of_nonneg
        fun o _ => fiberMass_nonneg hμ _ _).symm)
      exact Finset.prod_congr rfl fun o _ => ih o.1 o.2 (c o)
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun c _ => ?_
      refine ENNReal.tsum_eq_zero.mpr fun c' => ?_
      rw [if_neg (eraseValues_node_ne_of_ne hp' c _ ch)]
    · intro h
      exact absurd (Finset.mem_univ p) h

/-- Forgetting the values keeps the number of nodes. -/
theorem nodeCount_eraseValues {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Φ : V → Type} [(R : V) → Fintype (Φ R)]
    [(R : V) → DecidableEq (Φ R)] [∀ (R : V), Nonempty (Φ R)] {y : (S : V) × Φ S}
    (u : (PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).Derivation y) :
    PricedGrammars.DerivationLaw.nodeCount
    (PricedGrammars.ReplicatingAnnotation.eraseValues u) =
    PricedGrammars.DerivationLaw.nodeCount u := by
  rw [← Derivation.card_uses, ← Derivation.card_uses, ReplicatingLaw.uses_eraseValues,
    Multiset.card_map]

/-- **Sums over the duplication are sums of fibre masses**: for a nonnegative table `μ`, the sum
over the derivations from `⟨R, j⟩` of a function of the forgotten derivation times the weight is the
sum over the derivations `τ` of `G` of the function at `τ` times the fibre mass of `τ` at the value
`j`. -/
theorem tsum_eraseValues_mul {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Φ : V → Type} [(R : V) → Fintype (Φ R)]
    [(R : V) → DecidableEq (Φ R)] [∀ (R : V), Nonempty (Φ R)]
    {μ : (PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).ProdFun}
    (hμ : ∀ (x : (R : V) × Φ R) (e : (PricedGrammars.ReplicatingDuplication.replicateGraph
        G Φ).Production x), (0 : ℝ) ≤ μ x e)
    {R : V} (j : Φ R) (F : G.Derivation R → ENNReal) : ∑' (u :
    (PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).Derivation (Sigma.mk R j)),
    F (PricedGrammars.ReplicatingAnnotation.eraseValues u) * ENNReal.ofReal
    (PricedGrammars.Skeleton.Derivation.prob μ u) = ∑' (τ : G.Derivation R), F τ *
    ENNReal.ofReal (PricedGrammars.ReplicatingAnnotation.fiberMass μ τ j) := by
  classical
  calc ∑' u : (replicateGraph G Φ).Derivation ⟨R, j⟩,
        F (eraseValues u) * ENNReal.ofReal (u.prob μ)
      = ∑' u : (replicateGraph G Φ).Derivation ⟨R, j⟩, ∑' τ : G.Derivation R,
          if (eraseValues u : G.Derivation R) = τ then F τ * ENNReal.ofReal (u.prob μ)
          else 0 := by
        refine tsum_congr fun u => ?_
        rw [tsum_eq_single (eraseValues u : G.Derivation R) fun τ hτ => if_neg (Ne.symm hτ),
          if_pos rfl]
    _ = ∑' τ : G.Derivation R, ∑' u : (replicateGraph G Φ).Derivation ⟨R, j⟩,
          if (eraseValues u : G.Derivation R) = τ then F τ * ENNReal.ofReal (u.prob μ)
          else 0 := ENNReal.tsum_comm
    _ = ∑' τ : G.Derivation R, F τ * ENNReal.ofReal (fiberMass μ τ j) := by
        refine tsum_congr fun τ => ?_
        rw [← tsum_fiber_eq_fiberMass hμ τ j, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun u => ?_
        split_ifs <;> simp

end ReplicatingAnnotation

end

end PricedGrammars

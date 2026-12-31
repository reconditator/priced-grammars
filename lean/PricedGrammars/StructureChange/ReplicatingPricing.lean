/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.CarriedTriple
import PricedGrammars.StructureChange.CoarseningPricing

/-!
# Pricing carried onto the replicating duplication

Give every rule `R` of a grammar `G` a finite nonempty value set `𝒱(R)` (`Φ R` in the statements),
and let `G^𝒱` be the replicating duplication: one copy `⟨R, j⟩` of `R` for every value `j`, and at
every copy one replica `⟨p, c⟩` of each production `p` of `R` for every value tuple `c` on its child
occurrences. There are `n^𝒱_p = ∏ S, |𝒱(S)| ^ mult R p S` replicas of `p` at every copy. The
coarsening forgetting the values (`ReplicatingAnnotation.eraseCoarsening`) has onto production
maps, so the general carrying results for coarsenings apply to it. At the pulled-back charge, the
refined shares (`GrammarCoarsening.Coarsening.tiedShareLift`: each replica takes its production's
share divided by `n^𝒱_p`, rescaled to the copy's production count) and the matched values
(every copy reads its rule's value, `GrammarCoarsening.Coarsening.tiedState`):

* a fixed point of `G` is a fixed point of `G^𝒱`;
* every replica has the production charge of its base production;
* every replica receives the pricing output of its base production divided by `n^𝒱_p`, so the
  replicas of `p` together carry exactly the pricing output of `p`;
* the chart of `G^𝒱` at the pulled-back charge and the refined shares is the chart of `G` divided
  by `n^𝒱_p`.

The equal shares of `G^𝒱` are the refined shares of the shares of `G` *proportional to the replica
count* `n^𝒱_p`, normalised to the production count.

## Main results

* `ReplicatingPricing.eraseCoarsening_emap_surjective` — the production maps are onto.
* `ReplicatingPricing.replicate_pricing` — fixed points, production charges and pricing
  output carried onto `G^𝒱`.
* `ReplicatingPricing.chart_replicate`, `ReplicatingPricing.sum_chart_replicate` — the chart at
  the pulled-back charge and the refined shares.
* `ReplicatingPricing.replicaShares`, `ReplicatingPricing.tiedShareLift_replicaShares` — the shares
  proportional to the replica count, and equal shares on `G^𝒱` as their refined shares.
* `ReplicatingPricing.sum_chart_equalShares_replicate` — equal shares on `G^𝒱` at its unit charge
  price the base at the shares proportional to the replica count.

## Modeling decisions

* **Pricing coordinates only.** Everything is read from charges, shares and fixed points of the
  charged operator; the pricing output of `G^𝒱` is computed by `G^𝒱`'s own pricing and compared with
  that of `G`.
* **Replica counts as naturals.** `n^𝒱_p` is written `∏ S, Fintype.card (Φ S) ^ G.mult R p S` in
  `ℕ` and cast to `ℝ`, the form of `ReplicatingDuplication.card_productionFiber`.
* **Refined shares are share vectors.** Along onto production maps the tied share lift of a share
  vector is a share vector; that is another module's lemma
  (`GrammarCoarsening.Coarsening.isShareVector_tiedShareLift` of `CoarseningPricing`), used here.

## Scope

Only the value-erasing coarsening is treated. Nothing is said about charges of `G^𝒱` other than
the pulled-back one, nor about shares other than refined shares; the derivation law of the output
is treated in `ReplicatingLaw`.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ReplicatingPricing

open Skeleton ReplicatingDuplication ReplicatingAnnotation GrammarCoarsening

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **The production maps of the value-erasing coarsening are onto**: every production has a
value tuple, the value sets being nonempty. -/
theorem eraseCoarsening_emap_surjective (x : Σ R : V, Φ R) :
    Function.Surjective ((eraseCoarsening G Φ).emap x) :=
  fun p => ⟨⟨p, fun _ => Classical.arbitrary _⟩, rfl⟩

omit [DecidableEq V] [∀ R, DecidableEq (Φ R)] in
/-- The replica count `n^Φ_p = ∏ S, |Φ S| ^ mult R p S` of a production `p` of `R` is positive. -/
theorem replicaCount_pos {R : V} (p : G.Production R) :
    (0 : ℝ) < ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ) := by
  exact_mod_cast Finset.prod_pos fun S _ => pow_pos Fintype.card_pos _

/-- **The pricing output of a replica**: at the pulled-back charge, the refined shares and the
matched values, at every copy of `R`, a replica `⟨p, c⟩` of a production `p` of `R` receives the
pricing output of `p` divided by the replica count `n^Φ_p`. -/
theorem pricingOutput_replicate (γ m : G.ProdFun) (Γ : V → ℝ) (R : V) (j : Φ R) (p : G.Production R)
    (c : ValueTuple G Φ p) :
    (replicateGraph G Φ).pricingOutput ((eraseCoarsening G Φ).pullProdFun γ)
        ((eraseCoarsening G Φ).tiedShareLift m) ((eraseCoarsening G Φ).tiedState Γ) ⟨R, j⟩
        ⟨p, c⟩ =
      G.pricingOutput γ m Γ R p / ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ) := by
  rw [(eraseCoarsening G Φ).pricingOutput_tiedState γ m Γ ⟨R, j⟩ ⟨p, c⟩,
    ← card_productionFiber G Φ j p]
  rfl

/-- **Pricing carried onto the replicating duplication.** At a fixed point `Γ` of `G` at charge
`γ` and shares `m`, the pulled-back charge, the refined shares and the matched values on
`G^Φ` form a fixed point; every replica has the production charge of its base production;
and every replica receives the pricing output of its base production divided by `n^𝒱_p`. -/
theorem replicate_pricing :
    ∀ (γ m : G.ProdFun) (Γ : V → ℝ), G.IsNonnegFixedPoint γ m Γ →
      (replicateGraph G Φ).IsNonnegFixedPoint
          ((eraseCoarsening G Φ).pullProdFun γ)
          ((eraseCoarsening G Φ).tiedShareLift m)
          ((eraseCoarsening G Φ).tiedState Γ) ∧
        (∀ (R : V) (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p),
          (replicateGraph G Φ).prodChargeFun
              ((eraseCoarsening G Φ).pullProdFun γ)
              ((eraseCoarsening G Φ).tiedState Γ) ⟨R, j⟩ ⟨p, c⟩ =
            G.prodChargeFun γ Γ R p) ∧
        ∀ (R : V) (j : Φ R) (p : G.Production R) (c : ValueTuple G Φ p),
          (replicateGraph G Φ).pricingOutput
              ((eraseCoarsening G Φ).pullProdFun γ)
              ((eraseCoarsening G Φ).tiedShareLift m)
              ((eraseCoarsening G Φ).tiedState Γ) ⟨R, j⟩ ⟨p, c⟩ =
            G.pricingOutput γ m Γ R p /
              ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ) :=
  fun γ m Γ hΓ =>
    ⟨(eraseCoarsening G Φ).isNonnegFixedPoint_tiedState
        (eraseCoarsening_emap_surjective G Φ) hΓ,
      fun R j p c => (eraseCoarsening G Φ).prodChargeFun_tiedState γ Γ ⟨R, j⟩ ⟨p, c⟩,
      fun R j p c => pricingOutput_replicate G Φ γ m Γ R j p c⟩

omit [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] in
/-- A sum over the replicas of a production of a function of the base production alone is the number
of replicas times its value. -/
theorem sum_replicas_const {R : V} (p : G.Production R) (a : ℝ) :
    ∑ _c : ValueTuple G Φ p, a = ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ) * a := by
  rw [Finset.sum_const, Finset.card_univ, card_valueTuple, nsmul_eq_mul]

/-- **The chart of the replicating duplication** at the pulled-back charge and the refined shares:
every replica of a production `p` of `R`, at every copy of `R`, carries the chart of `G` at `p`
divided by `n^Φ_p`, the number of replicas of `p` (junk values included). -/
theorem chart_replicate (γ m : G.ProdFun) (R : V) (j : Φ R) (p : G.Production R)
    (c : ValueTuple G Φ p) :
    (replicateGraph G Φ).chart ((eraseCoarsening G Φ).pullProdFun γ)
        ((eraseCoarsening G Φ).tiedShareLift m) ⟨R, j⟩ ⟨p, c⟩ =
      G.chart γ m R p / ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ) := by
  have hW : (replicateGraph G Φ).chargedLfp ((eraseCoarsening G Φ).pullProdFun γ)
      ((eraseCoarsening G Φ).tiedShareLift m) =
        (eraseCoarsening G Φ).tiedState (G.chargedLfp γ m) :=
    funext fun x => (eraseCoarsening G Φ).chargedLfp_tiedShareLift
      (eraseCoarsening_emap_surjective G Φ) γ m x
  rw [chart_eq, hW, pricingOutput_replicate]
  rfl

/-- **The replicas of a production carry its chart**: summed over the value tuples, the chart of the
replicating duplication `G^Φ` at the pulled-back charge and the refined shares is the chart of `G`.
-/
theorem sum_chart_replicate (γ m : G.ProdFun) (R : V) (j : Φ R) (p : G.Production R) :
    ∑ c : ValueTuple G Φ p,
        (replicateGraph G Φ).chart ((eraseCoarsening G Φ).pullProdFun γ)
          ((eraseCoarsening G Φ).tiedShareLift m) ⟨R, j⟩ ⟨p, c⟩ =
      G.chart γ m R p := by
  simp_rw [chart_replicate G Φ γ m R j p]
  rw [sum_replicas_const G Φ p, mul_div_cancel₀ _ (replicaCount_pos G Φ p).ne']

/-- The **shares proportional to the replica count** of `G`: at a production `p` of `R`, the replica
count `n^Φ_p` normalised so that the shares of `R` sum to its production count `n_R`, that is
`n_R · n^Φ_p / Σ_{p'} n^Φ_{p'}`. -/
noncomputable def replicaShares : G.ProdFun :=
  fun R p => (G.n R : ℝ) * ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ) /
    ∑ p' : G.Production R, ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p' S : ℕ) : ℝ)

/-- **Equal shares on the replicating duplication are the refined shares of the shares proportional
to the replica count**: those refined shares are one at every replica. -/
theorem tiedShareLift_replicaShares :
    (eraseCoarsening G Φ).tiedShareLift
        (fun R p => (G.n R : ℝ) * ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ) /
          ∑ p' : G.Production R, ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p' S : ℕ) : ℝ)) =
      (replicateGraph G Φ).equalShares := by
  funext x e
  obtain ⟨R, j⟩ := x
  obtain ⟨p, c⟩ := e
  rw [StructureChange.tiedShareLift_eraseCoarsening, replicateGraph_n, Nat.cast_sum]
  have hq := replicaCount_pos G Φ p
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨p⟩
  have hs : (0 : ℝ) < ∑ p' : G.Production R,
      ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p' S : ℕ) : ℝ) :=
    Finset.sum_pos (fun p' _ => replicaCount_pos G Φ p') ⟨p, Finset.mem_univ _⟩
  change _ = (1 : ℝ)
  field_simp

/-- **Equal shares on the replicating duplication price the base at the shares proportional to the
replica count**: at the unit charge and equal shares of `G^Φ`, the replicas of a production together
carry the chart of `G` at the unit charge and the shares proportional to the replica count. -/
theorem sum_chart_equalShares_replicate (R : V) (j : Φ R) (p : G.Production R) :
    ∑ c : ValueTuple G Φ p,
        (replicateGraph G Φ).chart (replicateGraph G Φ).unitCharge
          (replicateGraph G Φ).equalShares ⟨R, j⟩ ⟨p, c⟩ =
      G.chart G.unitCharge (replicaShares G Φ) R p := by
  rw [← tiedShareLift_replicaShares]
  exact sum_chart_replicate G Φ G.unitCharge _ R j p

end ReplicatingPricing

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Pricing.ChargedDerivationClosedForm
import PricedGrammars.Diversity.DiversityComponentLedger
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Skeleton.ComponentShape

/-!
# The Diversity base at equal shares: the walk count, and the closed form of a derivation
  probability

Fix a productive skeleton and price the cut skeleton at the Diversity charge and
equal shares. This module reads two things off that pricing.

* **The walk count.** At a strictly positive export vector `pool`, the walk count
  `N_walk(R) = n_R / Γ̄_D(R)` at the Diversity solved charges `Γ̄_D` is the harmonic sum
  `Σ_p 1/Γ̄_D(p)` of the solved charges through the productions, and at an all-exit rule it is the
  count `Σ_p below(p)`. At a Diversity export vector it equals the diversity `eff(R)` at every
  all-exit rule and is strictly below it at every rule of a component that is not acyclic.
* **The closed form of a derivation probability.** The Diversity base draws the rows
  `P_D(p|R) = Γ̄_D(R)/(n_R·Γ̄_D(p))` at the Diversity charge `γ_D = charge G eff_D`. The probability
  of a complete derivation under these rows is a product of *node factors* over the applications at
  rules of cyclic components, times the exports `eff_D(R_c)` of the cyclic rules entered from
  another component, each raised to the number of such entries, divided by what the start rule
  exports when its component is acyclic.

## Main results

The walk count (productive, equal shares):

* `Skeleton.walkCount_diversityChargedLfp_equalShares` — at every positive export vector,
  `N_walk(R) = n_R / Γ̄_D(R) = Σ_p 1/Γ̄_D(p)`, and `N_walk(R) = Σ_p below(p)` at an all-exit rule.
* `Skeleton.walkCount_lt_exportMap_of_not_isAcyclicComponent` — at a Diversity
  export vector, `N_walk(R) < eff(R)` at every rule whose component is not acyclic.
* `Skeleton.exportVector_walkCount_equalShares` — at a Diversity export vector,
  `N_walk(R) = eff(R)` at every all-exit rule and `N_walk(R) < eff(R)` on every non-acyclic
  component.

The closed form (productive, the Diversity export vector, equal shares):

* `Skeleton.diversityBase_rows_mul_charge` — the node factor of a production under the Diversity
  base: `P_D(p|R)·γ_D(p) = Γ̄_D(R)·γ_D(p)/(n_R·Γ̄_D(p)) = (Γ̄_D(R)/n_R)·e^{−g(p)}`, with `g` the
  stay gain; at an exit it is `Γ̄_D(R)/n_R` (`diversityBase_rows_mul_charge_of_isExit`).
* `Skeleton.diversityBase_prob_closedForm` — the recursive closed form:
  `P_D(τ) = cycUnitProd·cycHangProd / (eff_D(s) if C(s) is acyclic, else 1)`.
* `Skeleton.diversityBase_prob_eq_prod_pow` — the same closed form written as products over
  the productions and the rules, with use counts as exponents.

## Modeling decisions

* **Pricing coordinates only.** The walk count is a function of the solved charges of the
  solve; every factor of the closed form is a solved charge (at a rule or through a production),
  a charge or an export of the Diversity base; the diversity is that of the cut law of the pricing
  output, and the probability is its output, never edited.
* **Equal shares.** Every statement is at the equal share vector; at a general share vector the
  logarithm of the export splits as in `Skeleton.log_exportMap_eq_ledger` and
  `Skeleton.diversity_chargedLfpLedger` of `DiversityComponentLedger`.
* **The recursive products are laws.** The node-factor product and the hanging product of a
  derivation are its probabilities under two auxiliary production functions; the conversion to
  use counts is then one statement about probabilities of derivations: that a derivation's
  probability under any rows is the product of the rows raised to the use counts is another
  module's lemma (`Skeleton.Derivation.prob_eq_prod_pow_useCount` of `PricedLaw`).
* **Cyclic means not acyclic.** A component is cyclic when it is not
  `Condensation.IsAcyclicComponent`; this
  is the same as the rule carrying a stay (`Condensation.isAcyclicComponent_iff_not_isOnCycle`).

## Scope

Productive skeletons and equal shares throughout; nothing is claimed at other shares.
The walk count identities hold at every positive export vector, the comparison with the
diversity at a Diversity export vector; the closed form is at the Diversity export vector only,
exact for every complete derivation. The strict inequality on a non-acyclic component is the
positivity of the component ledger at equal shares; nothing here quantifies the gap. The all-exit
identity at the export vector holds whatever lies below the rule.

## Tags

diversity, walk count, export vector, all-exit, cyclic component, closed form, derivation
probability, node factor, use count
-/

@[expose] public section
section WalkCountReading

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The walk count at equal shares**, at every positive export vector on a productive skeleton:
`N_walk(R) = n_R / Γ̄_D(R) = Σ_p 1/Γ̄_D(p)` at every rule, and `N_walk(R) = Σ_p below(p)` at every
all-exit rule. Here `Γ̄_D(R)` and `Γ̄_D(p)` are the Diversity solved charges at that export vector,
at the rule and through the production. -/
theorem walkCount_diversityChargedLfp_equalShares (hG : G.Productive)
    (pool : V → ℝ) (hpool : ∀ S, 0 < pool S) :
    (∀ R, Condensation.walkCount G (G.diversityChargedLfp pool G.equalShares) R =
        (G.n R : ℝ) / G.diversityChargedLfp pool G.equalShares R ∧
      Condensation.walkCount G (G.diversityChargedLfp pool G.equalShares) R =
        ∑ p : G.Production R, 1 / G.diversityProdCharge pool G.equalShares R p) ∧
    ∀ R, Condensation.IsAllExit G R →
      Condensation.walkCount G (G.diversityChargedLfp pool G.equalShares) R =
        ∑ p : G.Production R, Condensation.below G pool R p := by
  refine ⟨fun R => ⟨rfl, G.n_div_diversityChargedLfp_eq_sum hG hpool
    isShareVector_equalShares R⟩, fun R hR => ?_⟩
  rw [G.walkCount_diversityChargedLfp_eq_sum_mul_below hG hpool
      isShareVector_equalShares hR]
  exact Finset.sum_congr rfl fun p _ => one_mul _

/-- **The walk count is strictly below the diversity on a non-acyclic component**, at a
Diversity export vector at equal shares on a productive skeleton. -/
theorem walkCount_lt_exportMap_of_not_isAcyclicComponent (hG : G.Productive)
    (pool : V → ℝ) (hpool : G.IsDiversityExportVector G.equalShares pool) {R : V}
    (hR : ¬ Condensation.IsAcyclicComponent G R) :
    Condensation.walkCount G (G.diversityChargedLfp pool G.equalShares) R <
      G.exportMap G.equalShares pool R := by
  obtain ⟨heq, hpos⟩ := G.exportVector_cyclic_ledger hG pool hpool R hR
  rw [← heq, sub_pos] at hpos
  exact (Real.log_lt_log_iff
    (G.walkCount_diversityChargedLfp_pos hG hpool.1 isShareVector_equalShares.1 R)
    (G.exportMap_pos G.equalShares pool R)).1 hpos

/-- **The walk count at a Diversity export vector at equal shares**, on a productive skeleton: the
walk count `N_walk(R)` equals the diversity `eff(R)` of the cut law at every all-exit rule, whatever
lies below, and `N_walk(R) < eff(R)` at every rule of a component that is not acyclic. -/
theorem exportVector_walkCount_equalShares (hG : G.Productive) (pool : V
    → ℝ)
    (hpool : G.IsDiversityExportVector G.equalShares pool) :
    (∀ R, Condensation.IsAllExit G R →
      Condensation.walkCount G (G.diversityChargedLfp pool G.equalShares) R =
        G.exportMap G.equalShares pool R) ∧
    ∀ R, ¬ Condensation.IsAcyclicComponent G R →
      Condensation.walkCount G (G.diversityChargedLfp pool G.equalShares) R <
        G.exportMap G.equalShares pool R :=
  ⟨fun R hR => ((G.exportVector_componentLedger hG G.equalShares isShareVector_equalShares
      pool hpool).2.2 R hR).2.2 rfl |>.1.symm,
    fun _ hR => G.walkCount_lt_exportMap_of_not_isAcyclicComponent hG pool hpool hR⟩

end Skeleton

end PricedGrammars

end WalkCountReading

section ClosedForm

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Probabilities of derivations as products over productions -/

/-! ### The node factors of the Diversity base -/

/-- **The node factor of a production under the Diversity base**: `P_D(p|R)·γ_D(p) =
Γ̄_D(R)·γ_D(p)/(n_R·Γ̄_D(p)) = (Γ̄_D(R)/n_R)·e^{−g(p)}`, with `g = ln(Γ̄_D/γ_D)` the stay gain. Here
`G` is productive. -/
theorem diversityBase_rows_mul_charge (G : Skeleton V) (hG : G.Productive)
    (R : V) (p : G.Production R) :
    G.diversityBase.rows R p * G.diversityCharge R p =
        G.diversityBase.solvedCharge R * G.diversityCharge R p /
          ((G.n R : ℝ) * G.diversityBase.prodSolvedCharge R p) ∧
      G.diversityBase.rows R p * G.diversityCharge R p =
        G.diversityBase.solvedCharge R / (G.n R : ℝ) *
          Real.exp (-G.stayGain G.diversityExportVector G.equalShares R p) := by
  have hγ : 0 < G.diversityCharge R p :=
    Condensation.charge_pos G G.diversityExportVector G.diversityExportVector_pos R p
  have hw : 0 < G.diversityBase.prodSolvedCharge R p :=
    G.diversityProdCharge_pos hG G.diversityExportVector_pos
      G.isShareVector_equalShares.1 R p
  have h1 : G.diversityBase.rows R p * G.diversityCharge R p =
      G.diversityBase.solvedCharge R * G.diversityCharge R p /
        ((G.n R : ℝ) * G.diversityBase.prodSolvedCharge R p) := by
    rw [diversityBase_rows, diversityRows_apply,
        diversityBase_solvedCharge, diversityBase_prodSolvedCharge]
    change 1 * _ / _ * _ = _
    ring
  refine ⟨h1, ?_⟩
  rw [h1, stayGain_apply, ← diversityCharge_eq, ← diversityBase_prodSolvedCharge, Real.exp_neg,
    Real.exp_log (div_pos hw hγ)]
  field_simp

/-- **At an exit the node factor is `Γ̄_D(R)/n_R`**: the solved charge through an exit is its
charge. Here `G` is productive. -/
theorem diversityBase_rows_mul_charge_of_isExit (G : Skeleton V) (hG : G.Productive)
    {R : V} {p : G.Production R} (hp : Condensation.IsExit G R p) :
    G.diversityBase.rows R p * G.diversityCharge R p = G.diversityBase.solvedCharge R
        / (G.n R : ℝ) := by
  rw [(G.diversityBase_rows_mul_charge hG R p).1, diversityBase_prodSolvedCharge,
    G.diversityProdCharge_eq_charge_of_isExit _ _ hp, ← diversityCharge_eq]
  have hγ : 0 < G.diversityCharge R p :=
    Condensation.charge_pos G G.diversityExportVector G.diversityExportVector_pos R p
  field_simp

/-! ### The closed form -/

open scoped Classical in
/-- **The recursive closed form under the Diversity base.** A complete derivation's probability
under the rows of the Diversity base is the on-cycle node-factor product times the on-cycle hanging
product at the Diversity export vector, divided by the export of the start rule when its component
is acyclic. Here `G` is productive. -/
theorem diversityBase_prob_closedForm (G : Skeleton V) (hG : G.Productive)
    {s : V} (τ : G.Derivation s) :
    τ.prob G.diversityBase.rows =
      Condensation.cycUnitProd G G.diversityExportVector τ * Condensation.cycHangProd G
          G.diversityExportVector
          τ
        / (if Condensation.IsAcyclicComponent G s then G.diversityExportVector s else 1) := by
  have hpool : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hexp : G.IsDiversityExportVector G.equalShares G.diversityExportVector :=
    (diversityExportVectorAt_ticket hG G.equalShares G.isShareVector_equalShares).2.1
  have hacyc : ∀ R : V, (R = s ∨ Condensation.ReachByStep G s R) →
      (∀ p : G.Production R, Condensation.IsExit G R p) →
      G.diversityExportVector R
          = Condensation.walkCount G (Condensation.baseChargedLfp G
              G.diversityExportVector) R :=
    fun R _ hR => by
      rw [← G.diversityChargedLfp_equalShares_eq_baseChargedLfp hG hpool,
        (G.exportVector_walkCount_equalShares hG G.diversityExportVector hexp).1 R hR,
        hexp.2]
  have hiff : (∀ p : G.Production s, Condensation.IsExit G s p) ↔ Condensation.IsAcyclicComponent G
      s :=
    ((Condensation.not_isOnCycle_iff G s).symm.trans
      (Condensation.isAcyclicComponent_iff_not_isOnCycle G s).symm)
  rw [diversityBase_rows, G.diversityRows_equalShares_eq_baseAssign hG hpool,
    EntropyLedger.prob_eq_treeProb,
    ← if_congr hiff rfl rfl]
  exact Condensation.baseDerivProb_closedForm G G.diversityExportVector hpool hG hacyc τ

open scoped Classical in
/-- **The closed form as products over productions and rules.** A complete derivation's probability
under the Diversity base is the product, over the productions of rules of cyclic components, of the
node factor `Γ̄_D(R)·γ_D(p)/(n_R·Γ̄_D(p))` raised to the number of times the derivation applies the
production, times the product, over the rules of cyclic components, of their exports raised to the
number of references to them from productions of other components applied in the derivation, divided
by the export of the start rule when its component is acyclic. Here `G` is productive. -/
theorem diversityBase_prob_eq_prod_pow (G : Skeleton V) (hG : G.Productive)
    (s : V) (τ : G.Derivation s) :
    τ.prob G.diversityBase.rows =
      (∏ T : V, ∏ p : G.Production T,
          (if Condensation.IsAcyclicComponent G T then (1 : ℝ)
            else G.diversityBase.solvedCharge T * G.diversityCharge T p /
              ((G.n T : ℝ) * G.diversityBase.prodSolvedCharge T p)) ^ τ.useCount ⟨T, p⟩) *
        (∏ T : V, (if Condensation.IsAcyclicComponent G T then (1 : ℝ) else G.diversityExportVector
            T) ^
          ∑ U : V, ∑ q : G.Production U,
            (if T ∈ Condensation.component G U then 0 else G.mult U q T) * τ.useCount ⟨U, q⟩) /
        (if Condensation.IsAcyclicComponent G s then G.diversityExportVector s else 1) := by
  have hpool : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hcrit : ∀ T : V, Condensation.IsOnCycle G T ↔ ¬ Condensation.IsAcyclicComponent G T := fun T
      =>
    by
        rw [Condensation.isAcyclicComponent_iff_not_isOnCycle,
          not_not]
  rw [G.diversityBase_prob_closedForm hG τ, cycUnitProd_eq_prob, cycHangProd_eq_prob,
    Derivation.prob_eq_prod_pow_useCount, Derivation.prob_eq_prod_pow_useCount]
  congr 2
  · refine Finset.prod_congr rfl fun T _ => Finset.prod_congr rfl fun p _ => ?_
    congr 1
    by_cases hT : Condensation.IsAcyclicComponent G T
    · rw [if_neg ((hcrit T).not.mpr (not_not.mpr hT)), if_pos hT]
    · rw [if_pos ((hcrit T).mpr hT), if_neg hT,
        ← G.diversityRows_equalShares_eq_baseAssign hG hpool, diversityRows_apply,
        diversityBase_solvedCharge, diversityBase_prodSolvedCharge,
            diversityCharge_eq, Condensation.charge]
      change 1 * _ / _ / _ = _
      ring
  · have hnode : ∀ (U : V) (q : G.Production U),
        (∏ c : Σ S : V, Fin (G.mult U q S),
          (if Condensation.IsOnCycle G c.1 ∧ c.1 ∉ Condensation.component G U then
            G.diversityExportVector c.1 else 1)) =
        ∏ T : V, (if Condensation.IsAcyclicComponent G T then (1 : ℝ) else G.diversityExportVector
            T) ^
          (if T ∈ Condensation.component G U then 0 else G.mult U q T) := by
      intro U q
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun T _ => ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      by_cases hTU : T ∈ Condensation.component G U
      · rw [if_pos hTU, pow_zero, if_neg fun h => h.2 hTU, one_pow]
      · rw [if_neg hTU]
        congr 1
        by_cases hT : Condensation.IsAcyclicComponent G T
        · rw [if_pos hT, if_neg fun h => (hcrit T).mp h.1 hT]
        · rw [if_neg hT, if_pos ⟨(hcrit T).mpr hT, hTU⟩]
    simp only [hnode, ← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_congr rfl fun U _ => Finset.prod_comm, Finset.prod_comm]
    refine Finset.prod_congr rfl fun T _ => ?_
    simp only [Finset.prod_pow_eq_pow_sum]

end Skeleton

end PricedGrammars

end ClosedForm

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.NeumannSolvePruning
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityBaseInvariance
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The Diversity base read at the unit charge on acyclic parts

On a part of a productive grammar where nothing reachable lies on a cycle, the Diversity base draws
all derivations from one rule with the same probability. Charge every production one: the charge a
derivation accumulates is its size, and the share vector that reads the base's rows at the unit
charge gives each production `p` of a rule `T` the share `n_T·T(p)/Σ_q T(q)`, where `n_T` is the
number of productions of `T` and `T(p)` is the total size of the derivations from `T` whose root
applies `p`. The base agrees with the unit charge's equal-share pricing on the part exactly when, at
every rule, every production carries the same total size.

## Main results

* `Skeleton.tsum_nodeCount_rooted` — the total size through a production,
  `T(p) = |Der_p|·(1 + Σ_S c_p(S)·T(S)/|Der_S|)`, with `Der_p` the derivations rooted at `p`,
  `c_p(S)` the multiplicity of `S` in `p`, `Der_S` the derivations from `S` and `T(S)` their total
  size, where every rule that `p` references has finitely many derivations.
* `Skeleton.tsum_nodeCount_eq_sum_rooted` — the total size of a rule with finitely many derivations
  splits by root production.
* `Skeleton.expectedCharge_congr_of_eqOn_downClosure`,
  `Skeleton.chartInv_congr_of_eqOn_downClosure` — the expected charge and the read-off shares
  at a rule read the rows only on the rules reachable from it.
* `Skeleton.eqOn_downClosure_chart_equalShares_iff` — on a productive skeleton, a proper, strictly
  positive, subcritical row assignment is the equal-share pricing at a positive charge on a reach
  exactly when the shares reading it are one there.
* `Skeleton.expectedCharge_unitCharge_diversityBase_of_isAcyclicBelow` — under the Diversity base of
  a productive skeleton the expected size at a rule `T` acyclic below is the mean size
  `Σ_τ |τ| / |Der(T)|`.
* `Skeleton.chartInv_unitCharge_diversityBase_of_isAcyclicBelow`,
  `Skeleton.chartInv_unitCharge_diversityBase_of_mem_downClosure` — on a productive skeleton, the
  unit-charge shares of the Diversity base at a rule `T` acyclic below, and at every rule `T`
  reachable from one, are `n_T·T(p)/Σ_q T(q)`.
* `Skeleton.diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow` — on a productive skeleton, the
  base agrees with the unit charge's equal-share pricing on the reach of a rule acyclic below
  exactly when the totals through the productions of every reachable rule are equal.

## Modeling decisions

* **Size is the node count.** The size of a derivation is `DerivationLaw.nodeCount`, the
  number of production applications; the total size through `p` is the sum of the sizes of the
  derivations whose root applies `p`, written as a sum over the subtype of those derivations.
* **The reading is the chart's read-off.** The chart prices shares into a law and reads a law
  off into shares; the shares reading a row assignment at a charge are the read-off `chartInv`;
  nothing edits a probability.
* **Reach-local.** Every statement about a part is stated on the down-closure of a rule; the rest
  of the grammar may be cyclic.

## Scope

The unit-charge formulas are stated for the Diversity base of a productive skeleton on parts acyclic
below. The reach-local agreement holds at every positive charge and every proper, strictly positive,
subcritical row assignment on a productive skeleton; the locality lemmas hold at every charge and
every row assignment, on every skeleton.

## Tags

Diversity base, unit charge, total size, read-off shares, agreement
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V]

/-- **Summing a function of one coordinate over a finite product.** Over all families `c` of a
finite product, `Σ_c g(c i)` times the number of values of the coordinate `i` is `Σ_y g(y)` times
the number of families. -/
theorem sum_pi_apply_mul_card {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (i : ι) (g : β i → ℝ) :
    (∑ c : (∀ j, β j), g (c i)) * Fintype.card (β i) =
      (∑ y, g y) * Fintype.card (∀ j, β j) := by
  rw [Fintype.sum_equiv (Equiv.piSplitAt i β) (fun c => g (c i)) (fun z => g z.1) (fun c => rfl),
    Fintype.sum_prod_type, Fintype.card_congr (Equiv.piSplitAt i β), Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
  rw [← Finset.mul_sum]
  ring

variable (G : Skeleton V)

/-- **The total size through a production.** Summed over the derivations from `R` rooted at `p`, the
size is `|Der_p|·(1 + Σ_S c_p(S)·T(S)/|Der_S|)`, with `Der_p` those derivations, `c_p(S)` the
multiplicity of `S` in `p`, `Der_S` the derivations from `S` and `T(S)` their total size — each
derivation rooted at `p` counts its root once and the sizes of its offspring, and every derivation
from a referenced rule appears in `|Der_p|/|Der_S|` offspring tuples per reference. The rules that
`p` references need finitely many derivations. -/
theorem tsum_nodeCount_rooted {R : V} (p : G.Production R)
    (hfin : ∀ S, G.mult R p S ≠ 0 → Finite (G.Derivation S)) :
    ∑' τ : {τ : G.Derivation R // ∃ ch, τ = Derivation.node p ch}, (nodeCount τ.1 : ℝ) =
      (Nat.card {τ : G.Derivation R // ∃ ch, τ = Derivation.node p ch} : ℝ) *
        (1 + ∑ S, (G.mult R p S : ℝ) *
          ((∑' σ : G.Derivation S, (nodeCount σ : ℝ)) / Nat.card (G.Derivation S))) := by
  classical
  have hfin' : ∀ x : (Σ U : V, Fin (G.mult R p U)), Finite (G.Derivation x.1) :=
    fun x => hfin x.1 (Nat.pos_iff_ne_zero.mp x.2.pos)
  let _ : ∀ x : (Σ U : V, Fin (G.mult R p U)), Fintype (G.Derivation x.1) :=
    fun x => Fintype.ofFinite _
  rw [← (G.rootedOffspringEquiv p).tsum_eq, ← Nat.card_congr (G.rootedOffspringEquiv p),
      tsum_fintype,
    Nat.card_eq_fintype_card]
  have hnode : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      (nodeCount ((G.rootedOffspringEquiv p) c).1 : ℝ) = 1 + ∑ x, (nodeCount (c x) : ℝ) := by
    intro c
    change (nodeCount (Derivation.node p (fun S i => c ⟨S, i⟩)) : ℝ) = _
    rw [nodeCount_node]
    push_cast
    rfl
  have hx : ∀ x : (Σ U : V, Fin (G.mult R p U)),
      ∑ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1), (nodeCount (c x) : ℝ) =
        (∑' σ : G.Derivation x.1, (nodeCount σ : ℝ)) *
          Fintype.card (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1) /
            Nat.card (G.Derivation x.1) := by
    intro x
    rw [tsum_fintype, Nat.card_eq_fintype_card]
    rcases Nat.eq_zero_or_pos (Fintype.card (G.Derivation x.1)) with h0 | h0
    · have : IsEmpty (G.Derivation x.1) := Fintype.card_eq_zero_iff.mp h0
      have : IsEmpty (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1) :=
        ⟨fun c => isEmptyElim (c x)⟩
      simp
    · rw [eq_div_iff (Nat.cast_pos.mpr h0).ne']
      exact sum_pi_apply_mul_card (β := fun x : (Σ U : V, Fin (G.mult R p U)) => G.Derivation x.1)
        x (fun y => (nodeCount y : ℝ))
  rw [Finset.sum_congr rfl fun c _ => hnode c, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_comm,
    Finset.sum_congr rfl fun x _ => hx x, Fintype.sum_sigma, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The total size splits by root production**: over the finitely many derivations from a rule,
the total size is the sum over its productions of the totals through them. -/
theorem tsum_nodeCount_eq_sum_rooted {R : V} [Finite (G.Derivation R)] :
    ∑' τ : G.Derivation R, (nodeCount τ : ℝ) =
      ∑ q : G.Production R,
        ∑' τ : {τ : G.Derivation R // ∃ ch, τ = Derivation.node q ch}, (nodeCount τ.1 : ℝ) := by
  classical
  let _ : Fintype (G.Derivation R) := Fintype.ofFinite _
  rw [tsum_fintype, ← Finset.sum_fiberwise Finset.univ (fun τ => ((derivationEquiv R) τ).1)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tsum_fintype]
  exact Finset.sum_subtype _ (fun τ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.derivationEquiv_fst_eq_iff τ q) _

variable [DecidableEq V]

/-! ### Locality of the reading of a law -/

/-- **The expected charge of a law reads the rows only on the down-closure**: two row assignments
that agree at every production of every rule reachable from a rule `R` have, at every charge `γ`,
the same expected charge `E^γ` at every such rule. -/
theorem expectedCharge_congr_of_eqOn_downClosure {γ Q Q' : G.ProdFun} {R : V}
    (h : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, Q T p = Q' T p) :
    ∀ T ∈ Condensation.downClosure G R,
        G.expectedCharge γ Q T = G.expectedCharge γ Q' T := by
  intro T hT
  refine Matrix.neumannSolve_eq_of_eqOn_of_closed (fun T' hT' S hS => ?_)
    (fun T' hT' S => ?_) (fun T' hT' => ?_) hT
  · obtain ⟨p, hp⟩ := refs_of_meanMatrix_ne_zero hS
    exact PoweredDivergence.mem_downClosure_of_mult hT' hp
  · simp only [meanMatrix_apply, h T' hT']
  · simp only [chargePerNode_apply, h T' hT']

/-- **The read-off shares read the rows only on the down-closure**: two row assignments that agree
on the rules reachable from a rule `R` are read as the same shares there, at every charge. -/
theorem chartInv_congr_of_eqOn_downClosure {γ Q Q' : G.ProdFun} {R : V}
    (h : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, Q T p = Q' T p) :
    ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      G.chartInv γ Q T p = G.chartInv γ Q' T p := by
  intro T hT p
  have hW := G.expectedCharge_congr_of_eqOn_downClosure (γ := γ) h
  rw [chartInv_apply, chartInv_apply, prodChargeAtExpected_apply,
      prodChargeAtExpected_apply, h T hT p,
    hW T hT]
  congr 3
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : G.mult T p S = 0
  · rw [hS, Nat.cast_zero, zero_mul, zero_mul]
  · rw [hW S (PoweredDivergence.mem_downClosure_of_mult hT hS)]

/-- **Agreement with the equal-share pricing, read on a reach.** On a productive skeleton, at a
positive charge `γ` and a proper, positive, subcritical row assignment `Q`: `Q` is the equal-share
pricing at `γ` on every rule reachable from a rule `R` exactly when the shares that read `Q` at `γ`
are one on every production of every rule reachable from `R`. -/
theorem eqOn_downClosure_chart_equalShares_iff (hG : G.Productive)
    {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hP : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) (R : V) :
    (∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      Q T p = G.chart γ G.equalShares T p) ↔
    ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, G.chartInv γ Q T p = 1 := by
  constructor
  · intro h T hT p
    rw [G.chartInv_congr_of_eqOn_downClosure h T hT p,
      ChargedChartBijection.chartInv_chart hG hγ isShareVector_equalShares]
    rfl
  · intro h T hT p
    have hc := chart_congr_on (G := G) (γ := γ) (D := fun T => T ∈ Condensation.downClosure G R)
      (m := G.chartInv γ Q) (m' := G.equalShares)
      (fun T' hT' _ _ S hS => PoweredDivergence.mem_downClosure_of_mult hT' hS)
      (fun T' hT' q => h T' hT' q) T hT p
    rw [← hc, ChargedChartBijection.chart_chartInv hγ hP hpos hsub]

/-! ### The Diversity base read at the unit charge on an acyclic-below part -/

/-- **The expected size under the Diversity base on an acyclic-below part is the mean size.** At a
rule `T` acyclic below, the base law is uniform on the finitely many derivations from `T`, so the
expected unit charge is the total size of the derivations over their number, `E^1(T) = Σ_τ |τ| /
|Der(T)|`. Here `G` is productive. -/
theorem expectedCharge_unitCharge_diversityBase_of_isAcyclicBelow (hG : G.Productive)
    {T : V} (hT : Condensation.IsAcyclicBelow G T) :
    G.expectedCharge G.unitCharge G.diversityBase.rows T =
      (∑' τ : G.Derivation T, (nodeCount τ : ℝ)) / Nat.card (G.Derivation T) := by
  obtain ⟨-, -, -, hP, -, hsub, -⟩ := G.diversityBase_safePricing hG
  have hfin : Finite (G.Derivation T) := (G.diversityExportVector_acyclicBelow_count hG hT).1
  let _ : Fintype (G.Derivation T) := Fintype.ofFinite _
  have hN : (0 : ℝ) < Nat.card (G.Derivation T) := by
    have : Nonempty (G.Derivation T) := (G.nonempty_derivation_iff T).mpr (hG T)
    exact_mod_cast Nat.card_pos
  have hprob : ∀ τ : G.Derivation T,
      τ.prob G.diversityBase.rows = 1 / Nat.card (G.Derivation T) := by
    intro τ
    have h1 := G.prob_diversityBase_mul_diversityExportVector_of_isAcyclicBelow hG hT τ
    rw [G.diversityExportVector_eq_natCard_of_isAcyclicBelow hG hT] at h1
    rw [eq_div_iff hN.ne', h1]
  rw [G.expectedCharge_unitCharge_eq_toReal_lintegral_nodeCount hP hsub T, lintegral_fintype,
    ENNReal.toReal_sum fun τ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (by
          rw [RootConditioning.derivationMeasure_singleton G hP hsub τ]; exact
            ENNReal.ofReal_ne_top),
    tsum_fintype, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [RootConditioning.derivationMeasure_singleton G hP hsub τ, hprob τ, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), mul_one_div]

/-- **The unit-charge shares of the Diversity base at an acyclic-below rule.** At a rule `T` acyclic
below, the shares that read the Diversity base's rows at the unit charge are `m(p) = n_T·T(p)/Σ_q
T(q)`, `T(p)` the total size of the derivations from `T` rooted at `p`: `n_T` times the fraction of
the rule's total size carried by `p`. Here `G` is productive. -/
theorem chartInv_unitCharge_diversityBase_of_isAcyclicBelow (hG : G.Productive)
    {T : V} (hT : Condensation.IsAcyclicBelow G T) (p : G.Production T) :
    G.chartInv G.unitCharge G.diversityBase.rows T p =
      (G.n T : ℝ) *
          (∑' τ : {τ : G.Derivation T // ∃ ch, τ = Derivation.node p ch},
            (nodeCount τ.1 : ℝ)) /
        ∑ q : G.Production T,
          ∑' τ : {τ : G.Derivation T // ∃ ch, τ = Derivation.node q ch},
            (nodeCount τ.1 : ℝ) := by
  have hself : T ∈ Condensation.downClosure G T :=
    (Condensation.mem_downClosure G T T).mpr (Or.inl rfl)
  have hbelow : ∀ S ∈ Condensation.downClosure G T, Condensation.IsAcyclicBelow G S :=
    fun S hS => G.isAcyclicBelow_of_mem_downClosure hT hS
  have hfin : ∀ S ∈ Condensation.downClosure G T, Finite (G.Derivation S) :=
    fun S hS => (G.diversityExportVector_acyclicBelow_count hG (hbelow S hS)).1
  have hN : (0 : ℝ) < Nat.card (G.Derivation T) := by
    have : Finite (G.Derivation T) := hfin T hself
    have : Nonempty (G.Derivation T) := (G.nonempty_derivation_iff T).mpr (hG T)
    exact_mod_cast Nat.card_pos
  have hsum : ∑ S, (G.mult T p S : ℝ) * G.expectedCharge G.unitCharge G.diversityBase.rows S =
      ∑ S, (G.mult T p S : ℝ) *
        ((∑' σ : G.Derivation S, (nodeCount σ : ℝ)) / Nat.card (G.Derivation S)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : G.mult T p S = 0
    · rw [hS, Nat.cast_zero, zero_mul, zero_mul]
    · rw [G.expectedCharge_unitCharge_diversityBase_of_isAcyclicBelow hG
        (hbelow S (PoweredDivergence.mem_downClosure_of_mult hself hS))]
  have : Finite (G.Derivation T) := hfin T hself
  rw [← G.tsum_nodeCount_eq_sum_rooted, chartInv_apply,
      prodChargeAtExpected_apply, hsum,
    G.expectedCharge_unitCharge_diversityBase_of_isAcyclicBelow hG hT,
    G.diversityBase_rows_eq_card_div_of_isAcyclicBelow hG hT p,
    G.tsum_nodeCount_rooted p fun S hS => hfin S (PoweredDivergence.mem_downClosure_of_mult hself
      hS)]
  change _ * _ * (1 + _) / _ = _
  rw [div_div_eq_mul_div]
  field_simp

/-- **The unit-charge shares of the Diversity base on an acyclic-below part.** Let every rule
reachable from `R` be acyclic below. At every production `p` of every rule `T` reachable from `R`,
the shares that read the Diversity base's rows at the unit charge are `n_T·T(p)/Σ_q T(q)`, `T(p)`
the total size of the derivations from `T` rooted at `p`. Here `G` is productive. -/
theorem chartInv_unitCharge_diversityBase_of_mem_downClosure (hG : G.Productive)
    (R : V) (hR : Condensation.IsAcyclicBelow G R) :
    ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      G.chartInv G.unitCharge G.diversityBase.rows T p =
        (G.n T : ℝ) *
            (∑' τ : {τ : G.Derivation T // ∃ ch, τ = Derivation.node p ch},
              (nodeCount τ.1 : ℝ)) /
          ∑ q : G.Production T,
            ∑' τ : {τ : G.Derivation T // ∃ ch, τ = Derivation.node q ch},
              (nodeCount τ.1 : ℝ) :=
  fun _ hT p => G.chartInv_unitCharge_diversityBase_of_isAcyclicBelow hG
    (G.isAcyclicBelow_of_mem_downClosure hR hT) p

/-- **Agreement of the Diversity base with the unit charge's equal-share pricing on an acyclic-below
part.** Let every rule reachable from `R` be acyclic below. The Diversity base's rows and the rows
of the equal-share pricing at the unit charge coincide on every rule reachable from `R` exactly
when, at every such rule, every production carries the same total size `T(p)` (summed over the
derivations rooted at it). Here `G` is productive. -/
theorem diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow (hG : G.Productive)
    (R : V) (hR : Condensation.IsAcyclicBelow G R) :
    (∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      G.diversityBase.rows T p = G.chart G.unitCharge G.equalShares T p) ↔
    ∀ T ∈ Condensation.downClosure G R, ∀ p q : G.Production T,
      ∑' τ : {τ : G.Derivation T // ∃ ch, τ = Derivation.node p ch}, (nodeCount τ.1 : ℝ) =
        ∑' τ : {τ : G.Derivation T // ∃ ch, τ = Derivation.node q ch},
          (nodeCount τ.1 : ℝ) := by
  obtain ⟨-, -, -, hP, hpos, hsub, -⟩ := G.diversityBase_safePricing hG
  have hγ : G.IsPositiveCharge G.unitCharge := fun _ _ => one_pos
  have hshare := ChargedChartBijection.isShareVector_chartInv hγ hP hpos hsub
  rw [G.eqOn_downClosure_chart_equalShares_iff hG hγ hP hpos hsub R]
  refine forall₂_congr fun T hT => ?_
  have hm := G.chartInv_unitCharge_diversityBase_of_mem_downClosure hG R hR T hT
  have hn : (G.n T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero T)
  constructor
  · intro h p q
    have hp := h p
    have hq := h q
    rw [hm] at hp hq
    have hsum0 : (∑ q : G.Production T,
        ∑' τ : {τ : G.Derivation T // ∃ ch, τ = Derivation.node q ch},
          (nodeCount τ.1 : ℝ)) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hp
      exact zero_ne_one hp
    rw [div_eq_one_iff_eq hsum0] at hp hq
    exact mul_left_cancel₀ hn (hp.trans hq.symm)
  · intro h p
    have heq : ∀ q, G.chartInv G.unitCharge G.diversityBase.rows T q =
        G.chartInv G.unitCharge G.diversityBase.rows T p := fun q => by rw [hm, hm, h q p]
    have hnorm := hshare.2 T
    rw [Finset.sum_congr rfl fun q _ => heq q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      at hnorm
    exact (mul_eq_left₀ hn).mp hnorm

end Skeleton

end PricedGrammars

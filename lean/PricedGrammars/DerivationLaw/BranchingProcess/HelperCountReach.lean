/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
public import PricedGrammars.Skeleton.ReachProductivity

/-!
# Counts of a helper grammar read on the rules its start reaches

The complete derivations from a rule `T` reachable from a start `s` use only rules reachable from
`s`, so they are the complete derivations of the preconditioned skeleton `G.precondition s` from
`T` (`Skeleton.preconditionDerivationEquiv`). An offspring law read on the reachable rules
(`Skeleton.restrictLaw`) gives every derivation the same mass, and emission data read there gives
it the same count; so the mass of the derivations from `T` and the count's law from `T` are the
same on the two skeletons.

Hence the theorems on finite helper grammars that finish almost surely need only the helper rules
reached from the count's start to finish: the count's law from `R` is neither a Poisson law nor a
logarithmic law, and its generating function is algebraic, as soon as the derivations from every
rule reachable from `R` have mass one.

## Main definitions

* `Skeleton.Derivation.toPrecondition`, `Skeleton.Derivation.ofPrecondition`,
  `Skeleton.preconditionDerivationEquiv` — the complete derivations from a reachable rule on the
  skeleton and on its preconditioning, and the bijection between them.
* `Skeleton.restrictLaw` — an offspring law read on the rules reachable from the start.

## Main results

* `Skeleton.derivMass_ofPrecondition`, `Skeleton.emittedCount_ofPrecondition` — a derivation
  keeps its mass and its count.
* `Skeleton.nodeCount_ofPrecondition`, `Skeleton.tsum_nodeCount_precondition` — a derivation keeps
  its number of nodes, and a sum of a function of the size over the derivations from the start is
  the same on the preconditioned skeleton.
* `Skeleton.mass_restrictLaw`, `Skeleton.emittedCountLaw_restrictLaw` — the mass and the count's
  law from a reachable rule are those of the skeleton (any offspring law, any emission data).
* `Skeleton.emittedCountLaw_ne_poissonMeasure_of_reach`,
  `Skeleton.emittedCountLaw_ne_ofReal_pow_div_neg_mul_log_of_reach`,
  `Skeleton.isAlgebraic_emittedCountLaw_of_reach` — on a skeleton, at proper rows
  `Q` whose derivations from every rule reachable from `R` have mass one: the count's law from `R`
  is not a Poisson law at a rate `a > 0`, not the logarithmic law at `0 < c < 1`, and has an
  algebraic generating function.

## Modeling decisions

* Reach is the reflexive reach `Skeleton.Reach` along references; the preconditioned skeleton
  keeps the productions, multiplicities and costs of the reachable rules.
* The restricted law and the restricted rows are the ambient ones read at the reachable rules; no
  row is changed.

## Scope

* Only the mass, the sizes and the count's law from reachable rules are compared; the right-linear
  clause (`Skeleton.exists_mul_mk_emittedCountLaw_eq_of_linear`) is not restated here.

## Tags

helper rules, derivation count, preconditioning, reachable rules, Poisson law, logarithmic law
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PricedGrammars.Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}

/-- A reference of a production of a reachable rule is to a reachable rule. -/
theorem mem_reachSet_of_ref {T : V} (hT : T ∈ G.reachSet s) (p : G.Production T) {S : V}
    (i : Fin (G.mult T p S)) : S ∈ G.reachSet s :=
  G.mem_reachSet.mpr (G.reach_of_reach_of_mult_ne_zero (G.mem_reachSet.mp hT) p
    fun h0 => (Fin.cast h0 i).elim0)

/-- **A complete derivation from a reachable rule, read on the preconditioned skeleton**. -/
def Derivation.toPrecondition : ∀ {T : V}, G.Derivation T → ∀ hT : T ∈ G.reachSet s,
    (G.precondition s).Derivation ⟨T, hT⟩
  | _, .node p ch, _ => .node p fun S i => Derivation.toPrecondition (ch S.1 i) S.2

/-- **A complete derivation of the preconditioned skeleton, read on the skeleton**. -/
def Derivation.ofPrecondition : ∀ {T : {R : V // R ∈ G.reachSet s}},
    (G.precondition s).Derivation T → G.Derivation T.1
  | T, .node p ch => .node p fun S i =>
      Derivation.ofPrecondition (ch ⟨S, mem_reachSet_of_ref T.2 p i⟩ i)

theorem Derivation.ofPrecondition_toPrecondition {T : V} (τ : G.Derivation T)
    (hT : T ∈ G.reachSet s) : (τ.toPrecondition hT).ofPrecondition = τ := by
  induction τ with
  | node p ch ih =>
    simp only [Derivation.toPrecondition, Derivation.ofPrecondition]
    congr 1
    funext S i
    exact ih S i _

theorem Derivation.toPrecondition_ofPrecondition {T : {R : V // R ∈ G.reachSet s}}
    (τ : (G.precondition s).Derivation T) : τ.ofPrecondition.toPrecondition T.2 = τ := by
  induction τ with
  | node p ch ih =>
    simp only [Derivation.toPrecondition, Derivation.ofPrecondition]
    congr 1
    funext S i
    exact ih S i

/-- **The complete derivations from a reachable rule are those of the preconditioned
skeleton.** -/
def preconditionDerivationEquiv {T : V} (hT : T ∈ G.reachSet s) :
    (G.precondition s).Derivation ⟨T, hT⟩ ≃ G.Derivation T where
  toFun := Derivation.ofPrecondition
  invFun τ := τ.toPrecondition hT
  left_inv := Derivation.toPrecondition_ofPrecondition
  right_inv τ := τ.ofPrecondition_toPrecondition hT

/-- The references of a production of a reachable rule on the preconditioned skeleton are its
references on the skeleton. -/
def preconditionRefEquiv {T : V} (hT : T ∈ G.reachSet s) (p : G.Production T) :
    (Σ S : {R : V // R ∈ G.reachSet s}, Fin (G.mult T p S.1)) ≃ Σ S : V, Fin (G.mult T p S) where
  toFun c := ⟨c.1.1, c.2⟩
  invFun c := ⟨⟨c.1, mem_reachSet_of_ref hT p c.2⟩, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **An offspring law read on the rules reachable from the start**: the law of each reachable
rule is its law on the skeleton. -/
def restrictLaw (L : ProperLaw G) (s : V) : ProperLaw (G.precondition s) where
  productionLaw R := L.productionLaw R.1

/-- **A derivation keeps its mass** on the preconditioned skeleton under the restricted law. -/
theorem derivMass_ofPrecondition (L : ProperLaw G) {T : {R : V // R ∈ G.reachSet s}}
    (τ : (G.precondition s).Derivation T) :
    derivMass L τ.ofPrecondition = derivMass (G.restrictLaw L s) τ := by
  induction τ with
  | @node T p ch ih =>
    simp only [Derivation.ofPrecondition, derivMass]
    congr 1
    refine (Fintype.prod_equiv (preconditionRefEquiv T.2 p) _ _ fun c => ?_).symm
    exact (ih c.1 c.2).symm

/-- **A derivation keeps its count** on the preconditioned skeleton under the restricted emission
data. -/
theorem emittedCount_ofPrecondition (e : ∀ R, G.Production R → ℕ)
    {T : {R : V // R ∈ G.reachSet s}} (τ : (G.precondition s).Derivation T) :
    emittedCount e τ.ofPrecondition =
      emittedCount (G := G.precondition s) (fun R p => e R.1 p) τ := by
  induction τ with
  | @node T p ch ih =>
    simp only [Derivation.ofPrecondition, emittedCount]
    congr 1
    refine (Fintype.sum_equiv (preconditionRefEquiv T.2 p) _ _ fun c => ?_).symm
    exact (ih c.1 c.2).symm

/-- **A derivation keeps its number of nodes** on the preconditioned skeleton. -/
theorem nodeCount_ofPrecondition {T : {R : V // R ∈ G.reachSet s}}
    (τ : (G.precondition s).Derivation T) : nodeCount τ.ofPrecondition = nodeCount τ := by
  induction τ with
  | @node T p ch ih =>
    simp only [Derivation.ofPrecondition, nodeCount]
    congr 1
    refine (Fintype.sum_equiv (preconditionRefEquiv T.2 p) _ _ fun c => ?_).symm
    exact (ih c.1 c.2).symm

/-- **A sum of a function of the size** over the derivations from the start is the same on the
preconditioned skeleton. -/
theorem tsum_nodeCount_precondition (s : V) (f : ℕ → ℝ≥0∞) :
    ∑' τ : (G.precondition s).Derivation (G.reachStart s), f (nodeCount τ) =
      ∑' τ : G.Derivation s, f (nodeCount τ) := by
  rw [← (preconditionDerivationEquiv (G.self_mem_reachSet s)).tsum_eq]
  exact tsum_congr fun τ => by rw [← nodeCount_ofPrecondition]; rfl

/-- **The mass of the derivations from a reachable rule** is the same on the preconditioned
skeleton under the restricted law. -/
theorem mass_restrictLaw (L : ProperLaw G) {T : V} (hT : T ∈ G.reachSet s) :
    mass (G.restrictLaw L s) ⟨T, hT⟩ = mass L T := by
  rw [mass, mass, ← (preconditionDerivationEquiv hT).tsum_eq]
  exact tsum_congr fun τ => (derivMass_ofPrecondition L τ).symm

/-- **The count's law from a reachable rule** is the same on the preconditioned skeleton under the
restricted law and emission data. -/
theorem emittedCountLaw_restrictLaw (L : ProperLaw G) (e : ∀ R, G.Production R → ℕ) {T : V}
    (hT : T ∈ G.reachSet s) :
    emittedCountLaw (G.restrictLaw L s) (fun R p => e R.1 p) ⟨T, hT⟩ = emittedCountLaw L e T := by
  funext k
  rw [emittedCountLaw, emittedCountLaw, ← (preconditionDerivationEquiv hT).tsum_eq]
  refine tsum_congr fun τ => ?_
  change _ = if emittedCount e τ.ofPrecondition = k then derivMass L τ.ofPrecondition else 0
  rw [emittedCount_ofPrecondition, derivMass_ofPrecondition]

/-- The rows law of the restricted rows is the restricted rows law. Here `Q` and the restricted rows
are proper. -/
theorem rowsLaw_restrictProdFun {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V)
    (hQ' : (G.precondition s).IsProperLaw (G.restrictProdFun s Q)) :
    (G.precondition s).rowsLaw (G.restrictProdFun s Q) hQ' = G.restrictLaw (G.rowsLaw Q hQ) s :=
  rfl

/-- Finishing from every rule reachable from `R` is finishing from every rule of the skeleton
preconditioned at `R`. Here `Q` and the restricted rows are proper. -/
theorem mass_restrictLaw_eq_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hfin : ∀ S, G.Reach R S → mass (G.rowsLaw Q hQ) S = 1)
    (hQ' : (G.precondition R).IsProperLaw (G.restrictProdFun R Q))
    (S : {T : V // T ∈ G.reachSet R}) :
    mass ((G.precondition R).rowsLaw (G.restrictProdFun R Q) hQ') S = 1 := by
  rw [rowsLaw_restrictProdFun hQ, mass_restrictLaw]
  exact hfin S.1 (G.mem_reachSet.mp S.2)

/-- **No finite helper grammar whose rules reached from the start finish produces a Poisson
count**: on a skeleton, at proper rows whose derivations from every rule reachable
from `R` have mass one, the count's law from `R` is not a Poisson law at a rate `a > 0`. -/
theorem emittedCountLaw_ne_poissonMeasure_of_reach {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} (hfin : ∀ S, G.Reach R S → mass (G.rowsLaw Q hQ) S = 1)
    (e : ∀ R, G.Production R → ℕ) {a : NNReal} (ha : 0 < a) :
    emittedCountLaw (G.rowsLaw Q hQ) e R ≠
      fun k => ProbabilityTheory.poissonMeasure a {k} := by
  rw [← emittedCountLaw_restrictLaw _ e (G.self_mem_reachSet R),
    ← rowsLaw_restrictProdFun hQ R ⟨fun T p => hQ.1 T.1 p, fun T => hQ.2 T.1⟩]
  exact emittedCountLaw_ne_poissonMeasure _
    (mass_restrictLaw_eq_one hQ hfin _) _ _ ha

/-- **No finite helper grammar whose rules reached from the start finish produces a logarithmic
count**: on a skeleton, at proper rows whose derivations from every rule reachable
from `R` have mass one, the count's law from `R` is not the logarithmic law at `0 < c < 1`. -/
theorem emittedCountLaw_ne_ofReal_pow_div_neg_mul_log_of_reach
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hfin : ∀ S, G.Reach R S → mass (G.rowsLaw Q hQ) S = 1) (e : ∀ R, G.Production R → ℕ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    emittedCountLaw (G.rowsLaw Q hQ) e R ≠
      fun k : ℕ => ENNReal.ofReal (c ^ k / (-(k : ℝ) * Real.log (1 - c))) := by
  rw [← emittedCountLaw_restrictLaw _ e (G.self_mem_reachSet R),
    ← rowsLaw_restrictProdFun hQ R ⟨fun T p => hQ.1 T.1 p, fun T => hQ.2 T.1⟩]
  exact emittedCountLaw_ne_ofReal_pow_div_neg_mul_log
    _
    (mass_restrictLaw_eq_one hQ hfin _) _ _ hc0 hc1

/-- **The count of a finite helper grammar whose rules reached from the start finish has an
algebraic generating function**: on a skeleton, at proper rows whose derivations
from every rule reachable from `R` have mass one. -/
theorem isAlgebraic_emittedCountLaw_of_reach {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} (hfin : ∀ S, G.Reach R S → mass (G.rowsLaw Q hQ) S = 1)
    (e : ∀ R, G.Production R → ℕ) :
    IsAlgebraic (Polynomial ℝ)
      (PowerSeries.mk fun k => (emittedCountLaw (G.rowsLaw Q hQ) e R k).toReal) := by
  rw [← emittedCountLaw_restrictLaw _ e (G.self_mem_reachSet R),
    ← rowsLaw_restrictProdFun hQ R ⟨fun T p => hQ.1 T.1 p, fun T => hQ.2 T.1⟩]
  exact isAlgebraic_emittedCountLaw _
    (mass_restrictLaw_eq_one hQ hfin _) _ _

end PricedGrammars.Skeleton

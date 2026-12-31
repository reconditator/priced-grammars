/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.Synchronized
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# The size-weighted total of a synchronised grammar

Let `𝒮` be a synchronizer of a grammar `G`, `κ` a kept set and `x₀` a start copy at
which the synchronised grammar is not refused. A weight table `w > 0` on `G` is carried onto the
synchronised grammar (every production `⟨p, l⟩` reads `w(p)`) and multiplied by a real
production function `u` of the synchronised grammar (in the applications, a weight `v(l)` on the
labels). If, for every derivation `τ` of `G` from the rule of any copy, the products of `u` along
the derivations of the synchronised grammar lying over `τ` (the runs on `τ`) sum to at most one,
then from every copy the size-weighted total of `w·u` is at most the size-weighted total of `w`
from its rule. Each derivation of `G` is paid for once.

The run-mass hypothesis holds at `u ≡ 1` whenever runs are unique (the constraint by a tree
automaton, the depth limit, the full depth limit), and, for the product synchronizer, the
derivations of the second grammar synchronised with a derivation of the first have total
probability at most one under any proper law of the second grammar.

## Main results

* `Skeleton.Synchronizer.prob_carry_runEquiv` — under a carried strictly positive weight
  table a derivation of the synchronised grammar has the probability of the derivation of `G` it
  forgets to (unrefused start).
* `Skeleton.Synchronizer.sizeTotal_carry_mul_le`,
  `Skeleton.Synchronizer.sizeTotal_carry_mul_ne_top` — the run-mass size bound: under the
  run-mass hypothesis, `sizeTotal (carry w · u) y ≤ sizeTotal w y.1.1` at every copy `y`, and the
  left side is finite wherever the size-weighted total of `w` is finite from every rule
  (unrefused start, `w > 0`; no sign condition on `u`).
* `Skeleton.Synchronizer.runMass_one_le_one` — when runs are unique, the run mass at
  `u ≡ 1` is at most one (unrefused start).
* `Skeleton.Synchronization.tsum_synced_prob_le_one` — the derivations of `G₂` synchronised
  with a derivation of `G₁` have total probability at most one under proper rows of `G₂`;
  `Synchronization.tsum_synced_chart_prob_le_one` reads it at the pricing `G₂.chart γ₂ m₂` of an
  admissible `G₂` at a share vector `m₂`.

That under strictly positive values the probability of a derivation is the exponential of the
accumulated logarithm (`Skeleton.Derivation.prob_eq_exp_pathStat`) is proved in
`PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw`.

## Modeling decisions

* **Sums in `[0, ∞]`.** The size-weighted total is `NamedLaw.sizeTotal`, a sum over derivations in
  `ℝ≥0∞` of the node count times `ENNReal.ofReal` of the probability; the run mass is summed the
  same way, so no summability hypothesis is needed.
* **The run mass is read on the synchronised grammar.** "The runs on `τ`" are the derivations `t`
  of the synchronised grammar with `Synchronizer.forget κ _ t = some τ`; by the correspondence
  `Synchronizer.runEquiv` these are the runs on `τ`, and the product of `u` along `t` is
  `t.prob u`. The hypothesis is stated at every copy `y` of the synchronised grammar and every
  derivation of `G` from its rule.
* **General second factor.** The theorem is stated for any real production function `u` of the
  synchronised grammar, with no sign condition (both the run mass and the size-weighted total read
  probabilities through `ENNReal.ofReal`); a label weight `v` is the instance
  `u z e = v z.1 e.1.1 e.1.2`.
* **Positivity of `w`.** The carried probability is compared with the probability in `G` through
  the accumulated logarithm, which the correspondence keeps; this reads `w > 0`.

## Scope

* The bound is one-sided (`≤`); equality is not claimed. At an unrefused start, for `w > 0` with
  finite size-weighted total from every rule and a strictly positive label weight of run mass at
  most one, the named law of the carried table times the label weight is priced by exactly one share
  vector at every positive charge (`Skeleton.Synchronizer.sizeTotal_carry_mul_door`).
* The size bound needs an unrefused start and `w > 0`; the run-mass
  hypothesis is assumed, and proved here only at `u ≡ 1` under unique runs and, for the product
  synchronizer, for its synchronised derivations under a proper law of the second grammar (the
  identification of those derivations with the runs of the product synchronizer is not proved
  here).

## Tags

synchronizer, run, size-weighted total, run mass, carried weight
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace Derivation

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The probability of a derivation under the constant production function `1` is one. -/
theorem prob_one {R : V} (τ : G.Derivation R) : τ.prob (fun _ _ => (1 : ℝ)) = 1 := by
  rw [prob_eq, Multiset.map_const', Multiset.prod_replicate, one_pow]

end Derivation

namespace Synchronizer

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))

/-- **A carried weight table keeps probabilities**: on `G` at an unrefused start, under
a carried strictly positive weight table `w`, a derivation of the synchronised grammar has the
probability of the derivation of `G` it corresponds to. -/
theorem prob_carry_runEquiv {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) {x : Σ _ : V, Q}
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀
      hs)
    (t : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩) {w : G.ProdFun} (hw : ∀ R p, 0 < w R p) :
    t.prob (𝒮.carry κ x₀ hs w) = (𝒮.runEquiv κ hs h t).1.prob w := by
  rw [Derivation.prob_eq_exp_pathStat (f := 𝒮.carry κ x₀ hs w) (fun _ _ => hw _ _),
    Derivation.prob_eq_exp_pathStat hw,
    ← derivCharge_eq_pathStat, ← derivCharge_eq_pathStat]
  exact congrArg Real.exp (𝒮.derivCharge_runEquiv κ hs h t fun R p => Real.log (w R p))

/-- Forgetting onto a derivation `τ` of `G` is lying over `τ` in the correspondence. Here the
synchronised grammar is taken at an unrefused start copy. -/
theorem forget_eq_some_iff {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) {x : Σ _ : V, Q}
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀
      hs)
    (t : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩) (τ : G.Derivation x.1) :
    𝒮.forget κ hs h t = some τ ↔ (𝒮.runEquiv κ hs h t).1 = τ := by
  rw [𝒮.forget_eq_runEquiv κ hs h t]
  exact Option.some_inj

/-- **The run-mass size bound.** On `G` at an unrefused start `x₀`, let `w > 0` be a
weight table on `G` and `u` a real production function of the synchronised grammar whose products
along the derivations lying over any derivation of `G` (the runs on it) sum to at most one. Then
from every copy the size-weighted total of the carried `w` times `u` is at most the size-weighted
total of `w` from its rule. The sum is regrouped by the derivation of `G` each derivation forgets
to. -/
theorem sizeTotal_carry_mul_le {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) (w : G.ProdFun) (hw : ∀ R p, 0 < w R p)
    (u : (𝒮.atStart κ x₀ hs).ProdFun)
    (hrun : ∀ (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs})
      (τ : G.Derivation y.1.1),
      ∑' t : {t : (𝒮.atStart κ x₀ hs).Derivation y // 𝒮.forget κ hs y.2 t = some τ},
        ENNReal.ofReal (t.1.prob u) ≤ 1)
    (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}) :
    NamedLaw.sizeTotal (G := 𝒮.atStart κ x₀ hs) (fun z e => 𝒮.carry κ x₀ hs w z e * u z e) y ≤
      NamedLaw.sizeTotal w y.1.1 := by
  let g : (𝒮.atStart κ x₀ hs).Derivation y → G.Derivation y.1.1 :=
    fun t => (𝒮.runEquiv κ hs y.2 t).1
  rw [NamedLaw.sizeTotal, NamedLaw.sizeTotal, ← (Equiv.sigmaFiberEquiv g).tsum_eq,
    ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun τ => ?_
  have hterm : ∀ t : {t // g t = τ},
      (DerivationLaw.nodeCount ((Equiv.sigmaFiberEquiv g) ⟨τ, t⟩) : ℝ≥0∞) *
          ENNReal.ofReal (((Equiv.sigmaFiberEquiv g) ⟨τ, t⟩).prob
            (fun z e => 𝒮.carry κ x₀ hs w z e * u z e)) =
        (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob w) *
          ENNReal.ofReal (t.1.prob u) := by
    rintro ⟨t, rfl⟩
    have hn : DerivationLaw.nodeCount t = DerivationLaw.nodeCount (g t) := by
      exact 𝒮.nodeCount_runEquiv κ hs y.2 t
    have hp : t.prob (𝒮.carry κ x₀ hs w) = (g t).prob w :=
      𝒮.prob_carry_runEquiv κ hs y.2 t hw
    change (DerivationLaw.nodeCount t : ℝ≥0∞) *
        ENNReal.ofReal (t.prob (fun z e => 𝒮.carry κ x₀ hs w z e * u z e)) = _
    rw [Derivation.prob_mul, hp, hn,
      ENNReal.ofReal_mul (Derivation.prob_nonneg (fun R p => (hw R p).le) _), mul_assoc]
  rw [tsum_congr hterm, ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl ?_).trans (mul_one _).le
  have he := (Equiv.subtypeEquivRight
    fun t => 𝒮.forget_eq_some_iff κ hs y.2 t τ).symm.tsum_eq
    (fun t : {t // 𝒮.forget κ hs y.2 t = some τ} => ENNReal.ofReal (t.1.prob u))
  exact he.le.trans (hrun y τ)

/-- **The run-mass size bound, finiteness.** On `G` at an unrefused start, for a weight
table `w > 0` on `G` and `u` on the synchronised grammar with run mass at most one: where the
size-weighted total of `w` is finite from every rule, that of the carried `w` times `u` is finite
from every copy. -/
theorem sizeTotal_carry_mul_ne_top {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) (w : G.ProdFun) (hw : ∀ R p, 0 < w R p)
    (u : (𝒮.atStart κ x₀ hs).ProdFun)
    (hrun : ∀ (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs})
      (τ : G.Derivation y.1.1),
      ∑' t : {t : (𝒮.atStart κ x₀ hs).Derivation y // 𝒮.forget κ hs y.2 t = some τ},
        ENNReal.ofReal (t.1.prob u) ≤ 1)
    (hfin : ∀ R, NamedLaw.sizeTotal w R ≠ ⊤)
    (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}) :
    NamedLaw.sizeTotal (G := 𝒮.atStart κ x₀ hs) (fun z e => 𝒮.carry κ x₀ hs w z e * u z e) y ≠ ⊤ :=
  ne_top_of_le_ne_top (hfin y.1.1) (𝒮.sizeTotal_carry_mul_le κ hs w hw u hrun y)

/-- **Unique runs have run mass at most one at `u ≡ 1`.** On `G` at an unrefused
start, if a derivation of `G` has at most one run from each state, then over every derivation of
`G` there lies at most one derivation of the synchronised grammar, and the run mass at the
constant weight `1` is at most one. -/
theorem runMass_one_le_one {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀)
    (hsub : ∀ (R : V) (τ : G.Derivation R) (q : Q), Subsingleton (𝒮.Run κ R τ q)) :
    ∀ (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs})
      (τ : G.Derivation y.1.1),
      ∑' t : {t : (𝒮.atStart κ x₀ hs).Derivation y // 𝒮.forget κ hs y.2 t = some τ},
        ENNReal.ofReal (t.1.prob (G := 𝒮.atStart κ x₀ hs) fun _ _ => 1) ≤ 1 := by
  intro y τ
  have hsing :
      Subsingleton {t : (𝒮.atStart κ x₀ hs).Derivation y // 𝒮.forget κ hs y.2 t = some τ} := by
    constructor
    rintro ⟨t, ht⟩ ⟨t', ht'⟩
    rw [𝒮.forget_eq_some_iff κ hs y.2] at ht ht'
    have key : ∀ a b : Σ τ' : G.Derivation y.1.1, 𝒮.Run κ y.1.1 τ' y.1.2,
        a.1 = τ → b.1 = τ → a = b := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ rfl rfl
      rw [(hsub _ _ _).elim a₂ b₂]
    exact Subtype.ext ((𝒮.runEquiv κ hs y.2).injective (key _ _ ht ht'))
  rcases isEmpty_or_nonempty
      {t : (𝒮.atStart κ x₀ hs).Derivation y // 𝒮.forget κ hs y.2 t = some τ} with hT | hT
  · rw [tsum_empty]
    exact zero_le_one
  · rw [tsum_eq_single hT.some fun b hb => absurd (Subsingleton.elim b _) hb, Derivation.prob_one,
      ENNReal.ofReal_one]

end Synchronizer

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] {G₁ : Skeleton V₁}
  {G₂ : Skeleton V₂}

/-- **Synchronized derivations have total probability at most one**: under proper rows `P₂` of
`G₂`, the derivations of `G₂` from `R₂` synchronised with a derivation `τ₁` of `G₁` have total
probability at most one, being distinct derivations of `G₂` from `R₂`. -/
theorem tsum_synced_prob_le_one (sy : G₁.Synchronization G₂) {P₂ : G₂.ProdFun}
    (hP₂ : G₂.IsProperLaw P₂) (R₁ : V₁) (τ₁ : G₁.Derivation R₁) (R₂ : V₂) :
    ∑' τ₂ : {τ₂ : G₂.Derivation R₂ // Derivation.Synced sy τ₁ τ₂},
      ENNReal.ofReal (τ₂.1.prob P₂) ≤ 1 :=
  (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    fun τ₂ : G₂.Derivation R₂ => ENNReal.ofReal (τ₂.prob P₂)).trans
      (tsum_ofReal_prob_le_one hP₂ R₂)

/-- **The synchronised derivations have total probability at most one under the pricing of `G₂`**:
for an admissible `G₂` and a share vector `m₂`, the derivations of `G₂` from `R₂` synchronised with
a derivation `τ₁` of `G₁` have total probability at most one under the pricing `G₂.chart γ₂ m₂`. -/
theorem tsum_synced_chart_prob_le_one (sy : G₁.Synchronization G₂) {s₂ : V₂}
    {γ₂ m₂ : G₂.ProdFun} (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂) (hm₂ : G₂.IsShareVector m₂) :
    ∀ (R₁ : V₁) (τ₁ : G₁.Derivation R₁) (R₂ : V₂),
      ∑' τ₂ : {τ₂ : G₂.Derivation R₂ // Derivation.Synced sy τ₁ τ₂},
        ENNReal.ofReal (τ₂.1.prob (G₂.chart γ₂ m₂)) ≤ 1 := by
  classical
  exact sy.tsum_synced_prob_le_one
    (ChargedChartBijection.chart_mem hadm₂.productive hadm₂.charge_pos hm₂).1

end Synchronization

section

open PricedGrammars.Skeleton.Synchronizer
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))

/-- **The named law of a carried weight table times a label weight.** On `G` at an
unrefused start, for a weight table `w > 0` and a label weight `v` whose run mass is at most one:
the size-weighted total of `w · v` at every copy is at most that of `w` at its rule, and finite
when that of `w` is finite from every rule; if moreover `v > 0`, the normalised rows of `w · v`
are a proper, strictly positive, subcritical law, priced by exactly one share vector at every
positive charge of the synchronised grammar. -/
theorem Synchronizer.sizeTotal_carry_mul_door {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀)
    (w : G.ProdFun) (hw : ∀ R p, 0 < w R p) (v : ∀ x p, 𝒮.Label x p → ℝ)
    (hrun : ∀ (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs})
      (τ : G.Derivation y.1.1),
      ∑' t : {t : (𝒮.atStart κ x₀ hs).Derivation y // 𝒮.forget κ hs y.2 t = some τ},
        ENNReal.ofReal (t.1.prob (G := 𝒮.atStart κ x₀ hs) fun z e => v z.1 e.1.1 e.1.2) ≤ 1) :
    (∀ y, NamedLaw.sizeTotal (G := 𝒮.atStart κ x₀ hs)
        (fun z e => 𝒮.carry κ x₀ hs w z e * v z.1 e.1.1 e.1.2) y ≤
      NamedLaw.sizeTotal w y.1.1) ∧
    ((∀ R, NamedLaw.sizeTotal w R ≠ ⊤) →
      ∀ y, NamedLaw.sizeTotal (G := 𝒮.atStart κ x₀ hs)
        (fun z e => 𝒮.carry κ x₀ hs w z e * v z.1 e.1.1 e.1.2) y ≠ ⊤) ∧
    ((∀ x p (l : 𝒮.Label x p), 0 < v x p l) → (∀ R, NamedLaw.sizeTotal w R ≠ ⊤) →
      (𝒮.atStart κ x₀ hs).IsProperLaw ((𝒮.atStart κ x₀ hs).namedRows
          (fun z e => 𝒮.carry κ x₀ hs w z e * v z.1 e.1.1 e.1.2)) ∧
        (𝒮.atStart κ x₀ hs).IsPositiveLaw ((𝒮.atStart κ x₀ hs).namedRows
          (fun z e => 𝒮.carry κ x₀ hs w z e * v z.1 e.1.1 e.1.2)) ∧
        (𝒮.atStart κ x₀ hs).IsSubcriticalLaw ((𝒮.atStart κ x₀ hs).namedRows
          (fun z e => 𝒮.carry κ x₀ hs w z e * v z.1 e.1.1 e.1.2)) ∧
        ∀ γ' : (𝒮.atStart κ x₀ hs).ProdFun, (𝒮.atStart κ x₀ hs).IsPositiveCharge γ' →
          ∃! m' : (𝒮.atStart κ x₀ hs).ProdFun, (𝒮.atStart κ x₀ hs).IsShareVector m' ∧
            (𝒮.atStart κ x₀ hs).chart γ' m' = (𝒮.atStart κ x₀ hs).namedRows
              (fun z e => 𝒮.carry κ x₀ hs w z e * v z.1 e.1.1 e.1.2)) := by
  have hfin := 𝒮.sizeTotal_carry_mul_ne_top κ hs w hw (fun z e => v z.1 e.1.1 e.1.2) hrun
  refine ⟨𝒮.sizeTotal_carry_mul_le κ hs w hw _ hrun, hfin, fun hv hw' => ?_⟩
  obtain ⟨-, hprod⟩ := (𝒮.atStart_refusal κ x₀).2 hs
  obtain ⟨-, -, hP, hpos, hsub, hex, -⟩ := NamedLaw.door hprod
    (ω := fun z e => 𝒮.carry κ x₀ hs w z e * v z.1 e.1.1 e.1.2)
    (fun z e => mul_pos (hw _ _) (hv _ _ _)) (hfin hw')
  exact ⟨hP, hpos, hsub, hex⟩

end

end Skeleton

end PricedGrammars

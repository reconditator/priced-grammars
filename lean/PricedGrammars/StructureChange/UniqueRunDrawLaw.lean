/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.LabeledCopy
public import PricedGrammars.StructureChange.ReplicatingLaw
public import PricedGrammars.StructureChange.Synchronized
import PricedGrammars.Classical.Probability.ImportanceIdentity
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.StructureChange.TreeAutomatonEvaluation
import PricedGrammars.StructureChange.UniqueRunConditional

/-!
# Unique runs draw the conditional law through the labelled-copy door

Let `𝒮` be a synchroniser of a grammar `G` with a kept set `κ`, and `P` a law on `G`. On the
replicating duplication of `G` by the states, the kept-label table carries at the copy `⟨R, q⟩`
and the production `⟨p, c⟩` the value `P(p|R)` times the number of kept labels of `p` at `⟨R, q⟩`
naming the state tuple `c`. The fibre mass of a derivation `τ` of `G` under this table is `P(τ)`
times its fibre mass under the table at `1`, which is `0` when `τ` has no run and `1` when it has
exactly one. When runs from
`q₀` are unique on the derivations from `s`, the named law of the table, completed on the rooted
labelled copy by the point start law at `q₀`, meets the hypotheses of the labelled-copy door, and
its draw law is the law of `P` given "admits a run from `q₀`".

## Main definitions

* `LabeledCopy.pointStartLaw` — the point start law at `q₀`.
* `Skeleton.Synchronizer.keptLabelTable` — the kept-label table at `P`.
* `Skeleton.Synchronizer.keptLabelRootTable` — its named law completed on the rooted
  labelled copy by the point start law.

## Main results

* `Skeleton.Synchronizer.uniqueRun_drawLaw_theory` — `G` admissible at the charge `γ`, `m`
  a share vector, `P` the pricing at `(γ, m)`, the synchronised grammar unrefused at `⟨s, q₀⟩`
  and at most one run from `q₀` on every derivation from `s`, `Q` nonempty: every copy the root
  reaches through productions of positive weight of the completed table (`CountFlow.UsedReaches`
  along its support) has a nonzero tree total, the live part is formed with a finite size-weighted
  total of the live table from the live start, and the draw law is the law of `P` given "admits a
  run from `q₀`".
* `Skeleton.Synchronizer.fiberMass_keptLabelTable_eq_mul`,
  `Skeleton.Synchronizer.fiberMass_keptLabelTable_one_eq_zero`,
  `Skeleton.Synchronizer.fiberMass_keptLabelTable_one_eq_one` — the fibre mass of `τ` at `q`
  under the table at `P` is `P(τ)` times that under the table at `1`, which is `0` when `τ` has no
  run from `q` and `1` when it has exactly one (any `G`).
* `ReplicatingAnnotation.fiberMass_namedRows_mul` — on `G`, for a nonnegative
  table, at a copy of finite tree total, the fibre mass under the named law of the table times the
  tree total is the fibre mass under the table.
* `ReplicatingAnnotation.tsum_ofReal_fiberMass`,
  `ReplicatingAnnotation.ofReal_fiberMass_le_treeTotal` — for a nonnegative table, the fibre masses
  at a copy sum to its tree total, so each is at most it.
* `ReplicatingAnnotation.treeTotal_namedRows_eq_one` — on `G`, the named law of a
  nonnegative table of the duplication has total one at every copy of positive finite total.

## Modeling decisions

* The draw law is `LabeledCopy.drawLaw` of the completed table on the rooted labelled
  copy with the states as values (`𝒱 ≡ Q`); the table is the named law (`namedRows`) of the
  kept-label table, and nothing is drawn from an edited row: the kept-label table is a weight
  table read off `P` and the kept set.
* The label count in the kept-label table is a cardinality of a filter decided classically.
* `[Nonempty Q]` is the typing of the draw law (forgetting the values needs a value at every rule).

## Scope

* The draw-law identification needs an admissible `G`, a share vector, an unrefused start copy and
  unique runs from `q₀`. The fibre mass under the table at `1` is computed only for no run and
  for exactly one run; without uniqueness no draw law is identified here.
* The fibre-mass telescoping is stated at copies of finite tree total only.

## Tags

synchroniser, run, kept-label table, labelled-copy door, draw law, fibre mass
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace ReplicatingAnnotation

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]

variable [∀ R, Nonempty (Φ R)]

/-- **The fibre masses sum to the tree total**: for a nonnegative table `μ` of the duplication,
the fibre masses at `j` of the derivations of `G` from `R` sum to the tree total of `μ` at
`⟨R, j⟩`. -/
theorem tsum_ofReal_fiberMass {μ : (replicateGraph G Φ).ProdFun} (hμ : ∀ x e, 0 ≤ μ x e)
    (R : V) (j : Φ R) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (fiberMass μ τ j) =
      NamedLaw.treeTotal (G := replicateGraph G Φ) μ ⟨R, j⟩ := by
  rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hμ]
  have h := tsum_eraseValues_mul hμ (R := R) j fun _ => 1
  simp only [one_mul] at h
  exact h.symm

/-- For a nonnegative table of the duplication, the fibre mass of a derivation of `G` at a value `j`
is at most the tree total of the table at the copy of its root rule at `j`. -/
theorem ofReal_fiberMass_le_treeTotal {μ : (replicateGraph G Φ).ProdFun}
    (hμ : ∀ x e, 0 ≤ μ x e) {R : V} (τ : G.Derivation R) (j : Φ R) :
    ENNReal.ofReal (fiberMass μ τ j) ≤ NamedLaw.treeTotal (G := replicateGraph G Φ) μ ⟨R, j⟩ := by
  rw [← tsum_ofReal_fiberMass hμ]
  exact ENNReal.le_tsum τ

/-- **The named law of a table telescopes on fibres**: on `G`, for a nonnegative table
`μ` of the duplication, at a copy where the tree total of `μ` is finite, the fibre mass under the
named law of `μ` times that tree total is the fibre mass under `μ`. -/
theorem fiberMass_namedRows_mul {μ : (replicateGraph G Φ).ProdFun}
    (hμ : ∀ x e, 0 ≤ μ x e) :
    ∀ {R : V} (τ : G.Derivation R) (j : Φ R),
      NamedLaw.treeTotal (G := replicateGraph G Φ) μ ⟨R, j⟩ ≠ ⊤ →
      fiberMass ((replicateGraph G Φ).namedRows μ) τ j *
          (NamedLaw.treeTotal (G := replicateGraph G Φ) μ ⟨R, j⟩).toReal =
        fiberMass μ τ j := by
  set Z := NamedLaw.treeTotal (G := replicateGraph G Φ) μ with hZ
  have hle : ∀ {R : V} (τ : G.Derivation R) (j : Φ R), Z ⟨R, j⟩ = 0 → fiberMass μ τ j = 0 :=
    fun τ j h0 => le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm
      ((ofReal_fiberMass_le_treeTotal hμ τ j).trans h0.le) bot_le)) (fiberMass_nonneg hμ τ j)
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro j hZtop
    by_cases hZ0 : Z ⟨R, j⟩ = 0
    · rw [hle _ j hZ0, hZ0, ENNReal.toReal_zero, mul_zero]
    have hZpos : (Z ⟨R, j⟩).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hZ0, hZtop⟩
    rw [fiberMass.eq_1, fiberMass.eq_1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hω := NamedLaw.namedRows_apply_treeTotal μ hμ ⟨R, j⟩ ⟨p, c⟩
    rw [← hZ] at hω
    erw [hω, ENNReal.toReal_prod]
    simp only [ENNReal.toReal_pow]
    rw [prod_pow_mult_eq_prod_occ j c fun y => (Z y).toReal]
    by_cases hM : μ ⟨R, j⟩ ⟨p, c⟩ = 0
    · rw [hM]; simp
    have hMpos : 0 < μ ⟨R, j⟩ ⟨p, c⟩ := lt_of_le_of_ne (hμ _ _) (Ne.symm hM)
    have key : (∏ o : (Σ S : V, Fin (G.mult R p S)), (Z ⟨o.1, c o⟩).toReal) *
        ∏ o : (Σ S : V, Fin (G.mult R p S)),
          fiberMass ((replicateGraph G Φ).namedRows μ) (ch o.1 o.2) (c o) =
        ∏ o : (Σ S : V, Fin (G.mult R p S)), fiberMass μ (ch o.1 o.2) (c o) := by
      rw [← Finset.prod_mul_distrib]
      by_cases hall : ∀ o : (Σ S : V, Fin (G.mult R p S)), Z ⟨o.1, c o⟩ ≠ 0
      · have hfin : ∀ o : (Σ S : V, Fin (G.mult R p S)), Z ⟨o.1, c o⟩ ≠ ⊤ := by
          intro o hto
          apply hZtop
          have hfix := congrFun (TreeSystem.treeStep_treeTotal
            (G := replicateGraph G Φ) fun T e => ENNReal.ofReal (μ T e)) ⟨R, j⟩
          rw [TreeSystem.treeStep] at hfix
          change _ = Z ⟨R, j⟩ at hfix
          rw [← hfix]
          refine eq_top_iff.2 (le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le)
            (Finset.mem_univ (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩))))
          change ⊤ ≤ ENNReal.ofReal (μ ⟨R, j⟩ ⟨p, c⟩) *
            ∏ y, Z y ^ (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y
          rw [prod_pow_mult_eq_prod_occ j c Z, ← Finset.mul_prod_erase _ _ (Finset.mem_univ o),
            hto, ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun o' _ => hall o'),
            ENNReal.mul_top (ENNReal.ofReal_pos.2 hMpos).ne']
        exact Finset.prod_congr rfl fun o _ => by
          rw [mul_comm]; exact ih o.1 o.2 (c o) (hfin o)
      · push Not at hall
        obtain ⟨o, ho⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ o) (by rw [ho]; simp),
          Finset.prod_eq_zero (Finset.mem_univ o) (hle _ _ ho)]
    rw [← key]
    field_simp

end ReplicatingAnnotation

namespace Skeleton

namespace Synchronizer

open ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] [Nonempty Q] (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))

open scoped Classical in
/-- **The kept-label table** of a synchroniser at a production function `P` of `G`, on the
replicating duplication of `G` by the states: at the copy `⟨R, q⟩` the production `⟨p, c⟩` carries
`P(p|R)` times the number of kept labels of `p` at `⟨R, q⟩` naming the state tuple `c`. -/
noncomputable def keptLabelTable (P : G.ProdFun) :
    (ReplicatingDuplication.replicateGraph G fun _ => Q).ProdFun :=
  fun x e => P x.1 e.1 *
    ((Finset.univ.filter fun l : 𝒮.Label x e.1 =>
      (⟨e.1, l⟩ : 𝒮.graph.Production x) ∈ κ x ∧ 𝒮.next x e.1 l = e.2).card : ℝ)

omit [Nonempty Q] in
/-- **The point start law** at `q₀`: mass `1` at `q₀` and `0` at every other value. -/
def _root_.PricedGrammars.LabeledCopy.pointStartLaw (q₀ : Q) (q : Q) : ℝ :=
  if q = q₀ then 1 else 0

/-- **The kept-label table completed on the rooted labelled copy**: the named law
(`namedRows`) of the kept-label table at `P` on the replicating duplication by the states,
completed at the root by the point start law at `q₀`. -/
noncomputable def keptLabelRootTable (s : V) (q₀ : Q) (P : G.ProdFun) :
    (LabeledCopy.rootedCopy G (fun _ => Q) s).ProdFun :=
  LabeledCopy.rootTable G (fun _ => Q) s (LabeledCopy.pointStartLaw q₀)
    ((replicateGraph G fun _ => Q).namedRows (𝒮.keptLabelTable κ P))

/-- The kept-label table is nonnegative under a nonnegative `P`. -/
theorem keptLabelTable_nonneg {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (x : Σ _ : V, Q)
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x) :
    0 ≤ 𝒮.keptLabelTable κ P x e :=
  mul_nonneg (hP _ _) (Nat.cast_nonneg _)

open scoped Classical in
/-- **The fibre mass of the kept-label table at a node**: at a production function `P` of `G`, it is
the value of `P` at the node's production times the sum, over the kept labels of the production, of
the products of the children's fibre masses at the states the label names. -/
theorem fiberMass_keptLabelTable_node (P : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (q : Q) :
    fiberMass (𝒮.keptLabelTable κ P) (.node p ch) q =
      P R p * ∑ l : 𝒮.Label ⟨R, q⟩ p,
        if (⟨p, l⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ κ ⟨R, q⟩ then
          ∏ o : (Σ S, Fin (G.mult R p S)),
            fiberMass (𝒮.keptLabelTable κ P) (ch o.1 o.2) (𝒮.next ⟨R, q⟩ p l o)
        else 0 := by
  rw [fiberMass.eq_1]
  set F : ValueTuple G (fun _ => Q) p → ℝ := fun c => ∏ o : (Σ S, Fin (G.mult R p S)),
    fiberMass (𝒮.keptLabelTable κ P) (ch o.1 o.2) (c o) with hF
  have key : ∀ c : ValueTuple G (fun _ => Q) p,
      𝒮.keptLabelTable κ P ⟨R, q⟩ ⟨p, c⟩ = P R p * ∑ l : 𝒮.Label ⟨R, q⟩ p,
        if (⟨p, l⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ κ ⟨R, q⟩ ∧ 𝒮.next ⟨R, q⟩ p l = c then
          (1 : ℝ) else 0 := fun c => by
    simp only [keptLabelTable, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  calc ∑ c, 𝒮.keptLabelTable κ P ⟨R, q⟩ ⟨p, c⟩ * F c
      = P R p * ∑ c, ∑ l : 𝒮.Label ⟨R, q⟩ p,
          (if (⟨p, l⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ κ ⟨R, q⟩ ∧ 𝒮.next ⟨R, q⟩ p l = c then
            F c else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [key, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp
    _ = P R p * ∑ l : 𝒮.Label ⟨R, q⟩ p, ∑ c,
          (if (⟨p, l⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ κ ⟨R, q⟩ ∧ 𝒮.next ⟨R, q⟩ p l = c then
            F c else 0) := by
        rw [Finset.sum_comm]
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : (⟨p, l⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ κ ⟨R, q⟩
        · simp only [hl, true_and, if_true]
          rw [Finset.sum_ite_eq]
          simp [hF]
        · simp [hl]

/-- **The kept-label table factors through the run count**: the fibre mass of `τ` at `q` under the
kept-label table at a production function `P` of `G` is `P(τ)` times its fibre mass under the
kept-label table at `1`. -/
theorem fiberMass_keptLabelTable_eq_mul (P : G.ProdFun) :
    ∀ {R : V} (τ : G.Derivation R) (q : Q),
      fiberMass (𝒮.keptLabelTable κ P) τ q =
        τ.prob P * fiberMass (𝒮.keptLabelTable κ fun _ _ => 1) τ q := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q
    classical
    rw [𝒮.fiberMass_keptLabelTable_node, 𝒮.fiberMass_keptLabelTable_node, Derivation.prob_node,
      one_mul, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun o _ => ih o.1 o.2 _
    · rw [mul_zero]

/-- **No run, no mass**: when a derivation has no run from `q`, its fibre mass at `q` under the
kept-label table at `1` vanishes. -/
theorem fiberMass_keptLabelTable_one_eq_zero :
    ∀ {R : V} (τ : G.Derivation R) (q : Q), IsEmpty (𝒮.Run κ R τ q) →
      fiberMass (𝒮.keptLabelTable κ fun _ _ => 1) τ q = 0 := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q he
    classical
    rw [𝒮.fiberMass_keptLabelTable_node, one_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · by_contra hne
      have hall : ∀ o : (Σ S, Fin (G.mult R p S)),
          Nonempty (𝒮.Run κ o.1 (ch o.1 o.2) (𝒮.next ⟨R, q⟩ p l o)) := by
        intro o
        by_contra ho
        exact hne (Finset.prod_eq_zero (Finset.mem_univ o) (ih o.1 o.2 _ (not_nonempty_iff.1 ho)))
      exact he.false ⟨l, hl, fun S i => Classical.choice (hall ⟨S, i⟩)⟩
    · rfl

/-- **A unique run has mass one**: when a derivation has exactly one run from `q`, its fibre mass
at `q` under the kept-label table at `1` is `1`. -/
theorem fiberMass_keptLabelTable_one_eq_one :
    ∀ {R : V} (τ : G.Derivation R) (q : Q), Nonempty (𝒮.Run κ R τ q) →
      Subsingleton (𝒮.Run κ R τ q) →
      fiberMass (𝒮.keptLabelTable κ fun _ _ => 1) τ q = 1 := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q hne hsub
    classical
    obtain ⟨⟨l₀, hl₀, rs⟩⟩ := hne
    rw [𝒮.fiberMass_keptLabelTable_node, one_mul, Finset.sum_eq_single l₀]
    · rw [if_pos hl₀]
      refine Finset.prod_eq_one fun o _ => ih o.1 o.2 _ ⟨rs o.1 o.2⟩ ⟨fun r r' => ?_⟩
      let F : ∀ o' : (Σ S, Fin (G.mult R p S)),
          𝒮.Run κ o'.1 (ch o'.1 o'.2) (𝒮.next ⟨R, q⟩ p l₀ o') := fun o' => rs o'.1 o'.2
      have h := hsub.elim ⟨l₀, hl₀, fun S i => Function.update F o r ⟨S, i⟩⟩
        ⟨l₀, hl₀, fun S i => Function.update F o r' ⟨S, i⟩⟩
      change (⟨l₀, hl₀, fun S i => Function.update F o r ⟨S, i⟩⟩ :
          Σ' (l : 𝒮.Label ⟨R, q⟩ p) (_ : (⟨p, l⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ κ ⟨R, q⟩),
            ∀ (S : V) (i : Fin (G.mult R p S)), 𝒮.Run κ S (ch S i) (𝒮.next ⟨R, q⟩ p l ⟨S, i⟩)) =
        ⟨l₀, hl₀, fun S i => Function.update F o r' ⟨S, i⟩⟩ at h
      simp only [PSigma.mk.injEq, heq_eq_eq, true_and] at h
      have := congrFun (congrFun h o.1) o.2
      simpa using this
    · intro l _ hl
      split_ifs with hk
      · refine Finset.prod_eq_zero_iff.2 ?_
        by_contra hall
        push Not at hall
        have hall' : ∀ o : (Σ S, Fin (G.mult R p S)),
            Nonempty (𝒮.Run κ o.1 (ch o.1 o.2) (𝒮.next ⟨R, q⟩ p l o)) := by
          intro o
          by_contra ho
          exact hall o (Finset.mem_univ _) (𝒮.fiberMass_keptLabelTable_one_eq_zero κ _ _
            (not_nonempty_iff.1 ho))
        have h := hsub.elim ⟨l, hk, fun S i => Classical.choice (hall' ⟨S, i⟩)⟩ ⟨l₀, hl₀, rs⟩
        exact hl (congrArg PSigma.fst h)
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h

/-- **Unique runs draw the conditional law through the labelled-copy door.** Let `G` be admissible
with start `s` at the charge `γ`, `m` a share vector and `P` the pricing at `(γ, m)`; let a
synchroniser with a kept set `κ` be mask-productive at the start copy `⟨s, q₀⟩`, and let every
derivation of `G` from `s` have at most one run from `q₀`. On the rooted labelled copy with
the states as values and the point start law at `q₀`, the table completing the named law of the
kept-label table
at `P` meets the hypotheses of the labelled-copy door — every copy the root reaches through
productions of positive weight has a nonzero tree total, and the live part is formed with a finite
size-weighted total of the live table from the live start — and its draw law is the law of `P`
given "admits a run from `q₀`". -/
theorem uniqueRun_drawLaw_theory (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (q₀ : Q)
    (hs : 𝒮.graph.IsMaskProductive κ ⟨s, q₀⟩)
    (huniq : ∀ τ : G.Derivation s, Subsingleton (𝒮.Run κ s τ q₀)) :
    (∀ x, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
        (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m)) T) none x →
      NamedLaw.treeTotal (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m)) x ≠ 0) ∧
    (∃ hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m))) none,
      NamedLaw.sizeTotal
        (LabeledCopy.liveTable G (fun _ => Q) s (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m)) hr)
        (LabeledCopy.liveStart G (fun _ => Q) s
          (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m)) hr) ≠ ⊤) ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
            (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Q) s
          (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m)) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Q) s (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m)) hr)),
      LabeledCopy.drawLaw G (fun _ => Q) s (𝒮.keptLabelRootTable κ s q₀ (G.chart γ m)) hr hQ =
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
          {τ | Nonempty (𝒮.Run κ s τ q₀)} := by
  classical
  obtain ⟨hP, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  obtain ⟨hP', hEpos, -⟩ := 𝒮.uniqueRun_conditional_theory κ (d := inferInstance) s γ m hadm hm q₀
    hs huniq
  set P := G.chart γ m with hPdef
  set E : Set (G.Derivation s) := {τ | Nonempty (𝒮.Run κ s τ q₀)} with hEdef
  set M := 𝒮.keptLabelTable κ P with hMdef
  set π : Q → ℝ := LabeledCopy.pointStartLaw q₀ with hπdef
  set Z := NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) M with hZdef
  have hM0 : ∀ x e, 0 ≤ M x e := 𝒮.keptLabelTable_nonneg κ fun R p => (hpos R p).le
  have hEtop : G.derivationMeasure P hP s E ≠ ⊤ :=
    TreeAutomaton.derivationMeasure_ne_top hP s E
  have hfibM : ∀ τ : G.Derivation s, fiberMass M τ q₀ = E.indicator (fun τ => τ.prob P) τ := by
    intro τ
    rw [𝒮.fiberMass_keptLabelTable_eq_mul κ P]
    by_cases hτ : τ ∈ E
    · rw [Set.indicator_of_mem hτ, 𝒮.fiberMass_keptLabelTable_one_eq_one κ τ q₀ hτ (huniq τ),
        mul_one]
    · rw [Set.indicator_of_notMem hτ, 𝒮.fiberMass_keptLabelTable_one_eq_zero κ τ q₀
        (not_nonempty_iff.1 hτ), mul_zero]
  have hZ₀ : Z ⟨s, q₀⟩ = G.derivationMeasure P hP s E := by
    rw [hZdef, ← ReplicatingAnnotation.tsum_ofReal_fiberMass hM0,
      SizeEquipartition.derivationMeasure_eq_tsum hP hsub]
    refine tsum_congr fun τ => ?_
    rw [hfibM]
    by_cases hτ : τ ∈ E
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
    · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, ENNReal.ofReal_zero]
  have hω₀ : ∀ x e, 0 ≤ (replicateGraph G fun _ => Q).namedRows M x e := fun x e => by
    rw [NamedLaw.namedRows_apply_treeTotal M hM0]
    exact div_nonneg (mul_nonneg (hM0 _ _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  let I : Set (Σ _ : V, Q) := {x | Z x ≠ 0 ∧ Z x ≠ ⊤}
  have hpart1 : ∀ x ∈ I, NamedLaw.treeTotal (G := replicateGraph G fun _ => Q)
      ((replicateGraph G fun _ => Q).namedRows M) x = 1 := by
    rintro ⟨R, j⟩ ⟨hx0, hxt⟩
    have hpos' : 0 < (Z ⟨R, j⟩).toReal := ENNReal.toReal_pos hx0 hxt
    rw [← ReplicatingAnnotation.tsum_ofReal_fiberMass hω₀]
    have he : ∀ τ : G.Derivation R,
        ENNReal.ofReal (fiberMass ((replicateGraph G fun _ => Q).namedRows M) τ j) =
          ENNReal.ofReal (fiberMass M τ j) * (Z ⟨R, j⟩)⁻¹ := fun τ => by
      rw [eq_div_of_mul_eq hpos'.ne' (ReplicatingAnnotation.fiberMass_namedRows_mul hM0
        τ j hxt), ENNReal.ofReal_div_of_pos hpos', ENNReal.ofReal_toReal hxt, div_eq_mul_inv]
    rw [tsum_congr he, ENNReal.tsum_mul_right, ReplicatingAnnotation.tsum_ofReal_fiberMass hM0]
    exact ENNReal.mul_inv_cancel hx0 hxt
  have hI₀ : (⟨s, q₀⟩ : Σ _ : V, Q) ∈ I := ⟨by rw [hZ₀]; exact hEpos.ne', by rw [hZ₀]; exact hEtop⟩
  have hπq : ∀ a, 0 < π a → a = q₀ := fun a ha => by
    by_contra h
    simp [hπdef, LabeledCopy.pointStartLaw, h] at ha
  have hIstep : ∀ x ∈ I, ∀ e : (replicateGraph G fun _ => Q).Production x,
      0 < (replicateGraph G fun _ => Q).namedRows M x e →
        ∀ y, (replicateGraph G fun _ => Q).mult x e y ≠ 0 → y ∈ I := by
    intro x _ e he y hy
    rw [NamedLaw.namedRows_apply_treeTotal M hM0] at he
    have hprod : (∏ S, Z S ^ (replicateGraph G fun _ => Q).mult x e S).toReal ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_div] at he
      exact lt_irrefl _ he
    obtain ⟨hne0, hnetop⟩ := ENNReal.toReal_ne_zero.1 hprod
    have hall : ∀ S, Z S ^ (replicateGraph G fun _ => Q).mult x e S ≠ 0 :=
      fun S => Finset.prod_ne_zero_iff.1 hne0 S (Finset.mem_univ _)
    have hy0 : Z y ≠ 0 := fun h => hall y (by rw [h, zero_pow hy])
    refine ⟨hy0, fun hyt => hnetop ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), hyt, ENNReal.top_pow hy,
      ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun S _ => hall S)]
  have hS : NamedLaw.sizeTotal (G := replicateGraph G fun _ => Q)
      ((replicateGraph G fun _ => Q).namedRows M) ⟨s, q₀⟩ ≠ ⊤ := by
    have hpos' : 0 < (G.derivationMeasure P hP s E).toReal := ENNReal.toReal_pos hEpos.ne' hEtop
    rw [NamedLaw.sizeTotal]
    simp_rw [← nodeCount_eraseValues]
    rw [tsum_eraseValues_mul hω₀ q₀ fun τ => (DerivationLaw.nodeCount τ : ℝ≥0∞)]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (tsum_nodeCount_mul_ofReal_prob_ne_top hP hsub s)
      (ENNReal.ofReal_ne_top (r := ((G.derivationMeasure P hP s E).toReal)⁻¹))) ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hf := ReplicatingAnnotation.fiberMass_namedRows_mul hM0 τ q₀ hI₀.2
    rw [← hZdef, hZ₀, hfibM] at hf
    rw [eq_div_of_mul_eq hpos'.ne' hf, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hpos'.le)
    by_cases hτ : τ ∈ E
    · rw [Set.indicator_of_mem hτ]
    · rw [Set.indicator_of_notMem hτ]
      exact Derivation.prob_nonneg hP.1 τ
  have hπ0 : ∀ a, 0 ≤ π a := fun a => by
    simp only [hπdef, LabeledCopy.pointStartLaw]; split_ifs <;> norm_num
  have hπ1 : ∑ a, π a = 1 := by simp [hπdef, LabeledCopy.pointStartLaw]
  obtain ⟨hlive, hsize⟩ := LabeledCopy.liveConditions_rootTable G (fun _ => Q) s π hπ0 hπ1
    hω₀ I (fun a ha => hπq a ha ▸ hI₀) hIstep (fun x hx => by rw [hpart1 x hx]; exact one_ne_zero)
    (fun a ha => by rw [hπq a ha]; exact hpart1 _ hI₀) (fun a ha => by rw [hπq a ha]; exact hS)
  obtain ⟨hr, hQ, -, hsing⟩ := LabeledCopy.drawLaw_rootTable G (fun _ => Q) s π hπ0 hπ1
    hω₀ (fun a ha => by rw [hπq a ha]; exact hpart1 _ hI₀) (fun a ha => by rw [hπq a ha]; exact hS)
  refine ⟨hlive, hsize, hP, hr, hQ, Measure.ext_iff_singleton.2 fun τ => ?_⟩
  refine (hsing τ).trans ?_
  rw [Finset.sum_eq_single q₀ (fun a _ ha => by simp [hπdef, LabeledCopy.pointStartLaw, ha])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [hπdef, LabeledCopy.pointStartLaw, if_true, ENNReal.ofReal_one, one_mul]
  rw [tsum_fiber_eq_fiberMass hω₀ τ q₀]
  have hpos' : 0 < (G.derivationMeasure P hP s E).toReal := ENNReal.toReal_pos hEpos.ne' hEtop
  have hf := ReplicatingAnnotation.fiberMass_namedRows_mul hM0 τ q₀ hI₀.2
  rw [← hZdef, hZ₀, hfibM] at hf
  rw [eq_div_of_mul_eq hpos'.ne' hf]
  by_cases hτ : τ ∈ E
  · rw [Set.indicator_of_mem hτ, ProbabilityTheory.cond_singleton_of_mem _ hτ,
      RootConditioning.derivationMeasure_singleton G hP hsub,
      ENNReal.ofReal_div_of_pos hpos', ENNReal.ofReal_toReal hEtop, div_eq_mul_inv, mul_comm]
  · rw [Set.indicator_of_notMem hτ, zero_div, ENNReal.ofReal_zero,
      ProbabilityTheory.cond_apply (DiscreteMeasurableSpace.forall_measurableSet _),
      Set.inter_singleton_eq_empty.2 hτ, measure_empty, mul_zero]

end Synchronizer

end Skeleton

open PricedGrammars.ReplicatingDuplication in
/-- **The named law of a table has total one at every copy of positive finite total**: for a
nonnegative table `μ` of the replicating duplication, at a copy where the
tree total of `μ` is neither `0` nor `∞`, the tree total of the named law of `μ` is
`1`. -/
theorem ReplicatingAnnotation.treeTotal_namedRows_eq_one {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Φ : V → Type} [(R : V) → Fintype (Φ R)]
    [(R : V) → DecidableEq (Φ R)] [∀ (R : V), Nonempty (Φ R)]
    {μ : (PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).ProdFun}
    (hμ : ∀ (x : (R : V) × Φ R)
      (e : (PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).Production x),
        (0 : ℝ) ≤ μ x e)
    {x : (R : V) × Φ R} (hx0 : PricedGrammars.NamedLaw.treeTotal μ x ≠ (0 : ENNReal))
    (hxt : PricedGrammars.NamedLaw.treeTotal μ x ≠ ⊤) : PricedGrammars.NamedLaw.treeTotal
    ((PricedGrammars.ReplicatingDuplication.replicateGraph G Φ).namedRows μ) x =
      (1 : ENNReal) := by
  obtain ⟨R, j⟩ := x
  have hω₀ := NamedLaw.namedRows_nonneg hμ
  have hpos' : 0 < (NamedLaw.treeTotal (G := replicateGraph G Φ) μ ⟨R, j⟩).toReal :=
    ENNReal.toReal_pos hx0 hxt
  rw [← tsum_ofReal_fiberMass hω₀]
  have he : ∀ τ : G.Derivation R,
      ENNReal.ofReal (fiberMass ((replicateGraph G Φ).namedRows μ) τ j) =
        ENNReal.ofReal (fiberMass μ τ j) *
          (NamedLaw.treeTotal (G := replicateGraph G Φ) μ ⟨R, j⟩)⁻¹ := fun τ => by
    rw [eq_div_of_mul_eq hpos'.ne' (fiberMass_namedRows_mul hμ τ j hxt),
      ENNReal.ofReal_div_of_pos hpos', ENNReal.ofReal_toReal hxt, div_eq_mul_inv]
  rw [tsum_congr he, ENNReal.tsum_mul_right, tsum_ofReal_fiberMass hμ]
  exact ENNReal.mul_inv_cancel hx0 hxt

end PricedGrammars

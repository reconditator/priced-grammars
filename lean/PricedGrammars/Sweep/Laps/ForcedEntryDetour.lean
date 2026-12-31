/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
public import PricedGrammars.Sweep.Laps.ForcedStayBound
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Skeleton.NodeCountFiberFinite
import PricedGrammars.Sweep.Laps.ForcedSupport
import PricedGrammars.Sweep.Laps.LapsAtomBound
import PricedGrammars.Sweep.Laps.LapsEntryCutLaw
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# Bounded entries never lower the critical order of the forced law

Fix a grammar `G`, a proper, strictly positive, subcritical law `P`, a start `s` and a setting
`σ` of the decorated skeleton (`Laps.DecoratedSkeleton`: a minimum and a width per cyclic
component, and a switch). The forced law `σ.forcedLaw P hPp s` draws a count at every entry into a
cyclic component and, until the count is spent, forces a stay at every exit rule (a rule of the
component that offers an exit) it meets. This file shows that when every derivation from `s` enters
every forced component (a component whose range is not `(0, 1)`) at most `K` times, the critical
order of the forced law (`StageClock.lawCriticalOrder`: the abscissa of convergence of its powered
sums `β ↦ Σ_τ μ{τ}^β`) is at least that of the base law `G.derivationMeasure P hPp s`.

The route is a detour map: above every child occurrence that enters a forced component, fixed laps
through an exit rule of that component are hung, which spend the drawn count and return to the entry
rule with the count `0`; below them the original subtree is kept. The map is injective, and the
forced mass of the image of `τ` is at least a positive constant (depending on the skeleton, the
law, the setting and `K` only) times `P(τ)`, so the powered sums of the forced law diverge
wherever those of the base law do.

## Main definitions

* `Laps.DecoratedSkeleton.entryTally` — the entries of a derivation into a set of rules.
* `Laps.DecoratedSkeleton.forcedEntryCount`, `Laps.DecoratedSkeleton.forcedEntries` — the forced
  components a child occurrence enters, and the entries of a derivation into the forced components.
* `Laps.DecoratedSkeleton.entryDetourMap` — the detour map, for a family of maps on the
  derivations from each rule, applied at every forced entry.

## Main results

* `Laps.lawCriticalOrder_derivationMeasure_le_forcedLaw` — for a proper, strictly
  positive, subcritical `P`, any setting `σ` and `EntriesAtMost σ s K`:
  `lawCriticalOrder (G.derivationMeasure P hPp s) ≤ lawCriticalOrder (σ.forcedLaw P hPp s)`.
* `Laps.DecoratedSkeleton.exists_step`, `Laps.DecoratedSkeleton.exists_inComponentPath`,
  `Laps.DecoratedSkeleton.exists_lap`, `Laps.DecoratedSkeleton.exists_laps`,
  `Laps.DecoratedSkeleton.exists_entryDetour` — for a proper, strictly positive, subcritical `P`:
  fixed contexts inside a cyclic component (one production, a path, a lap through a rule with an
  exit, laps down to the count `0`, and the same averaged over the entry window), each injective
  with a decoration-sum ratio bounded below by a positive constant.
* `Laps.DecoratedSkeleton.le_decorationMass_entryDetourMap` — below a spent or unlabelled root
  label the detour image has decoration sum at least `min κ 1 ^ (forced entries) · P(τ)`;
  `Laps.DecoratedSkeleton.le_decorationMass_entryDetourMap_bit` — the same at the reach-bit label
  of an acyclic rule, for derivations with an application in a cyclic component, with a further
  factor `(maxOffspring G + 1)⁻¹` per condensation level.
* `Laps.DecoratedSkeleton.entryTally_add_eq`, `Laps.DecoratedSkeleton.forcedEntries_le` — the
  entries are the entry counts `Skeleton.entryCount` (the start aside), so
  `EntriesAtMost σ s K` bounds the forced entries by `K` per cyclic component.
* `Laps.DecoratedSkeleton.finite_setOf_forall_uses_isAcyclicComponent` — finitely many derivations
  avoid the cyclic components.
* `Laps.DecoratedSkeleton.lawCriticalOrder_derivationMeasure_le_of_le` — a finite law dominating
  the base law through a map injective off a finite set has at least its critical order (strict
  positivity of `P` handles the orders `β ≤ 0` on a finite derivation set).

## Modeling decisions

* **Decoration sums.** Every lower bound is proved on the decoration sums
  (`Laps.DecoratedSkeleton.decorationMass`), the masses the decorated skeleton's rows give the
  labelled derivations forgetting to a derivation; a single designation and a single label per child
  are kept, which can only lower the sum.
* **Fixed siblings.** The laps carry, at every other child occurrence, a fixed derivation of
  positive average decoration sum under that occurrence's label law; such derivations exist
  because the decoration sums total one (subcriticality of `P`).
* **Constants.** The detour constants are taken at the least over the rules (a finite minimum),
  and the forced entries are bounded through `EntriesAtMost` by `K` times the number of cyclic
  components. At an acyclic start with the switch on the derivations with no application in a
  cyclic component (finitely many) are set aside.
* **Pricing coordinates.** The statements read the forced law that the decorated skeleton's rows
  name and the base law; nothing here builds, edits or reweights a row or a law. The detour map acts
  on derivations only.

## Scope

The result is one inequality of critical orders; no equality and no rate is claimed, and the
constant is not made explicit. It uses the strict positivity, properness and subcriticality of
`P` and the entry bound `EntriesAtMost σ s K`; without a bound on the entries the constant
`c^K` degenerates and nothing is claimed. Admissibility of the grammar (productivity, charges)
is not read.

## Tags

forced law, decorated skeleton, critical order, detour, exit rule, entry bound
-/
@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **Every copy carries a derivation of positive decoration sum**, for a proper subcritical law:
the decoration sums of the derivations from a rule total one at every root label
(`tsum_decorationMass`). -/
theorem exists_decorationMass_pos (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (R : V) (v : σ.Label) : ∃ t : G.Derivation R, 0 < σ.decorationMass P t v := by
  by_contra h
  push Not at h
  have h1 := tsum_decorationMass (σ := σ) hPp hPsub R v
  simp_rw [ENNReal.ofReal_eq_zero.2 (h _), tsum_zero] at h1
  exact zero_ne_one h1

/-- **Against a probability vector of labels some derivation has a positive average decoration
sum**, for a proper subcritical law. -/
theorem exists_sum_mul_decorationMass_pos (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (R : V) {φ : σ.Label → ℝ} (hφ0 : ∀ w, 0 ≤ φ w) (hφ1 : ∑ w, φ w = 1) :
    ∃ t : G.Derivation R, 0 < ∑ w, φ w * σ.decorationMass P t w := by
  obtain ⟨w, hw⟩ : ∃ w, 0 < φ w := by
    by_contra h
    push Not at h
    have : ∑ w, φ w = 0 := Finset.sum_eq_zero fun w _ => le_antisymm (h w) (hφ0 w)
    rw [hφ1] at this
    exact one_ne_zero this
  obtain ⟨t, ht⟩ := exists_decorationMass_pos (σ := σ) hPp hPsub R w
  refine ⟨t, lt_of_lt_of_le (mul_pos hw ht) ?_⟩
  exact Finset.single_le_sum (f := fun w => φ w * σ.decorationMass P t w)
    (fun w _ => mul_nonneg (hφ0 w) (decorationMass_nonneg hPp.1 _ _)) (Finset.mem_univ w)

/-- **One step inside a cyclic component, with fixed siblings.** At a rule `A` of a cyclic
component, a production `p`, an in-component child occurrence `o` of it and a label `v`, there is an
injective map from the derivations of the child's rule to the derivations from `A` (it hangs a
derivation below `p`, the other children being fixed) whose value has decoration sum at `v` at least
a positive constant times the given derivation's decoration sum at the label the continuation
receives (`targetLabel`). Here `P` is proper, strictly positive and subcritical. -/
theorem exists_step (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {A : V} (hA : ¬ IsAcyclicComponent G A) (p : G.Production A)
    (o : Σ S, Fin (G.mult A p S)) (ho : o.1 ∈ component G A) (v : σ.Label) :
    ∃ g : G.Derivation o.1 → G.Derivation A, Function.Injective g ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ t, κ * σ.decorationMass P t (σ.targetLabel A v) ≤ σ.decorationMass P (g t) v := by
  classical
  set d₀ : Option (Σ S, Fin (G.mult A p S)) := if (v.1 : ℕ) = 0 then none else some o with hd₀
  have hd₀mem : d₀ ∈ σ.designations A v p := by
    by_cases hv : (v.1 : ℕ) = 0
    · rw [hd₀, if_pos hv]
      unfold designations
      rw [if_neg]
      · exact Finset.mem_singleton_self _
      · rintro ⟨o', ho'⟩
        rcases (Finset.mem_filter.1 ho').2 with h | h
        · exact hA h.1
        · exact h.2.1 hv
    · rw [hd₀, if_neg hv]
      exact σ.mem_designations_some.2 (Or.inr ⟨hA, hv, ho⟩)
  have hocc : ∀ w, σ.occFactor A v d₀ o w = labelWindow false (σ.target A v) 1 w := by
    intro w
    unfold occFactor
    rw [if_neg hA, if_pos ho]
    by_cases hv : (v.1 : ℕ) = 0
    · rw [if_pos hv]
      have : σ.target A v = 0 := by
        unfold target
        split_ifs <;> omega
      rw [this]
    · rw [if_neg hv, if_pos (by rw [hd₀, if_neg hv])]
  have hW : ∀ o' : Σ S, Fin (G.mult A p S), ∃ t : G.Derivation o'.1,
      0 < ∑ w, σ.occFactor A v d₀ o' w * σ.decorationMass P t w := fun o' =>
    exists_sum_mul_decorationMass_pos hPp hPsub o'.1 (σ.occFactor_nonneg A v d₀ o')
      (σ.sum_occFactor A v d₀ o')
  choose W hWpos using hW
  set F : (Σ S, Fin (G.mult A p S)) → ℝ := fun o' =>
    ∑ w, σ.occFactor A v d₀ o' w * σ.decorationMass P (W o') w with hF
  have hmult : G.mult A p o.1 ≠ 0 := Nat.pos_iff_ne_zero.1 (Fin.pos o.2)
  have hstay : IsStay G A p := ⟨o.1, ho, hmult⟩
  have hkept : p ∈ σ.keptSet A v := by
    have hc : p ∈ σ.keptCandidates A v := by
      unfold keptCandidates
      split_ifs with h1 h2
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hstay⟩
      · exact absurd h2.1 hA
      · exact Finset.mem_univ _
    rw [keptSet_eq_ite_keptCandidates]
    rw [if_pos ⟨p, hc⟩]
    exact hc
  set keep := keepRow (P A) (σ.keptSet A v) p with hkeep
  have hkeep0 : 0 < keep := keepRow_pos (hPpos A) hkept
  have hcard : 0 < (((σ.designations A v p).card : ℝ))⁻¹ :=
    inv_pos.2 (by exact_mod_cast (σ.designations_nonempty A v p).card_pos)
  refine ⟨fun t => Derivation.node p fun S i =>
    (Function.update W o t : ∀ o' : Σ S, Fin (G.mult A p S), G.Derivation o'.1) ⟨S, i⟩,
    fun t t' h => ?_, keep * (((σ.designations A v p).card : ℝ))⁻¹ *
      ∏ o' ∈ Finset.univ.erase o, F o', ?_, fun t => ?_⟩
  · simp only [Derivation.node.injEq, heq_eq_eq, true_and] at h
    have := congrFun (congrFun h o.1) o.2
    simpa using this
  · exact mul_pos (mul_pos hkeep0 hcard) (Finset.prod_pos fun o' _ => hWpos o')
  · rw [decorationMass_node_eq_keepRow_mul]
    set ch : ∀ o' : Σ S, Fin (G.mult A p S), G.Derivation o'.1 := Function.update W o t
      with hch
    have hterm : ∀ d ∈ σ.designations A v p, 0 ≤ ∏ o' : Σ S, Fin (G.mult A p S),
        ∑ w, σ.occFactor A v d o' w * σ.decorationMass P (ch o') w := fun d _ =>
      Finset.prod_nonneg fun o' _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (σ.occFactor_nonneg _ _ _ _ _) (decorationMass_nonneg hPp.1 _ _)
    have hsingle := Finset.single_le_sum hterm hd₀mem
    have hprod : ∏ o' : Σ S, Fin (G.mult A p S),
        ∑ w, σ.occFactor A v d₀ o' w * σ.decorationMass P (ch o') w =
          σ.decorationMass P t (σ.targetLabel A v) * ∏ o' ∈ Finset.univ.erase o, F o' := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ o)]
      congr 1
      · simp_rw [hch, Function.update_self, hocc]
        exact sum_labelWindow_one_mul _ _
      · refine Finset.prod_congr rfl fun o' ho' => ?_
        rw [hch, Function.update_of_ne (Finset.ne_of_mem_erase ho')]
    calc keep * (((σ.designations A v p).card : ℝ))⁻¹ * (∏ o' ∈ Finset.univ.erase o, F o') *
          σ.decorationMass P t (σ.targetLabel A v)
        = keep * ((((σ.designations A v p).card : ℝ))⁻¹ * ∏ o' : Σ S, Fin (G.mult A p S),
            ∑ w, σ.occFactor A v d₀ o' w * σ.decorationMass P (ch o') w) := by
          rw [hprod]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsingle hcard.le)
            hkeep0.le

/-- **A path inside a cyclic component, with fixed siblings.** For rules `A` and `B` of one cyclic
component there is an injective way to hang a derivation from `B` below a fixed in-component path
from `A`, whose decoration sum at a label `v` with the bit off is at least a positive constant times
the hung derivation's decoration sum at some label with the bit off and a count at most `v`'s. Here
`P` is proper, strictly positive and subcritical. -/
theorem exists_inComponentPath (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {A B : V} (hA : ¬ IsAcyclicComponent G A) (hB : B ∈ component G
        A)
    (v : σ.Label) (hv : v.2 = false) :
    ∃ g : G.Derivation B → G.Derivation A, Function.Injective g ∧ ∃ κ : ℝ, 0 < κ ∧
      ∃ v' : σ.Label, (v'.1 : ℕ) ≤ v.1 ∧ v'.2 = false ∧
        ∀ t, κ * σ.decorationMass P t v' ≤ σ.decorationMass P (g t) v := by
  by_cases hAB : B = A
  · subst hAB
    exact ⟨id, Function.injective_id, 1, one_pos, v, le_rfl, hv, fun t => by simp⟩
  have hreach : Condensation.ReachByStep G A B :=
      ((mem_component_iff G A B).1 hB).resolve_left hAB |>.1
  have hBA : Condensation.ReachByStep G B A :=
      ((mem_component_iff G A B).1 hB).resolve_left hAB |>.2
  clear hAB
  induction hreach using Relation.TransGen.head_induction_on generalizing v with
  | @single A' h =>
    obtain ⟨p, hp⟩ := h
    obtain ⟨g, hg, κ, hκ, hle⟩ :=
      exists_step (σ := σ) hPp hPpos hPsub hA p ⟨B, ⟨0, Nat.pos_of_ne_zero hp⟩⟩ hB v
    exact ⟨g, hg, κ, hκ, σ.targetLabel A' v, σ.target_le A' v, rfl, hle⟩
  | @head A' X h hXB ih =>
    obtain ⟨p, hp⟩ := h
    have hX : X ∈ component G A' := by
      rw [mem_component_iff]
      by_cases hXA : X = A'
      · exact Or.inl hXA
      · exact Or.inr ⟨Relation.TransGen.single ⟨p, hp⟩, hXB.trans hBA⟩
    have hcX : component G X = component G A' := component_eq_of_mem G hX
    have hBX : B ∈ component G X := hcX ▸ hB
    obtain ⟨g₁, hg₁, κ₁, hκ₁, hle₁⟩ :=
      exists_step (σ := σ) hPp hPpos hPsub hA p ⟨X, ⟨0, Nat.pos_of_ne_zero hp⟩⟩ hX v
    obtain ⟨g₂, hg₂, κ₂, hκ₂, v', hv'1, hv'2, hle₂⟩ :=
      ih (not_isAcyclicComponent_of_mem_component hA hX) hBX (σ.targetLabel A' v) rfl
        (hBA.trans (Relation.TransGen.single ⟨p, hp⟩))
    refine ⟨g₁ ∘ g₂, hg₁.comp hg₂, κ₁ * κ₂, mul_pos hκ₁ hκ₂, v',
      hv'1.trans (σ.target_le A' v), hv'2, fun t => ?_⟩
    calc κ₁ * κ₂ * σ.decorationMass P t v'
        = κ₁ * (κ₂ * σ.decorationMass P t v') := mul_assoc _ _ _
      _ ≤ κ₁ * σ.decorationMass P (g₂ t) (σ.targetLabel A' v) :=
          mul_le_mul_of_nonneg_left (hle₂ t) hκ₁.le
      _ ≤ _ := hle₁ _

/-- **A component some derivation passes through has an exit**: if a derivation starts at a rule of
a cyclic component, some rule of that component has an exit (a finite derivation must leave the
component). -/
theorem exists_hasExit_of_derivation : ∀ {R : V} (_τ : G.Derivation R),
    ¬ IsAcyclicComponent G R → ∃ g ∈ component G R, HasExit G g
  | R, .node p ch, hR => by
    by_cases hp : IsExit G R p
    · exact ⟨R, mem_component_self G R, p, hp⟩
    · obtain ⟨X, hX, hm⟩ : IsStay G R p := not_not.1 hp
      obtain ⟨g, hg, hgx⟩ := exists_hasExit_of_derivation (ch X ⟨0, Nat.pos_of_ne_zero hm⟩)
        (not_isAcyclicComponent_of_mem_component hR hX)
      exact ⟨g, component_eq_of_mem G hX ▸ hg, hgx⟩

/-- **One lap through an exit rule.** At a rule `S` of a cyclic component with a rule `g` with an
exit, and at a positive count `v` with the bit off, there is an injective way to hang a derivation
from `S` below a fixed lap from `S` back to `S` through `g`, whose decoration sum at `v` is at least
a positive constant times the hung derivation's decoration sum at some smaller count with the bit
off. Here `P` is proper, strictly positive and subcritical. -/
theorem exists_lap (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {S g : V} (hS : ¬ IsAcyclicComponent G S) (hg : g ∈ component G
        S)
    (hgx : HasExit G g) (v : σ.Label) (hv0 : (v.1 : ℕ) ≠ 0) (hv : v.2 = false) :
    ∃ f : G.Derivation S → G.Derivation S, Function.Injective f ∧ ∃ κ : ℝ, 0 < κ ∧
      ∃ v' : σ.Label, (v'.1 : ℕ) < v.1 ∧ v'.2 = false ∧
        ∀ t, κ * σ.decorationMass P t v' ≤ σ.decorationMass P (f t) v := by
  have hgc : ¬ IsAcyclicComponent G g := not_isAcyclicComponent_of_mem_component hS hg
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : G.Production g, ¬ IsExit G g p₀ := by
    by_contra h
    push Not at h
    exact hgc ((isAllExit_iff_isAcyclicComponent G g).1 h)
  obtain ⟨X, hX, hm⟩ : IsStay G g p₀ := not_not.1 hp₀
  have hcg : component G g = component G S := component_eq_of_mem G hg
  have hSX : S ∈ component G X := by
    rw [component_eq_of_mem G hX, hcg]
    exact mem_component_self G S
  obtain ⟨f₁, hf₁, κ₁, hκ₁, v₁, hv₁, hv₁b, hle₁⟩ :=
    exists_inComponentPath (σ := σ) hPp hPpos hPsub hS hg v hv
  obtain ⟨f₂, hf₂, κ₂, hκ₂, hle₂⟩ :=
    exists_step (σ := σ) hPp hPpos hPsub hgc p₀ ⟨X, ⟨0, Nat.pos_of_ne_zero hm⟩⟩ hX v₁
  obtain ⟨f₃, hf₃, κ₃, hκ₃, v₃, hv₃, hv₃b, hle₃⟩ :=
    exists_inComponentPath (σ := σ) hPp hPpos hPsub (not_isAcyclicComponent_of_mem_component hgc hX)
        hSX
      (σ.targetLabel g v₁) rfl
  have htg : (σ.targetLabel g v₁).1.val = (v₁.1 : ℕ) - 1 := by
    change σ.target g v₁ = _
    unfold target
    rw [if_pos hgx]
  refine ⟨f₁ ∘ f₂ ∘ f₃, hf₁.comp (hf₂.comp hf₃), κ₁ * κ₂ * κ₃,
    mul_pos (mul_pos hκ₁ hκ₂) hκ₃, v₃, by omega, hv₃b, fun t => ?_⟩
  calc κ₁ * κ₂ * κ₃ * σ.decorationMass P t v₃
      = κ₁ * (κ₂ * (κ₃ * σ.decorationMass P t v₃)) := by ring
    _ ≤ κ₁ * (κ₂ * σ.decorationMass P (f₃ t) (σ.targetLabel g v₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle₃ t) hκ₂.le) hκ₁.le
    _ ≤ κ₁ * σ.decorationMass P (f₂ (f₃ t)) v₁ := mul_le_mul_of_nonneg_left (hle₂ _) hκ₁.le
    _ ≤ _ := hle₁ _

/-- **Laps down to a spent count.** At a rule `S` of a cyclic component with a rule with an exit,
for every count `n`, there is an injective way to hang a derivation from `S` below fixed laps from
`S` back to `S`, whose decoration sum at the count `n` with the bit off is at least a positive
constant times the hung derivation's decoration sum at the spent label `(0, false)`. Here `P` is
proper, strictly positive and subcritical, and the count `n` is at most the bound of the setting
`σ`. -/
theorem exists_laps (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {S g : V} (hS : ¬ IsAcyclicComponent G S) (hg : g ∈ component G
        S)
    (hgx : HasExit G g) (n : ℕ) (hn : n < σ.bound + 1) :
    ∃ f : G.Derivation S → G.Derivation S, Function.Injective f ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ t, κ * σ.decorationMass P t ((0 : Fin (σ.bound + 1)), false) ≤
        σ.decorationMass P (f t) (⟨n, hn⟩, false) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨id, Function.injective_id, 1, one_pos, fun t => by simp⟩
    obtain ⟨f₁, hf₁, κ₁, hκ₁, v', hv'1, hv'2, hle₁⟩ :=
      exists_lap (σ := σ) hPp hPpos hPsub hS hg hgx (⟨n, hn⟩, false) hpos.ne' rfl
    obtain ⟨f₂, hf₂, κ₂, hκ₂, hle₂⟩ := ih v'.1 hv'1 v'.1.isLt
    have hv' : ((⟨(v'.1 : ℕ), v'.1.isLt⟩ : Fin (σ.bound + 1)), false) = v' :=
      Prod.ext rfl hv'2.symm
    refine ⟨f₁ ∘ f₂, hf₁.comp hf₂, κ₁ * κ₂, mul_pos hκ₁ hκ₂, fun t => ?_⟩
    calc κ₁ * κ₂ * σ.decorationMass P t ((0 : Fin (σ.bound + 1)), false)
        = κ₁ * (κ₂ * σ.decorationMass P t ((0 : Fin (σ.bound + 1)), false)) := mul_assoc _ _ _
      _ ≤ κ₁ * σ.decorationMass P (f₂ t) v' := by
          rw [← hv']; exact mul_le_mul_of_nonneg_left (hle₂ t) hκ₁.le
      _ ≤ _ := hle₁ _

/-- **The entry detour.** At a rule `S` of a cyclic component, for a proper, strictly positive,
subcritical law, there is an injective map on the derivations from `S` (fixed laps hung above
the derivation) whose decoration sum averaged over the entry window of `S` is at least a
positive constant times the decoration sum of the derivation at the spent label. -/
theorem exists_entryDetour (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {S : V} (hS : ¬ IsAcyclicComponent G S) :
    ∃ f : G.Derivation S → G.Derivation S, Function.Injective f ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ t, κ * σ.decorationMass P t ((0 : Fin (σ.bound + 1)), false) ≤
        ∑ w, σ.entryFactor S w * σ.decorationMass P (f t) w := by
  obtain ⟨t₀, -⟩ := exists_decorationMass_pos (σ := σ) hPp hPsub S
    ((0 : Fin (σ.bound + 1)), false)
  obtain ⟨g, hg, hgx⟩ := exists_hasExit_of_derivation t₀ hS
  have hL : σ.entryMin S < σ.bound + 1 := by
    have := σ.entryMin_add_entryWidth_le S
    have := σ.entryWidth_pos S
    omega
  obtain ⟨f, hf, κ, hκ, hle⟩ := exists_laps (σ := σ) hPp hPpos hPsub hS hg hgx _ hL
  have hW : 0 < ((σ.entryWidth S : ℝ))⁻¹ := inv_pos.2 (by exact_mod_cast σ.entryWidth_pos S)
  have hent : σ.entryFactor S (⟨σ.entryMin S, hL⟩, false) = ((σ.entryWidth S : ℝ))⁻¹ := by
    unfold entryFactor labelWindow
    rw [if_pos ⟨rfl, le_rfl, by simpa using σ.entryWidth_pos S⟩]
  refine ⟨f, hf, ((σ.entryWidth S : ℝ))⁻¹ * κ, mul_pos hW hκ, fun t => ?_⟩
  calc ((σ.entryWidth S : ℝ))⁻¹ * κ * σ.decorationMass P t ((0 : Fin (σ.bound + 1)), false)
      = ((σ.entryWidth S : ℝ))⁻¹ * (κ * σ.decorationMass P t ((0 : Fin (σ.bound + 1)), false)) :=
        mul_assoc _ _ _
    _ ≤ σ.entryFactor S (⟨σ.entryMin S, hL⟩, false) *
          σ.decorationMass P (f t) (⟨σ.entryMin S, hL⟩, false) := by
        rw [hent]; exact mul_le_mul_of_nonneg_left (hle t) hW.le
    _ ≤ _ := Finset.single_le_sum (f := fun w => σ.entryFactor S w * σ.decorationMass P (f t) w)
          (fun w _ => mul_nonneg (labelWindow_nonneg _ _ _ _) (decorationMass_nonneg hPp.1 _ _))
          (Finset.mem_univ _)

/-! ### Counting the entries into the forced components -/

open Classical in
/-- **The entries into a set of rules** `C` along a derivation: the number of child occurrences
of a rule in `C` below a node whose rule is outside `C`. -/
noncomputable def entryTally (C : Finset V) : ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch => ∑ o : Σ S, Fin (G.mult R p S),
      (entryTally C (ch o.1 o.2) + if R ∉ C ∧ o.1 ∈ C then 1 else 0)

open Classical in
/-- **The entries are the entry count, the start aside**: the entries into `C` along a
derivation from `R`, plus one when `R` lies in `C`, are the entry counts
(`Skeleton.entryCount`) summed over the rules of `C`. -/
theorem entryTally_add_eq (C : Finset V) : ∀ {R : V} (τ : G.Derivation R),
    entryTally C τ + (if R ∈ C then 1 else 0) = ∑ U ∈ C, G.entryCount C U τ
  | R, .node p ch => by
    have ih := fun o : Σ S, Fin (G.mult R p S) => entryTally_add_eq C (ch o.1 o.2)
    have hmem : ∀ o : Σ S, Fin (G.mult R p S),
        (∑ U ∈ C, if o.1 = U then 1 else 0) = if o.1 ∈ C then 1 else 0 := fun o => by
      rw [Finset.sum_ite_eq]
    by_cases hR : R ∈ C
    · -- inside `C`: the root counts once, the in-component children's starts do not
      let F : V → Multiset (Σ T, G.Production T) →+ ℕ := fun U =>
        { toFun := fun m => ((m.filter fun q => q.1 ∉ C).map fun q => G.mult q.1 q.2 U).sum
          map_zero' := by simp
          map_add' := fun a b => by simp [Multiset.filter_add] }
      have hnode : ∀ U ∈ C, G.entryCount C U (Derivation.node p ch) =
          (if R = U then 1 else 0) + ∑ o : Σ S, Fin (G.mult R p S), F U (ch o.1 o.2).uses := by
        intro U hU
        rw [entryCount_eq, if_pos hU, Derivation.uses_node,
          Multiset.filter_cons_of_neg (p := fun q : (Σ T, G.Production T) => q.1 ∉ C) _
            (not_not.2 hR)]
        exact congrArg _ (map_sum (F U) _ _)
      have hchild : ∀ U ∈ C, ∀ o : Σ S, Fin (G.mult R p S),
          G.entryCount C U (ch o.1 o.2) = (if o.1 = U then 1 else 0) + F U (ch o.1 o.2).uses :=
        fun U hU o => by rw [entryCount_eq, if_pos hU]; rfl
      have h1 : ∑ U ∈ C, G.entryCount C U (Derivation.node p ch) =
          1 + ∑ o : Σ S, Fin (G.mult R p S), ∑ U ∈ C, F U (ch o.1 o.2).uses := by
        rw [Finset.sum_congr rfl hnode, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hR,
          Finset.sum_comm]
      have h2 : ∀ o : Σ S, Fin (G.mult R p S), ∑ U ∈ C, F U (ch o.1 o.2).uses =
          entryTally C (ch o.1 o.2) := fun o => by
        have := ih o
        rw [Finset.sum_congr rfl fun U hU => hchild U hU o, Finset.sum_add_distrib, hmem] at this
        omega
      rw [h1, Finset.sum_congr rfl fun o _ => h2 o, if_pos hR, entryTally]
      simp only [hR, not_true_eq_false, false_and, if_false, add_zero]
      ring
    · rw [Finset.sum_congr rfl fun U hU => entryCount_node_of_not_mem hU hR p ch,
        Finset.sum_comm, if_neg hR, add_zero, entryTally]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [← ih o]
      simp only [hR, not_false_eq_true, true_and]

open Classical in
/-- **The forced entries of a child occurrence**: the number of forced components
(`IsForcedComponent`) that a child of rule `S` below a node of rule `R` enters — `1` when `S` lies
in a forced component not containing `R`, `0` otherwise. -/
noncomputable def forcedEntryCount (σ : DecoratedSkeleton G) (R S : V) : ℕ :=
  ∑ C : G.CycComponent, if IsForcedComponent σ C ∧ R ∉ C.1 ∧ S ∈ C.1 then 1 else 0

open Classical in
/-- **The forced entries of a derivation**: the entries (`entryTally`) into the forced components,
summed over the forced components. -/
noncomputable def forcedEntries (σ : DecoratedSkeleton G) {R : V} (τ : G.Derivation R) : ℕ :=
  ∑ C : G.CycComponent, if IsForcedComponent σ C then entryTally C.1 τ else 0

open Classical in
theorem forcedEntries_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    forcedEntries σ (Derivation.node p ch) =
      ∑ o : Σ S, Fin (G.mult R p S), (forcedEntries σ (ch o.1 o.2) + forcedEntryCount σ R o.1) := by
  unfold forcedEntries forcedEntryCount
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Σ S, Fin (G.mult R p S))),
    Finset.sum_comm (s := Finset.univ (α := Σ S, Fin (G.mult R p S))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hC : IsForcedComponent σ C
  · simp only [hC, if_true, true_and, entryTally, Finset.sum_add_distrib]
  · simp [hC]

/-- **Bounded entries bound the forced entries**: if every derivation from `s` enters every
forced component at most `K` times, every derivation from `s` has at most `K` forced entries per
cyclic component. -/
theorem forcedEntries_le {s : V} {K : ℕ} (hK : EntriesAtMost σ s K) (τ : G.Derivation s) :
    forcedEntries σ τ ≤ Fintype.card G.CycComponent * K := by
  classical
  unfold forcedEntries
  calc (∑ C : G.CycComponent, if IsForcedComponent σ C then entryTally C.1 τ else 0)
      ≤ ∑ _C : G.CycComponent, K := Finset.sum_le_sum fun C _ => by
        split_ifs with hC
        · have := entryTally_add_eq C.1 τ
          have := hK C hC τ
          omega
        · exact Nat.zero_le _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

open Classical in
/-- An in-component child enters no forced component. -/
theorem forcedEntryCount_eq_zero_of_mem_component {R S : V} (hS : S ∈ component G R) :
    forcedEntryCount σ R S = 0 := by
  unfold forcedEntryCount
  refine Finset.sum_eq_zero fun C _ => if_neg ?_
  rintro ⟨-, hRC, hSC⟩
  obtain ⟨X, -, hX⟩ := (mem_cycComponents G C.1).1 C.2
  rw [← hX] at hSC hRC
  rw [← component_eq_of_mem G hSC, component_eq_of_mem G hS] at hRC
  exact hRC (mem_component_self G R)

open Classical in
/-- Outside a forced entry, the entry window of a child is the spent point `(0, false)`: a child
occurrence that is not in-component (`S ∈ component R` at a cyclic `R`) and enters no forced
component has an
acyclic rule or a component with minimum `0` and width `1`. -/
theorem entryFactor_eq_of_forcedEntryCount_eq_zero {R S : V}
    (hbr : ¬ (S ∈ component G R ∧ ¬ IsAcyclicComponent G R)) (h0 : forcedEntryCount σ R S = 0) :
    σ.entryFactor S = labelWindow false 0 1 := by
  unfold entryFactor entryMin entryWidth
  by_cases hS : IsAcyclicComponent G S
  · rw [dif_pos hS, dif_pos hS]
  rw [dif_neg hS, dif_neg hS]
  have hRS : R ∉ component G S := by
    intro hR
    have hc : component G R = component G S := component_eq_of_mem G hR
    exact hbr ⟨hc ▸ mem_component_self G S, not_isAcyclicComponent_of_mem_component hS hR⟩
  have hnf : ¬ IsForcedComponent σ (cycComponentOf G hS) := by
    intro hf
    unfold forcedEntryCount at h0
    have := (Finset.sum_eq_zero_iff.1 h0) (cycComponentOf G hS) (Finset.mem_univ _)
    rw [if_pos ⟨hf, hRS, mem_component_self G S⟩] at this
    exact one_ne_zero this
  unfold IsForcedComponent at hnf
  push Not at hnf
  rw [hnf.1, hnf.2]

/-! ### The detour map -/

open Classical in
/-- **The detour map**: given a map `f S` on the derivations from every rule `S`, apply it,
recursively, to the subtree of every child occurrence that enters a forced component
(`forcedEntryCount σ R S ≠ 0`); every other node is kept. -/
noncomputable def entryDetourMap (σ : DecoratedSkeleton G) (f : ∀ S, G.Derivation S → G.Derivation
    S) :
    ∀ {R : V}, G.Derivation R → G.Derivation R
  | R, .node p ch => .node p fun S i =>
      if forcedEntryCount σ R S ≠ 0 then f S (entryDetourMap σ f (ch S i))
      else entryDetourMap σ f (ch S i)

/-- **The detour map is injective** when every `f S` is. -/
theorem entryDetourMap_injective {f : ∀ S, G.Derivation S → G.Derivation S}
    (hf : ∀ S, Function.Injective (f S)) :
    ∀ {R : V}, Function.Injective (entryDetourMap σ f (R := R)) := by
  intro R t
  induction t with
  | @node R p ch ih =>
    intro t' ht'
    cases t' with
    | node p' ch' =>
      simp only [entryDetourMap, Derivation.node.injEq] at ht'
      obtain ⟨rfl, hch⟩ := ht'
      have hch := eq_of_heq hch
      congr 1
      funext S i
      have := congrFun (congrFun hch S) i
      split_ifs at this with hS
      · exact ih S i (hf S this)
      · exact ih S i this

/-! ### The lower bound below a spent or unlabelled node -/

open Classical in
/-- **A child occurrence outside the component, with its detour.** Let every `f S` at a cyclic rule
`S` satisfy the entry-detour bound with constant `κ > 0`: `κ` times the decoration sum of a
derivation at the spent label is at most the entry-window average of the decoration sums of its
image. At a child occurrence of rule `S` below `R` that is not in-component, a derivation `y` from
`S` whose spent decoration sum is at least `a ≥ 0` gives, after the detour when the occurrence
enters a forced component, an entry-window average of decoration sums at least
`min κ 1 ^ forcedEntryCount σ R S * a`. -/
theorem le_sum_entryFactor_detour {f : ∀ S, G.Derivation S → G.Derivation S} {κ : ℝ}
    (hκ : 0 < κ)
    (hfκ : ∀ S, ¬ IsAcyclicComponent G S → ∀ x : G.Derivation S,
      κ * σ.decorationMass P x ((0 : Fin (σ.bound + 1)), false) ≤
        ∑ w, σ.entryFactor S w * σ.decorationMass P (f S x) w)
    {R S : V} (hbr : ¬ (S ∈ component G R ∧ ¬ IsAcyclicComponent G R)) (y : G.Derivation S) {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ σ.decorationMass P y ((0 : Fin (σ.bound + 1)), false)) :
    min κ 1 ^ forcedEntryCount σ R S * a ≤ ∑ w, σ.entryFactor S w *
      σ.decorationMass P (if forcedEntryCount σ R S ≠ 0 then f S y else y) w := by
  by_cases h0 : forcedEntryCount σ R S = 0
  · rw [if_neg (not_not.2 h0), h0, pow_zero, one_mul,
      entryFactor_eq_of_forcedEntryCount_eq_zero hbr h0, sum_labelWindow_one_mul (by omega)]
    exact ha
  · rw [if_pos h0]
    obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hC' : IsForcedComponent σ C ∧ R ∉ C.1 ∧ S ∈ C.1 := by
      by_contra h
      exact hC (if_neg h)
    have hS : ¬ IsAcyclicComponent G S :=
      CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 hC'.2.2
    have hm : min κ 1 ^ forcedEntryCount σ R S ≤ κ :=
      (pow_le_of_le_one (le_min hκ.le zero_le_one) (min_le_right _ _) h0).trans
        (min_le_left _ _)
    calc min κ 1 ^ forcedEntryCount σ R S * a ≤ κ * a :=
          mul_le_mul_of_nonneg_right hm ha0
      _ ≤ κ * σ.decorationMass P y ((0 : Fin (σ.bound + 1)), false) :=
          mul_le_mul_of_nonneg_left ha hκ.le
      _ ≤ _ := hfκ S hS y

/-- **Below a spent or unlabelled node the detour map loses at most a constant per forced entry.**
With `f` as in `le_sum_entryFactor_detour`, every derivation `τ` from `R` satisfies `min κ 1 ^
(forced entries of τ) · P(τ) ≤` the decoration sum of its detour image at any root label that is
spent (count `0` at a cyclic rule) or unlabelled (bit off at an acyclic rule). Here `P` is proper
and `κ` is positive. For every derivation `x` from a rule `S` of a cyclic component, `κ` times its
decoration sum at the spent label is at most the entry-weighted sum over all labels of the
decoration sums of `f S x`. -/
theorem le_decorationMass_entryDetourMap (hPp : G.IsProperLaw P)
    {f : ∀ S, G.Derivation S → G.Derivation S} {κ : ℝ} (hκ : 0 < κ)
    (hfκ : ∀ S, ¬ IsAcyclicComponent G S → ∀ x : G.Derivation S,
      κ * σ.decorationMass P x ((0 : Fin (σ.bound + 1)), false) ≤
        ∑ w, σ.entryFactor S w * σ.decorationMass P (f S x) w) :
    ∀ {R : V} (τ : G.Derivation R) (j : σ.Label),
      (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G R ∧ j.2 = false) →
      min κ 1 ^ forcedEntries σ τ * τ.prob P ≤ σ.decorationMass P (entryDetourMap σ f τ) j := by
  classical
  have hc0 : 0 ≤ min κ 1 := le_min hκ.le zero_le_one
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro j hj
    have hspent : ∀ S, ((¬ IsAcyclicComponent G S ∧
        (((0 : Fin (σ.bound + 1)), false) : σ.Label).1.val = 0) ∨
        (IsAcyclicComponent G S ∧ (((0 : Fin (σ.bound + 1)), false) : σ.Label).2 = false)) := by
      intro S
      by_cases hS : IsAcyclicComponent G S
      · exact Or.inr ⟨hS, rfl⟩
      · exact Or.inl ⟨hS, rfl⟩
    change _ ≤ σ.decorationMass P (Derivation.node p fun S i =>
      if forcedEntryCount σ R S ≠ 0 then f S (entryDetourMap σ f (ch S i))
      else entryDetourMap σ f (ch S i)) j
    rw [decorationMass_node_of_spent hPp hj, forcedEntries_node, Derivation.prob_node,
      ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun o _ => mul_nonneg
      (pow_nonneg hc0 _) (Derivation.prob_nonneg hPp.1 _)) fun o _ => ?_) (hPp.1 R p)
    have hih := ih o.1 o.2 _ (hspent o.1)
    by_cases hin : o.1 ∈ component G R ∧ ¬ IsAcyclicComponent G R
    · simp_rw [if_pos hin]
      rw [forcedEntryCount_eq_zero_of_mem_component hin.1, add_zero]
      simp only [ne_eq, not_true_eq_false, if_false, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hih
    · simp_rw [if_neg hin]
      rw [pow_add, mul_comm (min κ 1 ^ _) (min κ 1 ^ forcedEntryCount σ R o.1),
        mul_assoc]
      exact le_sum_entryFactor_detour hκ hfκ hin _
        (mul_nonneg (pow_nonneg hc0 _) (Derivation.prob_nonneg hPp.1 _)) hih

/-! ### The lower bound under the reach bit -/

omit [DecidableEq V] in
/-- The rule of every application in a derivation from `X` is `X` or reached from `X`. -/
theorem fst_eq_or_reach_of_mem_uses : ∀ {X : V} (t : G.Derivation X) {q : Σ T, G.Production T},
    q ∈ t.uses → q.1 = X ∨ Condensation.ReachByStep G X q.1
  | X, .node p ch, q, hq => by
    rw [Derivation.uses_node, Multiset.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inl rfl
    obtain ⟨o, -, ho⟩ := Multiset.mem_sum.1 hq
    have hm : G.mult X p o.1 ≠ 0 := Nat.pos_iff_ne_zero.1 (Fin.pos o.2)
    rcases fst_eq_or_reach_of_mem_uses (ch o.1 o.2) ho with h | h
    · exact Or.inr (h ▸ Relation.TransGen.single ⟨p, hm⟩)
    · exact Or.inr (Relation.TransGen.head ⟨p, hm⟩ h)

/-- **A derivation through acyclic components only is boundedly small**: if every application of a
derivation from `T` is at a rule of an acyclic component, it has at most
`(maxOffspring G + 1) ^ closureSize G T` expanding nodes. -/
theorem nodeCount_le_of_forall_uses_isAcyclicComponent : ∀ {T : V} (t : G.Derivation T),
    (∀ q ∈ t.uses, IsAcyclicComponent G q.1) →
      DerivationLaw.nodeCount t ≤
        (DerivationCount.maxOffspring G + 1) ^ Condensation.closureSize G T
  | T, .node p ch, hacyc => by
    rw [Derivation.uses_node] at hacyc
    have hT : IsAcyclicComponent G T := hacyc ⟨T, p⟩ (Multiset.mem_cons_self _ _)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Condensation.closureSize G T = k + 1 :=
      ⟨Condensation.closureSize G T - 1, by
        have := Condensation.closureSize_pos G T
        omega⟩
    have hchild : ∀ (U : V) (i : Fin (G.mult T p U)),
        DerivationLaw.nodeCount (ch U i) ≤ (DerivationCount.maxOffspring G + 1) ^ k := by
      intro U i
      have hne : G.mult T p U ≠ 0 := Nat.pos_iff_ne_zero.1 (Fin.pos i)
      have hlt : Condensation.closureSize G U < Condensation.closureSize G T :=
        Condensation.closureSize_lt_of_strictlyBelow G
          ⟨Relation.TransGen.single ⟨p, hne⟩,
            Skeleton.not_mem_component_of_mult_ne_zero_of_isAcyclicComponent G hT hne⟩
      calc DerivationLaw.nodeCount (ch U i)
          ≤ (DerivationCount.maxOffspring G + 1) ^ Condensation.closureSize G U :=
            nodeCount_le_of_forall_uses_isAcyclicComponent (ch U i) fun q hq =>
              hacyc q (Multiset.mem_cons_of_mem
                (Multiset.mem_sum.2 ⟨⟨U, i⟩, Finset.mem_univ _, hq⟩))
        _ ≤ (DerivationCount.maxOffspring G + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hsum : ∑ c : Σ U : V, Fin (G.mult T p U), DerivationLaw.nodeCount (ch c.1 c.2)
        ≤ DerivationCount.maxOffspring G * (DerivationCount.maxOffspring G + 1) ^ k := by
      calc ∑ c : Σ U : V, Fin (G.mult T p U), DerivationLaw.nodeCount (ch c.1 c.2)
          ≤ ∑ _c : Σ U : V, Fin (G.mult T p U), (DerivationCount.maxOffspring G + 1) ^ k :=
            Finset.sum_le_sum fun c _ => hchild c.1 c.2
        _ = (∑ U : V, G.mult T p U) * (DerivationCount.maxOffspring G + 1) ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, smul_eq_mul]
            simp
        _ ≤ _ := Nat.mul_le_mul_right _ (DerivationCount.sum_mult_le_maxOffspring G p)
    have hone : 1 ≤ (DerivationCount.maxOffspring G + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [DerivationLaw.nodeCount_node, hk, pow_succ]
    calc 1 + ∑ c : Σ U : V, Fin (G.mult T p U), DerivationLaw.nodeCount (ch c.1 c.2)
        ≤ 1 + DerivationCount.maxOffspring G * (DerivationCount.maxOffspring G + 1) ^ k :=
          Nat.add_le_add_left hsum 1
      _ ≤ (DerivationCount.maxOffspring G + 1) ^ k +
            DerivationCount.maxOffspring G * (DerivationCount.maxOffspring G + 1) ^ k :=
          Nat.add_le_add_right hone _
      _ = (DerivationCount.maxOffspring G + 1) ^ k * (DerivationCount.maxOffspring G + 1) := by ring

/-- **Finitely many derivations avoid the cyclic components**: the derivations from `s` all of
whose applications are at rules of acyclic components form a finite set. -/
theorem finite_setOf_forall_uses_isAcyclicComponent (s : V) :
    {t : G.Derivation s | ∀ q ∈ t.uses, IsAcyclicComponent G q.1}.Finite := by
  have hfin := Skeleton.finite_derivation_of_nodeCount_le G
    ((DerivationCount.maxOffspring G + 1) ^ Condensation.closureSize G s) s
  refine Set.Finite.subset (Set.finite_coe_iff.1 (Finite.of_injective
    (fun t : {t : G.Derivation s | DerivationLaw.nodeCount t ≤
      (DerivationCount.maxOffspring G + 1) ^ Condensation.closureSize G s} =>
      (⟨t.1, t.2⟩ : {t : G.Derivation s // DerivationLaw.nodeCount t ≤
        (DerivationCount.maxOffspring G + 1) ^ Condensation.closureSize G s}))
    fun a b h => Subtype.ext (congrArg Subtype.val h))) fun t ht => ?_
  exact nodeCount_le_of_forall_uses_isAcyclicComponent t ht

/-- A window of width one at the count `0` with the bit `b` is the point mass at `(0, b)`. -/
theorem sum_labelWindow_zero_one_mul (b : Bool) (g : σ.Label → ℝ) :
    ∑ w : σ.Label, labelWindow b 0 1 w * g w = g ((0 : Fin (σ.bound + 1)), b) := by
  rw [Fintype.sum_eq_single ((0 : Fin (σ.bound + 1)), b)]
  · rw [labelWindow, if_pos ⟨rfl, le_rfl, by simp⟩, Nat.cast_one, inv_one, one_mul]
  · intro w hw
    rw [labelWindow, if_neg, zero_mul]
    rintro ⟨h1, -, h3⟩
    exact hw (Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) h1)

/-- A production has at most `maxOffspring G + 1` designations. -/
theorem card_designations_le (R : V) (v : σ.Label) (p : G.Production R) :
    (σ.designations R v p).card ≤ DerivationCount.maxOffspring G + 1 := by
  classical
  unfold designations
  split_ifs
  · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (DerivationCount.sum_mult_le_maxOffspring G p).trans (Nat.le_succ _)
  · simp

/-- **Under the reach bit the detour map loses at most a constant per level and per forced entry.**
With `f` as in `le_sum_entryFactor_detour`, every derivation `τ` from a rule `R` of an acyclic
component having an application at a rule of a cyclic component satisfies `b ^ closureSize G R · min
κ 1 ^ (forced entries of τ) · P(τ) ≤` the decoration sum of its detour image at the reach-bit label
`(0, true)`, where `b = (maxOffspring G + 1)⁻¹`. Here `P` is proper and strictly positive and `κ` is
positive. For every derivation `x` from a rule `S` of a cyclic component, `κ` times its decoration
sum at the spent label is at most the entry-weighted sum over all labels of the decoration sums of
`f S x`. -/
theorem le_decorationMass_entryDetourMap_bit (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    {f : ∀ S, G.Derivation S → G.Derivation S} {κ : ℝ} (hκ : 0 < κ)
    (hfκ : ∀ S, ¬ IsAcyclicComponent G S → ∀ x : G.Derivation S,
      κ * σ.decorationMass P x ((0 : Fin (σ.bound + 1)), false) ≤
        ∑ w, σ.entryFactor S w * σ.decorationMass P (f S x) w) :
    ∀ {R : V} (τ : G.Derivation R), IsAcyclicComponent G R →
      (∃ q ∈ τ.uses, ¬ IsAcyclicComponent G q.1) →
      (((DerivationCount.maxOffspring G : ℝ) + 1)⁻¹) ^ Condensation.closureSize G R *
          (min κ 1 ^ forcedEntries σ τ * τ.prob P) ≤
        σ.decorationMass P (entryDetourMap σ f τ) ((0 : Fin (σ.bound + 1)), true) := by
  classical
  set b : ℝ := ((DerivationCount.maxOffspring G : ℝ) + 1)⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 (by positivity)
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hc0 : 0 ≤ min κ 1 := le_min hκ.le zero_le_one
  have hA := fun {R : V} => le_decorationMass_entryDetourMap (σ := σ) (R := R) hPp hκ hfκ
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR ⟨q, hq, hqc⟩
    rw [Derivation.uses_node, Multiset.mem_cons] at hq
    rcases hq with rfl | hq
    · exact absurd hR hqc
    obtain ⟨o, -, ho⟩ := Multiset.mem_sum.1 hq
    have hm : G.mult R p o.1 ≠ 0 := Nat.pos_iff_ne_zero.1 (Fin.pos o.2)
    have hob : ¬ IsAcyclicBelow G o.1 := by
      intro hab
      refine hqc (hab q.1 ((mem_downClosure G _ _).2 ?_))
      exact fst_eq_or_reach_of_mem_uses (ch o.1 o.2) ho
    set j : σ.Label := ((0 : Fin (σ.bound + 1)), true) with hj
    -- the kept set and the restricted row
    have hcand : p ∈ σ.keptCandidates R j := by
      unfold keptCandidates
      rw [if_neg (fun h => h.1 hR), if_pos ⟨hR, rfl⟩]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, o.1, hm, hob⟩
    have hkept : σ.keptSet R j = σ.keptCandidates R j := by
      rw [keptSet_eq_ite_keptCandidates, if_pos ⟨p, hcand⟩]
    have hkeep : P R p ≤ keepRow (P R) (σ.keptSet R j) p := by
      rw [hkept]
      have hs : 0 < ∑ k ∈ σ.keptCandidates R j, P R k :=
        Finset.sum_pos (fun k _ => hPpos R k) ⟨p, hcand⟩
      have hs1 : ∑ k ∈ σ.keptCandidates R j, P R k ≤ 1 := by
        rw [← hPp.2 R]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ => hPp.1 R k
      unfold keepRow
      rw [if_pos hcand, if_neg hs.ne']
      exact le_div_self (hPp.1 R p) hs hs1
    -- the designation of `o`
    have hdes : some o ∈ σ.designations R j p :=
      σ.mem_designations_some.2 (Or.inl ⟨hR, rfl, hob⟩)
    have hcard : b ≤ (((σ.designations R j p).card : ℝ))⁻¹ := by
      rw [hb]
      refine inv_anti₀ (by exact_mod_cast (σ.designations_nonempty R j p).card_pos) ?_
      exact_mod_cast σ.card_designations_le R j p
    set ch' : ∀ S, Fin (G.mult R p S) → G.Derivation S := fun S i =>
      if forcedEntryCount σ R S ≠ 0 then f S (entryDetourMap σ f (ch S i))
      else entryDetourMap σ f (ch S i) with hch'
    set gc : (Σ S, Fin (G.mult R p S)) → ℝ := fun o' =>
      min κ 1 ^ (forcedEntries σ (ch o'.1 o'.2) + forcedEntryCount σ R o'.1) *
        (ch o'.1 o'.2).prob P with hgc
    have hgc0 : ∀ o', 0 ≤ gc o' := fun o' =>
      mul_nonneg (pow_nonneg hc0 _) (Derivation.prob_nonneg hPp.1 _)
    set Fo : (Σ S, Fin (G.mult R p S)) → ℝ := fun o' =>
      ∑ w, σ.occFactor R j (some o) o' w * σ.decorationMass P (ch' o'.1 o'.2) w with hFo
    have hspent : ∀ S, ((¬ IsAcyclicComponent G S ∧
        (((0 : Fin (σ.bound + 1)), false) : σ.Label).1.val = 0) ∨
        (IsAcyclicComponent G S ∧ (((0 : Fin (σ.bound + 1)), false) : σ.Label).2 = false)) := by
      intro S
      by_cases hS : IsAcyclicComponent G S
      · exact Or.inr ⟨hS, rfl⟩
      · exact Or.inl ⟨hS, rfl⟩
    -- a child with an entry window
    have hent : ∀ o' : Σ S, Fin (G.mult R p S),
        min κ 1 ^ (forcedEntries σ (ch o'.1 o'.2) + forcedEntryCount σ R o'.1) *
          (ch o'.1 o'.2).prob P ≤
        ∑ w, σ.entryFactor o'.1 w * σ.decorationMass P (ch' o'.1 o'.2) w := by
      intro o'
      rw [pow_add, mul_comm (min κ 1 ^ _) (min κ 1 ^ forcedEntryCount σ R o'.1), mul_assoc]
      exact le_sum_entryFactor_detour hκ hfκ (fun h => h.2 hR) _
        (mul_nonneg (pow_nonneg hc0 _) (Derivation.prob_nonneg hPp.1 _))
        (hA _ _ (hspent o'.1))
    -- every child other than `o`
    have hother : ∀ o' : Σ S, Fin (G.mult R p S), o' ≠ o → gc o' ≤ Fo o' := by
      intro o' ho'
      have hocc : ∀ w, σ.occFactor R j (some o) o' w = σ.entryFactor o'.1 w := by
        intro w
        unfold occFactor
        rw [if_pos hR, if_neg (fun h => ho' (Option.some_injective _ h.1).symm)]
      simp only [hFo, hocc]
      exact hent o'
    -- the designated child
    have hself : (if IsAcyclicComponent G o.1 then
        (b ^ Condensation.closureSize G o.1) else 1) * gc o ≤ Fo o := by
      by_cases hoa : IsAcyclicComponent G o.1
      · rw [if_pos hoa]
        have h0 : forcedEntryCount σ R o.1 = 0 := by
          unfold forcedEntryCount
          refine Finset.sum_eq_zero fun C _ => if_neg ?_
          rintro ⟨-, -, hC⟩
          exact CensusShape.not_isAcyclicComponent_of_mem_cycComponents C.2 hC hoa
        have hocc : ∀ w, σ.occFactor R j (some o) o w = labelWindow true 0 1 w := by
          intro w
          unfold occFactor
          rw [if_pos hR, if_pos ⟨rfl, hoa⟩]
        simp only [hFo, hocc, hgc, h0, add_zero, hch', ne_eq, not_true_eq_false, if_false]
        rw [sum_labelWindow_zero_one_mul]
        simpa only [mul_assoc] using ih o.1 o.2 hoa ⟨q, ho, hqc⟩
      · rw [if_neg hoa, one_mul]
        have hocc : ∀ w, σ.occFactor R j (some o) o w = σ.entryFactor o.1 w := by
          intro w
          unfold occFactor
          rw [if_pos hR, if_neg (fun h => hoa h.2)]
        simp only [hFo, hocc]
        exact hent o
    -- the height factor
    have hheight : b ^ Condensation.closureSize G R ≤
        b * (if IsAcyclicComponent G o.1 then (b ^ Condensation.closureSize G o.1) else 1)
            := by
      split_ifs with hoa
      · have hlt : Condensation.closureSize G o.1 < Condensation.closureSize G R :=
          Condensation.closureSize_lt_of_strictlyBelow G
            ⟨Relation.TransGen.single ⟨p, hm⟩,
              Skeleton.not_mem_component_of_mult_ne_zero_of_isAcyclicComponent G hR hm⟩
        rw [← pow_succ']
        exact pow_le_pow_of_le_one hb0.le hb1 hlt
      · rw [mul_one]
        exact (pow_le_pow_of_le_one hb0.le hb1 (Condensation.closureSize_pos G R)).trans
          (le_of_eq (pow_one b))
    -- assemble
    have hβ0 : 0 ≤ (if IsAcyclicComponent G o.1 then (b ^ Condensation.closureSize G o.1) else
        1)
        :=
      by split_ifs <;> positivity
    have hprod : (if IsAcyclicComponent G o.1 then (b ^ Condensation.closureSize G o.1) else
        1) *
        ∏ o', gc o' ≤ ∏ o', Fo o' := by
      rw [← Finset.mul_prod_erase Finset.univ gc (Finset.mem_univ o),
        ← Finset.mul_prod_erase Finset.univ Fo (Finset.mem_univ o), ← mul_assoc]
      exact mul_le_mul hself (Finset.prod_le_prod (fun o' _ => hgc0 o')
        fun o' ho' => hother o' (Finset.ne_of_mem_erase ho'))
        (Finset.prod_nonneg fun o' _ => hgc0 o') ((mul_nonneg hβ0 (hgc0 o)).trans hself)
    have hterm : ∀ d ∈ σ.designations R j p, 0 ≤ ∏ o' : Σ S, Fin (G.mult R p S),
        ∑ w, σ.occFactor R j d o' w * σ.decorationMass P (ch' o'.1 o'.2) w := fun d _ =>
      Finset.prod_nonneg fun o' _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (σ.occFactor_nonneg _ _ _ _ _) (decorationMass_nonneg hPp.1 _ _)
    have hsingle := Finset.single_le_sum hterm hdes
    change _ ≤ σ.decorationMass P (Derivation.node p ch') j
    rw [decorationMass_node_eq_keepRow_mul, forcedEntries_node, Derivation.prob_node,
      ← Finset.prod_pow_eq_pow_sum]
    have hFo0 : 0 ≤ ∏ o', Fo o' := hterm _ hdes
    calc _ = P R p * (b ^ Condensation.closureSize G R * ∏ o', gc o') := by
          rw [hgc]; simp only [Finset.prod_mul_distrib]; ring
      _ ≤ P R p * (b * ((if IsAcyclicComponent G o.1 then (b ^ Condensation.closureSize G o.1)
            else 1) * ∏ o', gc o')) := by
          refine mul_le_mul_of_nonneg_left ?_ (hPp.1 R p)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hheight (Finset.prod_nonneg fun o' _ => hgc0 o')
      _ ≤ keepRow (P R) (σ.keptSet R j) p * ((((σ.designations R j p).card : ℝ))⁻¹ *
            ∏ o', Fo o') :=
          mul_le_mul hkeep (mul_le_mul hcard hprod (mul_nonneg hβ0
            (Finset.prod_nonneg fun o' _ => hgc0 o')) (inv_nonneg.2 (Nat.cast_nonneg _)))
            (mul_nonneg hb0.le (mul_nonneg hβ0 (Finset.prod_nonneg fun o' _ => hgc0 o')))
            (keepRow_nonneg (hPp.1 R) _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsingle
            (inv_nonneg.2 (Nat.cast_nonneg _))) (keepRow_nonneg (hPp.1 R) _ _)

/-! ### From point masses to critical orders -/

/-- **A law dominating the base through an injective map has at least its critical order.** For
a proper, strictly positive, subcritical `P` and a finite law `μ` on the derivations from `s`: if,
off a finite set of derivations, a map `φ` is injective and `a · P(τ) ≤ μ{φ τ}` for a constant
`a > 0`, then the critical order of the base law is at most that of `μ`. -/
theorem lawCriticalOrder_derivationMeasure_le_of_le (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    {μ : Measure (G.Derivation s)} [IsFiniteMeasure μ] {φ : G.Derivation s → G.Derivation s}
    {S : Set (G.Derivation s)} (hS : S.Finite) (hφ : Set.InjOn φ Sᶜ) {a : ℝ} (ha : 0 < a)
    (hle : ∀ τ ∉ S, ENNReal.ofReal (a * τ.prob P) ≤ μ {φ τ}) :
    StageClock.lawCriticalOrder (G.derivationMeasure P hPp s) ≤
      StageClock.lawCriticalOrder μ := by
  have := isProbabilityMeasure_derivationMeasure hPp hPsub s
  refine StageClock.lawCriticalOrder_le_of_le_mul_of_injOn hS
    (fun τ _ => measure_ne_top _ _) hφ (ENNReal.ofReal_pos.2 ha).ne' (fun τ hτ => ?_) ?_
  · rw [RootConditioning.derivationMeasure_singleton G hPp hPsub, ← ENNReal.ofReal_mul ha.le]
    exact hle τ hτ
  · intro β hβ hμ
    by_cases hinf : Infinite (G.Derivation s)
    · exact absurd (StageClock.tsum_rpow_eq_top_of_nonpos μ hβ) hμ
    · have : Finite (G.Derivation s) := not_infinite_iff_finite.1 hinf
      have := Fintype.ofFinite (G.Derivation s)
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun τ _ => ENNReal.rpow_ne_top_of_ne_zero
        (derivationMeasure_singleton_ne_zero G hPp hPpos hPsub τ) (measure_ne_top _ _)

/-- **The forced point mass at an acyclic start** is the decoration sum at `(0, switch)`. Here `P`
is proper and subcritical. -/
theorem forcedLaw_singleton_of_isAcyclicComponent (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (hs : IsAcyclicComponent G s) (τ : G.Derivation s) :
    σ.forcedLaw P hPp s {τ} =
      ENNReal.ofReal (σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), σ.switch)) := by
  rw [forcedLaw_singleton_eq_decorationMass hPp hPsub,
    ← sum_labelWindow_zero_one_mul (σ := σ) σ.switch (fun w => σ.decorationMass P τ w),
    ENNReal.ofReal_sum_of_nonneg fun w _ =>
      mul_nonneg (labelWindow_nonneg _ _ _ _) (decorationMass_nonneg hPp.1 _ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [startLaw, if_pos hs, ENNReal.ofReal_mul (labelWindow_nonneg _ _ _ _)]

end DecoratedSkeleton

open DecoratedSkeleton Skeleton in
/-- **Bounded entries never lower the critical order.** For a proper, strictly positive,
subcritical law `P`, a start `s`, any setting `σ` and a bound `K` on the entries of every
derivation from `s` into every forced component (`EntriesAtMost σ s K`), the critical order of the
base law `G.derivationMeasure P hPp s` is at most that of the forced law `σ.forcedLaw P hPp s`.
The detour map (`DecoratedSkeleton.entryDetourMap`) hangs fixed laps through an exit rule above
every forced entry; it is injective and the forced mass of the image is at least a constant times
`P(τ)`. -/
theorem lawCriticalOrder_derivationMeasure_le_forcedLaw {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (σ : DecoratedSkeleton G) (K : ℕ)
    (hK : EntriesAtMost σ s K) :
    StageClock.lawCriticalOrder (G.derivationMeasure P hPp s) ≤
      StageClock.lawCriticalOrder (σ.forcedLaw P hPp s) := by
  classical
  have := isProbabilityMeasure_forcedLaw (σ := σ) hPp s (isSubcriticalLaw_rows hPp hPsub)
  have hex : ∀ S, ∃ f : G.Derivation S → G.Derivation S, Function.Injective f ∧
      ∃ κ : ℝ, 0 < κ ∧ (¬ Condensation.IsAcyclicComponent G S → ∀ x : G.Derivation S,
        κ * σ.decorationMass P x ((0 : Fin (σ.bound + 1)), false) ≤
          ∑ w, σ.entryFactor S w * σ.decorationMass P (f x) w) := by
    intro S
    by_cases hS : Condensation.IsAcyclicComponent G S
    · exact ⟨id, Function.injective_id, 1, one_pos, fun h => absurd hS h⟩
    · obtain ⟨f, hf, κ, hκ, hle⟩ := exists_entryDetour (σ := σ) hPp hPpos hPsub hS
      exact ⟨f, hf, κ, hκ, fun _ => hle⟩
  choose f hf κ hκ hfκ using hex
  have : Nonempty V := ⟨s⟩
  obtain ⟨S₀, hS₀⟩ := Finite.exists_min κ
  set κ₀ := κ S₀ with hκ₀
  have hfκ₀ : ∀ S, ¬ Condensation.IsAcyclicComponent G S → ∀ x : G.Derivation S,
      κ₀ * σ.decorationMass P x ((0 : Fin (σ.bound + 1)), false) ≤
        ∑ w, σ.entryFactor S w * σ.decorationMass P (f S x) w := fun S hS x =>
    (mul_le_mul_of_nonneg_right (hS₀ S) (decorationMass_nonneg hPp.1 _ _)).trans (hfκ S hS x)
  set c := min κ₀ 1 with hc
  have hc0 : 0 < c := lt_min (hκ S₀) one_pos
  set N := Fintype.card G.CycComponent * K with hN
  have hcN : ∀ τ : G.Derivation s, c ^ N * τ.prob P ≤ c ^ forcedEntries σ τ * τ.prob P :=
    fun τ => mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0.le (min_le_right _ _)
      (forcedEntries_le hK τ)) (Derivation.prob_nonneg hPp.1 _)
  have hA := fun {R : V} => le_decorationMass_entryDetourMap (σ := σ) (R := R) hPp (hκ S₀) hfκ₀
  have hΦ := entryDetourMap_injective (σ := σ) (R := s) hf
  by_cases hs : Condensation.IsAcyclicComponent G s
  · by_cases hsw : σ.switch = true
    · -- the reach bit at an acyclic start
      set b : ℝ := ((DerivationCount.maxOffspring G : ℝ) + 1)⁻¹ with hb
      have hb0 : 0 < b := inv_pos.2 (by positivity)
      refine lawCriticalOrder_derivationMeasure_le_of_le hPp hPpos hPsub
        (finite_setOf_forall_uses_isAcyclicComponent s) hΦ.injOn
        (a := b ^ Condensation.closureSize G s * c ^ N) (by positivity) fun τ hτ => ?_
      have hτ' : ∃ q ∈ τ.uses, ¬ Condensation.IsAcyclicComponent G q.1 := by
        by_contra h
        push Not at h
        exact hτ h
      rw [forcedLaw_singleton_of_isAcyclicComponent hPp hPsub hs, hsw]
      refine ENNReal.ofReal_le_ofReal ?_
      calc b ^ Condensation.closureSize G s * c ^ N * τ.prob P
          = b ^ Condensation.closureSize G s * (c ^ N * τ.prob P) := mul_assoc _ _ _
        _ ≤ b ^ Condensation.closureSize G s * (c ^ forcedEntries σ τ * τ.prob P) :=
            mul_le_mul_of_nonneg_left (hcN τ) (by positivity)
        _ ≤ _ := le_decorationMass_entryDetourMap_bit hPp hPpos (hκ S₀) hfκ₀ τ hs hτ'
    · -- no bit at an acyclic start
      have hsw' : σ.switch = false := by simpa using hsw
      refine lawCriticalOrder_derivationMeasure_le_of_le hPp hPpos hPsub Set.finite_empty
        hΦ.injOn (a := c ^ N) (by positivity) fun τ _ => ?_
      rw [forcedLaw_singleton_of_isAcyclicComponent hPp hPsub hs, hsw']
      exact ENNReal.ofReal_le_ofReal ((hcN τ).trans (hA τ _ (Or.inr ⟨hs, rfl⟩)))
  · -- a cyclic start draws its count from its entry window
    refine lawCriticalOrder_derivationMeasure_le_of_le hPp hPpos hPsub Set.finite_empty
      ((hf s).comp hΦ).injOn (a := κ₀ * c ^ N) (mul_pos (hκ S₀) (by positivity))
      fun τ _ => ?_
    rw [← ofReal_sum_entryFactor_mul_decorationMass hPp hPsub hs]
    refine ENNReal.ofReal_le_ofReal ?_
    calc κ₀ * c ^ N * τ.prob P = κ₀ * (c ^ N * τ.prob P) := mul_assoc _ _ _
      _ ≤ κ₀ * σ.decorationMass P (entryDetourMap σ f τ) ((0 : Fin (σ.bound + 1)), false) :=
          mul_le_mul_of_nonneg_left ((hcN τ).trans (hA τ _ (Or.inl ⟨hs, rfl⟩))) (hκ S₀).le
      _ ≤ _ := hfκ₀ s hs _

end Laps

end PricedGrammars

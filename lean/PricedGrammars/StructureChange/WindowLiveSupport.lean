/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeTargetReading
public import PricedGrammars.StructureChange.WindowAtOwnOdds
import PricedGrammars.Pricing.SizeTargetLiveSupport

/-!
# The window at the caller's own odds, carried back from the live support

Let `ω ≥ 0` be a weight table on a grammar `G` with start `s`, and `G_ω` its live preconditioned
support (`Skeleton.liveTableSkeleton`). Price `G_ω` at an admissible charge `γ` and a share
vector `m` whose pricing output is the size-tilt rows of the live table at `x`, and take the
window regular mixture of `PricedGrammars.StructureChange.WindowAtOwnOdds` on `G_ω`. This
module carries that law back to the derivations of `G`: pushed forward by the forgetting of `G_ω`,
it gives every derivation `τ` of `G` from `s` with `a ≤ |τ| ≤ b` the mass `Π_τ ω / W_[a,b]`, with
`W_[a,b]` the table's own mass of the window on `G`, and every other derivation `0`.

## Main results

* `Skeleton.regularMixture_windowedNodeCounter_liveTable` — under the hypotheses above, with
  `b < J` and a derivation of positive weight in the window: the forgetting of the restriction
  along the support of the live weight is injective, keeps the node count and the weight, has
  image the derivations of positive weight, and pushes the window law forward to the masses
  `Π_τ ω / W_[a,b]` on the window and `0` elsewhere.

## Modeling decisions

* The pricing is on `G_ω`, where the live table is strictly positive; `G` itself may carry
  productions of weight zero and rules from which no derivation finishes. `G_ω` is taken formed
  (the proof `hk` that the start derives within the support of the live weight).
  Admissibility of `G_ω` at `γ` is a hypothesis.
* The two proof arguments of the regular mixture (the formation of the live part of the rooted
  labelled copy and the properness of its named law) are hypotheses: the measure does not depend
  on them, and `Skeleton.regularMixture_windowedNodeCounter_theory` supplies them.
* The push-forward is `MeasureTheory.Measure.map` along the forgetting, compared on singletons of
  the discrete derivation type.

## Scope

* The window lies below the cap (`b < J`) and must hold a derivation of positive weight; these are
  the hypotheses of the window law on `G_ω`.
* That a share vector pricing the size-tilt rows exists for given `x` is not proved here.
* The grammar is over `V : Type`.

## Tags

regular mixture, size window, live support, forgetting, push-forward
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open LabeledCopy DerivationLaw BranchingGap

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The window law on the live support, carried back to `G`**: at a formed live support, the
forgetting of the live support is an injective, size- and weight-keeping map onto the derivations of
positive weight, and it pushes the window law forward to the masses `Π_τ ω / W_[a,b]` on the window
and `0` elsewhere. Here `ω` is nonnegative, the live support is admissible from its start at the
charge `γ`, and `m` is a share vector of it whose pricing output is the size tilt at `x` of the
weights `ω` read on the live support. Also `b` is below the cap `J` of the node counter, and some
derivation of positive weight has size in `[a,b]`. -/
theorem regularMixture_windowedNodeCounter_liveTable (G : Skeleton V) (s : V)
    (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s)
    (γ m : (G.liveTableSkeleton ω s hk).ProdFun)
    (hadm : (G.liveTableSkeleton ω s hk).IsAdmissibleGrammar (G.liveTableStart ω s hk) γ)
    (hm : (G.liveTableSkeleton ω s hk).IsShareVector m) (x : ℝ)
    (hchart : (G.liveTableSkeleton ω s hk).chart γ m =
      (G.liveTableSkeleton ω s hk).sizeTiltRows (G.liveTableRead ω ω s hk) x)
    (J : ℕ) [NeZero J] (a b : ℕ) (hbJ : b < J)
    (hW : ∃ τ : G.Derivation s, a ≤ nodeCount τ ∧ nodeCount τ ≤ b ∧ 0 < τ.prob ω) :
    ∃ ι : (G.liveTableSkeleton ω s hk).Derivation (G.liveTableStart ω s hk) → G.Derivation s,
      Function.Injective ι ∧
      (∀ t, (G.restrictToKeptCoarsening (G.supportMask (G.liveTableWeight ω)) s hk).forget
          (G.liveTableStart ω s hk) t = ι t) ∧
      (∀ t, nodeCount (ι t) = nodeCount t ∧ (ι t).prob ω = t.prob (G.liveTableRead ω ω s hk)) ∧
      Set.range ι = {τ | 0 < τ.prob ω} ∧
      ∀ (hr : (rootedCopy (G.liveTableSkeleton ω s hk) (fun _ => Fin J)
            (G.liveTableStart ω s hk)).IsMaskProductive
          ((rootedCopy (G.liveTableSkeleton ω s hk) (fun _ => Fin J)
            (G.liveTableStart ω s hk)).supportMask
            (rootTable (G.liveTableSkeleton ω s hk) (fun _ => Fin J) (G.liveTableStart ω s hk)
              (((G.liveTableSkeleton ω s hk).windowedNodeCounter J a b).startLaw
                (G.liveTableStart ω s hk) ((G.liveTableSkeleton ω s hk).chart γ m)
                (windowSizeFactor J a b x))
              (((G.liveTableSkeleton ω s hk).windowedNodeCounter J a b).conditionalTable
                ((G.liveTableSkeleton ω s hk).chart γ m)))) none)
        (hQ : (livePart (G.liveTableSkeleton ω s hk) (fun _ => Fin J) (G.liveTableStart ω s hk)
            (rootTable (G.liveTableSkeleton ω s hk) (fun _ => Fin J) (G.liveTableStart ω s hk)
              (((G.liveTableSkeleton ω s hk).windowedNodeCounter J a b).startLaw
                (G.liveTableStart ω s hk) ((G.liveTableSkeleton ω s hk).chart γ m)
                (windowSizeFactor J a b x))
              (((G.liveTableSkeleton ω s hk).windowedNodeCounter J a b).conditionalTable
                ((G.liveTableSkeleton ω s hk).chart γ m))) hr).IsProperLaw
          (liveRows (G.liveTableSkeleton ω s hk) (fun _ => Fin J) (G.liveTableStart ω s hk)
            (rootTable (G.liveTableSkeleton ω s hk) (fun _ => Fin J) (G.liveTableStart ω s hk)
              (((G.liveTableSkeleton ω s hk).windowedNodeCounter J a b).startLaw
                (G.liveTableStart ω s hk) ((G.liveTableSkeleton ω s hk).chart γ m)
                (windowSizeFactor J a b x))
              (((G.liveTableSkeleton ω s hk).windowedNodeCounter J a b).conditionalTable
                ((G.liveTableSkeleton ω s hk).chart γ m))) hr)),
        ∀ τ : G.Derivation s,
          Measure.map ι (((G.liveTableSkeleton ω s hk).windowedNodeCounter J a b).regularMixture
              (windowSizeFactor J a b x) ((G.liveTableSkeleton ω s hk).chart γ m)
              (G.liveTableStart ω s hk) hr hQ) {τ} =
            if a ≤ nodeCount τ ∧ nodeCount τ ≤ b then
              ENNReal.ofReal (τ.prob ω) / G.windowTableSum s ω Set.univ a b
            else 0 := by
  obtain ⟨ι, hinj, hforget, hw, hrange⟩ : ∃ ι : (G.liveTableSkeleton ω s hk).Derivation
      (G.liveTableStart ω s hk) → G.Derivation s, _ :=
    liveTable_forget_theory hω s hk (G.liveTableStart ω s hk)
  refine ⟨ι, hinj, hforget, hw, hrange, fun hr hQ τ => ?_⟩
  have hW' : ∃ t : (G.liveTableSkeleton ω s hk).Derivation (G.liveTableStart ω s hk),
      a ≤ nodeCount t ∧ nodeCount t ≤ b ∧ 0 < t.prob (G.liveTableRead ω ω s hk) := by
    obtain ⟨τ, ha, hb, hτ⟩ := hW
    have hτr : τ ∈ Set.range ι := hrange ▸ hτ
    obtain ⟨t, rfl⟩ := hτr
    exact ⟨t, (hw t).1 ▸ ha, (hw t).1 ▸ hb, (hw t).2 ▸ hτ⟩
  obtain ⟨-, hr', hQ', -, hmass, -⟩ := regularMixture_windowedNodeCounter_theory
    (G.liveTableSkeleton ω s hk) (G.liveTableStart ω s hk) γ m hadm hm
    (G.liveTableRead ω ω s hk) x hchart J a b hbJ hW'
  have hWsum : (G.liveTableSkeleton ω s hk).windowTableSum (G.liveTableStart ω s hk)
      (G.liveTableRead ω ω s hk) Set.univ a b = G.windowTableSum s ω Set.univ a b := by
    have key := tsum_liveTableSkeleton_of_treeTotal_ne_zero hω s hk
      (G.liveTableStart ω s hk) (fun n => if a ≤ n ∧ n ≤ b then 1 else 0)
    have e1 : (G.liveTableSkeleton ω s hk).windowTableSum (G.liveTableStart ω s hk)
        (G.liveTableRead ω ω s hk) Set.univ a b = ∑' t : (G.liveTableSkeleton ω s hk).Derivation
          (G.liveTableStart ω s hk), (if a ≤ nodeCount t ∧ nodeCount t ≤ b then 1 else 0) *
            ENNReal.ofReal (t.prob (G.liveTableRead ω ω s hk)) := by
      unfold windowTableSum
      exact tsum_congr fun t => by
        by_cases h : a ≤ nodeCount t ∧ nodeCount t ≤ b <;> simp [h]
    have e2 : G.windowTableSum s ω Set.univ a b = ∑' τ : G.Derivation s,
        (if a ≤ nodeCount τ ∧ nodeCount τ ≤ b then 1 else 0) * ENNReal.ofReal (τ.prob ω) := by
      unfold windowTableSum
      exact tsum_congr fun τ => by
        by_cases h : a ≤ nodeCount τ ∧ nodeCount τ ≤ b <;> simp [h]
    rw [e1, e2]
    exact key
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  by_cases hτ : τ ∈ Set.range ι
  · obtain ⟨t, rfl⟩ := hτ
    rw [show ι ⁻¹' {ι t} = {t} from Set.ext fun u => ⟨fun h => hinj h, fun h => h ▸ rfl⟩,
      hmass t, hWsum]
    have h1 : nodeCount (ι t) = nodeCount t := (hw t).1
    have h2 : (ι t).prob ω = t.prob (G.liveTableRead ω ω s hk) := (hw t).2
    rw [h1, h2]
  · have h0 : ι ⁻¹' {τ} = ∅ := Set.eq_empty_of_forall_notMem fun u hu => hτ ⟨u, hu⟩
    have hp : τ.prob ω = 0 := le_antisymm
      (not_lt.1 fun h => hτ (hrange ▸ h)) (Derivation.prob_nonneg hω τ)
    rw [h0, measure_empty, hp, ENNReal.ofReal_zero, ENNReal.zero_div, ite_self]

end Skeleton

end PricedGrammars

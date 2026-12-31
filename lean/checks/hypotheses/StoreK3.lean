import StoreT0
import Store13
import StoreN
import StoreA2
import StoreA1
import StoreA3
import StoreA5
import StoreA4
import StoreA6
import StoreA8
import StoreB1
import StoreA7
import StoreB2
import StoreB3
import StoreB6
import StoreB7
import StoreB8
import StoreB4
import StoreB5
import StoreC1
import StoreC2
import StoreC3
import StoreC4
import StoreE1
import StoreE2
import StoreE3
import StoreE4
import StoreE5
import StoreD1
import StoreD2
import StoreF1
import StoreF2
import StoreF3
import StoreG1
import StoreG2
import StoreH1
import StoreH2
/- StoreK3.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.K3
noncomputable section
theorem acyc {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (rk : V → ℕ) (h : ∀ a b, Condensation.Refs G a b → rk b < rk a)
    (R : V) : Condensation.IsAcyclicComponent G R := by
  have t : ∀ a b, Condensation.ReachByStep G a b → rk b < rk a := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact lt_trans (h _ _ h2) ih
  refine ⟨?_, fun hr => lt_irrefl _ (h _ _ hr)⟩
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact h1
    · exact absurd (lt_trans (t _ _ h1) (t _ _ h2)) (lt_irrefl _)
  · exact Or.inl

theorem haltAc (U : Unit) : Condensation.IsAcyclicComponent halt U :=
  acyc halt (fun _ => 0) (fun a b ⟨_, hp⟩ => absurd rfl hp) U

theorem tGac (U : Fin 2) : Condensation.IsAcyclicComponent B2.tG U :=
  acyc B2.tG (fun R => if R = 0 then 1 else 0) (fun a b ⟨_, hp⟩ => by
    have : a = 0 ∧ b = 1 := by
      by_contra hn
      exact hp (if_neg hn)
    obtain ⟨rfl, rfl⟩ := this
    decide) U

local instance psub (x : B2.sy.ProductRule () () B2.sy_r) : Subsingleton ((B2.sy.product () () B2.sy_r).Production x) := by
  have h : Subsingleton (B2.sy.pairGraph.Production x.1) := by
    refine ⟨fun a b => ?_⟩
    unfold Synchronization.pairGraph at a b
    exact Subsingleton.elim (α := _) a b
  exact ⟨fun a b => Subtype.ext (h.elim _ _)⟩

theorem pflat : (B2.sy.product () () B2.sy_r).Productive :=
  B1.flat_prod fun _ _ _ => by
    simp [Synchronization.product, Synchronization.pairGraph, restrictToKept]

theorem p94 : (B2.sy.product () () B2.sy_r).chart (fun _ _ => 1) (fun _ _ => 1)
    = B2.sy.expertRows () () B2.sy_r (halt.chart B1.o B1.o) (halt.chart B1.o B1.o) := by
  have h1 := (ChargedChartBijection.chart_mem pflat (charge_one _) (share_one _)).1
  have h2 := B2.sy_safe.1
  funext x p
  have a := h1.2 x
  have b := h2.2 x
  rw [Fintype.sum_subsingleton _ p] at a b
  rw [a, b]

theorem exitH (R) (p : (BlockLift.liftGraph halt ∅).Production R) : Condensation.IsExit (BlockLift.liftGraph halt ∅) R p := by
  rintro ⟨S, _, hS⟩
  cases p with
  | inl q => exact hS rfl
  | inr b => exact absurd b.2 (by simp [BlockLift.blocksAt])

theorem fp24 : B2.tG.IsNonnegFixedPoint (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ => by simp [Skeleton.chargedPhiAtShares]⟩

def Q80 := mixedGrouping.carriedLaw (mixed.chart T0.mixedChargeUp mixedShares)
def m80 := mixedGrouping.graph.chartInv (fun _ _ => 1) Q80

theorem h80 : mixedGrouping.graph.IsShareVector m80 ∧ mixedGrouping.graph.chart (fun _ _ => 1) m80 = Q80 := by
  have c := ChargedChartBijection.chart_mem (mixed_admissible T0.mixedChargeUp_pos).productive T0.mixedChargeUp_pos mixedShares_isShareVector
  have p := mixedGrouping.isProperLaw_carriedLaw c.1 (mixedGrouping.groupedMass_pos c.2.1).ne'
  have q := mixedGrouping.isPositiveLaw_carriedLaw c.2.1
  have r := mixedGrouping.isSubcriticalLaw_carriedLaw c.1 c.2.1 c.2.2
  exact ⟨ChargedChartBijection.isShareVector_chartInv (charge_one _) p q r, ChargedChartBijection.chart_chartInv (charge_one _) p q r⟩

theorem dl : PricedGrammars.DepthLimitWitness.graph.IsAdmissibleGrammar PUnit.unit
    ((PricedGrammars.ComponentSpreadWitness.family.family Unit).charge PricedGrammars.DepthLimitWitness.graph) :=
  PricedGrammars.DepthLimitWitness.graph_isAdmissibleGrammar (PricedGrammars.ComponentSpreadWitness.charge_pos _)

theorem ng : ¬ mixedGrouping.IsGrouped 0 2 := by
  unfold Skeleton.Grouping.IsGrouped Skeleton.Grouping.memberSet mixedGrouping
  decide

theorem nr1 : ¬ B1.chG.IsMaskRefused (fun _ => Finset.univ) () := fun ⟨R, _, h⟩ =>
  h (.step (show B1.chG.Production () from (1 : Fin 2)) (Finset.mem_univ _) fun _ hT => absurd rfl hT)

theorem mp90 : (BlockLift.liftGraph B1.chG PricedGrammars.SelfInlineWitness.chainSite.blocks).IsMaskProductive
    (↑PricedGrammars.SelfInlineWitness.chainSite.keptSet) () :=
  .step (Sum.inl (show B1.chG.Production () from (1 : Fin 2))) (by
    classical
    refine (Finset.mem_filter (s := Finset.univ)).2 ⟨Finset.mem_univ _, fun h => ?_⟩
    have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact absurd (Sum.inl.inj this) (show ¬ ((1 : Fin 2) = 0) by decide)) fun _ hT => absurd rfl hT

theorem iA0 : 0 < ∑ k ∈ B4.aut2.accepting, B4.aut2.evalProb (T0.two.chart B4.oo B4.oo) () k := by
  rw [B4.acc_sum]; norm_num

theorem iA1 : ∑ k ∈ B4.aut2.accepting, B4.aut2.evalProb (T0.two.chart B4.oo B4.oo) () k < 1 := by
  rw [B4.acc_sum]; norm_num

theorem wst : ∃ q, 0 < (Skeleton.FiniteMachineWeighting.ofAutomaton (PricedGrammars.Book.ChapterVII.windowCounter halt 2 2 2)).start q := by
  refine ⟨1, ?_⟩
  simp [Skeleton.FiniteMachineWeighting.ofAutomaton, PricedGrammars.Book.ChapterVII.windowCounter]
  rw [if_pos (by decide)]
  exact one_pos

end
end HY.Store.K3

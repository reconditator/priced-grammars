/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
import PricedGrammars.Pricing

open PricedGrammars

/-- `S → a | ⟨S⟩⟨S⟩`: the production `false` is `a` (no references), `true` is `⟨S⟩⟨S⟩`. -/
def S : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 2 else 0
  cost _ _ := 0            -- the step-charge surcharge; the general theory never reads it
  cost_nonneg _ _ := le_rfl

theorem S_productive : S.Productive := fun _ =>
  Skeleton.IsProductive.step false fun _ h => (h rfl).elim

example : Set.BijOn (S.chart S.unitCharge) {m | S.IsShareVector m}
    {Q | S.IsProperLaw Q ∧ S.IsPositiveLaw Q ∧ S.IsSubcriticalLaw Q} :=
  (ChargedChartBijection.chart_bijection S S_productive S.unitCharge
    (fun _ _ => one_pos)).1

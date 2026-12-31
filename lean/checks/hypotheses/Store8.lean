import Store7
/- Store8.lean -- eighth part: values that exist beside every grammar.  The grammar on any set of rules in which every rule has one production
   and that production stops (`haltOn`); one-rule cases of it; a cost family, measures, matrices, sequences. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section
/-- every rule has one production, which stops -/
@[reducible] def haltOn (V : Type*) [Fintype V] : Skeleton V where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := ⟨()⟩
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
@[reducible] def halt : Skeleton Unit := haltOn Unit
section
variable (V : Type*) [Fintype V]
theorem haltOn_productive : (haltOn V).Productive := fun _ => .step () fun _ h => absurd rfl h
theorem haltOn_isProductive (R : V) : (haltOn V).IsProductive R := haltOn_productive V R
def haltOnRows : (haltOn V).ProdFun := fun _ _ => 1
theorem haltOnRows_proper : (haltOn V).IsProperLaw (haltOnRows V) := ⟨fun _ _ => zero_le_one, fun _ => by simp [haltOnRows]⟩
theorem haltOnRows_positive : (haltOn V).IsPositiveLaw (haltOnRows V) := fun _ _ => one_pos
theorem haltOn_mean (Q : (haltOn V).ProdFun) : (haltOn V).meanMatrix Q = 0 := by
  ext R S; rw [Skeleton.meanMatrix_apply]; simp
end
theorem halt_preconditioned : halt.IsPreconditioned () := fun R => by cases R; exact CountFlow.UsedReaches.refl
theorem halt_admissible {γ : halt.ProdFun} (h : halt.IsPositiveCharge γ) : halt.IsAdmissibleGrammar () γ :=
  ⟨halt_preconditioned, haltOn_productive Unit, h.isActiveCharge ()⟩
def haltPriced : halt.PricedGrammar := priced halt (haltOn_productive Unit) (charge_one halt) (share_one halt)
theorem halt_output (P : halt.PricedGrammar) (R : Unit) (p : halt.Production R) : P.output R p = 1 := by
  have h := P.output_isProperLaw.2 R
  cases p; simpa using h
def haltRows : halt.ProdFun := haltPriced.output
theorem haltRows_eq : haltRows = fun _ _ => 1 := by funext R p; exact halt_output _ _ _
theorem haltRows_proper : halt.IsProperLaw haltRows := haltPriced.output_isProperLaw
theorem haltRows_positive : halt.IsPositiveLaw haltRows := haltPriced.output_pos
theorem haltRows_subcritical : halt.IsSubcriticalLaw haltRows := haltPriced.isSubcriticalLaw_output
theorem haltRows_safe : halt.IsSafeLaw haltRows := ⟨haltRows_proper, haltRows_positive, haltRows_subcritical⟩
theorem haltRows_drawn : halt.IsDrawnRows haltRows := priced_drawn halt haltPriced
def haltTree : halt.Derivation () := .node () fun _ i => i.elim0
theorem halt_acyclic (R : Unit) : IsAcyclicComponent halt R := by
  refine ⟨?_, fun ⟨p, hp⟩ => hp rfl⟩
  ext S; simp [component]
theorem halt_acyclicBelow (R : Unit) : IsAcyclicBelow halt R := fun S _ => halt_acyclic S

/-- any productive grammar at charge one and equal shares -/
def pricedOne {V : Type*} [Fintype V] (G : Skeleton V) (h : G.Productive) : G.PricedGrammar := priced G h (charge_one G) (share_one G)

/-- the countable grammar in which every rule stops at once -/
@[reducible] def haltC (V : Type*) : CountableSkeleton V where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := ⟨()⟩
  mult _ _ := 0
theorem haltC_productive (V : Type*) (R : V) : (haltC V).IsProductive R := .step () fun S h => absurd rfl h

/-- the step charge on every type of rules -/
def stepAll : UniformCostFamily := UniformCostFamily.step
end
end HY.Store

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
/- StoreH1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.H1
noncomputable section
abbrev oo : halt.ProdFun := fun _ _ => 1
theorem c1 : Condensation.component halt () = {()} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun _ _ => rfl⟩
theorem rm : ∀ R : (Set.univ : Set Unit), haltK.rowMass (haltK.pricingOutput haltKCharge haltKShares C4.hks) Set.univ (R : Unit) = 1 := E1.hrmU
theorem rm1 : ∀ R : ({()} : Set Unit), haltK.rowMass (haltK.pricingOutput haltKCharge haltKShares C4.hks) {()} (R : Unit) = 1 := by
  have h : ({()} : Set Unit) = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  rw [h]; exact rm
theorem ry (hne) : (haltK.inlineOnto Set.univ hne).IsSolvedCharge (haltK.inlineOntoCharge haltKCharge Set.univ)
    (haltK.reducedProfile haltKCharge haltKShares C4.hks Set.univ) (fun S => C4.hks S) :=
  (CountableSkeleton.isSolvedPair_reducedProfile Set.univ haltKCharge_pos haltKShares_profile haltK_lfp hne rm).1.solved
theorem gr (R : Unit) : (haltK.meanMatrix haltKLaw.rows).green () R ≠ 0 := by
  intro h
  have h0 := (ENNReal.tsum_eq_zero.1 h) 0
  simp [Matrix.one_apply] at h0
theorem hfe : haltK.HasFiniteExpectedCharge haltKCharge haltKLaw.rows := haltKLaw_mem.2
def fc (_ : Unit × Unit) (_ : ℕ) : Option (ℕ × ℕ) := none
theorem fcc : Computable₂ fc := (Computable.const (none : Option (ℕ × ℕ)) : Computable fun _ : (Unit × Unit) × ℕ => (none : Option (ℕ × ℕ)))
theorem m0 : halt.ruleMass (halt.expectedCountsUnder (0 : Measure (halt.Derivation ()))) () = 0 := by
  simp [Skeleton.ruleMass, Skeleton.expectedCountsUnder]
def wa : WeightedAutomaton Unit Unit where
  start _ := 1
  final _ := 1
  Step _ _ _ := 1
  start_nonneg _ := zero_le_one
  final_nonneg _ := zero_le_one
  Step_nonneg _ _ _ := zero_le_one
theorem wa1 : ∑ k, wa.start k ≤ 1 := by simp [wa]
theorem wa2 (k) : wa.final k ≤ 1 := le_rfl
theorem wa3 (a k) : ∑ q, wa.Step a k q ≤ 1 := by simp [wa]
theorem ad : halt.IsAdmissibleGrammar () ((stepAll.family Unit).charge halt) := ⟨B1.ha.1, B1.ha.2, fun R _ => stepAll_pos halt R⟩

end
end HY.Store.H1

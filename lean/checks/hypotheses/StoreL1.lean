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
import StoreK1
import StoreK2
import StoreK3
import StoreK4
import StoreK5
/- StoreL1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.L1
noncomputable section
/-! the Diversity enclosures at `halt`: every end is 1 -/
theorem ends (R : Unit) :
    (E3.u1 : Unit → ℝ) R = Real.exp (DiversityIterationBrackets.logEndLower halt (Condensation.charge halt E3.u1) (Condensation.charge halt E3.u1) E3.u1 E3.u1 R) ∧
    (E3.u1 : Unit → ℝ) R = Real.exp (DiversityIterationBrackets.logEndUpper halt (Condensation.charge halt E3.u1) (Condensation.charge halt E3.u1) E3.u1 E3.u1 R) :=
  E3.exx _ _ _ _ (E3.nmz _ _ (fun S => E3.mx1 _ _ S) _) (E3.nmz _ _ (fun S => E3.mx2 _ _ S) _) (E3.nmz _ _ (fun S => E3.mx1 _ _ S) _) (E3.nmz _ _ (fun S => E3.mx2 _ _ S) _)
theorem ms : (() : Unit) ∈ Condensation.component halt () := Condensation.mem_component_self _ _
/-! the law of the finished records of `halt` -/
theorem frl : IsProbabilityMeasure (Skeleton.finishedRecordLaw halt haltRows ()) := ⟨by
  unfold Skeleton.finishedRecordLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, haltRows_extinction_one, div_one]
  exact E5.htm1 ()⟩
theorem frs : halt.IsDataSample onePoint (haltDraws ()) (Skeleton.finishedRecordLaw halt haltRows ()) := @halt_sample () _ frl
/-! an isolated fixed point: `halt` has one share vector -/
theorem iso {P : halt.ProdFun → Prop} : ∃ U ∈ 𝓝 (B7.oo : halt.ProdFun), ∀ m' ∈ U, halt.IsShareVector m' → P m' → m' = B7.oo :=
  ⟨Set.univ, Filter.univ_mem, fun _ _ hm _ => B7.hu ⟨fun R p => (hm.1 R p).le, hm.2⟩⟩
/-! countable grammars -/
theorem hub (R : Unit) : 1 + haltK.avoidanceVector haltKLaw.rows {()} R ≤ 1 := by
  rw [CountableSkeleton.avoidanceVector_of_mem _ (Set.mem_singleton _), add_zero]
theorem rf (R : Unit) (p : haltK.Production R) : Finsupp.toMultiset (haltK.mult R p) = (([] : List Unit) : Multiset Unit) := by
  rw [C4.hm0 R p, map_zero]; rfl
/-! the recursive Markov chain with one outlet -/
theorem oin : (() : Unit) ∈ oneOutlet.outlets (oneOutlet.routine ()) := ⟨rfl, rfl⟩
theorem opos : 0 < oneOutlet.outcomeTotal (oneOutlet.pair () (some ())) := (RecursiveMarkovChain.outcomeTotal_pos_iff_canReturnBy oin).2 A3.one_ret
def oneD : oneOutlet.returnPairSkeleton.Derivation ⟨((), ()), A3.one_ret⟩ :=
  (CountableSkeleton.nonempty_derivation_of_isProductive _ (RecursiveMarkovChain.productive_returnPairSkeleton _)).some
end
end HY.Store.L1

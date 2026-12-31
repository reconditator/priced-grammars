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
/- StoreK5.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.K5
noncomputable section

theorem lineWall : line.sizeWall line.unitCharge 0 = ⊤ :=
  sizeWall_eq_top_of_finite (DerivationCount.finite_derivation_of_acyclicBelow fun T _ => line_acyclic T)

theorem fh : Finite (halt.Derivation ()) :=
  DerivationCount.finite_derivation_of_acyclicBelow fun T _ => K3.haltAc T

theorem ec : halt.chargeCensusWall (fun _ _ => 1) () < ((1 / 2 : ℝ) : EReal) := by
  haveI := fh
  haveI := Fintype.ofFinite (halt.Derivation ())
  refine chargeCensusWall_lt_iff.mpr ⟨1 / 4, by norm_num, ?_⟩
  unfold Skeleton.chargeCensus
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top

theorem tt (R : Unit) : NamedLaw.treeTotal (H1.oo) R ≠ ⊤ := by
  haveI := fh
  haveI := Fintype.ofFinite (halt.Derivation ())
  unfold NamedLaw.treeTotal TreeSystem.treeTotal
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun τ _ => ?_
  induction τ with
  | node p ch ih =>
    simp only [ScoreTransform.derivFactor]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun x _ => x.2.elim0)

end
end HY.Store.K5

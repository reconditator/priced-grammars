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
import StoreK5
import StoreK4
/- StoreK6.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.K6
noncomputable section

def noG : Skeleton Empty where
  Production R := R.elim
  eFin R := R.elim
  nonempty R := R.elim
  mult R := R.elim
  cost R := R.elim
  cost_nonneg R := R.elim

theorem noNe (Q m : noG.ProdFun) : (noG.chargeFibreCone Q m).Nonempty :=
  ⟨fun R => R.elim, fun R => R.elim, fun R => R.elim⟩

theorem noInj (Q m : noG.ProdFun) : Set.InjOn (noG.shareCandidateCharge Q m) (noG.chargeFibreCone Q m) :=
  fun _ _ _ _ _ => funext fun R => R.elim

theorem st (R : Unit) : NamedLaw.sizeTotal (G := halt) (fun _ _ => 1) R ≠ ⊤ := by
  have : Finite (halt.Derivation ()) := DerivationCount.finite_derivation_of_acyclicBelow fun T _ => K3.haltAc T
  haveI := Fintype.ofFinite (halt.Derivation ())
  unfold NamedLaw.sizeTotal
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top

def leaf (n : ℕ) : ladder.Derivation n :=
  .node false (fun S k => absurd k.2 (by simp [ladder]))

theorem ct (R : ℕ) : ladder.chargeTransform ladderCharge ladderLaw.rows (1 / 2) R ≠ 0 := by
  intro h
  have := ENNReal.tsum_eq_zero.1 h (leaf R)
  simp [leaf, CountableSkeleton.derivMass, ladder, ladderLaw, CountableSkeleton.ProperLaw.rows, PMF.uniformOfFintype_apply] at this

theorem ext2 : ladder.extinctionVector ladderLaw.rows 2 ≠ 0 := by
  intro h
  have e : ladder.generatingMap ladderLaw.rows (ladder.extinctionVector ladderLaw.rows) = ladder.extinctionVector ladderLaw.rows :=
    OrderHom.map_lfp _
  rw [← e] at h
  have := ENNReal.tsum_eq_zero.1 h false
  simp [ladder, ladderLaw, CountableSkeleton.ProperLaw.rows, PMF.uniformOfFintype_apply] at this

theorem fib : ∀ R (p : halt.Production R), 0 < halt.shareCandidateCharge haltRows (fun _ _ => 1) (fun _ => 1) R p := by
  intro R p
  rw [haltRows_eq]
  simp [Skeleton.shareCandidateCharge, Skeleton.impliedCharge, halt, haltOn, Skeleton.n]

end
end HY.Store.K6

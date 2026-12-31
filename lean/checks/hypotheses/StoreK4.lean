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
/- StoreK4.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.K4
noncomputable section
abbrev oo {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
theorem hf : halt.IsNonnegFixedPoint oo oo E4.u1 := E4.h_fx _
theorem hP : halt.Productive := haltOn_productive _
theorem tm0 (x : Unit → ℝ) : halt.tangentMap oo oo x = 0 := by ext i j; simp [Skeleton.tangentMap]
theorem rm0 (x : Unit → ℝ) : Skeleton.reciprocalTangentMap (G := halt) oo oo x = 0 := by ext i j; simp [Skeleton.reciprocalTangentMap]
theorem r0 : (0 : Matrix Unit Unit ℝ).realRadius < 1 := by simp [Matrix.realRadius]
theorem tm (x : Unit → ℝ) : (halt.tangentMap oo oo x).realRadius < 1 := by rw [tm0]; exact r0
theorem rm (x : Unit → ℝ) : (Skeleton.reciprocalTangentMap (G := halt) oo oo x).realRadius < 1 := by rw [rm0]; exact r0
theorem dt (x : Unit → ℝ) : IsUnit (1 - halt.tangentMap oo oo x).det := by rw [tm0]; simp
theorem ps : halt.poweredSum (halt.pricingOutput oo oo E4.u1) 1 () ≠ ⊤ := by
  unfold Skeleton.poweredSum
  rw [tsum_eq_single (haltTreeAt ()) fun τ h => (h (Subsingleton.elim _ _)).elim]; exact ENNReal.rpow_ne_top_of_nonneg zero_le_one ENNReal.ofReal_ne_top
theorem cert : ∃ x : Unit → ℝ, (∀ R, 0 ≤ x R) ∧ ∀ R, (fun _ => 1 : Unit → ℝ) R + (0 : Matrix Unit Unit ℝ).mulVec x R ≤ x R := ⟨fun _ => 1, fun _ => zero_le_one, fun _ => by simp⟩
theorem pl : SqrtPrimeChainWitness.primeLadder 0 < 2 := Nat.one_lt_two
theorem asb (R : Unit) : IsAcyclicStrictlyBelow halt R := fun S _ => halt_acyclic S
theorem ex (p : halt.Production ()) : IsExit halt () p := E3.hxe _ _ p
theorem sf : halt.IsStayFree (haltTreeAt ()) := E3.hxe _ _ _
theorem ms : (() : Unit) ∈ component halt () := mem_component_self _ _
theorem sv {A : halt.KeptSet} : ((halt.maskSub A).precondition ()).IsShareVector ((halt.maskSub A).restrictProdFun () oo) := share_one _
abbrev bp0 : branchOrHalt.Production () := (0 : Fin 2)
abbrev bp1 : branchOrHalt.Production () := (1 : Fin 2)
abbrev bf : branchOrHalt.Factoring := Skeleton.Factoring.moveAll () bp0
theorem bst : bf.IsOnStay := ⟨(), mem_component_self _ _, by simp [bf, Skeleton.Factoring.moveAll]⟩
theorem bex : IsExit branchOrHalt () bp1 := fun ⟨S, _, h⟩ => h (by simp)
theorem bne : (⟨some (), bf.oldProduction bp1⟩ : Σ R', bf.graph.Production R') ≠ ⟨bf.inlineSite.rule, bf.inlineSite.prod⟩ := fun h =>
  absurd (show (1 : Fin 2) = 0 from eq_of_heq (Sigma.mk.inj h).2) (by decide)
theorem hfm (μ : Measure (halt.Derivation ())) [IsProbabilityMeasure μ] : halt.HasFiniteMeanSize μ := by rw [halt_prob_eq μ]; exact B7.h_ms
theorem lump : (0 : Matrix Unit Unit ℝ) * Matrix.submatrix 1 id id = Matrix.submatrix 1 id id * (0 : Matrix Unit Unit ℝ) := by simp
theorem tks : IsStay Book.ChapterIV.twoKindStayGrammar 0 (0 : Fin 6) := ⟨0, mem_component_self _ _, by simp⟩
theorem lt1 (R : Unit) : haltK.chargedLfp haltKCharge haltKShares R ≠ ⊤ := by rw [E2.lfe]; exact ENNReal.one_ne_top
theorem h4a : 4 * ⨆ S, haltK.tailShare haltKShares (fun R => (∅ : Set (haltK.Production R))ᶜ) S * haltK.chargedLfp haltKCharge haltKShares S / ((fun _ => 1 : Unit → ℝ≥0) S : ℝ≥0∞) ≤ haltK.chargedFloorModulus haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares) := by
  rw [← E2.eps0, mul_zero]; exact zero_le
theorem heps : ⨆ S, haltK.tailShare haltKShares (fun R => (∅ : Set (haltK.Production R))ᶜ) S * haltK.chargedLfp haltKCharge haltKShares S / ((fun _ => 1 : Unit → ℝ≥0) S : ℝ≥0∞) ≠ ⊤ := by
  rw [← E2.eps0]; exact ENNReal.zero_ne_top
theorem ggs : haltK.IsSolvedCharge haltKCharge haltKShares (OrderHom.gfp (haltK.chargedPhiAtShares haltKCharge haltKShares)) := by rw [E1.gfe]; exact haltK_lfp
theorem kss : haltK.IsSupersolution haltKCharge haltKShares C4.hks := haltK_lfp.fixed.le
def bk1 : haltK.Block Set.univ () := (E1.hbk ⟨(), trivial⟩).some

end
end HY.Store.K4

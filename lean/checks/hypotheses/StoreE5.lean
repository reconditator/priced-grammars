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
/- StoreE5.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.E5
noncomputable section
abbrev o {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
abbrev u1 {V : Type*} : V → ℝ := fun _ => 1
abbrev bh := branchOrHalt
abbrev H2 := haltOn (Fin 2)
theorem os {V : Type*} [Fintype V] {G : Skeleton V} : G.IsShareVector o := share_one G
theorem oc {V : Type*} [Fintype V] {G : Skeleton V} : G.IsPositiveCharge o := charge_one G
theorem hP (V : Type*) [Fintype V] : (haltOn V).Productive := haltOn_productive V
theorem n1 (V : Type*) [Fintype V] (R : V) : (haltOn V).n R = 1 := Fintype.card_unit
theorem h_phi (V : Type*) [Fintype V] (x : V → ℝ) (R : V) : (haltOn V).chargedPhiAtShares o o x R = 1 := by
  simp [Skeleton.chargedPhiAtShares, Skeleton.prodCharge, n1]
theorem h_fx (V : Type*) [Fintype V] : (haltOn V).IsNonnegFixedPoint o o u1 := ⟨fun _ => zero_le_one, fun R => h_phi V _ R⟩
theorem h_sp (V : Type*) [Fintype V] : (haltOn V).IsSupersolution o o u1 := (h_fx V).isSupersolution
theorem h_sb (V : Type*) [Fintype V] : (haltOn V).IsSubsolution o o u1 := (h_fx V).isSubsolution
theorem alg1 : ∀ (R : Unit) (_ : halt.Production R), IsAlgebraic ℚ (1:ℝ) := fun _ _ => isAlgebraic_one
theorem hocs : halt.IsClosedShare o := ⟨fun _ _ => zero_le_one, os.2⟩
theorem mP {V : Type*} [Fintype V] (A : (haltOn V).KeptSet) (R : V) : ((haltOn V).maskSub A).IsProductive R :=
  .step ⟨(), by obtain ⟨p, hp⟩ := A.2 R; exact hp⟩ fun _ h => absurd rfl h
theorem ien : (Matrix.weightedSupNorm (u1 : Unit → ℝ) (0 : Unit → ℝ)) = 0 := by simp [Matrix.weightedSupNorm]
theorem ie0 : errorNorm (u1 : Unit → ℝ) u1 = 0 := by simp [errorNorm, errorVec, Matrix.weightedSupNorm]
theorem ie : halt.IsInexactSolve o o u1 u1 (0 : Unit → ℝ) := by
  unfold Skeleton.IsInexactSolve; rw [Skeleton.tangentAffine_self]; ext R; simp [h_phi Unit u1 R]
theorem ie1 : Matrix.weightedSupNorm (u1 : Unit → ℝ) (0 : Unit → ℝ) ≤ errorNorm (u1 : Unit → ℝ) u1 / (2 * (2 * errorNorm (u1 : Unit → ℝ) u1 + 1) * halt.newtonLipschitz o o u1 u1) := by
  rw [ie0, ien]; simp
theorem ie2 : Matrix.weightedSupNorm (u1 : Unit → ℝ) (0 : Unit → ℝ) ≤ errorNorm (u1 : Unit → ℝ) u1 ^ 2 / ((2 * errorNorm (u1 : Unit → ℝ) u1 + 1) * halt.newtonLipschitz o o u1 u1) := by
  rw [ie0, ien]; simp
theorem ip (R : Unit) (p : halt.Production R) : |(o : halt.ProdFun) R p - (o : halt.ProdFun) R p| ≤ 0 * (o : halt.ProdFun) R p := by simp
theorem ir (x : ℝ) : 64 * (1 + (1:ℝ)) * 0 ^ 2 ≤ 1 * x ^ 2 := by nlinarith [sq_nonneg x]
-- layers
abbrev e0 : Finset Unit := ∅
theorem lx (R : Unit) : R ∉ e0 := Finset.notMem_empty R
abbrev lR : {R // R ∉ e0} := ⟨(), lx ()⟩
instance : Nonempty ((R : {R // R ∉ e0}) × (halt.layerSkeleton e0).Production R) := ⟨⟨lR, ()⟩⟩
theorem ln {P : Unit → Prop} (S : Unit) (h : S ∈ e0) : P S := absurd h (lx S)
theorem lfx (u : Unit → ℝ) : (halt.layerSkeleton e0).IsNonnegFixedPoint (halt.layerCharge e0 o u) (halt.layerShares e0 o) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun R => ?_⟩
  have h : ∀ p : (halt.layerSkeleton e0).Production R, (halt.layerShares e0 o) R p * ((halt.layerSkeleton e0).prodCharge (halt.layerCharge e0 o u) (fun _ => 1) p)⁻¹ = 1 := by
    intro p; simp [Skeleton.layerShares, Skeleton.layerCharge, Skeleton.prodCharge, Skeleton.layerSkeleton]
  unfold Skeleton.chargedPhiAtShares
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
theorem l0 (x : ℝ) (h : 0 ≤ x) : (1 - (0:ℝ)) * x ≤ x ∧ x ≤ (1 + 0) * x := by constructor <;> linarith
theorem lb (R : Unit) (_ : R ∉ e0) (p : halt.Production R) : (1 - (0:ℝ)) * (o : halt.ProdFun) R p ≤ (o : halt.ProdFun) R p ∧ (o : halt.ProdFun) R p ≤ (1 + 0) * (o : halt.ProdFun) R p := l0 1 zero_le_one
theorem lc (R : Unit) (_ : R ∉ e0) (p : halt.Production R) : (1:ℝ) * (o : halt.ProdFun) R p ≤ (o : halt.ProdFun) R p ∧ (o : halt.ProdFun) R p ≤ 1 * 1 * (o : halt.ProdFun) R p := by simp
theorem lr (R : {R // R ∉ e0}) : (1:ℝ) ≤ 1 * Skeleton.layerRestrict e0 (u1 : Unit → ℝ) R := by simp [Skeleton.layerRestrict]
theorem lni : halt.HasNoInLayerRef e0 := fun _ _ _ _ _ => rfl
-- newton
theorem nst (x : Unit → ℝ) : halt.newtonStep o o x = u1 := by
  have h : halt.tangentMap o o x = 0 := by ext R S; simp [Skeleton.tangentMap, Skeleton.meanMatrix]
  have h2 : halt.tangentConst o o x = u1 := by ext R; simp [Skeleton.tangentConst, Skeleton.chargedPhiAtShares, Skeleton.prodCharge, n1]
  unfold Skeleton.newtonStep; rw [h, h2]; simp
theorem csl (x : Unit → ℝ) : halt.chargeSlack o x = 1 := by
  have : (Set.range fun q : (Σ R : Unit, halt.Production R) => (o : halt.ProdFun) q.1 q.2 / halt.prodCharge o x q.2) = {1} := by
    ext t; simp [Skeleton.prodCharge]
  unfold Skeleton.chargeSlack; rw [this, csInf_singleton]
def nz : ℕ → Unit → ℝ
  | 0 => u1
  | n + 1 => fun S => (1 + (1/2 : ℝ) ^ (0+3)) * halt.newtonStep o o (nz n) S
theorem nz2 (n : ℕ) (S : Unit) : nz (n + 1) S ≤ (1 + (1/2 : ℝ) ^ (0+3) * halt.chargeSlack o (halt.newtonStep o o (nz n)) / 2) * ((1 + (1/2 : ℝ) ^ (0+3)) * halt.newtonStep o o (nz n) S) := by
  rw [csl]; show (1 + (1/2 : ℝ) ^ (0+3)) * halt.newtonStep o o (nz n) S ≤ _; rw [nst]; norm_num
def nd : ℕ → Unit → ℝ
  | 0 => u1
  | n + 1 => fun S => dyadicRoundUp ((1/2 : ℝ) ^ (0+3) * halt.chargeSlack o (halt.newtonStep o o (nd n)) / 2) ((1 + (1/2 : ℝ) ^ (0+3)) * halt.newtonStep o o (nd n) S)
def jj : ℕ := ⌈(halt.depthMax : ℝ) * Real.logb 2 (halt.maxDeg * (1 + halt.maxMult) / halt.minMult o) + Real.logb 2 (halt.maxCharge o / halt.leastCharge o) + Real.logb 2 (Real.log (1 / (1/2))) + 3⌉₊
theorem jjh : (halt.depthMax : ℝ) * Real.logb 2 (halt.maxDeg * (1 + halt.maxMult) / halt.minMult o) + Real.logb 2 (halt.maxCharge o / halt.leastCharge o) + Real.logb 2 (Real.log (1 / (1/2))) + 3 ≤ (jj : ℝ) := Nat.le_ceil _
theorem ns : ((halt.n () : ℕ) : ℝ) < ∑ _p : halt.Production (), (2:ℝ) := by simp [n1]
theorem brm (x y : Unit → ℝ) (R : Unit) : (halt.bracketMatrix o o y x).mulVec u1 R ≤ 0 * (u1 : Unit → ℝ) R := by
  simp [Skeleton.bracketMatrix, Skeleton.meanMatrix, Matrix.mulVec, dotProduct]
theorem fsb : halt.IsChargedFeasibleProfile o o u1 (0 : Unit → ℝ) := by
  refine ⟨fun _ => le_rfl, fun R => ?_⟩
  simp [Skeleton.residual, h_phi Unit u1 R]
theorem ics : ∃ R' R : Unit, (GrammarChange.refl halt).origin R' = some R ∧ (0 : Unit → ℝ) R < (u1 : Unit → ℝ) R' := ⟨(), (), rfl, zero_lt_one⟩
theorem wsU : () ∈ (GrammarChange.refl halt).unaffectedRules o o o o := (Skeleton.mem_unaffectedRulesIn _ _ _).2 fun S _ h =>
  (GrammarChange.mem_changedRules _ _ _ _ _ _).1 h ⟨(), rfl, Equiv.refl _, fun p => ⟨rfl, rfl, fun S' h => absurd rfl h, fun S => Finset.sum_eq_zero fun _ _ => rfl⟩⟩
-- the family W k: 0 -> 1 | halt ; 1 -> 1^k | halt
@[reducible] def W (k : ℕ) : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (p : ℕ) = 0 ∧ S = 1 then (if R = 0 then 1 else k) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
abbrev w0 {k : ℕ} {R : Fin 2} : (W k).Production R := (0 : Fin 2)
abbrev w1 {k : ℕ} {R : Fin 2} : (W k).Production R := (1 : Fin 2)
theorem wh {k : ℕ} {R S : Fin 2} : (W k).mult R w1 S = 0 := by simp
theorem wP (k : ℕ) : (W k).Productive := fun R => .step w1 fun S h => absurd wh h
theorem wm {k : ℕ} {R : Fin 2} {p : (W k).Production R} {S : Fin 2} (h : (W k).mult R p S ≠ 0) : S = 1 := by
  by_contra hS; exact h (by simp [hS])
theorem wr {k : ℕ} {R S : Fin 2} (h : ReachByStep (W k) R S) : S = 1 := by
  cases h with
  | single h => exact wm h.choose_spec
  | tail _ h => exact wm h.choose_spec
theorem wc (k : ℕ) (R : Fin 2) : component (W k) R = {R} := by
  ext S; rw [Condensation.mem_component_iff, Finset.mem_singleton]
  exact ⟨fun h => h.elim id fun h => (wr h.1).trans (wr h.2).symm, Or.inl⟩
theorem wrf (k : ℕ) : Refs (W k) 0 1 := ⟨w0, by simp⟩
theorem wrs (k : ℕ) : ReachByStep (W k) 0 1 := .single (wrf k)
theorem w11 (k : ℕ) : (W (k+1)).mult 1 w0 1 = k+1 := by simp
theorem wrl (k : ℕ) : Refs (W (k+1)) 1 1 := ⟨w0, by simp⟩
theorem wna (k : ℕ) : ¬ IsAcyclicComponent (W (k+1)) 1 := fun h => h.2 (wrl k)
theorem wcy (k : ℕ) : ({1} : Finset (Fin 2)) ∈ cycComponents (W (k+1)) :=
  by classical exact Finset.mem_image.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, wna k⟩, wc _ 1⟩
theorem wsb (k : ℕ) : StrictlyBelow (W k) 1 0 := ⟨wrs k, by rw [wc]; decide⟩
theorem wni (k : ℕ) (R S : Fin 2) (h : S ≠ R) : S ∉ component (W k) R := by rw [wc]; exact fun h' => h (Finset.mem_singleton.1 h')
theorem w01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
theorem dn {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (R : V) : R ∈ Condensation.downClosure G R := by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
theorem wdn (k : ℕ) : (1 : Fin 2) ∈ Condensation.downClosure (W k) 0 := by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (wrs k)⟩
theorem wex (k : ℕ) : ∃ T ∈ ({1} : Finset (Fin 2)), T ∈ Condensation.downClosure (W k) 0 := ⟨1, Finset.mem_singleton_self _, wdn k⟩
theorem wsm (k : ℕ) (p : (W k).Production 1) : stayMult (W k) 1 p ≤ k := by
  unfold stayMult; rw [wc, Finset.sum_singleton]; simp; split_ifs <;> omega
theorem wli : ∀ T ∈ ({1} : Finset (Fin 2)), IsLinearComponent (W 1) T := by
  intro T hT; rw [Finset.mem_singleton.1 hT]
  refine ⟨wna 0, fun S hS p => ?_⟩
  rw [wc, Finset.mem_singleton] at hS; subst hS; exact wsm 1 p
theorem wbr : ∃ T ∈ ({1} : Finset (Fin 2)), IsBranchingComponent (W 2) T :=
  ⟨1, Finset.mem_singleton_self _, 1, by rw [wc]; exact Finset.mem_singleton_self _, w0, by unfold stayMult; rw [wc, Finset.sum_singleton]; simp⟩
theorem wen (k : ℕ) : (1 : Fin 2) ∈ entryRules (W k) {1} 1 := by simp [entryRules]
theorem wm1 : (W 1).mult 1 w0 1 = 1 := by simp
theorem wo1 : ∑ S ∈ ({1} : Finset (Fin 2)), (W 1).mult 1 w0 S = 1 := by simp
theorem wst {k : ℕ} : IsStay (W (k+1)) 1 w0 := ⟨1, by rw [wc]; exact Finset.mem_singleton_self _, by simp⟩
theorem wab {k : ℕ} : IsAcyclicStrictlyBelow (W k) 1 := fun S h => absurd (wr h.1) fun e => h.2 (by rw [e, wc]; exact Finset.mem_singleton_self _)
theorem won : ∀ S ∈ component (W 1) 1, ∃! p, IsStay (W 1) S p := by
  intro S hS; rw [wc, Finset.mem_singleton] at hS; subst hS
  refine ⟨w0, wst, fun p ⟨S, _, hp⟩ => ?_⟩
  by_contra h
  have : p = w1 := (show ∀ p : Fin 2, p ≠ 0 → p = 1 by decide) p h
  exact hp (by rw [this]; exact wh)
theorem w1c (k : ℕ) : (1 : Fin 2) ∈ component (W k) 1 := Condensation.mem_component_self _ _
def wl : (W 1).Derivation 1 := .node w1 fun S i => (Fin.cast (wh (k := 1) (R := 1) (S := S)) i).elim0
-- masks on W
theorem wku : (W 2).IsKeptSet fun R => if R = 0 then {(1 : Fin 2)} else {(0 : Fin 2)} := fun R => by dsimp only; split_ifs <;> exact Finset.singleton_nonempty _
abbrev wK : (W 2).KeptSet := ⟨_, wku⟩
theorem wk0 : ((W 2).maskSub wK).IsProductive 0 := .step ⟨w1, by simp⟩ fun S h => absurd (wh (k := 2) (R := 0) (S := S)) h
theorem wk1 {R : Fin 2} (hR : R = 1) : ¬ ((W 2).maskSub wK).IsProductive R := by
  intro h
  induction h with
  | @step R p _ ih =>
    subst hR
    have hp : p.1 = (0 : Fin 2) := by have := p.2; simpa using this
    exact ih 1 (by show (W 2).mult 1 p.1 1 ≠ 0; rw [hp]; simp) rfl
def gW : ℝ → (W 2).ProdFun := fun g R p => if p ∈ wK.1 R then 1 else Real.exp g
theorem gWp (g : ℝ) : (W 2).IsPositiveCharge (gW g) := fun R p => by unfold gW; split_ifs <;> positivity
theorem gWk (g : ℝ) (R : Fin 2) (p : (W 2).Production R) (h : p ∈ wK.1 R) : gW g R p = (o : (W 2).ProdFun) R p := if_pos h
theorem gWo (R : Fin 2) (p : (W 2).Production R) (h : p ∉ wK.1 R) : Tendsto (fun g => gW g R p) atTop atTop := by
  have : (fun g => gW g R p) = Real.exp := funext fun g => if_neg h
  rw [this]; exact Real.tendsto_exp_atTop
def lf {V : Type*} [Fintype V] {G : Skeleton V} (γg : ℝ → G.ProdFun) : ℝ → V → ℝ := fun g => G.chargedLfp (γg g) o
theorem lff {V : Type*} [Fintype V] {G : Skeleton V} (hG : G.Productive) {γg : ℝ → G.ProdFun} (h : ∀ g, G.IsPositiveCharge (γg g)) (g : ℝ) : G.IsNonnegFixedPoint (γg g) o (lf γg g) :=
  ChargedLfp.isNonnegFixedPoint_chargedLfp (h g) oc hG
theorem lfg {V : Type*} [Fintype V] {G : Skeleton V} (hG : G.Productive) {γg : ℝ → G.ProdFun} (h : ∀ g, 0 < g → G.IsPositiveCharge (γg g)) (g : ℝ) (hg : 0 < g) : G.IsNonnegFixedPoint (γg g) o (lf γg g) :=
  ChargedLfp.isNonnegFixedPoint_chargedLfp (h g hg) oc hG
-- masks on bh
abbrev b0 {R : Unit} : bh.Production R := (0 : Fin 2)
abbrev b1 {R : Unit} : bh.Production R := (1 : Fin 2)
abbrev bK : bh.KeptSet := ⟨fun _ => {(0 : Fin 2)}, fun _ => Finset.singleton_nonempty _⟩
theorem bn (R : Unit) : ¬ (bh.maskSub bK).IsProductive R := by
  intro h
  induction h with
  | @step R p _ ih =>
    have hp : p.1 = (0 : Fin 2) := Finset.mem_singleton.1 p.2
    exact ih () (by show bh.mult R p.1 () ≠ 0; rw [hp]; simp)
theorem bi {R : Unit} : (b0 : bh.Production R) ∈ bK.1 R := Finset.mem_singleton_self _
def gB : ℝ → bh.ProdFun := fun g R p => if p ∈ bK.1 R then 1 else Real.exp g
theorem gBp (g : ℝ) : bh.IsPositiveCharge (gB g) := fun R p => by unfold gB; split_ifs <;> positivity
theorem gBk (g : ℝ) (R : Unit) (p : bh.Production R) (h : p ∈ bK.1 R) : gB g R p = (o : bh.ProdFun) R p := if_pos h
theorem gBo (R : Unit) (p : bh.Production R) (h : p ∉ bK.1 R) : Tendsto (fun g => gB g R p) atTop atTop := by
  have : (fun g => gB g R p) = Real.exp := funext fun g => if_neg h
  rw [this]; exact Real.tendsto_exp_atTop
def gC : ℝ → bh.ProdFun := fun g R p => if p ∈ bK.1 R then 1 else g
theorem gCp (g : ℝ) (hg : 0 < g) : bh.IsPositiveCharge (gC g) := fun R p => by unfold gC; split_ifs <;> [exact one_pos; exact hg]
theorem gCk (g : ℝ) (R : Unit) (p : bh.Production R) (h : p ∈ bK.1 R) : gC g R p = (o : bh.ProdFun) R p := if_pos h
theorem gCo (g : ℝ) (R : Unit) (p : bh.Production R) (h : p ∉ bK.1 R) : gC g R p = g * (o : bh.ProdFun) R p := (if_neg h).trans (mul_one g).symm
theorem bnt (R : Unit) (p : bh.Production R) : p ∈ bK.1 R ↔ ∃ S, bh.mult R p S ≠ 0 := by revert R; decide
theorem bor : bh.OneReference := fun _ _ _ _ _ _ => rfl
def gl : bh.ProdFun := fun R p => if p ∈ bK.1 R then 0 else 1
theorem glk (R : Unit) (p : bh.Production R) (h : p ∈ bK.1 R) : gl R p = 0 := if_pos h
theorem glo (R : Unit) (p : bh.Production R) (h : p ∉ bK.1 R) : gl R p = (o : bh.ProdFun) R p := if_neg h
abbrev G3 : Unit → ℝ := fun _ => 3/2
theorem gl0 (y : Unit → ℝ) (R : Unit) : bh.prodCharge gl y (b0 : bh.Production R) = 2 * y () := by simp [Skeleton.prodCharge, gl]
theorem gl1 (y : Unit → ℝ) (R : Unit) : bh.prodCharge gl y (b1 : bh.Production R) = 1 := by simp [Skeleton.prodCharge, gl]
theorem glp (y : Unit → ℝ) (R : Unit) : bh.chargedPhiAtShares gl o y R = 2 / ((2 * y ())⁻¹ + 1) := by
  have h : bh.chargedPhiAtShares gl o y R = (2 : ℝ) / ∑ p : Fin 2, 1 * (bh.prodCharge gl y (R := R) p)⁻¹ := by
    unfold Skeleton.chargedPhiAtShares; congr 1
  rw [h, Fin.sum_univ_two, gl0, gl1]; simp
theorem gle : (∀ p : bh.Production (), bh.prodCharge gl G3 p ≠ 0) ∧ bh.chargedPhiAtShares gl o G3 () = G3 () := by
  refine ⟨fun p => ?_, by rw [glp]; norm_num⟩
  obtain h | h : p = b0 ∨ p = b1 := by revert p; decide
  · rw [h, gl0]; norm_num
  · rw [h, gl1]; norm_num
theorem gL : (∀ S, 0 ≤ G3 S) ∧ (∀ S, (bh.maskSub bK).IsProductive S → G3 S = 0) ∧ ∀ R, ¬(bh.maskSub bK).IsProductive R →
    (∃ p : bh.Production R, bh.prodCharge gl G3 p = 0) ∧ G3 R = 0 ∨ (∀ p : bh.Production R, bh.prodCharge gl G3 p ≠ 0) ∧ bh.chargedPhiAtShares gl o G3 R = G3 R :=
  ⟨fun _ => by norm_num, fun S h => absurd h (bn S), fun _ _ => .inr gle⟩
theorem gM : ∀ y : Unit → ℝ, (∀ S, 0 ≤ y S) → (∀ S, (bh.maskSub bK).IsProductive S → y S = 0) → (∀ R, ¬(bh.maskSub bK).IsProductive R →
    (∃ p : bh.Production R, bh.prodCharge gl y p = 0) ∧ y R = 0 ∨ (∀ p : bh.Production R, bh.prodCharge gl y p ≠ 0) ∧ bh.chargedPhiAtShares gl o y R = y R) → ∀ S, y S ≤ G3 S := by
  intro y hy _ h S
  rcases h () (bn ()) with h | h
  · show y () ≤ 3/2; rw [h.2]; norm_num
  · have h0 : y () ≠ 0 := fun e => h.1 b0 (by rw [gl0, e, mul_zero])
    have hp : 0 < y () := lt_of_le_of_ne (hy ()) (Ne.symm h0)
    have e := h.2; rw [glp] at e
    show y () ≤ 3/2
    have : (2 : ℝ) / ((2 * y ())⁻¹ + 1) = 4 * y () / (1 + 2 * y ()) := by field_simp; ring
    rw [this, div_eq_iff (by positivity)] at e
    nlinarith [mul_left_cancel₀ h0 (show y () * 4 = y () * (1 + 2 * y ()) by linarith)]
-- masks on halt
abbrev hK : halt.KeptSet := ⟨fun _ => Finset.univ, fun _ => Finset.univ_nonempty⟩
theorem hKn {P : Prop} {R : Unit} {p : halt.Production R} (h : p ∉ hK.1 R) : P := absurd (Finset.mem_univ p) h
-- chapter IV on halt
theorem hcg (pool : Unit → ℝ) : Condensation.charge halt pool = o := by
  ext R p; simp [Condensation.charge, Condensation.below]
theorem hin (V : Type*) [Fintype V] [DecidableEq V] (x : V → ℝ) (R : V) (p : (haltOn V).Production R) : Condensation.inSum (haltOn V) x R p = 0 := by simp [Condensation.inSum]
theorem ctp (x : Unit → ℝ) (R : Unit) : (Condensation.cutGraph halt).chargedPhiAtShares o halt.equalShares x R = 1 := by
  have : ((Condensation.cutGraph halt).n R : ℝ) = 1 := by exact_mod_cast n1 Unit R
  refine (congrArg₂ (· / ·) this (Finset.sum_congr rfl fun p _ => (show halt.equalShares R p * ((Condensation.cutGraph halt).prodCharge o x p)⁻¹ = 1 from ?_))).trans ?_
  · simp [Skeleton.prodCharge, Condensation.cutGraph, Skeleton.equalShares, Skeleton.unitCharge]
  · show (1:ℝ) / ∑ _p : Unit, (1:ℝ) = 1; simp
theorem ct_lo (R : Unit) (pool : Unit → ℝ) : 0 ≤ (u1 : Unit → ℝ) R ∧ (u1 : Unit → ℝ) R ≤ (Condensation.cutGraph halt).chargedPhiAtShares (Condensation.charge halt pool) halt.equalShares u1 R := by
  rw [hcg]; exact ⟨zero_le_one, (ctp _ R).ge⟩
theorem ct_hi (R : Unit) (pool : Unit → ℝ) : 0 ≤ (u1 : Unit → ℝ) R ∧ (Condensation.cutGraph halt).chargedPhiAtShares (Condensation.charge halt pool) halt.equalShares u1 R ≤ (u1 : Unit → ℝ) R := by
  rw [hcg]; exact ⟨zero_le_one, (ctp _ R).le⟩
theorem ct_lo' (pool : Unit → ℝ) : (∀ S ∈ Condensation.component halt (), 0 ≤ (u1 : Unit → ℝ) S) ∧ ∀ R ∈ Condensation.component halt (), (u1 : Unit → ℝ) R ≤ (Condensation.cutGraph halt).chargedPhiAtShares (Condensation.charge halt pool) halt.equalShares u1 R :=
  ⟨fun S _ => (ct_lo S pool).1, fun S _ => (ct_lo S pool).2⟩
theorem ct_hi' (pool : Unit → ℝ) : (∀ S ∈ Condensation.component halt (), 0 ≤ (u1 : Unit → ℝ) S) ∧ ∀ R ∈ Condensation.component halt (), (Condensation.cutGraph halt).chargedPhiAtShares (Condensation.charge halt pool) halt.equalShares u1 R ≤ (u1 : Unit → ℝ) R :=
  ⟨fun S _ => (ct_hi S pool).1, fun S _ => (ct_hi S pool).2⟩
theorem ct_ms : (∀ S ∈ Condensation.component halt (), 0 ≤ (u1 : Unit → ℝ) S) ∧ ∀ R ∈ Condensation.component halt (), (u1 : Unit → ℝ) R ≤ (Condensation.cutGraph halt).chargedPhiAtShares o halt.equalShares u1 R :=
  ⟨fun _ _ => zero_le_one, fun S _ => (ctp _ S).ge⟩
theorem nsv (S R : Unit) (h : StrictlyBelow halt S R) {P : Prop} : P := absurd (Condensation.mem_component_self halt R) h.2
theorem hwk (S : Unit) : Condensation.walkCount halt u1 S = 1 := by unfold Condensation.walkCount; rw [n1]; simp
theorem nm0 (M : Matrix Unit Unit ℝ) (d : Unit → ℝ) (h : d = 0) : M.neumannSolve d = 0 := by
  subst h; ext i; simp [Matrix.neumannSolve]
theorem nmz (M : Matrix Unit Unit ℝ) (d : Unit → ℝ) (h : ∀ S, d S = 0) (R : Unit) : M.neumannSolve d R = 0 := by rw [nm0 M d (funext h)]; rfl
theorem sr0 (a : halt.ProdFun) (c : halt.ProdFun) (S : Unit) : Real.log (Condensation.walkCount halt u1 S) + ∑ q : halt.Production S, a S q * Real.log (1 + Condensation.inSum halt u1 S q / c S q) = 0 := by
  rw [hwk]; simp [Condensation.inSum]
theorem exx (a b c d : ℝ) (ha : a = 0) (hb : b = 0) (hc : c = 0) (hd : d = 0) : (u1 : Unit → ℝ) () = Real.exp (a - b) ∧ (u1 : Unit → ℝ) () = Real.exp (c - d) := by subst ha hb hc hd; simp
theorem brz (γ m : halt.ProdFun) (R S : Unit) (x y : Unit → ℝ) : (Condensation.cutGraph halt).bracketMatrix γ m x y R S = 0 := by
  simp [Skeleton.bracketMatrix, Skeleton.meanMatrix, Condensation.cutGraph]
theorem zz : ∃ z : Unit → ℝ, (∀ S ∈ Condensation.component halt (), 0 < z S) ∧ ∀ R ∈ Condensation.component halt (), ∑ S ∈ Condensation.component halt (), (Condensation.cutGraph halt).bracketMatrix (Condensation.charge halt u1) halt.equalShares u1 u1 R S * z S < z R :=
  ⟨u1, fun _ _ => one_pos, fun R _ => by simp only [brz, zero_mul, Finset.sum_const_zero]; exact one_pos⟩
theorem xy0 : Tendsto (fun _ : ℕ => (u1 : Unit → ℝ) () - (u1 : Unit → ℝ) ()) atTop (𝓝 0) := by simp
theorem hex1 (S : Unit) : halt.diversityExportVector S = 1 := by
  rw [halt.diversityExportVector_eq_n_of_forall_mult_eq_zero (hP Unit) (fun _ _ => rfl), n1]; simp
theorem dfx {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} (hG : G.Productive) : (Condensation.cutGraph G).IsNonnegFixedPoint G.diversityCharge G.equalShares G.diversityBase.solvedCharge :=
  (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG G.diversityExportVector_pos G.isShareVector_equalShares.1).1
theorem dbp {k : ℕ} : Condensation.below (W k) (fun _ => (2:ℝ)) 0 w1 < Condensation.below (W k) (fun _ => (2:ℝ)) 0 w0 := by
  unfold Condensation.below; rw [wc]; simp [Finset.prod_filter]
theorem dis {k : ℕ} (x : Fin 2 → ℝ) : Condensation.inSum (W k) x 0 w1 = Condensation.inSum (W k) x 0 w0 := by
  unfold Condensation.inSum; rw [wc]; simp
theorem bst : IsStay bh () b0 := ⟨(), Condensation.mem_component_self _ _, by simp⟩
theorem hrg (V : Type*) [Fintype V] (A : (haltOn V).KeptSet) (s R : V) (_ : ((haltOn V).maskSub A).Reach s R) : ((haltOn V).maskSub A).IsProductive R := mP A R
abbrev hU : (haltOn (Fin 2)).KeptSet := ⟨fun _ => Finset.univ, fun _ => Finset.univ_nonempty⟩
theorem hnr (h : (1 : Fin 2) ∈ ((haltOn (Fin 2)).maskSub hU).reachSet 0) {P : Prop} : P := by
  have h' : ((haltOn (Fin 2)).maskSub hU).Reach 0 1 := by classical exact (Finset.mem_filter.1 h).2
  cases h' with
  | step _ p _ hp => exact absurd rfl hp
theorem h0r : (0 : Fin 2) ∈ ((haltOn (Fin 2)).maskSub hU).reachSet 0 := by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl⟩
abbrev hA : ∀ R, Finset (halt.Production R) := fun _ => Finset.univ
theorem hAp : halt.IsMaskProductive hA () := .step () (Finset.mem_univ _) fun _ h => absurd rfl h
theorem h0k : (() : Unit) ∈ halt.keptReachSet hA () hAp := (halt.keptStart hA () hAp).2
theorem hAx (R : {R // R ∈ halt.keptReachSet hA () hAp}) (p : (halt.restrictToKept hA () hAp).Production R) : Condensation.IsExit (halt.restrictToKept hA () hAp) R p := fun ⟨_, _, h⟩ => absurd rfl h
theorem hxe (V : Type*) [Fintype V] [DecidableEq V] (R : V) (p : (haltOn V).Production R) : ¬ Condensation.IsStay (haltOn V) R p := fun ⟨_, _, h⟩ => h rfl
theorem wxe {k : ℕ} (p : (W k).Production 0) : ¬ Condensation.IsStay (W k) 0 p := fun ⟨S, hS, h⟩ => by
  rw [wc, Finset.mem_singleton] at hS; subst hS; exact absurd (wm h) (by decide)
theorem hcn : (1 : Fin 2) ∉ Condensation.component (haltOn (Fin 2)) 0 := by
  rw [Condensation.mem_component_iff]; rintro (h | h)
  · exact absurd h (by decide)
  · cases h.1 with
    | single h => exact h.choose_spec rfl
    | tail _ h => exact h.choose_spec rfl
theorem crr : critRows () b0 / critRows () b1 = 1 := by simp [critRows, boomRows]; norm_num
theorem bha (r : bh.Production ()) : r = b1 ∨ r = b0 := (show ∀ r : Fin 2, r = 1 ∨ r = 0 by decide) r
def dQ : halt.Production () → ℝ := halt.diversityRows u1 halt.equalShares ()
theorem dQp (p : halt.Production ()) : 0 < dQ p := (halt.diversityRows_isProperLaw_and_summable (hP Unit) (fun _ => one_pos) halt.isShareVector_equalShares).2.1 () p
theorem dQs : ∑ p : halt.Production (), dQ p = 1 := (halt.diversityRows_isProperLaw_and_summable (hP Unit) (pool := u1) (fun _ => one_pos) halt.isShareVector_equalShares).1.2 ()
theorem w0n (k : ℕ) : 2 ≤ (W k).n 1 := le_of_eq (Fintype.card_fin 2).symm
theorem w0t (q : (W 0).Production 1) (T : Fin 2) : (W 0).mult 1 q T = 0 := by simp
theorem w0u : (W 0).IsKeptSet fun R => if R = 1 then {(0 : Fin 2)} else Finset.univ := fun R => by dsimp only; split_ifs <;> simp
abbrev w0K : (W 0).KeptSet := ⟨_, w0u⟩
theorem wfl (h : (1:Fin 2) ≠ 1) {P : Prop} : P := absurd rfl h
-- chapter IX on haltK
instance hKf (R : Unit) : Finite (haltK.Production R) := inferInstanceAs (Finite Unit)
theorem ipw : Pairwise fun i j => ProbabilityTheory.IndepFun (fun ω : ℕ → haltK.Derivation () => ω i) (fun ω : ℕ → haltK.Derivation () => ω j) C4.hD := fun _ _ h => C4.hDi.indepFun h
theorem hrf0 (R : Unit) : {S | ∃ q, haltKLaw.rows R q ≠ 0 ∧ (haltK.mult R q) S ≠ 0} = ∅ := Set.eq_empty_of_forall_notMem fun S ⟨q, _, h⟩ => h (by rw [C4.hm0]; rfl)
theorem hrt0 (R : Unit) : ∑' S : ↥{S | ∃ q, haltKLaw.rows R q ≠ 0 ∧ (haltK.mult R q) S ≠ 0}, haltK.treeLawVisitation haltKLaw.rows () ↑S * haltK.expectedCharge haltKCharge haltKLaw.rows ↑S ≠ ⊤ := by
  haveI : IsEmpty ↥{S | ∃ q, haltKLaw.rows R q ≠ 0 ∧ (haltK.mult R q) S ≠ 0} := Set.isEmpty_coe_sort.2 (hrf0 R)
  rw [tsum_empty]; exact ENNReal.zero_ne_top
theorem hv0 (R : Unit) : haltK.treeLawVisitation haltKLaw.rows () R ≠ 0 := by rw [C4.hvi]; exact one_ne_zero
theorem hcv (R S : Unit) (h : haltK.meanMatrix haltKLaw.rows R S ≠ 0) : ∃ i : Empty, S ∈ (fun _ => Set.univ : Empty → Set Unit) i := absurd (by rw [C4.hmm]; rfl) h
theorem hlc : haltK.chargedLfp haltKCharge haltKShares = C4.hks := rfl
theorem hsc : haltK.IsSolvedCharge haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares) := by rw [hlc]; exact haltK_lfp
theorem bcp : haltKShares ∈ haltK.boundedChargeProfiles haltKCharge :=
  ⟨haltKShares_profile, by rw [iSup_unique]; exact lt_top_iff_ne_top.2 (hsc.ne_top _)⟩
theorem hjp : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (haltK.solverJacobian haltKCharge haltKShares).potential (haltK.chargedLfp haltKCharge haltKShares) ≤ C • haltK.chargedLfp haltKCharge haltKShares :=
  ⟨1, ENNReal.one_ne_top, by unfold CountableSkeleton.solverJacobian CountableSkeleton.tangentMap; rw [C4.hmm, A3.pot_zero, one_smul]⟩
theorem hpw (x : Unit → ℝ≥0∞) (R : Unit) : Tendsto (fun N : ℕ => (haltK.meanMatrix (haltK.pricingOutput haltKCharge haltKShares x) ^ N • (1 : Unit → ℝ≥0∞)) R) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
  show 0 = ((haltK.meanMatrix _ ^ N) • (1 : Unit → ℝ≥0∞)) R
  rw [C4.hmm, zero_pow (show N ≠ 0 by omega), A3.K0_smul]; rfl
theorem hhm : (haltK.meanMatrix haltKLaw.rows).IsHarmonic 0 := by rw [C4.hmm]; exact A3.K0_smul 0
theorem ch1 : haltK.chart haltKCharge haltKShares = haltKLaw.rows := funext fun R => funext fun p => (C4.hrw haltK_lfp.pricedLaw R p).trans (C4.hrw _ R p).symm
theorem hep : haltK.IsExactProfile haltKCharge haltKShares := by unfold CountableSkeleton.IsExactProfile; rw [hlc]; exact C4.hexact
theorem trl : ∑' R : Unit, haltK.treeLawVisitation haltKLaw.rows () R * ∑' p : haltK.Production R, haltKLaw.rows R p * ENNReal.ofReal |(0:ℝ)| ≠ ⊤ := by simp
theorem h_cphi (x : Unit → ℝ) (R : Unit) : (Condensation.cutGraph halt).chargedPhiAtShares o o x R = 1 := ctp x R
abbrev hp : halt.PricedGrammar := ⟨o, o, u1, oc, os, h_fx _⟩
abbrev cp : halt.CutPricing := ⟨o, o, u1, oc, os, ⟨fun _ => zero_le_one, fun R => h_cphi _ R⟩⟩
theorem c_sp : (Condensation.cutGraph halt).IsSupersolution cp.charge cp.shares u1 := cp.isFixedPoint.isSupersolution
theorem c_sb : (Condensation.cutGraph halt).IsSubsolution cp.charge cp.shares u1 := cp.isFixedPoint.isSubsolution
theorem hcl : Tendsto (fun _ : ℕ => (u1 : Unit → ℝ) - u1) atTop (𝓝 0) := by simp
theorem mm0 (Q : halt.ProdFun) : halt.meanMatrix Q = 0 := by ext R S; simp [Skeleton.meanMatrix]
theorem mv0 (Q : halt.ProdFun) (R : Unit) : (halt.meanMatrix Q).mulVec u1 R ≤ 0 * (u1 : Unit → ℝ) R := by rw [mm0]; simp
theorem af1 (Q : halt.ProdFun) (R : Unit) : (Pi.single () 1 : Unit → ℝ) R + (halt.meanMatrix Q).transpose.mulVec u1 R ≤ (u1 : Unit → ℝ) R := by rw [mm0]; simp
theorem af2 (Q : halt.ProdFun) (R : Unit) : (u1 : Unit → ℝ) R ≤ (Pi.single () 1 : Unit → ℝ) R + (halt.meanMatrix Q).transpose.mulVec u1 R := by rw [mm0]; simp
theorem hdr : halt.IsDrawnRows haltRows := haltRows_drawn
theorem hfn (R : Unit) : LawVisitation.finishProb haltRows R = 1 := by
  rw [Skeleton.finishProb_eq_ofReal_extinctionVector haltRows_proper, haltRows_extinction_one, ENNReal.ofReal_one]
theorem hvp : 0 < halt.treeLawVisitation haltRows () () := by
  unfold Skeleton.treeLawVisitation; rw [mm0, Matrix.neumannSolve, tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]
theorem hde (a b : halt.Derivation ()) : a = b := (halt_deriv_eq a).trans (halt_deriv_eq b).symm
local instance hdU : Unique (halt.Derivation ()) := ⟨⟨haltTree⟩, fun a => hde a _⟩
instance hdF : Finite (halt.Derivation ()) := inferInstance
theorem hwl (θ : ℝ) : halt.chargeCensusWall o () < (θ : EReal) := by rw [Skeleton.chargeCensusWall_eq_bot_of_finite o hdF]; exact EReal.bot_lt_coe θ
theorem hc0 : halt.chargeCensus o 0 () = 1 := by
  unfold Skeleton.chargeCensus; rw [tsum_eq_single default fun b hb => absurd (hde b _) hb]; simp
theorem hs1 (f : halt.Derivation () → ℝ) : HasSum f (f haltTree) := hasSum_single haltTree fun b hb => absurd (hde b _) hb
-- masks on halt
abbrev kS : ∀ R, (halt.maskSub hK).Production R → ℝ := fun _ _ => 1
theorem kSm : halt.IsMaskShare hK kS := ⟨fun _ _ => one_pos, fun R => by
  rw [n1]; simp; exact (Fintype.card_eq_one_iff.2 ⟨⟨(), Finset.mem_univ _⟩, fun _ => rfl⟩)⟩
theorem hr1 (R : Unit) (p : halt.Production R) : haltRows R p = 1 := by
  have h := haltRows_proper.2 R
  rw [Fintype.sum_eq_single p fun b hb => absurd (Subsingleton.elim b p) hb] at h; exact h
theorem kph (x : Unit → ℝ) (R : Unit) : (halt.maskSub hK).chargedPhiAtShares (halt.maskCharge o hK) (halt.maskSubShares hK kS) x R = 1 := by
  let q : (halt.maskSub hK).Production R := ⟨(), Finset.mem_univ _⟩
  have hU : ∀ p : (halt.maskSub hK).Production R, p = q := fun _ => rfl
  have h1 : ((halt.maskSub hK).n R : ℝ) = 1 := by
    exact_mod_cast (Fintype.card_eq_one_iff.2 ⟨q, hU⟩)
  unfold Skeleton.chargedPhiAtShares
  rw [h1, Finset.sum_eq_single_of_mem q (Finset.mem_univ _) fun b _ hb => absurd (hU b) hb]
  simp [Skeleton.maskSubShares, Skeleton.prodCharge, Skeleton.maskCharge, Skeleton.maskRestrict, Skeleton.maskDeg, n1]
  exact Or.inl rfl
theorem kgm : halt.maskChargedLfp o hK kS = u1 := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (G := halt.maskSub hK) (fun _ _ => one_pos) (fun R p => ?_) ⟨fun _ => zero_le_one, fun R => kph _ R⟩
  simp [Skeleton.maskSubShares, Skeleton.maskDeg, n1]
theorem kml (R : Unit) (p : halt.Production R) : haltRows R p = halt.maskLaw o hK kS R p := by
  rw [hr1, Skeleton.maskLaw_eq_of_mem o hK kS (Finset.mem_univ p), kgm, n1]; simp [Skeleton.prodCharge]
theorem pkl (R : Unit) (p : halt.Production R) : haltRows R p = halt.productionCountKeptLaw o o (fun _ => Finset.univ) R p := by
  have hph : ∀ x : Unit → ℝ, halt.productionCountKeptPhi o o (fun _ => Finset.univ) x = u1 := fun x => funext fun R => h_phi Unit x R
  have hl : halt.productionCountKeptChargedLfp o o (fun _ => Finset.univ) = u1 := by
    funext S; unfold Skeleton.productionCountKeptChargedLfp
    have hb : ∀ k : ℕ, ((halt.productionCountKeptPhi o o (fun _ => Finset.univ))^[k] 0) S ≤ 1 := by
      intro k; cases k with
      | zero => exact zero_le_one
      | succ k => rw [Function.iterate_succ_apply', hph]
    refine le_antisymm (ciSup_le hb) (le_ciSup_of_le ⟨1, by rintro _ ⟨k, rfl⟩; exact hb k⟩ 1 ?_)
    rw [Function.iterate_one, hph]
  rw [hr1]; unfold Skeleton.productionCountKeptLaw; rw [if_pos (Finset.mem_univ p), hl]
  simp [Skeleton.chargedPAtShares, Skeleton.prodCharge, n1]
theorem krs : () ∈ (halt.maskSub hK).reachSet () := by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl⟩
-- the two-class objects: tree skeleton
abbrev tS := BranchingDivergence.treeSkeleton
def tP : tS.PricedGrammar := CriticalEndpointWitness.exists_pricedGrammarP.choose
def tQ : tS.PricedGrammar := CriticalEndpointWitness.exists_pricedGrammarQ.choose
theorem tPo : tP.output () true = 2/5 ∧ tP.output () false = 3/5 := CriticalEndpointWitness.outputP_eq tP CriticalEndpointWitness.exists_pricedGrammarP.choose_spec.1 CriticalEndpointWitness.exists_pricedGrammarP.choose_spec.2
theorem tQo : tQ.output () true = 1/5 ∧ tQ.output () false = 4/5 := CriticalEndpointWitness.outputQ_eq tQ CriticalEndpointWitness.exists_pricedGrammarQ.choose_spec.1 CriticalEndpointWitness.exists_pricedGrammarQ.choose_spec.2
theorem tO : tS.twoLawDivergenceOrder tP.output tQ.output () = ((Real.log (25 / 16) / Real.log (3 / 2) : ℝ) : EReal) := CriticalEndpointWitness.twoLawDivergenceOrder_eq_criticalOrder tPo.1 tPo.2 tQo.1 tQo.2
theorem tO2 : tS.twoLawDivergenceOrder tP.output tQ.output () < ((2:ℝ) : EReal) := by
  rw [tO]; exact EReal.coe_lt_coe_iff.2 (CriticalEndpointWitness.criticalOrder_bounds.2.trans (by norm_num))
theorem tO1 : ((1:ℝ) : EReal) < tS.twoLawDivergenceOrder tP.output tQ.output () := by
  rw [tO]; exact EReal.coe_lt_coe_iff.2 (lt_trans (by norm_num) CriticalEndpointWitness.criticalOrder_bounds.1)
theorem tdP : tS.IsDrawnRows tP.output := priced_drawn _ tP
theorem tdQ : tS.IsDrawnRows tQ.output := priced_drawn _ tQ
theorem tcm : component tS () = Finset.univ := by ext S; simp [Condensation.mem_component_iff]
theorem trf : Refs tS () () := ⟨true, by simp⟩
theorem tna : ¬ IsAcyclicComponent tS () := fun h => h.2 trf
theorem tcy : (Finset.univ : Finset Unit) ∈ cycComponents tS := by
  classical exact Finset.mem_image.2 ⟨(), Finset.mem_filter.2 ⟨Finset.mem_univ _, tna⟩, tcm⟩
theorem tdn : ∃ R ∈ (Finset.univ : Finset Unit), R ∈ Condensation.downClosure tS () := ⟨(), Finset.mem_univ _, dn _ _⟩
theorem tbr : ∃ R ∈ (Finset.univ : Finset Unit), IsBranchingComponent tS R :=
  ⟨(), Finset.mem_univ _, (), Condensation.mem_component_self _ _, true, by unfold stayMult; rw [tcm]; simp⟩
theorem urad (M : Matrix Unit Unit ℝ) (h : 0 ≤ M () ()) : M.realRadius = M () () := by
  have h1 := congrFun (A1.unit_eigr M h) ()
  simpa [Matrix.mulVec, dotProduct, A1.one1] using h1.symm
theorem trad (α : ℝ) : (tS.meanMatrix fun R p => tP.output R p ^ α * tQ.output R p ^ (1 - α)).componentRadius (Finset.univ : Finset Unit) = 2 * (2 ^ α / 5) := by
  have hM : (tS.meanMatrix fun R p => tP.output R p ^ α * tQ.output R p ^ (1 - α)) () () = 2 * (2 ^ α / 5) := by
    rw [Skeleton.meanMatrix_apply]
    change ∑ p : Bool, (tP.output () p ^ α * tQ.output () p ^ (1 - α)) * ((tS.mult () p () : ℕ) : ℝ) = _
    rw [Fintype.sum_bool, tPo.1, tQo.1, CriticalEndpointWitness.stayWeight_eq]; simp; ring
  have hb : ∀ M : Matrix Unit Unit ℝ, M.blockOn ((Finset.univ : Finset Unit) : Set Unit) = M := by
    intro M; ext i j; simp [Matrix.blockOn]
  unfold Matrix.componentRadius; rw [hb, urad _ (by rw [hM]; positivity), hM]
theorem tr2 : 1 < (tS.meanMatrix fun R p => tP.output R p ^ (2:ℝ) * tQ.output R p ^ (1 - (2:ℝ))).componentRadius (Finset.univ : Finset Unit) := by
  rw [trad]; norm_num
theorem tss : sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ (tS.meanMatrix fun R p => tP.output R p ^ a * tQ.output R p ^ (1 - a)).componentRadius (Finset.univ : Finset Unit) ≤ 1}) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (EReal.coe_ne_top 2) (sSup_le ?_)
  rintro _ ⟨a, ⟨_, h⟩, rfl⟩
  rw [trad] at h
  refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun ha => ?_)
  have : (2:ℝ)^(2:ℝ) < 2 ^ a := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ha
  norm_num at this h; linarith
theorem tprod : tS.Productive := BranchingDivergence.treeSkeleton_productive
-- mask law over all productions
abbrev tK : tS.KeptSet := ⟨fun _ => Finset.univ, fun _ => Finset.univ_nonempty⟩
abbrev tm : ∀ R, (tS.maskSub tK).Production R → ℝ := fun R p => tP.shares R p.1
theorem fph {V : Type*} [Fintype V] {G : Skeleton V} (P : G.PricedGrammar) (K : G.KeptSet) (hK : ∀ R, K.1 R = Finset.univ) (R : V) :
    (G.maskSub K).chargedPhiAtShares (G.maskCharge P.charge K) (G.maskSubShares K fun R p => P.shares R p.1) P.solvedCharge R = P.solvedCharge R := by
  have hd : (G.maskDeg K R : ℝ) / (G.n R : ℝ) = 1 := by
    have : G.maskDeg K R = G.n R := by show (K.1 R).card = _; rw [hK]; rfl
    rw [this]; exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hn : (G.maskSub K).n R = G.n R := by rw [G.maskSub_n K]; show (K.1 R).card = _; rw [hK]; rfl
  refine Eq.trans ?_ (P.isFixedPoint.2 R)
  unfold Skeleton.chargedPhiAtShares
  rw [hn]; congr 1
  refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun p => by rw [show (K : ∀ R, Finset (G.Production R)) R = K.1 R from rfl, hK]; exact Finset.mem_univ p) _ _ fun p => ?_
  refine congrArg₂ (· * ·) ?_ (congrArg _ (G.prodCharge_maskCharge P.charge K P.solvedCharge p))
  exact (congrArg (· * P.shares R p.1) hd).trans (one_mul _)
theorem fml {V : Type*} [Fintype V] {G : Skeleton V} (P : G.PricedGrammar) (K : G.KeptSet) (hK : ∀ R, K.1 R = Finset.univ) (R : V) (p : G.Production R) :
    P.output R p = G.maskLaw P.charge K (fun R p => P.shares R p.1) R p := by
  have hm : ∀ R, (G.maskDeg K R : ℝ) / (G.n R : ℝ) = 1 := fun R => by
    have : G.maskDeg K R = G.n R := by show (K.1 R).card = _; rw [hK]; rfl
    rw [this]; exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hG : G.maskChargedLfp P.charge K (fun R p => P.shares R p.1) = P.solvedCharge :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (G := G.maskSub K) (fun R p => P.charge_pos R p.1) (fun R p => by
      show 0 < (G.maskDeg K R : ℝ) / (G.n R : ℝ) * P.shares R p.1
      rw [hm, one_mul]; exact P.isShareVector.1 R p.1) ⟨P.isFixedPoint.1, fph P K hK⟩
  rw [Skeleton.maskLaw_eq_of_mem P.charge K _ (by show p ∈ K.1 R; rw [hK]; exact Finset.mem_univ p), hG]
  rfl
theorem tmS : tS.IsMaskShare tK tm := ⟨fun R p => tP.isShareVector.1 R p.1, fun R => by
  refine Eq.trans ?_ (tP.isShareVector.2 R)
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun p => Finset.mem_univ p) _ _ fun p => rfl⟩
-- census at the wall on bh
theorem chL : bh.chargeCensus o (Real.log 2) () = 1 := by
  refine (bh.chargeCensus_unitCharge _ ()).trans ?_
  rw [SizeTargetWitness.sizeTransform_branchOrHalt_eq (a := 1) (b := 1) rfl rfl one_pos one_pos (Real.exp_pos _) (by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num)]
  rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
theorem chW : bh.chargeCensusWall o () = ((Real.log 2 : ℝ) : EReal) := by
  refine le_antisymm (Skeleton.chargeCensusWall_le_of_ne_top (by rw [chL]; exact ENNReal.one_ne_top)) ?_
  rw [Skeleton.chargeCensusWall_eq]
  refine le_sInf ?_
  rintro _ ⟨θ, hθ, rfl⟩
  refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun hlt => hθ ?_)
  refine (bh.chargeCensus_unitCharge _ ()).trans (SizeTargetWitness.sizeTransform_branchOrHalt_eq_top (a := 1) (b := 1) rfl rfl one_pos one_pos (Real.exp_pos _) ?_)
  have h1 : (1/2 : ℝ) < Real.exp (-θ) := by
    have := Real.exp_lt_exp.2 (neg_lt_neg hlt)
    rw [Real.exp_neg, Real.exp_log two_pos] at this; simpa using this
  nlinarith
theorem bad : bh.IsAdmissibleGrammar () o := B7.bh_adm
def bl : bh.Derivation () := .node b1 fun S i => (i : Fin 0).elim0
theorem bls (f : bh.Derivation () → ℝ) (h : ∀ τ, τ ≠ bl → f τ = 0) : HasSum f (f bl) := hasSum_single bl h
def dq : bh.Derivation () → ℝ := by classical exact fun τ => if τ = bl then 1 else 0
theorem dq0 (τ) : 0 ≤ dq τ := by unfold dq; split_ifs <;> norm_num
theorem dqs : HasSum dq 1 := by have := bls dq fun τ h => if_neg h; rwa [show dq bl = 1 from if_pos rfl] at this
theorem dqc : HasSum (fun τ => dq τ * Skeleton.Derivation.pathStat o τ) (dq bl * Skeleton.Derivation.pathStat o bl) := bls _ fun τ h => by rw [show dq τ = 0 from if_neg h, zero_mul]
def bb2 : bh.Derivation () := .node b0 fun _ _ => bl
theorem bps : Skeleton.Derivation.pathStat (o : bh.ProdFun) bl ≠ Skeleton.Derivation.pathStat (o : bh.ProdFun) bb2 := by
  have e : ∀ τ : bh.Derivation (), Skeleton.Derivation.pathStat (o : bh.ProdFun) τ = DerivationLaw.nodeCount τ := fun τ => Skeleton.Derivation.pathStat_unitCharge τ
  rw [e, e]; intro h; have h := Nat.cast_injective h; simp [bl, bb2, DerivationLaw.nodeCount] at h
-- critical rows on branch or halt
abbrev cR := critRows
theorem u_rch (R S : Unit) : (bh.meanMatrix cR).Reachable R S := ⟨1, one_pos, by rw [pow_one]; have := congrFun critRows_ones_left (); simp [Matrix.vecMul, dotProduct, ones] at this; cases R; cases S; show 0 < bh.meanMatrix cR () (); rw [this]; exact one_pos⟩
theorem chN (C C' : Set Unit) (h : IsCriticalClass (bh.meanMatrix cR) C) (h' : IsCriticalClass (bh.meanMatrix cR) C') (hn : C ≠ C') : ∀ c ∈ C, ∀ c' ∈ C', ¬ (bh.meanMatrix cR).Reachable c c' := absurd (critRows_class_unique C C' h h') hn
theorem cEL (C : Set Unit) (h : IsCriticalClass (bh.meanMatrix cR) C) : IsEntranceLeft (Skeleton.offspringSystem cR critRows_proper.1) C (onesOfSet C) (onesOfSet C) := by
  rw [(critRows_critical_iff C).1 h]
  refine ⟨fun _ => zero_le_one, ?_, fun _ _ => rfl, fun R hR => ?_⟩
  · rw [Skeleton.meanMatrix_offspringSystem]; exact critRows_ones_left
  · refine absurd ?_ (hR () trivial); rw [Skeleton.meanMatrix_offspringSystem]; exact u_rch _ _
theorem cER (C : Set Unit) (h : IsCriticalClass (bh.meanMatrix cR) C) : IsEntranceRight (Skeleton.offspringSystem cR critRows_proper.1) C (onesOfSet C) (onesOfSet C) := by
  rw [(critRows_critical_iff C).1 h]
  refine ⟨fun _ => zero_le_one, ?_, fun _ _ => rfl, fun R hR => ?_⟩
  · rw [Skeleton.meanMatrix_offspringSystem]; exact critRows_ones_right
  · refine absurd ?_ (hR () trivial); rw [Skeleton.meanMatrix_offspringSystem]; exact u_rch _ _
theorem cRe : ∃ C, IsCriticalClass (bh.meanMatrix cR) C ∧ ∃ c ∈ C, (bh.meanMatrix cR).Reachable () c := ⟨Set.univ, critRows_critical, (), trivial, u_rch _ _⟩
theorem cK : 0 < bh.chargeConstant cR critRows_proper o () :=
  Skeleton.chargeConstant_pos_of_one_le_criticalHeight critRows_proper (fun _ _ => zero_le_one) (fun C hC _ => ⟨(), by rw [(critRows_finishing_iff C).1 hC]; trivial, b1, critRows_positive _ _, one_pos⟩) (critRows_criticalHeight_pos ())
theorem cCl : (bh.meanMatrix cR).IsClass ((Finset.univ : Finset Unit) : Set Unit) := by
  rw [Finset.coe_univ]; exact critRows_critical.1
theorem cCr : (bh.meanMatrix cR).componentRadius (Finset.univ : Finset Unit) = 1 := B8.bh_cR
theorem cCm : (bh.meanMatrix cR).componentRadius (Finset.univ : Finset Unit) = (bh.meanMatrix cR).realRadius := cCr.trans critRows_radius.symm
theorem cUs (used) : ∃ T ∈ (Finset.univ : Finset Unit), CountFlow.UsedReaches bh used () T := ⟨(), Finset.mem_univ _, .refl⟩
theorem cLs (r : ℝ) (K : Finset Unit) (_ : (bh.meanMatrix cR).IsClass ↑K) (_ : (bh.meanMatrix cR).componentRadius K = r) (h : ∃ T ∈ K, Relation.ReflTransGen (Condensation.Refs bh) () T) : ∃ T ∈ K, ∃ T' ∈ (Finset.univ : Finset Unit), (bh.meanMatrix cR).Reachable T T' := by
  obtain ⟨T, hT, _⟩ := h; exact ⟨T, hT, (), Finset.mem_univ _, u_rch _ _⟩
theorem cLp : bh.IsLeftPerronVector cR ones := ⟨ones_nonneg, ones_ne, by rw [critRows_radius, one_smul]; exact critRows_ones_left⟩
def sg (t : ℕ) : ℝ := 1 + 1 / ((t : ℝ) + 1)
theorem sg1 (t : ℕ) : (bh.meanMatrix cR).realRadius < sg t := by rw [critRows_radius]; exact lt_add_of_pos_right 1 (by positivity)
theorem sg2 : Tendsto sg atTop (𝓝 1) := by have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1; rwa [add_zero] at this
theorem cus (R : Unit) (h : ¬ Relation.ReflTransGen (Condensation.Refs bh) () R) : ones R = 0 := absurd .refl h
theorem cvm (S : Unit) : Matrix.vecMul ones (bh.meanMatrix cR) S = 1 * ones S := by rw [one_mul]; exact congrFun critRows_ones_left S
-- two productions, two charges
abbrev t2 := T0.two
def tl (p : Fin 2) : t2.Derivation () := .node p fun _ i => (i : Fin 0).elim0
theorem tlp (p : Fin 2) : (tl p).pathStat T0.twoCharge = T0.twoCharge () p := by unfold tl; rw [Skeleton.Derivation.pathStat]; simp; rfl
theorem tne : ∃ τ τ' : t2.Derivation (), Skeleton.Derivation.pathStat T0.twoCharge τ ≠ Skeleton.Derivation.pathStat T0.twoCharge τ' := ⟨tl 0, tl 1, by rw [tlp, tlp]; norm_num [T0.twoCharge]⟩
theorem tba : Skeleton.bottleneckCharge T0.twoCharge () < t2.prodBottleneckCharge T0.twoCharge (R := ()) (1 : Fin 2) := by
  have h1 : Skeleton.bottleneckCharge T0.twoCharge () ≤ ((1:ℝ) : EReal) := (Skeleton.bottleneckCharge_le_dearestStep _ (tl 0)).trans (by unfold tl; rw [Skeleton.Derivation.dearestStep]; refine sup_le (by norm_num [T0.twoCharge]) (Finset.sup_le fun c _ => (show Fin 0 from c.2).elim0))
  refine h1.trans_lt (lt_of_lt_of_le (b := ((2:ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 one_lt_two) ?_)
  unfold Skeleton.prodBottleneckCharge; exact le_sup_of_le_left (by norm_num [T0.twoCharge])
theorem tnc : ¬ t2.IsCheapestProduction T0.twoCharge () (1 : Fin 2) := by
  unfold Skeleton.IsCheapestProduction; intro h
  have h1 := t2.minDerivationCharge_le (fun T q => (T0.twoCharge_pos T q).le) (tl 0)
  rw [tlp, h] at h1
  have h2 : ∑ S, ((t2.mult () (1 : Fin 2) S : ℕ) : ℝ) * t2.minDerivationCharge T0.twoCharge S = 0 := Finset.sum_eq_zero fun S _ => by simp
  rw [h2] at h1; norm_num [T0.twoCharge] at h1
-- drawn triple, energy, policy
theorem hen : halt.energy haltRows o o () ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((OrderHom.lfp_le (halt.energyHom haltRows o o) (a := fun _ => 1) fun R => ?_) ())
  show ∑ p : halt.Production R, _ ≤ _
  simp [hr1, n1]
def pol {V : Type*} [Fintype V] (G : Skeleton V) : G.ConductancePolicy := ⟨fun _ _ => 1, fun _ _ _ => 0, fun _ _ => zero_le_one, fun _ _ _ => le_rfl, fun _ _ => by simp⟩
theorem hpc : Condensation.IsPathClassFrom halt () := fun R _ p => by simp
theorem hvr (R : Unit) : (0:ℝ) ≤ (LawVisitation.visits haltRows () R).toReal ∧ (LawVisitation.visits haltRows () R).toReal ≤ (LawVisitation.visits haltRows () R).toReal ∧ (LawVisitation.visits haltRows () R).toReal ≤ (LawVisitation.visits haltRows () R).toReal := ⟨ENNReal.toReal_nonneg, le_rfl, le_rfl⟩
theorem hmem : (⟨(), ()⟩ : (T : Unit) × halt.Production T) ∈ haltTree.uses := by simp [haltTree]
theorem hsN (F : Unit → Unit → Prop) : True := trivial
theorem hsig : (halt.meanMatrix haltRows).realRadius < 2 := by rw [mm0, urad _ le_rfl]; norm_num
theorem lst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
-- growth grammars
theorem hrig (C : Finset Unit) (h : C ∈ cycComponents halt) (_ : ∃ R ∈ C, R ∈ Condensation.downClosure halt ()) : Condensation.IsRigid halt C := by
  classical
  obtain ⟨R, hR, _⟩ := Finset.mem_image.1 h
  exact absurd (halt_acyclic R) (Finset.mem_filter.1 hR).2
def L3 : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := ⟨0⟩
  mult _ p _ := if p = (2 : Fin 3) then 0 else 1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem L3p : L3.Productive := fun _ => .step (2 : Fin 3) fun _ h => absurd (show (if (2 : Fin 3) = 2 then 0 else 1) = 0 from if_pos rfl) h
def L3P : L3.PricedGrammar := priced L3 L3p (charge_one _) (share_one _)
theorem L3c (R S : Unit) : S ∈ component L3 R := by simp [Condensation.mem_component_iff]
theorem L3m (p : Fin 3) (h : p ≠ 2) : L3.mult () p () = 1 := if_neg h
theorem L3s (p : Fin 3) (h : p ≠ 2) : Condensation.IsStay L3 () p := ⟨(), L3c _ _, by rw [L3m p h]; exact one_ne_zero⟩
theorem L3le (p : Fin 3) : L3.mult () p () ≤ 1 := by
  by_cases h : p = 2
  · exact (show L3.mult () p () = 0 from if_pos h).trans_le zero_le_one
  · exact (L3m p h).le
theorem L3l : Condensation.IsLinearComponent L3 () := by
  refine ⟨fun h => h.2 ⟨(0 : Fin 3), by rw [L3m 0 (by decide)]; exact one_ne_zero⟩, fun S _ p => ?_⟩
  refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
  rw [Fintype.sum_unique]; exact L3le p
theorem L3h : ∃ R ∈ Condensation.downClosure L3 (), Condensation.IsLinearComponent L3 R ∧ ∃ p q, p ≠ q ∧ Condensation.IsStay L3 R p ∧ Condensation.IsStay L3 R q :=
  ⟨(), dn _ _, L3l, (0 : Fin 3), (1 : Fin 3), (by decide : (0 : Fin 3) ≠ 1), L3s 0 (by decide), L3s 1 (by decide)⟩
def L4 : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := ⟨0⟩
  mult R p _ := if R = 0 ∧ p = (0 : Fin 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem L4p : L4.Productive := fun R => .step (1 : Fin 2) fun _ h => absurd (show (if R = 0 ∧ (1 : Fin 2) = 0 then 1 else 0) = 0 from if_neg (by simp)) h
def L4P : L4.PricedGrammar := priced L4 L4p (charge_one _) (share_one _)
theorem L4z (p S : Fin 2) : L4.mult 1 p S = 0 := show (if (1 : Fin 2) = 0 ∧ p = (0 : Fin 2) then 1 else 0) = 0 from if_neg fun h => absurd h.1 (by decide)
theorem L4o (S : Fin 2) : L4.mult 0 (0 : Fin 2) S = 1 := show (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then 1 else 0) = 1 from if_pos ⟨rfl, rfl⟩
def L4t (p : Fin 2) : L4.Derivation 1 := .node p fun S i => (Fin.cast (L4z p S) i).elim0
theorem L4te : L4t 0 ≠ L4t 1 := fun h => by
  unfold L4t at h
  have h2 := (Skeleton.Derivation.node.inj h).1
  exact absurd h2 (show (0 : Fin 2) ≠ 1 by decide)
theorem L4r (S : Fin 2) : Condensation.Refs L4 0 S := ⟨(0 : Fin 2), by rw [L4o]; exact one_ne_zero⟩
theorem L4n (x S : Fin 2) (hx : x = 1) : ¬ Condensation.Refs L4 x S := by subst hx; exact fun ⟨p, h⟩ => h (L4z p S)
theorem L4c : (1 : Fin 2) ∉ component L4 0 := by
  intro h
  rcases (Condensation.mem_component_iff L4 0 1).1 h with h | h
  · exact absurd h (by decide)
  · have h1 : Relation.TransGen (Condensation.Refs L4) 1 0 := h.2
    obtain ⟨c, hc, _⟩ := Relation.TransGen.head'_iff.1 h1
    exact L4n 1 c rfl hc
theorem dn4 : (0 : Fin 2) ∈ Condensation.downClosure L4 0 := (Condensation.mem_downClosure L4 0 0).2 (Or.inl rfl)
theorem L4h : ∃ R ∈ Condensation.downClosure L4 0, ¬ Condensation.IsAcyclicComponent L4 R ∧ ∃ p, Condensation.IsStay L4 R p ∧ ∃ S ∉ Condensation.component L4 R, L4.mult R p S ≠ 0 ∧ ∃ τ τ' : L4.Derivation S, τ ≠ τ' :=
  ⟨0, dn4, fun h => h.2 (L4r 0), (0 : Fin 2), ⟨0, Condensation.mem_component_self _ _, by rw [L4o]; exact one_ne_zero⟩, 1, L4c, by rw [L4o]; exact one_ne_zero, L4t 0, L4t 1, L4te⟩
-- the golden solved charge on the tree skeleton
def tG : tS.PricedGrammar := priced tS tprod (charge_one _) (share_one _)
theorem tGl : tS.chargedLfp o o () = Real.goldenRatio := (IrrationalPricingWitness.irrational_solvedCharge_output tG rfl rfl).1
theorem tGi : Irrational (tS.chargedLfp o o ()) := by rw [tGl]; exact Real.goldenRatio_irrational
theorem q1 {V : Type*} [Fintype V] {G : Skeleton V} : ∀ (R : V) (p : G.Production R), ∃ q : ℚ, (o : G.ProdFun) R p = ↑q := fun _ _ => ⟨1, by norm_num⟩
theorem q1' {V : Type*} [Fintype V] {G : Skeleton V} : ∀ (R : V) (p : G.Production R), ∃ q : ℚ, (q : ℝ) = (o : G.ProdFun) R p := fun _ _ => ⟨1, by norm_num⟩
theorem tGe (R : Unit) : Even (minpoly ℚ (tS.chargedLfp o o R)).natDegree := by
  cases R; rw [show tS.chargedLfp o o PUnit.unit = Real.goldenRatio from tGl]
  have hp : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ).Monic := by monicity!
  have hd : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
  have h0 : Polynomial.aeval Real.goldenRatio (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ) = 0 := by
    simp [Real.goldenRatio_sq]
  have hi : IsIntegral ℚ Real.goldenRatio := ⟨_, hp, by rwa [Polynomial.aeval_def] at h0⟩
  have h2 : (minpoly ℚ Real.goldenRatio).natDegree ≤ 2 := by
    rw [← hd]; exact Polynomial.natDegree_le_natDegree (minpoly.min ℚ _ hp h0)
  have h1 := minpoly.natDegree_pos hi
  have h3 : (minpoly ℚ Real.goldenRatio).natDegree ≠ 1 := fun h => by
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.1 h
    exact Real.goldenRatio_irrational ⟨q, by simpa using hq⟩
  exact ⟨1, by omega⟩
theorem ucc (G : Skeleton Unit) : G.CycleCutRule := fun R => ⟨R, Condensation.mem_component_self _ _, fun S h => by
  obtain ⟨c, hc, _⟩ := Relation.TransGen.head'_iff.1 h
  exact hc.2.2.2.1 rfl⟩
theorem tGa : tS.chargedLfp o o () ∈ IntermediateField.adjoin ℚ (Set.range (tS.chargedLfp o o)) := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
-- certified pressure
theorem bGf : bh.IsNonnegFixedPoint o o (bh.chargedLfp o o) := (pricedOne bh branchOrHalt_productive).isFixedPoint


theorem birr : (bh.meanMat o o (bh.chargedLfp o o)).IsIrreducible := by
  have hp : ∀ p, 0 < (pricedOne bh branchOrHalt_productive).output () p := fun p => Skeleton.isPositiveLaw_of_isDrawnRows (priced_drawn bh (pricedOne bh branchOrHalt_productive)) () p
  have h : 0 < bh.meanMat o o (bh.chargedLfp o o) () () := by
    unfold Skeleton.meanMat; rw [Skeleton.meanMatrix_apply]
    refine Finset.sum_pos' (fun p _ => mul_nonneg (hp p).le (Nat.cast_nonneg _)) ⟨b0, Finset.mem_univ _, mul_pos (hp b0) (by simp [b0])⟩
  exact Matrix.IsPrimitive.isIrreducible ⟨fun _ _ => h.le, 1, one_pos, fun _ _ => by rw [pow_one]; exact h⟩
theorem bbr : ∃ R p, 2 ≤ ∑ S, bh.mult R p S := ⟨(), b0, by simp [b0]⟩
-- chain
theorem hlu (Vs : Finset Unit) (x : Unit → ℝ) (Γl : {R // R ∉ Vs} → ℝ) (h : (halt.layerSkeleton Vs).IsNonnegFixedPoint (halt.layerCharge Vs o x) (halt.layerShares Vs o) Γl) (R : {R // R ∉ Vs}) : Γl R = 1 := by
  rw [← h.2 R]
  have h1 : ∀ p : (halt.layerSkeleton Vs).Production R, (halt.layerShares Vs o) R p * ((halt.layerSkeleton Vs).prodCharge (halt.layerCharge Vs o x) Γl p)⁻¹ = 1 := by
    intro p; simp [Skeleton.layerShares, Skeleton.layerCharge, Skeleton.prodCharge, Skeleton.layerSkeleton]
  unfold Skeleton.chargedPhiAtShares
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
theorem z01 (_ : ℕ) : (0:ℝ) ≤ 0 ∧ (0:ℝ) < 1 := ⟨le_rfl, zero_lt_one⟩
theorem hl1 (g : ℝ) (h : g = 1) : (1 - (0:ℝ)) * g ≤ 1 ∧ 1 ≤ (1 + (0:ℝ)) * g := by subst h; norm_num
-- certificate frame on halt
theorem hpr : halt.chargedCertProfile o o u1 u1 = 0 := by
  ext R; simp [Skeleton.chargedCertProfile, ie0, errorVec, Matrix.mulVec, dotProduct]
theorem hfe : halt.IsChargedFeasibleProfile o o u1 (halt.chargedCertProfile o o u1 u1) := by rw [hpr]; exact fsb
theorem hrs : halt.residual o o u1 = 0 := by ext R; simp [Skeleton.residual, h_phi]
theorem hdo (d : Unit → ℕ) (hd : IsDepthAssignment d) : halt.chargedDepthOp o o u1 d 0 = 0 := by
  ext R; simp [Skeleton.chargedDepthOp, hrs]
theorem hd1 : IsDepthAssignment (fun _ : Unit => 1) := fun _ => le_rfl
theorem hmx : halt.ChargedMixedDepthRule o o u1 u1 fun _ => 1 := fun R => by
  unfold Skeleton.ChargedDepthRuleAt; rw [hpr, hdo _ hd1]
theorem hrr : halt.ruleRatio o o u1 u1 () ≤ 1 + errorNorm (u1 : Unit → ℝ) u1 / 2 := by
  rw [ie0]; simp [Skeleton.ruleRatio, h_phi]
theorem htm (x : Unit → ℝ) : halt.tangentMap o o x = 0 := by ext R S; simp [Skeleton.tangentMap]
theorem hrz (x : Unit → ℝ) : (halt.tangentMap o o x).realRadius < 1 := by rw [htm, urad _ le_rfl]; norm_num
theorem hba (x : Unit → ℝ) : ¬ halt.BracketAbstains o o x := not_le.2 (hrz x)
theorem hlf : halt.chargedLfp o o = u1 := ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint oc os.1 (h_fx _)
theorem hsp : halt.shareStepPredictor o o o = u1 := by
  unfold Skeleton.shareStepPredictor Skeleton.shareStepDifferential; rw [hlf]
  have : halt.shareDifferential o o u1 (fun R p => (o : halt.ProdFun) R p - (o : halt.ProdFun) R p) = 0 := by ext R; simp [Skeleton.shareDifferential]
  rw [this]; simp
theorem hspS : halt.IsSupersolution o o (halt.shareStepPredictor o o o) := by rw [hsp]; exact h_sp _
theorem hcs (R : Unit) : (GrammarChange.refl halt).carriedState (u1 : Unit → ℝ) u1 R ≤ 1 * (u1 : Unit → ℝ) R := by
  simp [GrammarChange.carriedState, GrammarChange.refl]
-- two rules that halt
theorem H2f : (Condensation.cutGraph H2).IsNonnegFixedPoint o o u1 := by
  refine ⟨fun _ => zero_le_one, fun R => ?_⟩
  have h1 : ∀ p : (Condensation.cutGraph H2).Production R, (o : (Condensation.cutGraph H2).ProdFun) R p * ((Condensation.cutGraph H2).prodCharge o u1 p)⁻¹ = 1 := by
    intro p; simp [Skeleton.prodCharge, Condensation.cutGraph]
  unfold Skeleton.chargedPhiAtShares
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
theorem H2n : (1 : Fin 2) ∉ component H2 0 := by
  intro h
  rcases (Condensation.mem_component_iff H2 0 1).1 h with h | h
  · exact absurd h (by decide)
  · have h1 : Relation.TransGen (Condensation.Refs H2) 1 0 := h.2
    obtain ⟨c, ⟨_, hc⟩, _⟩ := Relation.TransGen.head'_iff.1 h1
    exact hc rfl
-- error norms at constants
theorem enc (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) : errorNorm (fun _ : Unit => a) (fun _ => b) = (b - a) / a := by
  have h0 : 0 ≤ (b - a) / a := div_nonneg (sub_nonneg.2 hb) ha.le
  simp only [errorNorm, errorVec, Matrix.weightedSupNorm, Finset.univ_unique, Finset.sup_singleton]
  rw [abs_of_nonneg (sub_nonneg.2 hb), Real.coe_toNNReal _ h0]
theorem h2s : halt.IsSupersolution o o (fun _ => 2) := ⟨fun _ => zero_le_two, fun R => by rw [h_phi]; norm_num⟩
theorem h5s : halt.IsSubsolution o o (fun _ => 1/2) := ⟨fun _ => by norm_num, fun R => by rw [h_phi]; norm_num⟩
theorem en2 : errorNorm (u1 : Unit → ℝ) (fun _ => 2) = 1 := by rw [enc 1 2 one_pos one_le_two]; norm_num
theorem en5 : 0 < errorNorm (fun _ : Unit => (1/2 : ℝ)) u1 := by rw [enc _ 1 (by norm_num) (by norm_num)]; norm_num
def nk (k : ℕ) : ℕ → Unit → ℝ
  | 0 => u1
  | n + 1 => fun S => (1 + (1/2 : ℝ) ^ (k+3)) * halt.newtonStep o o (nk k n) S
theorem nk2 (k n : ℕ) (S : Unit) : nk k (n + 1) S ≤ (1 + (1/2 : ℝ) ^ (k+3) * halt.chargeSlack o (halt.newtonStep o o (nk k n)) / 2) * ((1 + (1/2 : ℝ) ^ (k+3)) * halt.newtonStep o o (nk k n) S) := by
  rw [csl]; show (1 + (1/2 : ℝ) ^ (k+3)) * halt.newtonStep o o (nk k n) S ≤ _; rw [nst]
  have : (0:ℝ) < (1/2) ^ (k+3) := by positivity
  nlinarith
theorem hps : halt.HasProductiveSupport o := (Skeleton.hasProductiveSupport_iff_productive fun _ _ => one_pos).2 (hP _)
theorem hmz (R : Unit) : Polynomial.aeval ((halt.chargedLfp o o R : ℝ) : ℂ) (minpoly ℚ (halt.chargedLfp o o R)) = 0 := by
  have := Polynomial.aeval_algebraMap_apply ℂ (halt.chargedLfp o o R) (minpoly ℚ (halt.chargedLfp o o R))
  rw [minpoly.aeval, map_zero] at this; exact this
-- one rule that refers only to itself
def bc : bh.ProdFun := fun _ (p : Fin 2) => if p = 0 then 1 else 3/5
theorem bqp : bh.IsPositiveCharge bc := fun _ p => by unfold bc; split_ifs <;> norm_num
theorem bqs (t : ℝ) (R : Unit) : bh.chargedPhiAtShares bc o (fun _ => t) R = 2 / ((1 + 2 * t)⁻¹ + 5/3) := by
  unfold Skeleton.chargedPhiAtShares
  have h2 : (bh.n R : ℝ) = 2 := by exact_mod_cast (show Fintype.card (Fin 2) = 2 from rfl)
  rw [h2]; congr 1
  change ∑ p : Fin 2, (1:ℝ) * (bc () p + ∑ S, ((bh.mult () p S : ℕ) : ℝ) * t)⁻¹ = _
  rw [Fin.sum_univ_two]; norm_num [bc]
theorem bqf : bh.IsNonnegFixedPoint bc o u1 := ⟨fun _ => zero_le_one, fun R => by rw [bqs]; norm_num⟩
theorem bq2 : bh.IsSupersolution bc o (fun _ => 2) := ⟨fun _ => zero_le_two, fun R => by rw [bqs]; norm_num⟩
theorem bre : relError (u1 : Unit → ℝ) (fun _ => 2) () = errorNorm (u1 : Unit → ℝ) (fun _ => 2) := by rw [en2]; norm_num [relError]
theorem e2p : 0 < errorNorm (u1 : Unit → ℝ) (fun _ => 2) := by rw [en2]; exact one_pos
theorem bsr : ∃ p, bh.mult () p () ≠ 0 := ⟨b0, by simp [b0]⟩
def hhP : H2.PricedGrammar := pricedOne H2 (hP _)
abbrev kV : H2.KeptSet := ⟨fun _ => Finset.univ, fun _ => Finset.univ_nonempty⟩
theorem hhr (R : Fin 2) (p : H2.Production R) : hhP.output R p = 1 := by
  have h := hhP.output_isProperLaw.2 R
  rw [Fintype.sum_eq_single p fun b hb => absurd (Subsingleton.elim b p) hb] at h; exact h
theorem hhk (R : Fin 2) (p : H2.Production R) : hhP.output R p = H2.productionCountKeptLaw o o (fun _ => Finset.univ) R p := by
  have hph : ∀ x : Fin 2 → ℝ, H2.productionCountKeptPhi o o (fun _ => Finset.univ) x = u1 := fun x => funext fun R => h_phi (Fin 2) x R
  have hl : H2.productionCountKeptChargedLfp o o (fun _ => Finset.univ) = u1 := by
    funext S; unfold Skeleton.productionCountKeptChargedLfp
    have hb : ∀ k : ℕ, ((H2.productionCountKeptPhi o o (fun _ => Finset.univ))^[k] 0) S ≤ 1 := by
      intro k; cases k with
      | zero => exact zero_le_one
      | succ k => rw [Function.iterate_succ_apply', hph]
    refine le_antisymm (ciSup_le hb) (le_ciSup_of_le ⟨1, by rintro _ ⟨k, rfl⟩; exact hb k⟩ 1 ?_)
    rw [Function.iterate_one, hph]
  rw [hhr]; unfold Skeleton.productionCountKeptLaw; rw [if_pos (Finset.mem_univ p), hl]
  simp [Skeleton.chargedPAtShares, Skeleton.prodCharge, n1]
theorem hhn : (1 : Fin 2) ∉ (H2.maskSub kV).reachSet 0 := by
  classical
  intro h
  have h1 := (Finset.mem_filter.1 h).2
  generalize h0 : (1 : Fin 2) = x at h1
  cases h1 with
  | refl => exact absurd h0 (by decide)
  | step _ p _ hp => exact hp rfl
theorem hhu (used) : ¬ CountFlow.UsedReaches H2 used 0 1 := by
  intro h
  generalize h0 : (1 : Fin 2) = x at h
  cases h with
  | refl => exact absurd h0 (by decide)
  | step _ q _ hm => exact hm rfl
def tl0 : tS.Derivation () := .node false fun S i => (Fin.cast (show tS.mult () false S = 0 from BranchingDivergence.treeSkeleton_mult false) i).elim0
theorem tl0m : (⟨(), false⟩ : (T : Unit) × tS.Production T) ∈ tl0.uses := by unfold tl0; simp only [Skeleton.Derivation.uses]; exact List.mem_cons_self
theorem hpt : halt.twoLawPoweredSum haltRows haltRows 1 () ≠ ⊤ := by
  unfold Skeleton.twoLawPoweredSum
  rw [tsum_eq_single haltTree fun b hb => absurd (hde b _) hb]
  first
    | exact ENNReal.ofReal_ne_top
    | (simp [Skeleton.Derivation.prob, haltTree, hr1])
-- E5: mask rows, enumerations
theorem mPr (R : Unit) : (halt.maskSub hK).IsProductive R := mP _ R
theorem hM : halt.IsMaskPricingFrom () haltRows := ⟨hK, fun R _ => mPr R, o, oc, kS, kSm, haltRows_proper, haltRows_subcritical, fun R _ p => kml R p⟩
theorem hF1 : Finite (halt.Derivation ()) := hdF
theorem bcy : ¬ Condensation.IsAcyclicBelow bh () := fun h => boom_not_acyclic () (h () (dn _ _))
theorem tcyb : ¬ Condensation.IsAcyclicBelow tS () := fun h => tna (h () (dn _ _))
theorem rcy : ¬ Condensation.IsAcyclicBelow B8.rs () := fun h => (h () (dn _ _)).2 ⟨true, by simp⟩
theorem bnc : DerivationLaw.nodeCount bl < DerivationLaw.nodeCount bb2 := by simp [bl, bb2, DerivationLaw.nodeCount]
theorem hsx (P : halt.PricedGrammar) : (Pi.single () 1 : Unit → ℝ) = Pi.single () 1 + P.meanMat.transpose.mulVec (Pi.single () 1) := by
  rw [show P.meanMat = 0 from mm0 _, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]
theorem hsy (P : halt.CutPricing) : (Pi.single () 1 : Unit → ℝ) = Pi.single () 1 + P.drawnMean.transpose.mulVec (Pi.single () 1) := by
  rw [show P.drawnMean = 0 from mm0 _, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]
theorem hx0 (P : halt.PricedGrammar) (f : Unit → ℝ) : f = f + P.meanMat.mulVec f := by rw [show P.meanMat = 0 from mm0 _]; simp
theorem hy0 (P : halt.CutPricing) (f : Unit → ℝ) : f = f + P.drawnMean.mulVec f := by rw [show P.drawnMean = 0 from mm0 _]; simp
-- siblings
abbrev bi0 : (S : Unit) × Fin (bh.mult () b0 S) := ⟨(), ⟨0, by simp [b0]⟩⟩
abbrev bi1 : (S : Unit) × Fin (bh.mult () b0 S) := ⟨(), ⟨1, by simp [b0]⟩⟩
theorem bij : bi0 ≠ bi1 := fun h => by simp [bi0, bi1] at h
def rsl : bh.NodeSelection () := Skeleton.rootSelection bh ()
abbrev SA : Set (bh.Derivation ()) := bh.selectedApplies rsl (R := ()) b0
noncomputable def sμ := bh.derivationMeasure subRows subRows_proper ()
theorem sμs (τ : bh.Derivation ()) : sμ {τ} = ENNReal.ofReal (Skeleton.Derivation.prob subRows τ) := RootConditioning.derivationMeasure_singleton _ subRows_proper subRows_subcritical τ
theorem sel_app (t : bh.Derivation ()) (ch : ∀ S, Fin (bh.mult () b0 S) → bh.Derivation S) (h : t = .node b0 ch) : t ∈ SA := by
  subst h; exact ⟨[], rfl, ch, Skeleton.Derivation.subAt_nil _⟩
theorem sμ0 : sμ (SA) ≠ 0 := by
  intro h
  have h1 := MeasureTheory.measure_mono_null (Set.singleton_subset_iff.2 (sel_app bb2 _ rfl)) h
  exact Skeleton.derivationMeasure_singleton_ne_zero _ subRows_proper subRows_positive subRows_subcritical bb2 h1
def t11 : bh.Derivation () := .node b0 fun _ _ => bl
def t22 : bh.Derivation () := .node b0 fun _ _ => bb2
noncomputable def mμ : Measure (bh.Derivation ()) := (1/2 : ℝ≥0∞) • Measure.dirac t11 + (1/2 : ℝ≥0∞) • Measure.dirac t22
open Classical in
noncomputable def fS : ((T : Unit) × bh.Derivation T) → ℝ := fun x => if x = ⟨(), bl⟩ then 1 else 0
theorem bl2 : bl ≠ bb2 := fun h => by have := bnc; rw [h] at this; exact lt_irrefl _ this
theorem c11 (i : Fin 2) (d : bh.Derivation ()) : bh.selectedChild rsl (R := ()) (p := b0) ⟨(), (i : Fin 2)⟩ (.node b0 fun _ _ => d) = ⟨(), d⟩ := by
  unfold Skeleton.selectedChild
  show ((some [] : Option (List (Unit × ℕ))).bind _).getD _ = _
  rw [Option.bind_some, List.nil_append, Skeleton.Derivation.subAt_cons_node, dif_pos (show i.1 < bh.mult () b0 () from i.2), Skeleton.Derivation.subAt_nil]; rfl
theorem dind {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (x : Ω) (X Y : Ω → ℝ) : ProbabilityTheory.IndepFun X Y (Measure.dirac x) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  rw [Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply]
  by_cases h1 : x ∈ X ⁻¹' s <;> by_cases h2 : x ∈ Y ⁻¹' t <;> simp [Set.indicator, h1, h2]
theorem mcond : ProbabilityTheory.cond mμ (SA) = mμ := by
  have a1 := sel_app t11 _ rfl
  have a2 := sel_app t22 _ rfl
  have hr : mμ.restrict (SA) = mμ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    unfold mμ; rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact a1) _, Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact a2) _⟩
  have h1 : mμ (SA) = 1 := by
    unfold mμ; rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply_of_mem a1, Measure.dirac_apply_of_mem a2]
    simp [ENNReal.inv_two_add_inv_two]
  unfold ProbabilityTheory.cond; rw [hr, h1]; simp
theorem mpos : ∃ (sel' : bh.NodeSelection ()) (R' : Unit) (p' : bh.Production R') (i' j' : (S : Unit) × Fin (bh.mult R' p' S)) (f g : ((T : Unit) × bh.Derivation T) → ℝ), i' ≠ j' ∧ 0 < bh.siblingMutualInfo mμ sel' p' i' j' f g := by
  refine ⟨rsl, (), b0, bi0, bi1, fS, fS, bij, ?_⟩
  unfold Skeleton.siblingMutualInfo; rw [show ProbabilityTheory.cond mμ (bh.selectedApplies rsl (R := ()) b0) = mμ from mcond]; unfold mμ
  have v1 : ∀ i : Fin 2, fS (bh.selectedChild rsl (R := ()) (p := b0) ⟨(), (i : Fin 2)⟩ t11) = 1 := fun i => by unfold t11; rw [c11]; exact if_pos rfl
  have v2 : ∀ i : Fin 2, fS (bh.selectedChild rsl (R := ()) (p := b0) ⟨(), (i : Fin 2)⟩ t22) = 0 := fun i => by unfold t22; rw [c11]; exact if_neg fun h => bl2 (by simpa using h.symm)
  have key : ∀ i : Fin 2, (Measure.dirac t11 : Measure (bh.Derivation ())) ((fun τ => fS (bh.selectedChild rsl (R := ()) (p := b0) ⟨(), (i : Fin 2)⟩ τ)) ⁻¹' {1}) ≠ (Measure.dirac t22 : Measure (bh.Derivation ())) ((fun τ => fS (bh.selectedChild rsl (R := ()) (p := b0) ⟨(), (i : Fin 2)⟩ τ)) ⁻¹' {1}) := by
    intro i
    rw [Measure.dirac_apply, Measure.dirac_apply, Set.indicator_of_mem (by exact v1 i), Set.indicator_of_notMem (by intro h; have : fS _ = 1 := h; rw [v2 i] at this; exact zero_ne_one this)]
    exact one_ne_zero
  exact SiblingInformation.mutualInfo_mix_pos Measurable.of_discrete Measurable.of_discrete (dind _ _ _) (dind _ _ _) (by simp) (by simp) (by simp [ENNReal.inv_two_add_inv_two]) (key 0) (key 1)
-- charge inference on halt
theorem slm (σ) : halt.selectionMatrix haltRows σ = 0 := by ext R S; simp [Skeleton.selectionMatrix]
theorem slr (σ) : (halt.selectionMatrix haltRows σ).realRadius < 1 := by rw [slm, urad _ le_rfl]; exact zero_lt_one
theorem slb (E : Unit → ℝ) : halt.selectionBellman haltRows E = 0 := by ext R; simp [Skeleton.selectionBellman]
theorem slq (E : Unit → ℝ) (R : Unit) : (u1 : Unit → ℝ) R = 1 + halt.selectionBellman haltRows E R := by rw [slb]; simp
theorem slg (σ) (x y : Unit → ℝ) : (halt.selectionMatrix haltRows σ).mulVec x = halt.selectionBellman haltRows y := by rw [slm, slb, Matrix.zero_mulVec]
theorem hIR : (u1 : Unit → ℝ) ∈ halt.inferenceRegion haltRows := by
  refine ⟨fun _ => one_pos, fun R p => ?_⟩
  simp only [Skeleton.candidateCharge, Skeleton.impliedCharge, hr1, n1]; simp
theorem hIC : (halt.inferredCharges haltRows).Nonempty := ⟨_, u1, hIR, rfl⟩
theorem hdc (R : Unit) : R ∈ Condensation.downClosure halt () := dn _ _
theorem spl {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) : ((G.maskSub hQ.support).precondition s).IsProperLaw ((G.maskSub hQ.support).restrictProdFun s (G.supportRestrict Q Q hQ.isKeptSet_supportMask)) :=
  Skeleton.IsProperLaw.restrictProdFun ⟨fun R (p : (G.maskSub hQ.support).Production R) => hQ.1 R p.1, fun R => ImportedLaw.sum_supportRestrict hQ⟩ s
theorem spn : (((halt.maskSub haltRows_proper.support).precondition ()).inferredCharges ((halt.maskSub haltRows_proper.support).restrictProdFun () (halt.supportRestrict haltRows haltRows haltRows_proper.isKeptSet_supportMask))).Nonempty := by
  refine ⟨_, fun _ => 1, ⟨fun _ => one_pos, fun R p => ?_⟩, rfl⟩
  have hq : ((halt.maskSub haltRows_proper.support).restrictProdFun () (halt.supportRestrict haltRows haltRows haltRows_proper.isKeptSet_supportMask)) R p = 1 := hr1 _ _
  have hz : ∑ S, ((((halt.maskSub haltRows_proper.support).precondition ()).mult R p S : ℕ) : ℝ) * (1:ℝ) = 0 := Finset.sum_eq_zero fun S _ => by
    rw [show ((halt.maskSub haltRows_proper.support).precondition ()).mult R p S = 0 from rfl]; simp
  have hn : (0:ℝ) < (((halt.maskSub haltRows_proper.support).precondition ()).n R : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  unfold Skeleton.candidateCharge Skeleton.impliedCharge
  refine lt_of_lt_of_eq (one_div_pos.2 hn) ?_
  refine (sub_zero _).symm.trans (congrArg₂ _ ?_ hz.symm)
  exact congrArg _ ((mul_one _).symm.trans (congrArg _ hq.symm))
def tq (a : ℝ) : t2.ProdFun := fun _ (p : Fin 2) => if p = 0 then a else 1 - a
theorem tqs (a : ℝ) (R : Unit) : ∑ p : t2.Production R, tq a R p = 1 := by
  change ∑ p : Fin 2, tq a () p = 1; rw [Fin.sum_univ_two]; simp [tq]
theorem tqp {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : t2.IsProperLaw (tq a) := ⟨fun R p => by unfold tq; split_ifs <;> linarith, tqs a⟩
theorem tqo {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : t2.IsPositiveLaw (tq a) := fun R p => by unfold tq; split_ifs <;> linarith
theorem tmm (Q : t2.ProdFun) : t2.meanMatrix Q = 0 := by ext R S; rw [Skeleton.meanMatrix_apply]; simp
theorem tqb (Q : t2.ProdFun) : t2.IsSubcriticalLaw Q := (Matrix.realRadius_lt_one_iff _).1 (by rw [tmm, urad _ le_rfl]; exact zero_lt_one)
theorem tqv : ∃ R p, 0 < t2.treeLawVisitation (tq 1) () R ∧ tq 1 R p = 0 := by
  refine ⟨(), (1 : Fin 2), ?_, by simp [tq]⟩
  unfold Skeleton.treeLawVisitation; rw [tmm, Matrix.neumannSolve, tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]
-- natural domain on halt
theorem hnd (θ : halt.ProdFun) : θ ∈ NaturalDomain.natDomain (G := halt) () := by
  show NaturalDomain.treeTotal θ () ≠ ⊤
  unfold NaturalDomain.treeTotal
  rw [tsum_eq_single haltTree fun b hb => absurd (hde b _) hb]; exact ENNReal.ofReal_ne_top
theorem hni (θ : halt.ProdFun) : θ ∈ interior (NaturalDomain.natDomain (G := halt) ()) := by
  rw [Set.eq_univ_of_forall hnd, interior_univ]; trivial
theorem hpre : halt.IsPreconditioned () := fun _ => .refl
theorem bpre : bh.IsPreconditioned () := boom_preconditioned ()
theorem iq (S : ℕ → ℝ → ℝ≥0∞) (h : ∃ t ∈ A2.grid.gridTuples 10, WideningGrid.Qualifies S 10 t) : ∃ t ∈ A2.grid.gridTuples 10, WideningGrid.Qualifies (WideningGrid.intervalStrata S S t.β) 10 t := by
  obtain ⟨t, ht, hq⟩ := h
  refine ⟨t, ht, ?_⟩
  rwa [show WideningGrid.intervalStrata S S t.β = S from by funext n b; simp [WideningGrid.intervalStrata]]
-- self loop
theorem rlW : B8.rs.sizeWall B8.lh () = ENNReal.ofReal (B8.rs.sizeWall B8.lh ()).toReal := (ENNReal.ofReal_toReal B8.lWt.ne).symm
theorem rlp : 0 < (B8.rs.sizeWall B8.lh ()).toReal := by rw [B8.lW]; norm_num
theorem rlb (S : Unit) (_ : S ∈ Condensation.component B8.rs ()) (T : Unit) (_ : Condensation.Refs B8.rs S T) (h : T ∉ Condensation.component B8.rs ()) : BranchingGap.sizeTransform B8.rs B8.lh (B8.rs.sizeWall B8.lh ()).toReal T ≠ ⊤ := absurd (B8.lm T) h
theorem htp : Skeleton.Derivation.prob haltRows haltTree = 1 := by simp [haltTree, Skeleton.Derivation.prob, hr1]
theorem htm1 (T : Unit) : ∑' τ : halt.Derivation T, ENNReal.ofReal (Skeleton.Derivation.prob haltRows τ) = 1 := by
  cases T; rw [tsum_eq_single haltTree fun b hb => absurd (hde b _) hb, htp, ENNReal.ofReal_one]
theorem hts1 (T : Unit) : ∑' τ : halt.Derivation T, (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (Skeleton.Derivation.prob haltRows τ) ≠ ⊤ := by
  cases T; rw [tsum_eq_single haltTree fun b hb => absurd (hde b _) hb]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
theorem hbf (μ : Measure (halt.Derivation ())) : ProbabilityTheory.Occupancy.BoundedFibers (id : halt.Derivation () → halt.Derivation ()) μ 1 := by
  intro y; refine Set.encard_le_one_iff.2 fun a b _ _ => hde a b
theorem hhc (μ : Measure (halt.Derivation ())) : Tendsto (fun x => Real.log (ProbabilityTheory.Occupancy.heavyFiberCard (id : halt.Derivation () → halt.Derivation ()) μ x : ℕ) / Real.log x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun x => ?_
  have h : ProbabilityTheory.Occupancy.heavyFiberCard (id : halt.Derivation () → halt.Derivation ()) μ x ≤ 1 := ciSup_le' fun y => (Set.ncard_le_one (Set.toFinite _)).2 fun a _ b _ => hde a b
  interval_cases ProbabilityTheory.Occupancy.heavyFiberCard (id : halt.Derivation () → halt.Derivation ()) μ x <;> simp
theorem hps1 (k : ℝ) : halt.poweredSum haltRows k () ≠ ⊤ ∧ halt.poweredSum haltRows k () = 1 := by
  have : halt.poweredSum haltRows k () = 1 := by
    unfold Skeleton.poweredSum; rw [tsum_eq_single haltTree fun b hb => absurd (hde b _) hb, htp]; simp
  exact ⟨by rw [this]; exact ENNReal.one_ne_top, this⟩
theorem hcl2 : ((2 : ℕ) : ℝ≥0∞) ≤ 2 * 1 * halt.renyiDiversity haltRows 2 () + 1 := by
  unfold Skeleton.renyiDiversity; rw [if_neg (by norm_num), (hps1 2).2, ENNReal.one_rpow]; norm_num
theorem upq (α : ℝ) (hα : α ∈ Set.Ioc (0:ℝ) 1) (h : halt.IsMaskProductive (halt.supportMask haltRows) ()) :
    (halt.restrictToKept (halt.supportMask haltRows) () h).chart (fun _ _ => 1) (fun _ _ => 1) = halt.keptProdFun (halt.supportMask haltRows) () h (halt.geometricMixtureRows haltRows haltRows α) := by
  have h1 : ∀ (Q : halt.ProdFun), halt.IsProperLaw Q → ∀ R p, Q R p = 1 := fun Q hQ R p => by
    have h := hQ.2 R
    rw [Fintype.sum_eq_single p fun b hb => absurd (Subsingleton.elim b p) hb] at h; exact h
  funext R p
  refine Eq.trans ?_ (h1 _ (Skeleton.isProperLaw_geometricMixtureRows haltRows_proper haltRows_subcritical haltRows_proper haltRows_subcritical haltRows_positive ⟨hα.1.le, hα.2⟩) _ _).symm
  have hG : (halt.restrictToKept (halt.supportMask haltRows) () h).Productive := (Skeleton.restrictToKept_isPreconditioned_productive halt _ h).2
  have hp := (priced (halt.restrictToKept (halt.supportMask haltRows) () h) hG (charge_one _) (share_one _)).output_isProperLaw
  have hs := hp.2 R
  rw [Fintype.sum_eq_single p fun b hb => absurd (Subtype.ext (Subsingleton.elim b.1 p.1)) hb] at hs
  exact hs
theorem hnC : ¬ ∃ C, IsCriticalClass (halt.meanMatrix haltRows) C ∧ ∃ c ∈ C, (halt.meanMatrix haltRows).Reachable () c := by
  rintro ⟨C, h, _⟩
  have h2 := h.2
  rw [mm0, show Matrix.blockOn (0 : Matrix Unit Unit ℝ) C = 0 from by ext i j; simp [Matrix.blockOn], Matrix.spectralRadius_zero_map_ofReal] at h2
  exact zero_ne_one h2
-- branching skeleton
theorem tcu : ({()} : Finset Unit) ∈ cycComponents tS := by rw [show ({()} : Finset Unit) = Finset.univ from rfl]; exact tcy
theorem tdu : ∃ R ∈ ({()} : Finset Unit), R ∈ Condensation.downClosure tS () := ⟨(), Finset.mem_singleton_self _, dn _ _⟩
theorem tbu : ∃ R ∈ ({()} : Finset Unit), IsBranchingComponent tS R := by rw [show ({()} : Finset Unit) = Finset.univ from rfl]; exact tbr
theorem tbd : ∃ R ∈ Condensation.downClosure tS (), IsBranchingComponent tS R := by obtain ⟨R, _, h⟩ := tbr; exact ⟨R, dn _ _, h⟩
theorem tGd : tS.IsDrawnRows tG.output := priced_drawn _ tG
theorem tGr (β : ℝ) : (tS.poweredMatrix tG.output β).componentRadius {()} = 2 * BranchingDivergence.stayOutput ^ β := BranchingDivergence.componentRadius_poweredMatrix tG rfl rfl β
theorem tG1 : (tS.poweredMatrix tG.output BranchingDivergence.componentOrder).componentRadius {()} = 1 := BranchingDivergence.componentRadius_componentOrder tG rfl rfl
theorem co0 : 0 < BranchingDivergence.componentOrder := div_pos (Real.log_pos one_lt_two) BranchingDivergence.log_inv_stayOutput_pos
theorem co1 : BranchingDivergence.componentOrder < 1 := by
  unfold BranchingDivergence.componentOrder
  rw [div_lt_one BranchingDivergence.log_inv_stayOutput_pos]
  refine Real.log_lt_log two_pos ?_
  have h := BranchingDivergence.stayOutput_bounds
  rw [lt_div_iff₀ h.1]; linarith
theorem cI : BranchingDivergence.componentOrder ∈ Set.Icc (0:ℝ) 1 := ⟨co0.le, co1.le⟩
theorem cJ : BranchingDivergence.componentOrder ∈ Set.Ioo (0:ℝ) 1 := ⟨co0, co1⟩
theorem cH : BranchingDivergence.componentOrder / 2 ∈ Set.Ioo (0:ℝ) 1 := ⟨half_pos co0, (half_lt_self co0).trans co1⟩
theorem tGh : 1 < (tS.poweredMatrix tG.output (BranchingDivergence.componentOrder / 2)).componentRadius {()} := by
  rw [tGr]
  have h2 := BranchingDivergence.two_mul_rpow_componentOrder
  have hp := BranchingDivergence.stayOutput_bounds.1
  set x := BranchingDivergence.stayOutput ^ (BranchingDivergence.componentOrder / 2) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hp _
  have h3 : x * x = BranchingDivergence.stayOutput ^ BranchingDivergence.componentOrder := by rw [hx, ← Real.rpow_add hp, add_halves]
  nlinarith
theorem tGe1 : tS.discoveryExponent tG.output () = BranchingDivergence.divergenceOrder := BranchingDivergence.discoveryExponent_eq tG rfl rfl
theorem tGp : 0 < tS.discoveryExponent tG.output () := by rw [tGe1]; exact BranchingDivergence.divergenceOrder_pos
theorem tGt : tS.poweredSum tG.output (tS.discoveryExponent tG.output ()) () ≠ ⊤ := by
  rw [tGe1]; exact BranchingDivergence.poweredSum_ne_top_of_le tG rfl rfl BranchingDivergence.divergenceOrder_pos.le ((BranchingDivergence.four_mul_rpow_le_one_iff _).2 le_rfl)
theorem tGz : tS.realPressure tG.output () (tS.discoveryExponent tG.output ()) = 0 := by
  haveI : Nonempty ((R : Unit) × tS.Production R) := ⟨⟨(), true⟩⟩
  exact (realPressure_discoveryExponent_eq_zero tGd tGp (PricedDiscoveryLaw.discoveryExponent_lt_one tGd ())).1
theorem tpr : tS.IsPreconditioned () := fun _ => .refl
theorem tw1 : tS.criticalOrder tG.output () < ((2 : ℝ) : EReal) := by
  refine lt_of_le_of_lt (sInf_le ⟨tS.discoveryExponent tG.output (), tGt, rfl⟩) (EReal.coe_lt_coe_iff.2 ?_)
  exact (PricedDiscoveryLaw.discoveryExponent_lt_one tGd ()).trans one_lt_two
theorem tw2 : ((-1 : ℝ) : EReal) < tS.criticalOrder tG.output () := lt_of_lt_of_le (show ((-1 : ℝ) : EReal) < ((0 : ℝ) : EReal) from EReal.coe_lt_coe_iff.2 (by norm_num)) (BatchCollision.zero_le_criticalOrder_of_not_isAcyclicBelow tGd tcyb)
theorem tgr : 0 < tS.censusGrowth tG.output () := CensusShapeTheory.zero_lt_censusGrowth_of_exists_isBranchingComponent tprod _ tbd
theorem tng : -tS.pressure tG.output () 0 < ((Real.log 1 : ℝ) : EReal) := by
  rw [Real.log_one, EReal.coe_zero, EReal.neg_lt_comm, neg_zero]; exact tgr
theorem hpb (β : ℝ) : halt.pressure haltRows () β = ⊥ := pressure_eq_bot_of_finite _ _ hdF
theorem hgr : halt.censusGrowth haltRows () ≤ 0 := (hpb 0).le.trans bot_le
theorem hgb (β : ℝ) : ((Real.log 1 : ℝ) : EReal) < -halt.pressure haltRows () β := by rw [hpb, EReal.neg_bot]; exact EReal.coe_lt_top _
theorem tif : Infinite (tS.Derivation ()) := DerivationCount.infinite_derivation_of_cyclic ((absorbing_iff_productive _).2 tprod) ⟨(), .single trf, .single trf⟩
theorem thf (ν : ((R : Unit) × tS.Production R) → ℝ) (h : tS.IsFlowTable () ν) : ν = fun _ => 1/2 := by
  have h1 := h.2.1; have h2 := h.2.2.2 ()
  rw [Fintype.sum_sigma] at h1 h2
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1 h2
  change ∑ p : Bool, ν ⟨(), p⟩ = 1 at h1
  change ∑ p : Bool, ν ⟨(), p⟩ = ∑ p : Bool, ν ⟨(), p⟩ * ((tS.mult () p () : ℕ) : ℝ) at h2
  rw [Fintype.sum_bool] at h1
  rw [Fintype.sum_bool, Fintype.sum_bool, BranchingDivergence.treeSkeleton_mult, BranchingDivergence.treeSkeleton_mult] at h2
  norm_num at h2
  funext ⟨R, p⟩; cases R
  cases p
  · change ν ⟨(), false⟩ = 1/2; linarith
  · change ν ⟨(), true⟩ = 1/2; linarith
theorem tfM (Q : tS.ProdFun) (ν : ((R : Unit) × tS.Production R) → ℝ) (h : tS.IsFlowTable () ν) : Skeleton.flowLogMean Q ν ≤ Skeleton.flowLogMean Q fun _ => 1/2 := by rw [thf ν h]
theorem tfm (Q : tS.ProdFun) (ν : ((R : Unit) × tS.Production R) → ℝ) (h : tS.IsFlowTable () ν) : Skeleton.flowLogMean Q (fun _ => 1/2) ≤ Skeleton.flowLogMean Q ν := by rw [thf ν h]
theorem tsc (S : Set Unit) : (tS.meanMatrix tG.output).StronglyConnectedOn S := by
  intro i _ j _
  refine ⟨1, one_pos, ?_⟩
  rw [pow_one, Skeleton.meanMatrix_apply]; cases i; cases j
  change 0 < ∑ p : Bool, tG.output () p * ((tS.mult () p () : ℕ) : ℝ)
  rw [Fintype.sum_bool, BranchingDivergence.treeSkeleton_mult, BranchingDivergence.treeSkeleton_mult]
  have := tG.output_pos () true
  simp; exact this
theorem tb2 : ∃ R ∈ Condensation.downClosure tS (), ∃ p, 2 ≤ ∑ T, tS.mult R p T := ⟨(), dn _ _, true, by simp⟩
-- masked tree
theorem ucm (H : Skeleton Unit) : component H () = Finset.univ := by ext S; simp [Condensation.mem_component_iff]
theorem mrf : Refs (tS.maskSub tK) () () := ⟨⟨true, Finset.mem_univ _⟩, by show tS.mult () true () ≠ 0; simp⟩
theorem mcy : (Finset.univ : Finset Unit) ∈ cycComponents (tS.maskSub tK) := by
  classical exact Finset.mem_image.2 ⟨(), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => h.2 mrf⟩, ucm _⟩
theorem mdn : ∃ R ∈ (Finset.univ : Finset Unit), R ∈ Condensation.downClosure (tS.maskSub tK) () := ⟨(), Finset.mem_univ _, dn _ _⟩
theorem mbr : ∃ R ∈ (Finset.univ : Finset Unit), IsBranchingComponent (tS.maskSub tK) R :=
  ⟨(), Finset.mem_univ _, (), Condensation.mem_component_self _ _, ⟨true, Finset.mem_univ _⟩, by
    unfold stayMult; rw [ucm]; show 2 ≤ ∑ S : Unit, tS.mult () true S; simp⟩
theorem mtf (α : ℝ) : (fun R p => (tS.twoLawFactor tP.output tQ.output α R p).toReal) = fun R p => tP.output R p ^ α * tQ.output R p ^ (1 - α) := by
  funext R p
  have h1 := tP.output_pos R p; have h2 := tQ.output_pos R p
  unfold Skeleton.twoLawFactor
  rw [if_pos h1, ENNReal.toReal_mul, ENNReal.ofReal_rpow_of_pos h1, ENNReal.ofReal_rpow_of_pos h2, ENNReal.toReal_ofReal (Real.rpow_nonneg h1.le _), ENNReal.toReal_ofReal (Real.rpow_nonneg h2.le _)]
theorem mr2 : 1 < (tS.meanMatrix fun R p => (tS.twoLawFactor tP.output tQ.output 2 R p).toReal).componentRadius (Finset.univ : Finset Unit) := by rw [mtf]; exact tr2
theorem mss : sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ (tS.meanMatrix fun R p => (tS.twoLawFactor tP.output tQ.output a R p).toReal).componentRadius (Finset.univ : Finset Unit) ≤ 1}) ≠ ⊤ := by
  simp only [mtf]; exact tss
theorem hpm : Condensation.IsPathClassFrom (halt.maskSub hK) () := fun R _ p => by
  refine le_trans (le_of_eq (Finset.sum_eq_zero fun S _ => ?_)) zero_le_one
  rfl
-- frontiers on bh
noncomputable def bW : ℝ := (bh.sizeWall subRows ()).toReal
theorem bW0 : 0 < bW := B8.sub_wall_pos
theorem bWe : bh.sizeWall subRows () = ENNReal.ofReal bW := (ENNReal.ofReal_toReal B8.sub_wall.ne).symm
theorem bin (t : ℝ) : bh.shareLogits subRows + t • (1 : bh.ProdFun) ∈ interior (NaturalDomain.natDomain (G := bh) ()) ↔ t < Real.log bW := by
  have h := (NaturalDomain.natDomain_sizeTilt bh () subRows subRows_positive).2.2 (Real.exp t) (Real.exp_pos t)
  rw [Real.log_exp] at h
  rw [h, bWe, ENNReal.ofReal_lt_ofReal_iff bW0, Real.lt_log_iff_exp_lt bW0]
theorem bfr : Real.log bW ∈ frontier {t : ℝ | bh.shareLogits subRows + t • (1 : bh.ProdFun) ∈ interior (NaturalDomain.natDomain (G := bh) ())} := by
  rw [show {t : ℝ | bh.shareLogits subRows + t • (1 : bh.ProdFun) ∈ interior (NaturalDomain.natDomain (G := bh) ())} = Set.Iio (Real.log bW) from Set.ext bin, frontier_Iio]; rfl
theorem bi0' : bh.shareLogits subRows ∈ interior (NaturalDomain.natDomain (G := bh) ()) :=
  ((NaturalDomain.interior_natDomain_eq_safe bh branchOrHalt_productive () bpre).2.2.1 subRows ⟨subRows_proper, subRows_positive, subRows_subcritical⟩).1
theorem bi1' : bh.shareLogits subRows + (0:ℝ) • (1 : bh.ProdFun) ∈ interior (NaturalDomain.natDomain (G := bh) ()) := by rw [zero_smul, add_zero]; exact bi0'
theorem bs0 : bh.shareLogits subRows + ∑ i : Fin 1, (0 : Fin 1 → ℝ) i • (fun _ : Fin 1 => (1 : bh.ProdFun)) i ∈ interior (NaturalDomain.natDomain (G := bh) ()) := by simpa using bi0'
theorem bsf : (fun _ : Fin 1 => Real.log bW) ∈ frontier {l : Fin 1 → ℝ | bh.shareLogits subRows + ∑ i, l i • (fun _ : Fin 1 => (1 : bh.ProdFun)) i ∈ interior (NaturalDomain.natDomain (G := bh) ())} := by
  have h : {l : Fin 1 → ℝ | bh.shareLogits subRows + ∑ i, l i • (fun _ : Fin 1 => (1 : bh.ProdFun)) i ∈ interior (NaturalDomain.natDomain (G := bh) ())} = (Homeomorph.funUnique (Fin 1) ℝ) ⁻¹' Set.Iio (Real.log bW) := by
    ext l; simp only [Set.mem_setOf_eq, Fin.sum_univ_one]; exact bin (l 0)
  rw [h, ← Homeomorph.preimage_frontier, frontier_Iio]; rfl
theorem bgr (Q : bh.ProdFun) : 0 < bh.censusGrowth Q () := by
  refine CensusShapeTheory.zero_lt_censusGrowth_of_exists_isBranchingComponent branchOrHalt_productive _ ⟨(), dn _ _, boom_branching ()⟩
theorem blp : bh.IsLeftPerronVector subRows u1 := ⟨fun _ => zero_le_one, fun h => one_ne_zero (congrFun h ()), A1.unit_eig _ (by rw [Skeleton.meanMatrix_apply]; exact Finset.sum_nonneg fun p _ => mul_nonneg (subRows_proper.1 _ p) (Nat.cast_nonneg _))⟩
theorem bho (C : Finset Unit) : C ∈ ({Finset.univ} : Finset (Finset Unit)) ↔ bh.IsHeightOneCriticalComponent cR () C := by
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨B8.bh_crit, ⟨(), Finset.mem_univ _, .refl⟩, fun K hK _ => B8.bh_univ K hK.1⟩
  · intro h; exact B8.bh_univ C h.1.1
theorem buC (C : Finset Unit) (h : C ∈ ({Finset.univ} : Finset (Finset Unit))) (R : Unit) (_ : ones R ≠ 0) : ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs bh) T R := by
  rw [Finset.mem_singleton] at h; subst h; exact ⟨R, Finset.mem_univ _, .refl⟩
theorem bfc : bh.IsFinishingCriticalClass cR ((Finset.univ : Finset Unit) : Set Unit) := by rw [Finset.coe_univ]; exact critRows_finishing
theorem bpp (C : Set Unit) (h : IsCriticalClass (bh.meanMatrix cR) C) : IsClassPerronPair (bh.meanMatrix cR) C (onesOfSet C) (onesOfSet C) := critRows_pairs' C ((critRows_finishing_iff C).2 ((critRows_critical_iff C).1 h))
-- self loop
theorem rps : Condensation.IsPathClassFrom B8.rs () := fun R _ (p : Bool) => by cases p <;> simp [RigidSelfLoopWitness.skeleton]
theorem rif : Infinite (B8.rs.Derivation ()) := SelfLoopTiltOrderWitness.infinite_derivation
-- five rules
def fP : CumulantSourceWitness.fiveRule.PricedGrammar := CumulantSourceWitness.fifthSource_witness.1.choose
theorem fc : fP.charge = CumulantSourceWitness.fourthCharge := CumulantSourceWitness.fifthSource_witness.1.choose_spec.1
theorem fs : fP.shares = CumulantSourceWitness.fiveRule.equalShares := CumulantSourceWitness.fifthSource_witness.1.choose_spec.2
theorem f1 (p q : CumulantSourceWitness.fiveRule.Production 2) : fP.prodSolvedCharge 2 p = fP.prodSolvedCharge 2 q := by
  obtain ⟨h1, h2, -⟩ := CumulantSourceWitness.fourth_values fP fc fs
  have h : ∀ p : Bool, fP.prodSolvedCharge 2 p = 5/2 := fun p => by cases p <;> assumption
  exact (h p).trans (h q).symm
theorem f2 : ∃ p q : CumulantSourceWitness.fiveRule.Production 2, fP.offspringAggregate fP.charge 2 2 p ≠ fP.offspringAggregate fP.charge 2 2 q := by
  obtain ⟨-, -, -, k0, k1, -⟩ := CumulantSourceWitness.fourth_values fP fc fs
  obtain ⟨u1, u2, -⟩ := CumulantSourceWitness.fiveRule_offspring (fP.cumulantVector fP.charge 2)
  refine ⟨true, false, fun h => ?_⟩
  have h' : ∑ S, (CumulantSourceWitness.fiveRule.mult 2 true S : ℝ) * fP.cumulantVector fP.charge 2 S = ∑ S, (CumulantSourceWitness.fiveRule.mult 2 false S : ℝ) * fP.cumulantVector fP.charge 2 S := h
  rw [u1, u2, k0, k1] at h'; norm_num at h'
-- stay rule
abbrev sR := PathRuleSpreadWitness.stayRule 1
theorem sad : sR.IsAdmissibleGrammar () (fun _ _ => 1) := CensusGapOneRule.isAdmissibleGrammar_stayRule 1 fun _ _ => one_pos
theorem swl : sR.chargeCensusWall (fun _ _ => 1) () < ((Real.log 2 : ℝ) : EReal) := EntropyPerChargeWitness.mem_entropyPerChargeRates_single.1
theorem sw1 : sR.chargeCensus (fun _ _ => 1) (Real.log 2) () = 1 := EntropyPerChargeWitness.mem_entropyPerChargeRates_single.2.1
theorem srf : Refs sR () () := ⟨true, by simp⟩
theorem sif : Infinite (sR.Derivation ()) := DerivationCount.infinite_derivation_of_cyclic ((absorbing_iff_productive _).2 sad.productive) ⟨(), .single srf, .single srf⟩
theorem swe : sR.chargeCensusWall (fun _ _ => 1) () = ((Skeleton.exists_chargeCensusWall_eq_of_infinite (G := sR) (s := ()) (γ := fun _ _ => 1) (fun _ _ => one_pos) sif).choose : EReal) := (Skeleton.exists_chargeCensusWall_eq_of_infinite (G := sR) (s := ()) (γ := fun _ _ => 1) (fun _ _ => one_pos) sif).choose_spec.2
-- two productions
theorem ttl (τ : t2.Derivation ()) : ∃ p, tl p = τ := by
  cases τ with | node p ch => exact ⟨p, congrArg _ (funext fun S => funext fun i => (i : Fin 0).elim0)⟩
theorem tlb : Function.Bijective tl := ⟨fun p q h => by
  have h' := congrArg (fun τ => Skeleton.Derivation.pathStat T0.twoCharge τ) h
  simp only [tlp] at h'
  fin_cases p <;> fin_cases q <;> simp [T0.twoCharge] at h' ⊢, ttl⟩
theorem tfn : Finite (t2.Derivation ()) := Finite.of_surjective tl tlb.2
theorem tcd : Nat.card (t2.Derivation ()) = 2 := by rw [← Nat.card_congr (Equiv.ofBijective tl tlb), Nat.card_eq_fintype_card, Fintype.card_fin]
theorem tad : t2.IsAdmissibleGrammar () T0.twoCharge := ⟨fun _ => CountFlow.UsedReaches.refl, fun _ => .step (0 : Fin 2) fun _ h => absurd rfl h, fun _ _ _ => T0.twoCharge_pos _ _⟩
theorem tlo : t2.minDerivationCharge T0.twoCharge () < 3/2 := lt_of_le_of_lt (minDerivationCharge_le (G := t2) (γ := T0.twoCharge) (fun R p => (T0.twoCharge_pos R p).le) (tl 0)) (by rw [tlp]; norm_num [T0.twoCharge])
theorem thi : ∃ τ : t2.Derivation (), (3/2 : ℝ) < Skeleton.Derivation.pathStat T0.twoCharge τ := ⟨tl 1, by rw [tlp]; norm_num [T0.twoCharge]⟩
theorem twb : t2.chargeCensusWall T0.twoCharge () < ((0 : ℝ) : EReal) := by rw [Skeleton.chargeCensusWall_eq_bot_of_finite _ tfn]; exact EReal.bot_lt_coe 0
theorem tmr (τ : t2.Derivation ()) : Skeleton.Derivation.prob (t2.maxEntropyRows T0.twoCharge 0) τ = 1/2 := by
  rw [prob_maxEntropyRows_zero_eq_inv_card tad tfn, tcd]; norm_num
theorem ths (f : t2.Derivation () → ℝ) : HasSum f (f (tl 0) + f (tl 1)) := by
  rw [← (Equiv.ofBijective tl tlb).hasSum_iff]
  have := hasSum_fintype (f ∘ (Equiv.ofBijective tl tlb))
  rwa [Fin.sum_univ_two] at this
theorem tsa : HasSum (fun τ : t2.Derivation () => Skeleton.Derivation.prob (t2.maxEntropyRows T0.twoCharge 0) τ * Skeleton.Derivation.pathStat T0.twoCharge τ) (3/2) := by
  convert ths _ using 1
  rw [tmr, tmr, tlp, tlp]; norm_num [T0.twoCharge]
def tqh : t2.Derivation () → ℝ := fun _ => 1/2
theorem tq1 : HasSum tqh 1 := by convert ths _ using 1; norm_num [tqh]
theorem tq2 : HasSum (fun τ => tqh τ * Skeleton.Derivation.pathStat T0.twoCharge τ) (3/2) := by
  convert ths _ using 1; unfold tqh; rw [tlp, tlp]; norm_num [T0.twoCharge]
theorem trd : Skeleton.ReachesDiffer (tq (1/3)) (tq (1/2)) () := ⟨(), .refl, (0 : Fin 2), by norm_num [tq]⟩
theorem tnt (P Q : t2.ProdFun) : Skeleton.NoTwoDiffering P Q := fun R p x => (x.2 : Fin 0).elim0
theorem tpf (P Q : t2.ProdFun) : Skeleton.IsPosteriorFactor P Q () fun _ => 1 := ⟨fun _ _ => one_pos, fun _ => rfl, fun _ _ _ _ _ h => absurd rfl h⟩
-- mixture on halt
theorem hnd' (P : halt.ProdFun) (R : Unit) : ¬ Skeleton.ReachesDiffer P P R := fun ⟨_, _, _, h⟩ => h rfl
theorem hnt (P Q : halt.ProdFun) : Skeleton.NoTwoDiffering P Q := fun R p x => (x.2 : Fin 0).elim0
theorem hpf (P Q : halt.ProdFun) : Skeleton.IsPosteriorFactor P Q () fun _ => 1 := ⟨fun _ _ => one_pos, fun _ => rfl, fun _ _ _ _ _ h => absurd rfl h⟩
theorem hhf : (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
theorem hmi (τ : halt.Derivation ()) : (Skeleton.mixtureLaw haltRows haltRows haltRows_proper haltRows_proper () (1/2)) {τ} = ENNReal.ofReal (Skeleton.Derivation.prob haltRows τ) := by
  unfold Skeleton.mixtureLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, RootConditioning.derivationMeasure_singleton _ haltRows_proper haltRows_subcritical τ, ← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
theorem hsw (Q : halt.ProdFun) : halt.sizeWall Q () = ⊤ := sizeWall_eq_top_of_finite hdF
theorem hsk (L : ℕ) (τ : halt.Derivation ()) (h : 1 ≤ DerivationSizeCount.sizeCount halt () L) : DerivationLaw.nodeCount τ ≤ L := by
  have : 0 < Nat.card {τ : halt.Derivation () // DerivationLaw.nodeCount τ ≤ L} := h
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.1 this).1
  rwa [hde τ x]
theorem hrk (o) (Q : halt.ProdFun) (L : ℕ) (τ : halt.Derivation ()) : SizeEnumeration.probRankUpTo o Q L τ < 1 := by
  have h2 : IsEmpty {t : halt.Derivation () // DerivationLaw.nodeCount t ≤ L ∧ SizeEnumeration.ProbBefore o Q t τ} := ⟨fun ⟨t, _, h⟩ => by
    rw [hde t τ] at h
    simp [SizeEnumeration.ProbBefore] at h⟩
  unfold SizeEnumeration.probRankUpTo
  rw [Nat.card_eq_zero.2 (Or.inl h2)]; exact one_pos
theorem hc1 : ((1 : ℕ) : ℕ∞) ≤ ENat.card (halt.Derivation ()) := by
  haveI := hdF
  rw [ENat.card_eq_coe_natCard]; exact_mod_cast Nat.card_pos_iff.2 ⟨⟨haltTree⟩, hdF⟩
-- remaining facts
theorem hst (x : ℝ) (hx : 0 < x) (Q : halt.ProdFun) (hQ : halt.IsPositiveCharge Q) (R : Unit) : BranchingGap.sizeTransform halt Q x R ≠ ⊤ ∧ BranchingGap.sizeTransform halt Q x R ≠ 0 := by
  cases R
  unfold BranchingGap.sizeTransform
  rw [tsum_eq_single haltTree fun b hb => absurd (hde b _) hb]
  refine ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top, mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 hx).ne') (ENNReal.ofReal_pos.2 ?_).ne'⟩
  exact RootConditioning.prob_pos hQ haltTree
theorem hsp1 : halt.IsProperLaw (halt.sizeTiltRows halt.unitCharge 1) :=
  isProperLaw_sizeTiltRows (fun _ _ => zero_le_one) zero_le_one (fun R => (hst 1 one_pos _ (fun _ _ => one_pos) R).1) (fun R => (hst 1 one_pos _ (fun _ _ => one_pos) R).2)
theorem hsw1 : ENNReal.ofReal 1 < halt.sizeWall halt.unitCharge () := by rw [hsw]; exact ENNReal.ofReal_lt_top
theorem hee : halt.energyStep haltRows o o 1 ≤ 1 := by
  intro R
  unfold Skeleton.energyStep
  rw [Fintype.sum_eq_single (Classical.arbitrary (halt.Production R)) fun b hb => absurd (Subsingleton.elim b _) hb]
  have h : ∑ S, (halt.mult R (Classical.arbitrary (halt.Production R)) S : ℝ≥0∞) * (1 : Unit → ℝ≥0∞) S = 0 := Finset.sum_eq_zero fun S _ => by
    rw [show halt.mult R (Classical.arbitrary (halt.Production R)) S = 0 from rfl]; simp
  rw [h, hr1, n1]; simp
def rP : B8.rs.PricedGrammar := priced B8.rs RigidSelfLoopWitness.skeleton_productive (charge_one _) (share_one _)
theorem rPd : B8.rs.IsDrawnRows rP.output := priced_drawn _ rP
theorem rPr (β : ℝ) : 0 < (B8.rs.poweredMatrix rP.output β).componentRadius (Condensation.downClosure B8.rs ()) := by
  have hc : Condensation.downClosure B8.rs () = Finset.univ := by ext x; exact ⟨fun _ => Finset.mem_univ _, fun _ => dn _ _⟩
  rw [hc]
  change 0 < ((B8.rs.poweredMatrix rP.output β).blockOn ((Finset.univ : Finset Unit) : Set Unit)).realRadius
  rw [show (B8.rs.poweredMatrix rP.output β).blockOn ((Finset.univ : Finset Unit) : Set Unit) = B8.rs.poweredMatrix rP.output β from by ext i j; simp [Matrix.blockOn]]
  have h : 0 < B8.rs.poweredMatrix rP.output β () () := by
    change 0 < ∑ p : Bool, rP.output () p ^ β * ((B8.rs.mult () p () : ℕ) : ℝ)
    rw [Fintype.sum_bool]
    have h1 := Real.rpow_pos_of_pos (rP.output_pos () true) β
    simp [RigidSelfLoopWitness.skeleton]; exact h1
  rw [urad _ h.le]; exact h
noncomputable def swt : ℝ := (Skeleton.exists_chargeCensusWall_eq_of_infinite (G := sR) (s := ()) (γ := fun _ _ => 1) (fun _ _ => one_pos) sif).choose
theorem swe' : sR.chargeCensusWall (fun _ _ => 1) () = (swt : EReal) := swe
theorem hsk' {X : Prop} (L : ℕ) (τ : halt.Derivation ()) (h : 1 ≤ DerivationSizeCount.sizeCount halt () L ∧ X) : DerivationLaw.nodeCount τ ≤ L := hsk L τ h.1
theorem hpp : halt.poweredStep haltRows 1 (halt.poweredSum haltRows 1) = halt.poweredSum haltRows 1 := BatchCollision.poweredStep_poweredSum _ haltRows_proper zero_le_one
theorem e1x : (1:ℝ) < 10 := by norm_num
theorem hIoc : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := ⟨one_pos, le_rfl⟩
theorem hIcc : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
theorem rnb (R : Unit) (_ : R ∈ Condensation.downClosure B8.rs ()) : ¬ Condensation.IsBranchingComponent B8.rs R := by
  rintro ⟨S, _, p, h⟩
  have h1 : stayMult B8.rs S p ≤ 1 := (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (rps S (dn _ _) p)
  omega
theorem hcm (h) : () ∈ halt.keptReachSet (halt.supportMask haltRows) () h := (Skeleton.mem_keptReachSet _ _ h).2 .refl
instance tnse : Nonempty ((R : Unit) × tS.Production R) := ⟨⟨(), true⟩⟩

end
end HY.Store.E5

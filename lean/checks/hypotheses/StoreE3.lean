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
/- StoreE3.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.E3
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
theorem mx1 (a c : halt.ProdFun) (S : Unit) : max (Real.log (Condensation.walkCount halt u1 S) + ∑ q : halt.Production S, a S q * Real.log (1 + Condensation.inSum halt u1 S q / c S q)) 0 = 0 := by rw [sr0]; simp
theorem mx2 (a c : halt.ProdFun) (S : Unit) : max (-(Real.log (Condensation.walkCount halt u1 S) + ∑ q : halt.Production S, a S q * Real.log (1 + Condensation.inSum halt u1 S q / c S q))) 0 = 0 := by rw [sr0]; simp
theorem hss (R : Unit) : haltK.shareScale haltKShares R ≠ ⊤ := ((haltKShares_scale_le R).trans_lt ENNReal.one_lt_top).ne

end
end HY.Store.E3

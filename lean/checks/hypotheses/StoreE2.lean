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
/- StoreE2.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.E2
noncomputable section
section e2a
open CountableSkeleton
theorem ts1 (R : Unit) (f : haltK.Production R → ℝ≥0∞) : ∑' p, f p = f (default : halt.Production R) := tsum_eq_single _ fun q hq => absurd (Subsingleton.elim _ _) hq
theorem nr (R S : Unit) : ¬ haltK.Refs R S := fun ⟨p, h⟩ => h (DFunLike.congr_fun (C4.hm0 R p) S)
theorem cs1 (N : ∀ R, haltK.Production R → ℝ≥0∞) : haltK.IsCountSystemSolution haltKCharge N (fun _ => 1) := fun R _ _ => by
  rw [mul_one]; exact tsum_congr fun p => by rw [C4.hp1, mul_one]
theorem hh0 : (haltK.meanMatrix haltKLaw.rows).IsHarmonic (fun _ => 0) := by unfold NonnegKernel.IsHarmonic; rw [C4.hmm]; exact A3.K0_smul _
theorem sz1 : (LabeledCopy.rootedCopy haltK (fun _ => ℕ) ()).extinctionVector (LabeledCopy.sizeTable haltK haltKLaw.rows () fun _ => 1) none = 1 := by
  refine (LabeledCopy.extinctionVector_maskedTable_none_eq_tsum _ _ _ _).trans ?_
  simp only [one_mul]
  rw [tsum_derivMass]; exact C4.hxt _ _
theorem bcp : haltKShares ∈ haltK.boundedChargeProfiles haltKCharge := ⟨haltKShares_profile, (iSup_le fun R => (C4.hks1 R).le).trans_lt ENNReal.one_lt_top⟩
theorem lfT (R : Unit) : haltK.chargedLfp haltKCharge haltKShares R ≠ ⊤ := haltK_lfp.ne_top R
theorem hRFk : haltK.HasPositiveRuleFloor haltKCharge haltKShares := fun R => by rw [ts1]; exact ENNReal.div_ne_top (haltKShares_unnormalized R _).2 (ENNReal.coe_ne_zero.2 (haltKCharge_pos R _).ne')
theorem usc {ι : Type*} [Primcodable ι] : ENNReal.IsUpperSemicomputable fun _ : ι => (1:ℝ≥0∞) := by
  have h := (ENNReal.isComputable_ofFracCode (Computable.const (FracCode.ofNat 1) : Computable fun _ : ι => FracCode.ofNat 1)).2
  exact (congrArg ENNReal.IsUpperSemicomputable (funext fun _ => by simp)).mp h
def c0 : haltK.PrefixCode := ⟨fun _ _ => [], fun R p q _ => Subsingleton.elim p q, fun R u hu v hv _ => by obtain ⟨_, rfl⟩ := hu; obtain ⟨_, rfl⟩ := hv; rfl⟩
def cu {V : Type*} (G : CountableSkeleton V) : G.PrefixCode := G.nonempty_productionEnumeration.some.unaryCode
theorem hrb1 : haltK.RefsBoundedBy 1 := fun R p => (C4.hrb R p).trans zero_le_one
theorem n1 (R : Unit) (p : haltK.Production R) : haltKLaw.rows R p = haltK.ruleMass haltKLaw.rows R * haltKLaw.rows R p := by
  rw [C4.hrm, C4.hrw]; simp
def lpQ : C4.lpK.ProperLaw := ⟨fun _ => PMF.pure ()⟩
theorem lpX (Q : C4.lpK.ProperLaw) (R : Unit) : C4.lpK.extinctionVector Q.rows R = 0 := extinctionVector_eq_zero_of_not_isProductive _ (C4.lpN R)
theorem emt (R : Unit) : ∃ t : ℝ, 1 < t ∧ ∑' p : haltK.Production R, haltKShares R p * ENNReal.ofReal t ^ haltK.refCount p ≠ ⊤ :=
  ⟨2, one_lt_two, by rw [ts1]; exact ENNReal.mul_ne_top (haltKShares_unnormalized R _).2 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)⟩
end e2a
section e2b
open CountableSkeleton
def pγ : ∀ n, passStop.Production n → ℝ≥0 := fun n b => if (show Bool from b) then 2⁻¹ ^ n else 1
def pm : ∀ n, passStop.Production n → ℝ≥0∞ := fun n b => if (show Bool from b) then 1 else 2⁻¹ ^ n
theorem pγp : passStop.IsPositiveCharge pγ := fun n b => by unfold pγ; split_ifs <;> positivity
theorem pmu : passStop.IsUnnormalizedShares pm := fun n b => by
  unfold pm; split_ifs
  · exact ⟨one_pos, ENNReal.one_ne_top⟩
  · exact ⟨ENNReal.pow_pos (by simp) _, ENNReal.pow_ne_top (by simp)⟩
theorem pmF : passStop.HasPositiveRuleFloor pγ pm := hasPositiveRuleFloor_of_hasFiniteProductions (fun _ => inferInstanceAs (Finite Bool)) pγp fun R p => (pmu R p).2
theorem ptP : passStop.IsProductionPath (fun n => n) (fun _ => (true : Bool)) := fun n => by
  change (Finsupp.single (n + 1) 1 : ℕ →₀ ℕ) (n + 1) ≠ 0; simp
theorem ptS (n : ℕ) : passStop.productionPathShareProduct pm (fun n => n) (fun _ => (true : Bool)) n = 1 := by
  unfold CountableSkeleton.productionPathShareProduct
  refine Finset.prod_eq_one fun i _ => ?_
  change (1 : ℝ≥0∞) / ((Finsupp.single (i + 1) 1 : ℕ →₀ ℕ) (i + 1) : ℕ) = 1
  simp
theorem tw2 : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := by rw [ENNReal.tsum_geometric]; simp
theorem ptR : ∑' n, passStop.productionPathResistance pγ pm (passStop.structuralBound pγ pm) (fun n => n) (fun _ => (true : Bool)) n ≠ ⊤ := by
  refine ne_top_of_le_ne_top tw2 (ENNReal.tsum_le_tsum fun n => le_of_eq ?_)
  unfold CountableSkeleton.productionPathResistance CountableSkeleton.productionPathOffCharge
  rw [ptS]
  classical
  have h : ∀ D : DecidableEq ℕ, @Finset.erase ℕ D (passStop.mult n (true : Bool)).support (n + 1) = ∅ := fun D => by
    ext S
    simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finset.notMem_empty, iff_false, not_and, not_not]
    exact fun h => Finsupp.single_eq_of_ne h
  beta_reduce
  simp only [h, Finset.sum_empty, add_zero]
  simp [pγ, pm, ENNReal.inv_pow]
theorem ptC : ∑' n, passStop.productionPathSideConductance pγ pm (fun n => n) (fun _ => (true : Bool)) n ≠ ⊤ := by
  refine ne_top_of_le_ne_top tw2 (ENNReal.tsum_le_tsum fun n => le_of_eq ?_)
  unfold CountableSkeleton.productionPathSideConductance
  rw [ptS, one_mul]
  refine (tsum_fintype (β := Bool) _).trans ?_
  simp [pγ, pm]
theorem pxs : passStop.IsSolvedCharge pγ pm (passStop.chargedLfp pγ pm) := isSolvedCharge_chargedLfp passStop_productive pmu pmF
theorem pgx : passStop.IsSolvedCharge pγ pm (OrderHom.gfp (passStop.chargedPhiAtShares pγ pm)) :=
  ⟨fun R => lt_of_lt_of_le (pxs.pos R) ((show passStop.chargedLfp pγ pm ≤ OrderHom.gfp (passStop.chargedPhiAtShares pγ pm) from OrderHom.lfp_le_gfp _) R), fun R => ne_top_of_le_ne_top (structuralBound_lt_top pγ pmu (passStop_productive R)).ne (gfp_le_structuralBound pγ pmu R), OrderHom.map_gfp _⟩
end e2b
section e2c
open CountableSkeleton
/-! two rules: `true` refers to `false`, which stops -/
def rf : CountableSkeleton Bool where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := if R then Finsupp.single false 1 else 0
theorem rfm (p : rf.Production true) : rf.mult true p false ≠ 0 := by change (Finsupp.single false 1 : Bool →₀ ℕ) false ≠ 0; simp
theorem rfr (R S : Bool) (p : rf.Production R) (h : rf.mult R p S ≠ 0) : R = true ∧ S = false := by
  cases R
  · exact absurd rfl h
  · exact ⟨rfl, by by_contra h2; exact h (Finsupp.single_eq_of_ne h2)⟩
theorem rfp : rf.Productive := fun R => by
  have h0 : rf.IsProductive false := .step () fun S h => absurd rfl h
  cases R
  · exact h0
  · exact .step () fun S h => (rfr _ _ _ h).2 ▸ h0
theorem rfs : rf.IsShareProfile fun _ _ => 1 := ⟨fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩, fun R => by
  change ∑' _ : Unit, (1:ℝ≥0∞) = 1
  rw [tsum_fintype]; simp⟩
theorem rfF : rf.HasPositiveRuleFloor (fun _ _ => 1) fun _ _ => 1 := hasPositiveRuleFloor_of_hasFiniteProductions (fun _ => inferInstanceAs (Finite Unit)) (fun _ _ => one_pos) fun _ _ => ENNReal.one_ne_top
theorem rfn : ¬ rf.Reach false true := fun h => by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨S, ⟨p, hp⟩, _⟩
  · exact absurd h (by decide)
  · exact absurd rfl hp
theorem rfc : (false : Bool) ∉ rf.component true := fun h => rfn h.2
def rD : ∀ T : Bool, rf.Block (rf.component true) T := fun T => .node () fun S i => .node () fun S' i' => absurd (Finsupp.mem_support_iff.1 (Finsupp.mem_support_iff.2 (Nat.ne_of_gt (Nat.zero_lt_of_lt i'.2)))) (by
  classical
  intro h
  have h1 : rf.mult S () S' ≠ 0 := fun h0 => h (by rw [Finsupp.filter_apply, h0]; exact ite_self _)
  have h2 : rf.mult T () S ≠ 0 := fun h0 => (Nat.ne_of_gt (Nat.zero_lt_of_lt i.2)) (by rw [Finsupp.filter_apply, h0]; exact ite_self _)
  have e1 := (rfr _ _ _ h1).1; have e2 := (rfr _ _ _ h2).2
  exact absurd (e1.symm.trans e2) (by decide))
/-! two rules without references, two charges -/
def tG : CountableSkeleton Bool := C4.hN Bool Unit
theorem tph (γ : ∀ R, tG.Production R → ℝ≥0) (x : Bool → ℝ≥0∞) (R : Bool) : tG.chargedPhiAtShares γ (fun _ _ => 1) x R = γ R () := by
  change (∑' p : Unit, (1:ℝ≥0∞) / tG.prodCharge γ x p)⁻¹ = _
  rw [tsum_fintype, Fintype.sum_unique]
  have : tG.prodCharge γ x (R := R) (() : Unit) = γ R () := by
    unfold CountableSkeleton.prodCharge
    rw [show tG.mult R (() : Unit) = 0 from rfl]; simp
  exact (congrArg (fun z => (1 / z)⁻¹) this).trans (by simp)
theorem tlf (γ : ∀ R, tG.Production R → ℝ≥0) (R : Bool) : tG.chargedLfp γ (fun _ _ => 1) R = γ R () := (congrFun (OrderHom.map_lfp _) R).symm.trans (tph γ _ R)
theorem tsv {γ : ∀ R, tG.Production R → ℝ≥0} (h : ∀ R p, 0 < γ R p) : tG.IsSolvedCharge γ (fun _ _ => 1) (tG.chargedLfp γ fun _ _ => 1) :=
  ⟨fun R => by rw [tlf]; exact ENNReal.coe_pos.2 (h _ _), fun R => by rw [tlf]; exact ENNReal.coe_ne_top, OrderHom.map_lfp _⟩
def tg : ∀ R, tG.Production R → ℝ≥0 := fun _ _ => 2
def tg' : ∀ R, tG.Production R → ℝ≥0 := fun R _ => if R then 1 else 2
theorem ttm : 0 < tG.tangentMargin tg (fun _ _ => 1) (tG.chargedLfp tg fun _ _ => 1) := by
  refine lt_of_lt_of_le one_pos (le_iInf fun R => ?_)
  refine le_trans ?_ (ENNReal.le_tsum (() : Unit))
  have hp : tG.prodCharge tg (tG.chargedLfp tg fun _ _ => 1) (R := R) (() : Unit) = 2 := by
    unfold CountableSkeleton.prodCharge
    rw [show tG.mult R (() : Unit) = 0 from rfl]; simp [tg]
  have hq : tG.pricingOutput tg (fun _ _ => 1) (tG.chargedLfp tg fun _ _ => 1) R (() : Unit) = 1 := by
    refine (pricingOutput_apply (G := tG) tg (fun _ _ => 1) (tG.chargedLfp tg fun _ _ => 1) (R := R) (() : Unit)).trans ?_
    refine (congrArg₂ (fun a b => (1 : ℝ≥0∞) * b / a) hp (tlf tg R)).trans ?_
    simp [tg]; exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine le_of_le_of_eq ?_ (congrArg₂ (fun a b => a * ((tg R () : ℝ≥0) : ℝ≥0∞) / b) hq hp).symm
  simp [tg]; exact (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top).ge
/-! a stopping rule beside a loop: the loop's charge is infinite -/
def lb : CountableSkeleton Bool where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := if R then 0 else Finsupp.single false 1
def lx : Bool → ℝ≥0∞ := fun R => if R then 1 else ⊤
theorem lbs : lb.IsShareProfile fun _ _ => 1 := ⟨fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩, fun R => by
  change ∑' _ : Unit, (1:ℝ≥0∞) = 1
  rw [tsum_fintype]; simp⟩
theorem lbp : lb.IsPhantom (fun _ _ => 1) lx (R := false) (() : Unit) := by
  unfold CountableSkeleton.IsPhantom CountableSkeleton.prodCharge
  have : ∀ b : ℝ≥0∞, b + (Finsupp.single false 1 : Bool →₀ ℕ).sum (fun S k => (k : ℝ≥0∞) * lx S) = ⊤ := fun b => by rw [Finsupp.sum_single_index (by simp)]; simp [lx]
  exact this _
theorem lbf : lb.chargedPhiAtShares (fun _ _ => 1) (fun _ _ => 1) lx = lx := funext fun R => by
  change (∑' p : Unit, (1:ℝ≥0∞) / lb.prodCharge (fun _ _ => 1) lx p)⁻¹ = _
  rw [tsum_fintype, Fintype.sum_unique]
  cases R
  · exact (congrArg (fun z => (1 / z)⁻¹) lbp).trans (by simp [lx])
  · have : lb.prodCharge (fun _ _ => 1) lx (R := true) (() : Unit) = 1 := by
      unfold CountableSkeleton.prodCharge
      rw [show lb.mult true (() : Unit) = 0 from rfl]; simp
    exact (congrArg (fun z => (1 / z)⁻¹) this).trans (by simp [lx])
theorem lbo (R : Bool) : 0 < lx R := by cases R <;> simp [lx]
/-! every rule refers to the rule below it -/
def dn : CountableSkeleton ℕ where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := match R with | 0 => 0 | n + 1 => Finsupp.single n 1
theorem dnh (R : ℕ) (p : dn.Production R) (h : 0 < (id R : ℕ)) : ∃ S, dn.mult R p S ≠ 0 ∧ (id R : ℕ) ≤ id S + 1 := by
  cases R with
  | zero => exact absurd h (lt_irrefl _)
  | succ n => exact ⟨n, by change (Finsupp.single n 1 : ℕ →₀ ℕ) n ≠ 0; simp, le_rfl⟩
/-! the loop -/
theorem lpM : C4.lpK.meanMatrix lpQ.rows = 1 := by
  funext R S
  change ∑' p : Unit, (PMF.pure () : PMF Unit) p * ((C4.lpK.mult R p S : ℕ) : ℝ≥0∞) = _
  rw [tsum_fintype, Fintype.sum_unique, NonnegKernel.one_apply, if_pos (Subsingleton.elim _ _)]
  simp [C4.lpK]
theorem lpq1 (R : Unit) : C4.lpK.extinctionVector lpQ.rows R < 1 := by rw [lpX]; exact one_pos
theorem lpnf : ¬ C4.lpK.IsFinishing lpQ.rows := fun h => absurd (congrFun h ()) (lpq1 ()).ne
theorem lpc : C4.lpK.IsCyclicRule () := ⟨(() : Unit), (), by simp [C4.lpK], .refl⟩
theorem lpne : ¬ C4.lpK.IsExitRule () := fun ⟨p, h⟩ => h ⟨(), by simp [C4.lpK], .refl⟩
theorem lp1 (p : C4.lpK.Production ()) : C4.lpK.mult () p = Finsupp.single () 1 := by simp [C4.lpK]
def lσ : Laps.DecoratedSkeleton C4.lpK := ⟨fun _ => 0, fun _ => 1, fun _ => one_pos, false⟩
def lz : ChildRef C4.lpK (R := ()) (() : Unit) := ⟨⟨(), by simp [C4.lpK]⟩, ⟨0, by simp [C4.lpK]⟩⟩
theorem lpt : lσ.table (fun _ _ => 1) () (some ⟨(), (1, false)⟩) (Laps.constProduction (() : Unit) (1, false)) ≠ 0 := by
  rw [Laps.DecoratedSkeleton.table_some]
  refine mul_ne_zero ?_ (ne_of_gt (lt_of_lt_of_le ?_ (lσ.prod_occFactor_le_labelFactor
    (Laps.DecoratedSkeleton.card_designations_le_one (Laps.DecoratedSkeleton.card_ref_of_mult_eq_single (lp1 ())).le) (d := some lz) (Laps.DecoratedSkeleton.mem_designations_some.2 (Or.inr ⟨lpc, one_ne_zero, .refl, .refl⟩)) _)))
  · unfold CountableSkeleton.Laps.DecoratedSkeleton.keptRow
    rw [if_neg fun h => lpne h.2.2, if_neg fun h => h.1 lpc]; exact one_ne_zero
  · refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun o _ => ?_)
    have ho : o = lz := by
      haveI := Fintype.card_le_one_iff_subsingleton.1 (Laps.DecoratedSkeleton.card_ref_of_mult_eq_single (lp1 ())).le
      exact Subsingleton.elim _ _
    subst ho
    unfold CountableSkeleton.Laps.DecoratedSkeleton.occFactor
    rw [if_neg (not_not.2 lpc), if_pos ⟨.refl, .refl⟩, if_neg one_ne_zero, if_pos rfl, Laps.labelWindow_one, if_pos]
    · exact one_ne_zero
    · show (1, false) = _
      unfold CountableSkeleton.Laps.DecoratedSkeleton.target; rw [if_neg lpne]
theorem lpT : Relation.TransGen (fun x y => ∃ e, lσ.table (fun _ _ => 1) () x e ≠ 0 ∧ (LabeledCopy.rootedCopy C4.lpK (fun _ => Laps.Label) ()).mult x e y ≠ 0) (some ⟨(), (1, false)⟩) (some ⟨(), (1, false)⟩) := by
  refine .single ⟨Laps.constProduction (() : Unit) (1, false), lpt, ?_⟩
  have h := LabeledCopy.refTarget_mem_support (Laps.constProduction (G := C4.lpK) (R := ()) (() : Unit) (1, false)) lz
  exact Finsupp.mem_support_iff.1 h
/-! two copies of a rule nobody refers to -/
theorem dcf : tG.IsCopyAssignment false Unit fun _ _ => 0 := fun R' p => by
  change (0 : Unit →₀ ℕ).mapDomain _ = Finsupp.single false 0
  rw [Finsupp.mapDomain_zero, Finsupp.single_zero]
theorem dcz (T' : SplitGrammar.SplitRule Bool false Unit) (q : (tG.duplicate false Unit fun _ _ => 0).Production T') (R') : (tG.duplicate false Unit fun _ _ => 0).mult T' q R' = 0 := by
  change ((0 : Bool →₀ ℕ).subtypeDomain (· ≠ false)).mapDomain Sum.inl R' + (0 : Unit →₀ ℕ).mapDomain Sum.inr R' = 0
  simp
theorem bcy : ∃ R, Relation.TransGen boomC.Refs R R := ⟨(), .single ⟨(show Fin 2 from 0), by change (2 : ℕ) ≠ 0; exact two_ne_zero⟩⟩
end e2c
section e2d
open CountableSkeleton
/-! enumerations and codes -/
theorem lenp {V : Type*} {G : CountableSkeleton V} (e : G.ProductionEnumeration) (R : V) : ((0 : ℕ) : ℕ∞) < e.len R := by
  obtain ⟨p⟩ := G.nonempty R
  exact lt_of_le_of_lt (by simp) ((e.enum R).symm p).2
theorem lent {V : Type*} {G : CountableSkeleton V} (e : G.ProductionEnumeration) {R : V} (h : Infinite (G.Production R)) : e.len R = ⊤ := by
  by_contra h2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
  have : Finite {k : ℕ // (k : ℕ∞) < e.len R} := by
    refine Set.Finite.subset (Set.finite_Iio n) fun k hk => ?_
    have : (k : ℕ∞) < e.len R := hk
    rw [← hn] at this; exact Nat.cast_lt.1 this
  exact (Finite.of_equiv _ (e.enum R)).not_infinite h
def nE : (C4.hN Unit ℕ).ProductionEnumeration := (nonempty_productionEnumeration (G := C4.hN Unit ℕ)).some
theorem nEt : nE.len () = ⊤ := lent nE (inferInstanceAs (Infinite ℕ))
def cf1 : Unit → FracCode := fun _ => some (1, 0)
theorem cfe (a : Unit) : ENNReal.ofFracCode (cf1 a) = 1 := by simp [cf1, ENNReal.ofFracCode]
theorem hsc (R : Unit) : haltK.shareScale haltKShares R = 1 := haltKShares_profile.2 R
theorem usS : ENNReal.IsUpperSemicomputable fun q : Unit × Unit => haltK.shareScale haltKShares q.2 := (congrArg ENNReal.IsUpperSemicomputable (funext fun q => (hsc _).symm)).mp usc
theorem ec1 (R : Unit) : haltK.expectedCharge haltKCharge haltKLaw.rows R = 1 := by rw [← discountedExpectedCharge_one, C4.hdc]; simp
theorem cmp1 : ENNReal.IsComputable fun q : Unit × Unit => haltK.expectedCharge haltKCharge haltKLaw.rows q.2 :=
  (congrArg ENNReal.IsComputable (funext fun q => by rw [ec1]; simp)).mp (ENNReal.isComputable_ofFracCode (Computable.const (FracCode.ofNat 1) : Computable fun _ : Unit × Unit => FracCode.ofNat 1))
/-! the branching grammar, presented -/
def bP : ComputablePresentation (fun _ : Unit => boomC) where
  refLists _ _ := [[(), ()], []]
  computable_rows := (Computable.const _).to₂
  prodEquiv _ _ := (Equiv.refl (Fin 2) : Fin 2 ≃ Fin 2)
  mult_eq _ R p := by
    refine Finsupp.ext fun S => ?_
    revert p
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change (2 : ℕ) = _; simp
    · change (0 : ℕ) = _; simp
theorem bPc : bP.IsComputableRow (fun _ => critLaw.rows) := ⟨fun _ _ => some (1, 1), (Computable.const _).to₂, fun _ R p => by refine (C4.crw R p).trans ?_; simp [ENNReal.ofFracCode, one_add_one_eq_two]⟩
def bE := bP.toEnumeratedPresentation
theorem bEc : bE.IsComputableRow (fun _ => critLaw.rows) := bPc.toEnumeratedPresentation
/-! the pricing of the one-production grammar -/
theorem tu0 (S : Unit) : haltK.tailShare haltKShares (fun _ => Set.univ) S = 0 := by unfold CountableSkeleton.tailShare; simp
theorem ts0 (S : Unit) : haltK.tailShare haltKShares (fun R => (∅ : Set (haltK.Production R))ᶜ) S = 0 := by unfold CountableSkeleton.tailShare; simp
theorem eps0 : (0 : ℝ≥0∞) = ⨆ S, haltK.tailShare haltKShares (fun R => (∅ : Set (haltK.Production R))ᶜ) S * haltK.chargedLfp haltKCharge haltKShares S / ((fun _ => 1 : Unit → ℝ≥0) S : ℝ≥0∞) := by simp [tu0]
theorem ups1 : (1 : ℝ≥0∞) = haltK.chargedFloorModulus haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares) := by
  unfold CountableSkeleton.chargedFloorModulus
  rw [iInf_unique, C4.hphi, show haltK.chargedLfp haltKCharge haltKShares default = 1 from C4.hks1 _]; simp
theorem lfe (S : Unit) : haltK.chargedLfp haltKCharge haltKShares S = 1 := C4.hks1 S
theorem h4' : 4 * ((⨆ S, haltK.tailShare haltKShares (fun R => (∅ : Set (haltK.Production R))ᶜ) S) * 1 / ((1:ℝ≥0) : ℝ≥0∞)) ≤ ((1:ℝ≥0) : ℝ≥0∞) / 1 := by simp [tu0]
theorem rfl1 {m : ∀ R, haltK.Production R → ℝ≥0∞} (h : ∀ R p, m R p ≠ ⊤) : haltK.HasPositiveRuleFloor haltKCharge m := fun R => by rw [ts1]; exact ENNReal.div_ne_top (h R _) (ENNReal.coe_ne_zero.2 (haltKCharge_pos R _).ne')
theorem pc1 (x : Unit → ℝ≥0∞) (R : Unit) (p : haltK.Production R) : haltK.prodCharge haltKCharge x p = 1 := by
  unfold CountableSkeleton.prodCharge; rw [C4.hm0 R p]; simp [haltKCharge]
theorem lfF : haltK.HasPositiveRuleFloor haltKCharge (haltK.lawFamily haltKCharge haltKLaw fun _ => 1) := rfl1 fun R p => by
  unfold CountableSkeleton.lawFamily; rw [pc1, show (haltKLaw.productionLaw R) p = 1 from C4.hrw haltKLaw R p]; simp
theorem gk1 (n : ℕ) : haltK.growKeptShares haltKShares n = haltKShares := by
  have h : haltK.keptShares haltKShares (fun _ => {p | haltK.IsGrowKept n p}) = haltKShares := funext fun R => funext fun p => by
    unfold CountableSkeleton.keptShares
    exact Set.indicator_of_mem (show haltK.IsGrowKept n p from fun S hS => absurd ⟨p, hS⟩ (nr _ _)) _
  funext R p
  unfold CountableSkeleton.growKeptShares
  rw [h, hsc, div_one]
theorem gv1 (R : Unit) : Tendsto (fun n => haltK.growValue haltKCharge haltKShares n R) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change _ = haltK.chargedPhiAtShares haltKCharge (haltK.growKeptShares haltKShares (k + 1)) _ R
    rw [gk1, C4.hphi]⟩)
theorem lc1 : haltK.leastCharge haltKCharge = 1 := by
  unfold CountableSkeleton.leastCharge
  haveI (R : Unit) : Nonempty (haltK.Production R) := haltK.nonempty R
  simp [haltKCharge]
theorem lam1 : 1 - haltK.leastCharge haltKCharge / ⨆ R, haltK.chargedLfp haltKCharge haltKShares R < 1 := by
  rw [lc1, iSup_unique, lfe]; simp
theorem tm1 : ENNReal.ofReal (Real.exp 0) < 1 + haltK.tangentMargin haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares) := by
  rw [Real.exp_zero, ENNReal.ofReal_one]
  refine ENNReal.lt_add_right ENNReal.one_ne_top (ne_of_gt (lt_of_lt_of_le one_pos (le_iInf fun R => ?_)))
  rw [ts1, pc1, show haltK.pricingOutput haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares) R _ = 1 from C4.hrw haltK_lfp.pricedLaw R _]; simp [haltKCharge]
def tR : {R // haltK.IsProductiveWithin (fun _ : Unit => 0) 0 R} := ⟨(), .step le_rfl (default : halt.Production ()) fun S h => absurd ⟨_, h⟩ (nr _ _)⟩
theorem ch1 : haltK.chart haltKCharge haltKShares = haltKLaw.rows := funext fun R => funext fun p => (C4.hrw haltK_lfp.pricedLaw R p).trans (C4.hrw _ R p).symm
theorem hsafe : haltK.IsSafeLaw haltKLaw := ⟨haltKLaw_positive, fun R => C4.hes R⟩
theorem hv1 : haltK.ruleMass haltKLaw.rows = haltK.treeLawVisitation haltKLaw.rows () := funext fun R => by rw [C4.hrm, C4.hrw, C4.hvi]
theorem liv2 : (LabeledCopy.rootedCopy haltK (fun _ => ℕ) ()).IsLive ((LabeledCopy.rootedCopy haltK (fun _ => ℕ) ()).productiveTable (LabeledCopy.sizeTable haltK haltKLaw.rows () fun _ => 1)) none (some ⟨(), 1⟩) := by
  refine Relation.ReflTransGen.single ⟨ULift.up 1, ?_, ?_⟩
  · unfold CountableSkeleton.productiveTable
    rw [if_neg]
    · change (1 : ℝ≥0∞) ≠ 0; exact one_ne_zero
    · refine Finset.prod_ne_zero_iff.2 fun S hS => pow_ne_zero _ ?_
      have hS' : S = some ⟨(), 1⟩ := by
        by_contra h
        exact Finsupp.mem_support_iff.1 hS (Finsupp.single_eq_of_ne h)
      subst hS'
      refine C2.ext_pos (⟨(default : halt.Production ()), fun z => 1⟩ : LabeledCopy.ReplicatedProduction haltK (fun _ => ℕ) ()) ?_ fun y hy => ?_
      · have e : LabeledCopy.sizeTable haltK haltKLaw.rows () (fun _ => 1) (some ⟨(), 1⟩) (⟨(default : halt.Production ()), fun z => 1⟩ : LabeledCopy.ReplicatedProduction haltK (fun _ => ℕ) ()) = haltKLaw.rows () (default : halt.Production ()) := by
          refine if_pos ?_
          haveI : IsEmpty (Σ S : (haltK.mult () (default : halt.Production ())).support, Fin (haltK.mult () (default : halt.Production ()) S)) := ⟨fun x => (Finsupp.mem_support_iff.1 x.1.2) rfl⟩
          unfold LabeledCopy.sizeStep
          rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
        rw [e, C4.hrw]; exact one_ne_zero
      · refine absurd ?_ hy
        haveI : IsEmpty (Σ S : (haltK.mult () (default : halt.Production ())).support, Fin (haltK.mult () (default : halt.Production ()) S)) := ⟨fun x => (Finsupp.mem_support_iff.1 x.1.2) rfl⟩
        change (LabeledCopy.copyMult haltK (fun _ => ℕ) (R := ()) ⟨(default : halt.Production ()), fun z => 1⟩) y = 0
        unfold LabeledCopy.copyMult
        rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  · change (Finsupp.single (some ⟨(), 1⟩) 1 : Option (Σ _ : Unit, ℕ) →₀ ℕ) (some ⟨(), 1⟩) ≠ 0; simp
theorem sz1n : (LabeledCopy.rootedCopy haltK (fun _ => ℕ) ()).extinctionVector (LabeledCopy.sizeTable haltK haltKLaw.rows () fun _ => 1) none ≠ 0 := by rw [sz1]; exact one_ne_zero
theorem sz1t : (LabeledCopy.rootedCopy haltK (fun _ => ℕ) ()).extinctionVector (LabeledCopy.sizeTable haltK haltKLaw.rows () fun _ => 1) none ≠ ⊤ := by rw [sz1]; exact ENNReal.one_ne_top
theorem crt : haltKShares ∈ haltK.certifiedShareSet haltKCharge C4.hks := ⟨haltKShares_profile, haltK_lfp.fixed.le⟩
theorem css (R : Unit) : haltK.countSystemSolution haltKCharge haltKLaw.rows R ≠ ⊤ := by
  unfold CountableSkeleton.countSystemSolution
  have h : haltK.countFreq haltKLaw.rows = haltKLaw.rows := funext fun R => funext fun p => by
    unfold CountableSkeleton.countFreq; rw [C4.hrm, C4.hrw]; simp
  rw [h, ec1]; exact ENNReal.one_ne_top
theorem ecs : haltK.IsSolvedCharge haltKCharge haltKShares (haltK.expectedCharge haltKCharge haltKLaw.rows + fun _ => 0) := by
  have : haltK.expectedCharge haltKCharge haltKLaw.rows + (fun _ => 0) = C4.hks := funext fun R => by rw [Pi.add_apply, ec1, C4.hks1, add_zero]
  rw [this]; exact haltK_lfp
theorem ecp : haltK.pricingOutput haltKCharge haltKShares (haltK.expectedCharge haltKCharge haltKLaw.rows + fun _ => 0) = haltKLaw.rows := funext fun R => funext fun p => (C4.hrw ecs.pricedLaw R p).trans (C4.hrw _ R p).symm
theorem rr0 : ENNReal.ofReal (haltK.meanMatrix haltKLaw.rows).toMatrix.realRadius < 1 := by
  have h : (haltK.meanMatrix haltKLaw.rows).toMatrix = 0 := by rw [C4.hmm]; ext a b; rfl
  rw [h]; simp [Matrix.realRadius]
theorem szb : (critLaw.rows () (show Fin 2 from 0) * ∑ S ∈ (boomC.mult () (show Fin 2 from 0)).support, ((boomC.mult () (show Fin 2 from 0) S : ℕ) : ℝ≥0∞) * (fun _ => 1 : Unit → ℝ≥0∞) S) / (fun _ => 1 : Unit → ℝ≥0∞) () ≠ 0 := by
  have h2 : boomC.mult () (show Fin 2 from 0) () = 2 := rfl
  have : () ∈ (boomC.mult () (show Fin 2 from 0)).support := Finsupp.mem_support_iff.2 (by rw [h2]; exact two_ne_zero)
  rw [div_one, C4.crw]
  refine mul_ne_zero (by simp) (ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) this)))
  rw [h2]; simp
theorem fkK (R : Unit) (p : haltK.Production R) : (⟨R, Fragment.ofProduction p⟩ : Σ R, haltK.Fragment R) ∈ (FragmentSystem.depthSystem (∅ : Set Unit) 0).frags := fun _ _ => rfl
theorem dmT (R : Unit) : ∑' σ : haltK.Derivation R, haltK.derivMass haltKLaw.rows σ ≠ ⊤ := by rw [tsum_derivMass, C4.hxt]; exact ENNReal.one_ne_top
theorem dv1 : haltK.IsDialVector haltKCharge haltKLaw.rows 1 1 := ⟨C4.hpk.pos, C4.hpk.ne_top, by rw [one_smul]; exact C4.hpk.le⟩
/-! the branching grammar at its solved charge -/
theorem rmu (Q : boomC.ProperLaw) (R : Unit) : boomC.rowMass Q.rows Set.univ R = 1 := by
  have hm : ∀ p : boomC.Production R, (boomC.killedRegion Set.univ).mult R p = 0 := fun p => Finsupp.ext fun S => @Finsupp.filter_apply_neg _ _ _ _ (_) _ _ (fun h => h trivial)
  unfold CountableSkeleton.rowMass CountableSkeleton.blockLaw
  rw [tsum_derivMass, ← generatingMap_extinctionVector, generatingMap_apply]
  exact (tsum_congr fun p => by rw [hm p, Finsupp.prod_zero_index, mul_one]).trans (Q.tsum_rows R)
theorem irb {Q : ∀ R, boomC.Production R → ℝ≥0∞} (h : Q () (show Fin 2 from 0) ≠ 0) : (boomC.meanMatrix Q).IsIrreducible := fun i j => by
  refine .single (ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum (show Fin 2 from 0))))
  exact pos_iff_ne_zero.2 (mul_ne_zero h (by change ((2 : ℕ) : ℝ≥0∞) ≠ 0; simp))
end e2d
section e2f
open CountableSkeleton
/-! a loop with an exit: the laps are the blocks at the exit rule -/
def ll : CountableSkeleton Unit where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ b := if b then Finsupp.single () 1 else 0
def llQ : ∀ R, ll.Production R → ℝ≥0∞ := fun _ _ => 2⁻¹
def llL : ll.ProperLaw := ⟨fun _ => PMF.uniformOfFintype Bool⟩
theorem llr : llL.rows = llQ := funext fun R => funext fun p => by
  exact (PMF.uniformOfFintype_apply (show Bool from p)).trans (by simp [llQ])
theorem lll (U : Unit) (_ : U ∈ ll.component ()) (p : ll.Production U) : (open Classical in ((ll.mult U p).filter (· ∈ ll.component ())).degree) ≤ 1 := by
  classical
  have h : ((ll.mult U p).filter (· ∈ ll.component ())).degree ≤ (ll.mult U p).degree := Finsupp.degree_mono fun S => by
    rw [Finsupp.filter_apply]; split_ifs <;> simp
  refine h.trans ?_
  cases p
  · exact (map_zero Finsupp.degree).trans_le zero_le_one
  · exact (Finsupp.degree_single () 1).le
theorem lle : () ∈ ll.exitRuleSet () := ⟨⟨.refl, .refl⟩, (false : Bool), fun ⟨S, h, _⟩ => h rfl⟩
theorem llz (p : ll.Production ()) : (ll.killedRegion (ll.exitRuleSet ())).mult () p = 0 := Finsupp.ext fun S => @Finsupp.filter_apply_neg _ _ _ _ (_) _ _ (fun h => h lle)
def llb : ll.Block (ll.exitRuleSet ()) () := .leafNode (true : Bool) (llz _)
theorem llm : ll.blockMult (ll.exitRuleSet ()) llb ≠ 0 := by
  classical
  intro h
  have h1 := DFunLike.congr_fun h ()
  unfold llb CountableSkeleton.Derivation.leafNode at h1
  unfold CountableSkeleton.blockMult at h1
  rw [Finsupp.add_apply, Finsupp.filter_apply, if_pos lle] at h1
  exact absurd (Nat.add_eq_zero_iff.1 h1).1 (by change (Finsupp.single () 1 : Unit →₀ ℕ) () ≠ 0; simp)
theorem llw : ll.blockLaw llQ (ll.exitRuleSet ()) () llb ≠ 0 := by
  unfold CountableSkeleton.blockLaw llb CountableSkeleton.Derivation.leafNode
  unfold CountableSkeleton.derivMass
  refine mul_ne_zero (by simp [llQ]) (Finset.prod_ne_zero_iff.2 fun S hS => absurd (DFunLike.congr_fun (llz _) S) (Finsupp.mem_support_iff.1 hS))
theorem llT0 : (open Classical in ∑' (blk' : ll.Block (ll.exitRuleSet ()) ()), if ll.blockMult (ll.exitRuleSet ()) blk' ≠ 0 then ll.blockLaw llQ (ll.exitRuleSet ()) () blk' else 0) ≠ 0 := by
  classical
  intro h
  have := ENNReal.tsum_eq_zero.1 h llb
  rw [if_pos llm] at this; exact llw this
theorem llTt : (open Classical in ∑' (blk' : ll.Block (ll.exitRuleSet ()) ()), if ll.blockMult (ll.exitRuleSet ()) blk' ≠ 0 then ll.blockLaw llQ (ll.exitRuleSet ()) () blk' else 0) ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (ENNReal.tsum_le_tsum fun b => ?_) (rowMass_le_one llL (ll.exitRuleSet ()) ()))
  rw [llr]; split_ifs
  · exact le_rfl
  · exact zero_le
/-! infinite rates, and draws -/
theorem grt : FamilyOfALawWitness.powerSkeleton.globalRate FamilyOfALawWitness.inverseSquareLaw.rows () = ⊤ := by
  have hK : ∀ n, 1 ≤ n → ((FamilyOfALawWitness.powerSkeleton.meanMatrix FamilyOfALawWitness.inverseSquareLaw.rows) ^ n • fun _ => (1 : ℝ≥0∞)) () = ⊤ := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero =>
      rw [zero_add, pow_one, NonnegKernel.smul_apply, tsum_fintype, Fintype.sum_unique, FamilyOfALawWitness.meanMatrix_inverseSquareLaw, mul_one]
    | succ k ih =>
      rw [pow_succ', mul_smul, NonnegKernel.smul_apply, tsum_fintype, Fintype.sum_unique, FamilyOfALawWitness.meanMatrix_inverseSquareLaw]
      exact (congrArg (fun z => ⊤ * z) (ih (Nat.succ_le_succ (Nat.zero_le _)))).trans ENNReal.top_mul_top
  unfold CountableSkeleton.globalRate NonnegKernel.rowGrowthRate
  refine (limsup_congr (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)).trans (limsup_const (⊤ : ℝ≥0∞))
  rw [hK n hn]; exact ENNReal.top_rpow_of_pos (by positivity)
theorem sbd {V : Type*} [Fintype V] {G : Skeleton V} (h : ∀ R, Subsingleton (G.Production R)) {R : V} (τ τ' : G.Derivation R) : τ = τ' := by
  induction τ with
  | node p ch ih =>
    cases τ' with | node q ch' =>
      obtain rfl := (h _).elim p q
      congr 1; funext S i; exact ih S i _
theorem lvs : ∀ x, Subsingleton ((_root_.PricedGrammars.LabeledCopy.livePart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)).Production x) := fun x => by
  have : ∀ y, Subsingleton (C4.rc1.Production y) := fun y => by
    rcases y with _ | y
    · exact inferInstanceAs (Subsingleton Unit)
    · refine ⟨fun a b => ?_⟩
      obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
      obtain rfl : a = b := Subsingleton.elim (α := Unit) _ _
      rw [show a' = b' from funext fun x => rfl]
  haveI := this x.1
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
theorem lvL : (_root_.PricedGrammars.LabeledCopy.livePart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)).IsProperLaw (_root_.PricedGrammars.LabeledCopy.liveRows halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)) ∧
    (_root_.PricedGrammars.LabeledCopy.livePart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)).IsSubcriticalLaw (_root_.PricedGrammars.LabeledCopy.liveRows halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)) := by
  refine _root_.PricedGrammars.LabeledCopy.isProperLaw_and_isSubcriticalLaw_liveRows _ _ _ _ _ ?_
  unfold NamedLaw.sizeTotal
  haveI : Finite ((_root_.PricedGrammars.LabeledCopy.livePart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)).Derivation (_root_.PricedGrammars.LabeledCopy.liveStart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none))) :=
    haveI : Subsingleton ((_root_.PricedGrammars.LabeledCopy.livePart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)).Derivation (_root_.PricedGrammars.LabeledCopy.liveStart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none))) := ⟨sbd lvs⟩
    inferInstance
  haveI := Fintype.ofFinite ((_root_.PricedGrammars.LabeledCopy.livePart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)).Derivation (_root_.PricedGrammars.LabeledCopy.liveStart halt (fun _ : Unit => Unit) () (fun _ _ => 1) (C4.rc1p none)))
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun τ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
theorem msk1 : (LabeledCopy.rootedCopy haltK (fun _ => Unit) ()).extinctionVector (LabeledCopy.maskedTable haltK (fun _ => Unit) haltKLaw.rows (fun _ _ _ => ()) () (LabeledCopy.oneStartWeight (Φ := fun _ : Unit => Unit) ())) none ≠ 0 := by
  refine ne_of_eq_of_ne (LabeledCopy.extinctionVector_maskedTable_none_eq_tsum _ _ _ _) ?_
  simp only [LabeledCopy.oneStartWeight, one_mul]
  rw [tsum_derivMass, C4.hxt]; exact one_ne_zero
theorem sqa : (1 - boomC.extinctionVector superLaw.rows ()) ≠ 0 := (tsub_pos_of_lt (lt_of_le_of_ne (extinctionVector_le_one _ _) C4.sxt)).ne'
theorem sqb (S : Unit) : boomC.extinctionVector superLaw.rows S + (1 - boomC.extinctionVector superLaw.rows ()) ≤ 1 := (add_tsub_cancel_of_le (extinctionVector_le_one _ _)).le
def bm : ∀ R, boomC.Production R → ℝ≥0∞ := fun _ _ => 2⁻¹
theorem bmp : boomC.IsShareProfile bm := ⟨fun _ _ => ⟨by simp [bm], by simp [bm]⟩, fun R => by
  change ∑' _ : Fin 2, (2⁻¹:ℝ≥0∞) = 1
  rw [tsum_fintype, Fin.sum_univ_two, ENNReal.inv_two_add_inv_two]⟩
theorem bmx : boomC.IsSolvedCharge boomCCharge bm (boomC.chargedLfp boomCCharge bm) :=
  isSolvedCharge_chargedLfp boomC_productive bmp.isUnnormalizedShares (hasPositiveRuleFloor_of_hasFiniteProductions boomC_finite (fun _ _ => one_pos) fun _ _ => by simp [bm])
theorem bmr (R : (Set.univ : Set Unit)) : boomC.rowMass (boomC.pricingOutput boomCCharge bm (boomC.chargedLfp boomCCharge bm)) Set.univ (R : Unit) = 1 := rmu bmx.pricedLaw _
theorem bmi : (boomC.meanMatrix (boomC.pricingOutput boomCCharge bm (boomC.chargedLfp boomCCharge bm))).IsIrreducible := irb (bmx.isPositiveLaw_pricedLaw bmp.isUnnormalizedShares _ _).ne'
theorem ct1 (R : Unit) (x : ℝ≥0∞) (hx : x = 1) : haltK.chargeTransform haltKCharge haltKLaw.rows x R = 1 := by
  subst hx
  unfold CountableSkeleton.chargeTransform
  simp only [ENNReal.one_rpow, mul_one]
  rw [tsum_derivMass]; exact C4.hxt _ _
theorem ifN : {p : (C4.hN Unit ℕ).Production () | (1 : ℝ≥0∞) ≤ ((C4.hN Unit ℕ).mult () p).prod fun S k => (C4.hN Unit ℕ).chargeTransform (fun _ _ => 1) (fun _ _ => 1) 1 S ^ k}.Infinite := by
  rw [show {p : (C4.hN Unit ℕ).Production () | (1 : ℝ≥0∞) ≤ ((C4.hN Unit ℕ).mult () p).prod fun S k => (C4.hN Unit ℕ).chargeTransform (fun _ _ => 1) (fun _ _ => 1) 1 S ^ k} = Set.univ from Set.eq_univ_of_forall fun p => (show (1 : ℝ≥0∞) = (0 : Unit →₀ ℕ).prod _ from Finsupp.prod_zero_index.symm).le]
  exact @Set.infinite_univ _ (inferInstanceAs (Infinite ℕ))
theorem ifN2 : {p : (C4.hN Unit ℕ).Production () | (C4.hN Unit ℕ).mult () p = 0}.Infinite := by
  rw [show {p : (C4.hN Unit ℕ).Production () | (C4.hN Unit ℕ).mult () p = 0} = Set.univ from Set.eq_univ_of_forall fun p => rfl]
  exact @Set.infinite_univ _ (inferInstanceAs (Infinite ℕ))
theorem rfW : rf.IsClassWF := rf.isClassWF_of_finite
theorem rfC : (false : Bool) ∉ (rf.toComponent true).rules := fun h => by
  have h2 : rf.toComponent false = rf.toComponent true := h
  have h3 := Quotient.exact h2
  first | exact rfc h3 | exact rfc h3.symm | exact rfn h3.1 | exact rfn h3.2
theorem rfC' : (true : Bool) ∈ (rf.toComponent true).rules := by
  exact rfl
end e2f
section e2g
open CountableSkeleton
theorem ssc : haltK.shareScaleChart haltKCharge 1 haltKShares = haltKLaw.rows := by
  unfold CountableSkeleton.shareScaleChart
  rw [one_smul]; exact ch1
theorem lpC : C4.lpK.IsCell4 lpQ.rows := ⟨fun R => by
  unfold CountableSkeleton.globalRate NonnegKernel.rowGrowthRate
  rw [lpM]
  simp only [one_pow, one_smul, ENNReal.one_rpow]
  exact limsup_const _, lpnf⟩
theorem lpI : (C4.lpK.meanMatrix lpQ.rows).IsIrreducible := fun i j => .single (by rw [lpM, NonnegKernel.one_apply, if_pos (Subsingleton.elim _ _)]; exact one_ne_zero)
end e2g
section e2h
open CountableSkeleton
theorem cfin : boomC.IsFinishing critLaw.rows := funext fun R => by
  have h := congrFun (generatingMap_extinctionVector (G := boomC) critLaw.rows) ()
  rw [generatingMap_apply] at h
  replace h := ((Fin.sum_univ_two (M := ℝ≥0∞) _).symm.trans (tsum_fintype (α := ℝ≥0∞) (β := Fin 2) _).symm).trans h
  have hle := extinctionVector_le_one critLaw ()
  generalize hq : boomC.extinctionVector critLaw.rows = q at h hle
  have e : ∀ p : boomC.Production (), ((boomC.mult () p).prod fun S k => q S ^ k) = q () ^ (boomC.mult () p ()) := fun p => by
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; exact Fintype.prod_unique _
  rw [e, e, show boomC.mult () (0 : Fin 2) () = 2 from rfl, show boomC.mult () (1 : Fin 2) () = 0 from rfl, C4.crw, C4.crw, pow_zero, mul_one] at h
  have ht : q () ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ht)) (by simp), ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h2
  have h3 : (q ()).toReal = 1 := by nlinarith [sq_nonneg ((q ()).toReal - 1)]
  change q () = 1
  rw [← ENNReal.ofReal_toReal ht, h3, ENNReal.ofReal_one]
theorem sth (R : Unit) : BranchingGap.sizeTransform halt haltRows 1 R ≠ ⊤ := by rw [B8.st_h]; exact ENNReal.one_ne_top
end e2h

end
end HY.Store.E2

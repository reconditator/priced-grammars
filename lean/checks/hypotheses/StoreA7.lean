import StoreT0
import Store13
import StoreN
import StoreA2
import Book.ChapterV
import Book.ChapterVI
import Book.ChapterVII
import StoreA1
import StoreA3
import StoreA5
import StoreA4
/- StoreA7.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
open PricedGrammars.Book
namespace HY.Store.A7
noncomputable section

/-! ### probability basics -/
abbrev d1 : Measure Unit := Measure.dirac ()
theorem cindep {ι β : Type*} [MeasurableSpace β] (c : ι → β) : ProbabilityTheory.iIndepFun (fun i (_ : Unit) => c i) d1 := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, c i ∈ sets i
  · have h1 : (⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i) = Set.univ := by
      ext x; simp; exact h
    have h2 : ∀ i ∈ S, d1 ((fun _ : Unit => c i) ⁻¹' sets i) = 1 := fun i hi => by
      have : (fun _ : Unit => c i) ⁻¹' sets i = Set.univ := by ext x; simp [h i hi]
      rw [this]; simp
    rw [h1, Finset.prod_congr rfl h2]; simp
  · push Not at h
    obtain ⟨i, hi, hn⟩ := h
    have h0 : (fun _ : Unit => c i) ⁻¹' sets i = ∅ := by ext x; simp [hn]
    have h1 : (⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have := Set.mem_iInter₂.1 hx i hi
      rw [h0] at this; exact this
    rw [h1, Finset.prod_eq_zero hi (by rw [h0]; simp)]; simp
theorem cpair {β : Type*} [MeasurableSpace β] (c : ℕ → β) : Pairwise fun i j => ProbabilityTheory.IndepFun (fun _ : Unit => c i) (fun _ : Unit => c j) d1 :=
  fun i j h => (cindep c).indepFun h
theorem cident {β : Type*} [MeasurableSpace β] (b : β) : ProbabilityTheory.IdentDistrib (fun _ : Unit => b) (fun _ : Unit => b) d1 d1 :=
  ProbabilityTheory.IdentDistrib.refl aemeasurable_const
theorem negl : ProbabilityTheory.NegligibleRate (fun _ => 1) 1 := fun n i _ => by
  simp [Budget.spend]
theorem sub_bdd (ι : Type) (A : Set (ι → ℝ)) [Subsingleton (ι → ℝ)] (f : (ι → ℝ) → ℝ) : BddAbove (f '' A) :=
  ((Set.subsingleton_of_subsingleton (s := A)).image f).finite.bddAbove
theorem feas_ne : (BasicFeasibleSolution.feasibleSet (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) 0).Nonempty :=
  ⟨0, by simp [BasicFeasibleSolution.feasibleSet]⟩
theorem lan0 : ProbabilityTheory.IsLocallyAsymptoticallyNormal (ι := Fin 0) (Ω := fun _ => Unit) (fun _ _ => d1) (fun _ _ _ => 0) (fun _ _ => 0) 0 where
  posDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · exact Matrix.isHermitian_zero
    · intro x hx; exact absurd (Subsingleton.elim x 0) hx
  isProbabilityMeasure_zero _ := inferInstance
  eventually_isProbabilityMeasure _ := Filter.Eventually.of_forall fun _ => inferInstance
  eventually_eq_withDensity _ := Filter.Eventually.of_forall fun _ => by simp
  aemeasurable_logRatio _ _ := aemeasurable_const
  aemeasurable_centralSeq _ := aemeasurable_const
  tendsto_measure_logRatio h ε hε := by
    have hh : h = 0 := Subsingleton.elim _ _
    subst hh
    have : ¬ ε ≤ 0 := not_le.2 hε
    simp [this]
  tendsto_integral_centralSeq g := by
    have h1 : ∫ x : EuclideanSpace ℝ (Fin 0), g x ∂ProbabilityTheory.multivariateGaussian 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) = g 0 := by
      have e : (fun x : EuclideanSpace ℝ (Fin 0) => g x) = fun _ => g 0 := funext fun x => congrArg g (Subsingleton.elim x 0)
      rw [e]; simp
    rw [h1]; simp
def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance : IsProbabilityMeasure coin := PMF.toMeasure.isProbabilityMeasure _
def coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin
instance : IsProbabilityMeasure coins := by unfold coins; infer_instance
def sg (b : Bool) : ℝ := if b then 1 else -1
def rad (i : ℕ) (ω : ℕ → Bool) : ℝ := sg (ω i)
theorem sg_m : Measurable sg := measurable_of_finite _
theorem rad_m (i : ℕ) : Measurable (rad i) := sg_m.comp (measurable_pi_apply i)
theorem rad_indep : ProbabilityTheory.iIndepFun rad coins :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ => coin) (X := fun _ => sg) (fun _ => sg_m)
theorem rad_map (i : ℕ) : coins.map (rad i) = coin.map sg := by
  have h : coins.map (fun ω => ω i) = coin := (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) i).map_eq
  have e : rad i = sg ∘ fun ω => ω i := rfl
  rw [e, ← Measure.map_map sg_m (measurable_pi_apply i), h]
theorem rad_ident (i : ℕ) : ProbabilityTheory.IdentDistrib (rad i) (rad 0) coins coins :=
  ⟨(rad_m i).aemeasurable, (rad_m 0).aemeasurable, by rw [rad_map, rad_map]⟩
theorem rad_int (f : ℝ → ℝ) (hf : Measurable f) : ∫ ω, f (rad 0 ω) ∂coins = (f 1 + f (-1)) / 2 := by
  rw [← integral_map (rad_m 0).aemeasurable hf.aestronglyMeasurable, rad_map,
    integral_map sg_m.aemeasurable hf.aestronglyMeasurable, coin, PMF.integral_eq_sum]
  simp [sg, PMF.uniformOfFintype_apply]; ring
theorem rad_h3 : Integrable (fun ω => |rad 0 ω| ^ 3) coins := by
  have : (fun ω => |rad 0 ω| ^ 3) = fun _ => 1 := funext fun ω => by
    unfold rad sg; split_ifs <;> norm_num
  rw [this]; exact integrable_const _
theorem rad_m1 : ∫ ω, rad 0 ω ∂coins = 0 := by
  have := rad_int id measurable_id; simpa using this
theorem rad_m2 : ∫ ω, rad 0 ω ^ 2 ∂coins = 1 := by
  have := rad_int (fun x => x ^ 2) (measurable_id.pow_const 2); norm_num at this; exact this
theorem maxsh : Tendsto (fun n : ℕ => ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun _ => (1:ℝ)) / ∑ i ∈ Finset.range (n + 1), (1:ℝ)) * Real.log (n + 2) ^ 2) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / (1 * x + (-1))) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 2 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine (h1.comp h2).congr fun n => ?_
  simp only [Function.comp, Finset.sup'_const, Finset.sum_const, Finset.card_range]
  push_cast; ring_nf
theorem limsup_h : ∑' (n : ℕ), d1 ((fun _ : ℕ => (Set.univ : Set Unit)) n) = ⊤ := by
  simp [ENNReal.tsum_const_eq_top_of_ne_zero]
theorem indset : ProbabilityTheory.iIndepSet (fun _ : ℕ => (Set.univ : Set Unit)) d1 := by
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter (fun _ => MeasurableSet.univ)]
  intro S; simp
theorem pvar0 (a : EuclideanSpace ℝ (Fin 0)) : ProbabilityTheory.variance (fun _ : Unit => inner ℝ (0 : EuclideanSpace ℝ (Fin 0)) a) d1 = a.ofLp ⬝ᵥ (0 : Matrix (Fin 0) (Fin 0) ℝ).mulVec a.ofLp := by
  simp [ProbabilityTheory.variance_eq_integral]
theorem psd0 : (0 : Matrix (Fin 0) (Fin 0) ℝ).PosSemidef := Matrix.PosSemidef.zero

/-! ### the margin of chapter VI -/
theorem margin0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
      (m : G.ProdFun), G.IsClosedShare m → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - (0:ℝ)) := by
  intro V _ _ G s m hm lam h0 h1 cut γ hadm
  have h := (((ShrinkMargins.shrinkToward_base_margins G s G.equalShares isShareVector_equalShares m hm lam h0 h1).1.2.2 cut γ hadm).2.2.2)
  rw [sub_zero, ENNReal.ofReal_one]
  exact le_of_lt h
theorem lanreg (h : EuclideanSpace ℝ (Fin 0)) (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 0)) ℝ) :
    Tendsto (fun _ : ℕ => ∫ _ω : Unit, g (0 - WithLp.toLp 2 ((0 : Matrix (Fin 0) (Fin 0) ℝ).mulVec h.ofLp)) ∂d1) atTop
      (nhds (∫ y, g y ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))))) := by
  have e : ∀ x y : EuclideanSpace ℝ (Fin 0), g x = g y := fun x y => congrArg g (Subsingleton.elim x y)
  have e1 : ∫ y, g y ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))) = g 0 := integral_dirac _ _
  rw [e1]
  refine Tendsto.congr (fun _ => ?_) tendsto_const_nhds
  rw [integral_const]; simp only [probReal_univ, one_smul]; exact e _ _

/-! ### chapter V witnesses -/
theorem subc {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (z : V → ℝ) (hz : ∀ R, 0 ≤ z R)
    (h : ∀ R, 1 + ∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * z S ≤ z R) : G.IsSubcriticalLaw Q := by
  refine (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ.1).2 ⟨z, hz, fun R => ?_⟩
  rw [PricedGrammars.Skeleton.mulVec_meanMatrix_apply]; exact h R
abbrev tex := TiedBranchSize.exists_tie_rows (πA := 1 / 2) (a := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def tP : ChapterV.tiedBranchGrammar.ProdFun := tex.choose
theorem tPp : ChapterV.tiedBranchGrammar.IsProperLaw tP := tex.choose_spec.1
theorem tPpos : ChapterV.tiedBranchGrammar.IsPositiveLaw tP := tex.choose_spec.2.1
theorem tPsub : ChapterV.tiedBranchGrammar.IsSubcriticalLaw tP := tex.choose_spec.2.2.1
theorem tS : ∀ (e : ChapterV.tiedBranchGrammar.Production 0), tP 0 e = if e.val = 0 then (1/2 : ℝ) else 1 - 1/2 := tex.choose_spec.2.2.2.1
theorem tA : ∀ (e : ChapterV.tiedBranchGrammar.Production 1), tP 1 e = if e.val = 0 then (1/2 : ℝ) else 1 - 1/2 := tex.choose_spec.2.2.2.2.1
theorem tB : ∀ (e : ChapterV.tiedBranchGrammar.Production 2), tP 2 e = if e.val ≤ 1 then (1/2 : ℝ)/2 else (1 - 1/2)/3 := tex.choose_spec.2.2.2.2.2
def tPm : ProbabilityMeasure (ChapterV.tiedBranchGrammar.Derivation 0) :=
  ⟨ChapterV.tiedBranchGrammar.derivationMeasure tP tPp 0, isProbabilityMeasure_derivationMeasure tPp tPsub 0⟩
theorem tdelta : (1/100 : ℝ) < (1/2) * (Real.exp 1 - 1) / (8 * Real.exp 1) := by
  have h := Real.exp_one_gt_d9
  rw [lt_div_iff₀ (by positivity)]; nlinarith
theorem q5 : BranchingDivergence.treeSkeleton.IsProperLaw (fun _ p => cond p (1/5 : ℝ) (1 - 1/5)) :=
  ⟨fun _ p => by cases p <;> norm_num, fun _ => by
    change ∑ p : Bool, cond p (1/5 : ℝ) (1 - 1/5) = 1
    rw [Fintype.sum_bool]; norm_num⟩
def tl : BranchingDivergence.treeSkeleton.Derivation () :=
  .node false (fun S k => absurd k.isLt (by simp [BranchingDivergence.treeSkeleton]))
def tsP : ChapterV.twoSizesGrammar.ProdFun := fun R (p : Fin (if R = 0 then 2 else 1)) => if R = 0 then (if p.val = 0 then 9/10 else 1/10) else 1
theorem tsP_row : tsP 0 = ![9 / 10, 1 / 10] := by
  funext p
  have : ∀ q : Fin 2, (if q.val = 0 then (9/10:ℝ) else 1/10) = ![9 / 10, 1 / 10] q := fun q => by fin_cases q <;> simp
  exact this p
theorem tsPp : ChapterV.twoSizesGrammar.IsProperLaw tsP := by
  have nn : ∀ (R : Fin 2) (p : Fin (if R = 0 then 2 else 1)), (0:ℝ) ≤ tsP R p := fun R p => by
    unfold tsP
    exact ite_nonneg (ite_nonneg (by norm_num) (by norm_num)) zero_le_one
  refine ⟨nn, fun R => ?_⟩
  fin_cases R
  · have : ∑ q : Fin 2, (if q.val = 0 then (9/10:ℝ) else 1/10) = 1 := by rw [Fin.sum_univ_two]; norm_num
    exact this
  · have : ∑ q : Fin 1, (1:ℝ) = 1 := by simp
    exact this

theorem tsPs : ChapterV.twoSizesGrammar.IsSubcriticalLaw tsP := by
  refine subc tsPp ![2, 1] (fun R => by fin_cases R <;> norm_num) (fun R => ?_)
  fin_cases R
  · change 1 + ∑ q : Fin 2, (if q.val = 0 then (9/10:ℝ) else 1/10) * ∑ S : Fin 2, ((if (0:Fin 2) = 0 ∧ q.val = 1 ∧ S = 1 then 1 else 0 : ℕ) : ℝ) * ![(2:ℝ), 1] S ≤ 2
    simp [Fin.sum_univ_two]; norm_num
  · change 1 + ∑ q : Fin 1, (1:ℝ) * ∑ S : Fin 2, ((if (1:Fin 2) = 0 ∧ q.val = 1 ∧ S = 1 then 1 else 0 : ℕ) : ℝ) * ![(2:ℝ), 1] S ≤ 1
    simp
def tsPm : ProbabilityMeasure (ChapterV.twoSizesGrammar.Derivation 0) :=
  ⟨ChapterV.twoSizesGrammar.derivationMeasure tsP tsPp 0, isProbabilityMeasure_derivationMeasure tsPp tsPs 0⟩
/-! ### chapter VI: general helpers -/
section Gen
variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
theorem prodT (t : ∀ R, G.Production R) (h : ∀ R S, G.mult R (t R) S = 0) : G.Productive :=
  fun R => .step (t R) (fun S hS => absurd (h R S) hS)
def leaf (R : V) (p : G.Production R) (h : ∀ S, G.mult R p S = 0) : G.Derivation R :=
  .node p (fun S k => (Fin.cast (h S) k).elim0)
theorem uses_leaf (R : V) (p : G.Production R) (h : ∀ S, G.mult R p S = 0) : (leaf G R p h).uses = {⟨R, p⟩} := by
  have e : IsEmpty (Σ S : V, Fin (G.mult R p S)) := ⟨fun ⟨S, k⟩ => (Fin.cast (h S) k).elim0⟩
  simp [leaf, Skeleton.Derivation.uses]
theorem uc_eq (R : V) (p : G.Production R) (h : ∀ S, G.mult R p S = 0) : Skeleton.Derivation.useCount ⟨R, p⟩ (leaf G R p h) = 1 := by
  classical
  unfold Skeleton.Derivation.useCount
  rw [uses_leaf]; simp
theorem uc_ne (q : Σ T : V, G.Production T) (R : V) (p : G.Production R) (h : ∀ S, G.mult R p S = 0) (hq : q ≠ ⟨R, p⟩) :
    Skeleton.Derivation.useCount q (leaf G R p h) = 0 := by
  classical
  unfold Skeleton.Derivation.useCount
  rw [uses_leaf]; simp [hq, Multiset.count_singleton]
theorem adm (s : V) (γ : G.ProdFun) (hr : ∀ R, G.Reach s R) (hp : G.Productive) (hγ : G.IsPositiveCharge γ) : G.IsAdmissibleGrammar s γ where
  preconditioned := hr
  productive := hp
  activeCharge := fun R _ p => hγ R p
def od {s : V} (A : Set (G.Derivation s)) (h : A.Nonempty) : G.ObservationData s :=
  ⟨1, fun _ => ⟨A, h⟩, fun _ => 1, fun _ => one_pos, by simp⟩
theorem etaEx (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : ℕ → G.ProdFun)
    (hQ : ∀ n, G.IsProperLaw (Q n) ∧ G.IsPositiveLaw (Q n) ∧ G.IsSubcriticalLaw (Q n)) :
    ∃ η : ℕ → G.ProdFun, ∀ n, G.drawnChart false γ (G.softmaxShare (η n)) = Q n := by
  have h := Skeleton.range_drawnChart_softmaxShare G s hadm false
  have : ∀ n, Q n ∈ Set.range (fun η : G.ProdFun => G.drawnChart false γ (G.softmaxShare η)) := fun n => by
    rw [h]; exact hQ n
  choose η hη using this
  exact ⟨η, hη⟩
end Gen
def ee (n : ℕ) : ℝ := 1 / ((n : ℝ) + 3)
theorem ee_pos (n : ℕ) : 0 < ee n := by unfold ee; positivity
theorem ee_le (n : ℕ) : ee n ≤ 1 / 3 := by
  unfold ee; exact one_div_le_one_div_of_le (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
theorem ee01 (n : ℕ) : 0 < ee n ∧ ee n < 1 := ⟨ee_pos n, lt_of_le_of_lt (ee_le n) (by norm_num)⟩
theorem ee_lim : Tendsto ee atTop (nhds 0) := by
  have : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_inv_atTop_zero.comp this).congr fun n => by simp [ee, Function.comp]

/-! ### rank one, resolvent, spread -/
def rkQ (n : ℕ) : ChapterVI.rankOneGraph.ProdFun := fun R (p : Fin (if R = 0 then 2 else 1)) =>
  if R = 0 then (if p.val = 0 then 1 - ee n else ee n) else 1
theorem rk_prod : ChapterVI.rankOneGraph.Productive := fun R => by
  have h0 : ChapterVI.rankOneGraph.IsProductive 0 := .step (G := ChapterVI.rankOneGraph) (1 : Fin 2) (fun S hS => absurd rfl hS)
  fin_cases R
  · exact h0
  · refine .step (G := ChapterVI.rankOneGraph) (0 : Fin 1) (fun S hS => ?_)
    have : S = 0 := by
      fin_cases S
      · rfl
      · exact absurd rfl hS
    subst this; exact h0
theorem rk_adm : ChapterVI.rankOneGraph.IsAdmissibleGrammar 0 ChapterVI.rankOneGraph.unitCharge := by
  refine adm _ 0 _ (fun R => ?_) rk_prod (fun _ _ => one_pos)
  fin_cases R
  · exact .refl
  · exact .step .refl (0 : Fin 2) trivial (by change (1:ℕ) ≠ 0; decide)
theorem rk_law (n : ℕ) : ChapterVI.rankOneGraph.IsProperLaw (rkQ n) ∧ ChapterVI.rankOneGraph.IsPositiveLaw (rkQ n) ∧ ChapterVI.rankOneGraph.IsSubcriticalLaw (rkQ n) := by
  have h := ee01 n
  have pos : ∀ (R : Fin 2) (p : Fin (if R = 0 then 2 else 1)), 0 < rkQ n R p := fun R p => by
    have a : (0:ℝ) < if p.val = 0 then 1 - ee n else ee n := by
      by_cases hp : p.val = 0
      · rw [if_pos hp]; linarith [h.2]
      · rw [if_neg hp]; exact h.1
    unfold rkQ
    by_cases hR : R = 0
    · rw [if_pos hR]; exact a
    · rw [if_neg hR]; exact one_pos
  have pr : ChapterVI.rankOneGraph.IsProperLaw (rkQ n) := by
    refine ⟨fun R p => (pos R p).le, fun R => ?_⟩
    fin_cases R
    · change ∑ q : Fin 2, (if q.val = 0 then 1 - ee n else ee n) = 1
      rw [Fin.sum_univ_two]; simp
    · change ∑ q : Fin 1, (1:ℝ) = 1
      simp
  refine ⟨pr, pos, subc pr ![(2 - ee n) / ee n, 1 + (2 - ee n) / ee n] (fun R => ?_) (fun R => ?_)⟩
  · have : 0 ≤ (2 - ee n) / ee n := div_nonneg (by linarith [h.2]) h.1.le
    fin_cases R <;> simp <;> linarith
  · have hne : ee n ≠ 0 := h.1.ne'
    fin_cases R
    · change 1 + ∑ q : Fin 2, (if q.val = 0 then 1 - ee n else ee n) * ∑ S : Fin 2, ((if q.val = 0 then (if S = 0 then 0 else 1) else 0 : ℕ) : ℝ) * ![(2 - ee n) / ee n, 1 + (2 - ee n) / ee n] S ≤ (2 - ee n) / ee n
      simp [Fin.sum_univ_two]; apply le_of_eq; field_simp; ring
    · change 1 + ∑ q : Fin 1, (1:ℝ) * ∑ S : Fin 2, ((if q.val = 0 then (if S = 1 then 0 else 1) else 0 : ℕ) : ℝ) * ![(2 - ee n) / ee n, 1 + (2 - ee n) / ee n] S ≤ 1 + (2 - ee n) / ee n
      simp [Fin.sum_univ_two]
abbrev rkE := etaEx _ 0 _ rk_adm rkQ rk_law
def rkEta : ℕ → ChapterVI.rankOneGraph.ProdFun := rkE.choose
theorem rk_eq (n : ℕ) : ChapterVI.rankOneGraph.chart ChapterVI.rankOneGraph.unitCharge (ChapterVI.rankOneGraph.softmaxShare (rkEta n)) 0 = fun p : Fin 2 => if p.val = 0 then 1 - ee n else ee n :=
  congrFun (rkE.choose_spec n) 0

def reQ (n : ℕ) : ChapterVI.resolventGraph.ProdFun := fun _ (p : Bool) => if p = true then 1 - ee n else ee n
theorem re_prod : ChapterVI.resolventGraph.Productive := prodT _ (fun _ => false) (fun _ _ => rfl)
theorem re_adm : ChapterVI.resolventGraph.IsAdmissibleGrammar 0 ChapterVI.resolventGraph.unitCharge := by
  refine adm _ 0 _ (fun R => ?_) re_prod (fun _ _ => one_pos)
  fin_cases R
  · exact .refl
  · exact .step .refl true trivial (by change (1:ℕ) ≠ 0; decide)
theorem re_law (n : ℕ) : ChapterVI.resolventGraph.IsProperLaw (reQ n) ∧ ChapterVI.resolventGraph.IsPositiveLaw (reQ n) ∧ ChapterVI.resolventGraph.IsSubcriticalLaw (reQ n) := by
  have h := ee01 n
  have pos : ∀ (R : Fin 2) (p : Bool), 0 < reQ n R p := fun R p => by
    unfold reQ; split_ifs <;> linarith [h.1, h.2]
  have pr : ChapterVI.resolventGraph.IsProperLaw (reQ n) := by
    refine ⟨fun R p => (pos R p).le, fun R => ?_⟩
    change ∑ q : Bool, (if q = true then 1 - ee n else ee n) = 1
    simp
  refine ⟨pr, pos, subc pr (fun _ => 1 / ee n) (fun _ => (one_div_pos.2 h.1).le) (fun R => ?_)⟩
  have hne : ee n ≠ 0 := h.1.ne'
  change 1 + ∑ q : Bool, (if q = true then 1 - ee n else ee n) * ∑ S : Fin 2, ((if q then (if S = R then 0 else 1) else 0 : ℕ) : ℝ) * (1 / ee n) ≤ 1 / ee n
  apply le_of_eq
  fin_cases R <;> simp [Fin.sum_univ_two] <;> field_simp <;> ring
abbrev reE := etaEx _ 0 _ re_adm reQ re_law
def reEta : ℕ → ChapterVI.resolventGraph.ProdFun := reE.choose
theorem re_eq (n : ℕ) : ChapterVI.resolventGraph.chart ChapterVI.resolventGraph.unitCharge (ChapterVI.resolventGraph.softmaxShare (reEta n)) = fun _ (p : Bool) => if p = true then 1 - ee n else ee n :=
  reE.choose_spec n

def spQ (n : ℕ) : ChapterVI.spreadPGraph.ProdFun := fun R (p : Bool) => if p = true then (if R = 1 then 1 - ee n else 1 / 2) else (if R = 1 then ee n else 1 / 2)
theorem sp_prod : ChapterVI.spreadPGraph.Productive := prodT _ (fun _ => false) (fun _ _ => rfl)
theorem sp_adm : ChapterVI.spreadPGraph.IsAdmissibleGrammar 0 ChapterVI.spreadPGraph.unitCharge := by
  refine adm _ 0 _ (fun R => ?_) sp_prod (fun _ _ => one_pos)
  have h1 : ChapterVI.spreadPGraph.Reach 0 1 := .step .refl true trivial (by change (1:ℕ) ≠ 0; decide)
  fin_cases R
  · exact .refl
  · exact h1
  · exact .step h1 true trivial (by change (1:ℕ) ≠ 0; decide)
theorem sp_law (n : ℕ) : ChapterVI.spreadPGraph.IsProperLaw (spQ n) ∧ ChapterVI.spreadPGraph.IsPositiveLaw (spQ n) ∧ ChapterVI.spreadPGraph.IsSubcriticalLaw (spQ n) := by
  have h := ee01 n
  have pos : ∀ (R : Fin 3) (p : Bool), 0 < spQ n R p := fun R p => by
    unfold spQ; split_ifs <;> linarith [h.1, h.2]
  have pr : ChapterVI.spreadPGraph.IsProperLaw (spQ n) := by
    refine ⟨fun R p => (pos R p).le, fun R => ?_⟩
    change ∑ q : Bool, (if q = true then (if R = 1 then 1 - ee n else 1 / 2) else (if R = 1 then ee n else 1 / 2)) = 1
    rw [Fintype.sum_bool]; simp; split_ifs <;> norm_num
  refine ⟨pr, pos, subc pr ![5/2, 3, 2] (fun R => by fin_cases R <;> norm_num) (fun R => ?_)⟩
  change 1 + ∑ q : Bool, (if q = true then (if R = 1 then 1 - ee n else 1 / 2) else (if R = 1 then ee n else 1 / 2)) * ∑ S : Fin 3, ((if q then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0 : ℕ) : ℝ) * ![(5:ℝ)/2, 3, 2] S ≤ ![(5:ℝ)/2, 3, 2] R
  fin_cases R <;> simp [Fin.sum_univ_three] <;> linarith [h.1]
abbrev spE := etaEx _ 0 _ sp_adm spQ sp_law
def spEta : ℕ → ChapterVI.spreadPGraph.ProdFun := spE.choose
theorem sp_eq (n : ℕ) : ChapterVI.spreadPGraph.chart ChapterVI.spreadPGraph.unitCharge (ChapterVI.spreadPGraph.softmaxShare (spEta n)) = fun R (p : Bool) => if p = true then (if R = 1 then 1 - ee n else 1 / 2) else (if R = 1 then ee n else 1 / 2) :=
  spE.choose_spec n

def scQ (n : ℕ) : ChapterVI.spreadSolvedChargeGraph.ProdFun := fun R (p : Bool) => if p = true then (if R = 2 then ee n else 1 / 2) else (if R = 2 then 1 - ee n else 1 / 2)
theorem sc_prod : ChapterVI.spreadSolvedChargeGraph.Productive := prodT _ (fun _ => false) (fun _ _ => rfl)
theorem sc_adm : ChapterVI.spreadSolvedChargeGraph.IsAdmissibleGrammar 0 ChapterVI.spreadSolvedChargeGraph.unitCharge := by
  refine adm _ 0 _ (fun R => ?_) sc_prod (fun _ _ => one_pos)
  fin_cases R
  · exact .refl
  · exact .step .refl true trivial (by change (1:ℕ) ≠ 0; decide)
  · exact .step .refl true trivial (by change (1:ℕ) ≠ 0; decide)
theorem sc_law (n : ℕ) : ChapterVI.spreadSolvedChargeGraph.IsProperLaw (scQ n) ∧ ChapterVI.spreadSolvedChargeGraph.IsPositiveLaw (scQ n) ∧ ChapterVI.spreadSolvedChargeGraph.IsSubcriticalLaw (scQ n) := by
  have h := ee01 n
  have h3 := ee_le n
  have pos : ∀ (R : Fin 3) (p : Bool), 0 < scQ n R p := fun R p => by
    unfold scQ; split_ifs <;> linarith [h.1, h.2]
  have pr : ChapterVI.spreadSolvedChargeGraph.IsProperLaw (scQ n) := by
    refine ⟨fun R p => (pos R p).le, fun R => ?_⟩
    change ∑ q : Bool, (if q = true then (if R = 2 then ee n else 1 / 2) else (if R = 2 then 1 - ee n else 1 / 2)) = 1
    rw [Fintype.sum_bool]; simp; split_ifs <;> norm_num
  refine ⟨pr, pos, subc pr ![3, 2, 2] (fun R => by fin_cases R <;> norm_num) (fun R => ?_)⟩
  change 1 + ∑ q : Bool, (if q = true then (if R = 2 then ee n else 1 / 2) else (if R = 2 then 1 - ee n else 1 / 2)) * ∑ S : Fin 3, ((if q then (if R = 0 then (if S = 0 then 0 else 1) else (if S = R then 1 else 0)) else 0 : ℕ) : ℝ) * ![(3:ℝ), 2, 2] S ≤ ![(3:ℝ), 2, 2] R
  fin_cases R <;> simp [Fin.sum_univ_three] <;> linarith [h.1]
abbrev scE := etaEx _ 0 _ sc_adm scQ sc_law
def scEta : ℕ → ChapterVI.spreadSolvedChargeGraph.ProdFun := scE.choose
theorem sc_eq (n : ℕ) : ChapterVI.spreadSolvedChargeGraph.chart ChapterVI.spreadSolvedChargeGraph.unitCharge (ChapterVI.spreadSolvedChargeGraph.softmaxShare (scEta n)) = fun R (p : Bool) => if p = true then (if R = 2 then ee n else 1 / 2) else (if R = 2 then 1 - ee n else 1 / 2) :=
  scE.choose_spec n

/-! ### count refusal -/
abbrev crG := ChapterVI.countRefusalSkeleton
def crT : crG.Derivation 0 := leaf crG 0 false (fun _ => rfl)
def crC : crG.Corpus 0 := ⟨1, fun _ => crT, fun _ => 1, fun _ => one_pos⟩
theorem crC_pos : 0 < crC.size := Nat.one_pos
theorem crC_count : crC.count = fun R (p : Bool) => if R = 0 ∧ p = false then 1 else 0 := by
  classical
  funext R p
  have h : DerivationLaw.derivProductionCount crG p crT = if R = 0 ∧ p = false then 1 else 0 := by
    rw [← VisitationNeumann.useCount_cast]
    by_cases hh : R = 0 ∧ p = false
    · rw [if_pos hh]; obtain ⟨rfl, rfl⟩ := hh
      rw [show Skeleton.Derivation.useCount (⟨0, false⟩ : (T : Fin 2) × crG.Production T) crT = 1 from uc_eq crG 0 (false : Bool) _]; simp
    · rw [if_neg hh]
      rw [show Skeleton.Derivation.useCount (⟨R, p⟩ : (T : Fin 2) × crG.Production T) crT = 0 from uc_ne crG _ 0 (false : Bool) _ (fun h => hh (by cases h; exact ⟨rfl, rfl⟩))]; simp
  change ∑ _i : Fin 1, (1:ℝ) * (DerivationLaw.derivProductionCount crG p crT).toReal = _
  rw [h, Fin.sum_univ_one, one_mul]
  by_cases hh : R = 0 ∧ p = false
  · rw [if_pos hh]; simp [hh]
  · rw [if_neg hh]; simp
    exact fun a b => hh ⟨a, b⟩
theorem cr_adm : crG.IsAdmissibleGrammar 0 crG.unitCharge := by
  refine adm _ 0 _ (fun R => ?_) (prodT _ (fun _ => false) (fun _ _ => rfl)) (fun _ _ => one_pos)
  fin_cases R
  · exact .refl
  · exact .step .refl true trivial (by change (1:ℕ) ≠ 0; decide)
theorem cr_fed (cut : Bool) : PricedGrammars.Skeleton.IsFedAt cut crG crG.unitCharge (Skeleton.ObservationData.ofCorpus crC crC_pos) crG.equalShares :=
  crG.isFed_arm_of_isShareVector cr_adm cut _ isShareVector_equalShares

/-! ### damped witness, map EM, rigid self loop -/
abbrev dwG := ChapterVI.dampedWitness
def dwT : dwG.Derivation 0 := leaf dwG 0 (⟨1, by decide⟩ : Fin 3) (fun S => by
  change (if (0:Fin 2) = 0 ∧ S = 1 then (if 1 = 0 then 2 else if 1 = 2 then 1 else 0) else 0) = 0
  simp)
def p00 : (T : Fin 2) × dwG.Production T := ⟨0, (⟨0, by decide⟩ : Fin 3)⟩
def p11 : (T : Fin 2) × dwG.Production T := ⟨1, (⟨1, by decide⟩ : Fin 2)⟩
def dwA : Set (dwG.Derivation 0) := {τ | Skeleton.Derivation.useCount p00 τ = 0 ∧ Skeleton.Derivation.useCount p11 τ = 0}
theorem dw_ne : dwA.Nonempty := by
  classical
  refine ⟨dwT, ?_, ?_⟩ <;> unfold dwT <;> refine uc_ne _ _ _ _ _ (fun h => ?_)
  · exact absurd (congrArg (fun x : (T : Fin 2) × dwG.Production T => (show ℕ from Fin.val (n := if x.1 = 0 then 3 else 2) x.2)) h) (by decide)
  · exact absurd (congrArg Sigma.fst h) (by decide)
def dwD : dwG.ObservationData 0 := od dwG dwA dw_ne
theorem dwD_c : ∀ i : Fin dwD.size, (dwD.obs i).carrier = dwA := fun _ => rfl
abbrev meG := ChapterVI.mapEMGrammar
def meT : meG.Derivation () := leaf meG () false (fun _ => rfl)
def meA : Set (meG.Derivation ()) := {τ | Skeleton.Derivation.useCount (⟨(), true⟩ : (_ : Unit) × Bool) τ = 0}
theorem me_ne : meA.Nonempty := by
  classical
  refine ⟨meT, ?_⟩
  change Skeleton.Derivation.useCount _ (leaf meG () false _) = 0
  refine uc_ne _ _ _ _ _ (fun h => ?_); exact absurd (congrArg Sigma.snd h) (by decide)
def meD : meG.ObservationData () := od meG meA me_ne
theorem meD_c : ∀ i : Fin meD.size, (meD.obs i).carrier = meA := fun _ => rfl
theorem me_adm : meG.IsAdmissibleGrammar () meG.unitCharge :=
  adm _ () _ (fun _ => .refl) (prodT _ (fun _ => false) (fun _ _ => rfl)) (fun _ _ => one_pos)
theorem me_fed : PricedGrammars.Skeleton.IsFedAt false meG meG.unitCharge meD meG.equalShares :=
  meG.isFed_arm_of_isShareVector me_adm false _ isShareVector_equalShares
abbrev rsG := ChapterVI.rigidSelfLoop
def rsT : rsG.Derivation () := leaf rsG () false (fun _ => rfl)
def rsD : rsG.ObservationData () := od rsG Set.univ ⟨rsT, trivial⟩
theorem rsD_c : ∀ i : Fin rsD.size, (rsD.obs i).carrier = Set.univ := fun _ => rfl
def rsB : rsG.BodyAssignment Unit := ⟨fun {R} (p : Bool) => match R, p with
  | (), true => ⟨[.ref ⟨(), (0 : Fin 1)⟩], fun x => by
      obtain ⟨⟨⟩, i⟩ := x
      have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst this; simp [Skeleton.BodyItem.ref?], by simp [Skeleton.BodyItem.ref?]⟩
  | (), false => ⟨[.token ()], fun x => (show Fin 0 from x.2).elim0, List.Pairwise.nil⟩⟩
theorem rsB_t : (rsB.body (R := ()) true).word = [Skeleton.BodySymbol.ref ()] := rfl
theorem rsB_f : (rsB.body (R := ()) false).word = [Skeleton.BodySymbol.token ()] := rfl
theorem rsB_y : rsB.yield rsT = [()] := by
  simp [rsT, leaf, rsB, Skeleton.BodyAssignment.yield, Skeleton.Body.fill, Skeleton.BodyItem.fill]
def rsD2 : rsG.ObservationData () := od rsG (rsB.stringObs () [()]) ⟨rsT, rsB_y⟩
theorem rsD2_c : ∀ i : Fin rsD2.size, (rsD2.obs i).carrier = rsB.stringObs () [()] := fun _ => rfl

/-! ### the two-leaf graph -/
abbrev dvG := ReplicatingDivergenceWitness.divGraph
def dvB : dvG.BodyAssignment Unit := ⟨fun {_} _ => ⟨[.token ()], fun x => (show Fin 0 from x.2).elim0, List.Pairwise.nil⟩⟩
theorem dvB_w : ∀ (p : dvG.Production ()), (dvB.body p).word = [Skeleton.BodySymbol.token ()] := fun _ => rfl
def dvm' : dvG.ProdFun := fun _ (p : Fin 2) => if p = 0 then 2/3 else 4/3
def dvm : dvG.ProdFun := fun _ (p : Fin 2) => if p = 0 then 1/2 else 3/2
theorem dvn (R : Unit) : dvG.n R = 2 := Fintype.card_fin 2
theorem dv_share (m : dvG.ProdFun) (h0 : ∀ R p, 0 < m R p) (h1 : m () (0 : Fin 2) + m () (1 : Fin 2) = 2) : dvG.IsShareVector m := by
  refine ⟨h0, fun R => ?_⟩
  change ∑ p : Fin 2, m () p = (dvG.n () : ℝ)
  rw [Fin.sum_univ_two, dvn ()]; exact_mod_cast h1
theorem dvm_sv : dvG.IsShareVector dvm := dv_share _ (fun _ p => by unfold dvm; split_ifs <;> norm_num) (by simp [dvm]; norm_num)
theorem dvm'_sv : dvG.IsShareVector dvm' := dv_share _ (fun _ p => by unfold dvm'; split_ifs <;> norm_num) (by simp [dvm']; norm_num)
theorem dvm_ne : dvG.equalShares ≠ dvm' := fun h => by
  have := congrFun (congrFun h ()) (0 : Fin 2)
  change (1:ℝ) = 2/3 at this
  norm_num at this
theorem dv_chart (m : dvG.ProdFun) (hm : dvG.IsShareVector m) : dvG.chart dvG.unitCharge m = fun R p => m R p / 2 := by
  have hsum : ∑ p : Fin 2, m () p = 2 := (hm.2 ()).trans (by rw [dvn ()]; norm_num)
  have hW : dvG.chargedLfp dvG.unitCharge m = fun _ => 1 := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos) hm.1 ⟨fun _ => zero_le_one, fun R => ?_⟩
    have hn := dvn R
    cases R
    simp [chargedPhiAtShares, prodCharge, unitCharge, hsum, hn, ← Finset.sum_div]
  funext R p
  rw [chart_eq, hW]
  have hn := dvn R
  cases R
  simp [pricingOutput_apply, prodCharge, unitCharge, hsum, hn]
theorem dv_uses : dvG.drawnUses false dvG.unitCharge dvm () = fun R p => dvm R p / 2 := by
  funext R p
  have hc : dvG.drawnChart false dvG.unitCharge dvm = fun R p => dvm R p / 2 := dv_chart dvm dvm_sv
  have hM : dvG.meanMatrix (fun R p => dvm R p / 2) = 0 := by
    ext a b; simp [Skeleton.meanMatrix, Matrix.of_apply]
  have hv : dvG.drawnTreeLawVisitation false dvG.unitCharge dvm () R = 1 := by
    change dvG.treeLawVisitation (dvG.drawnChart false dvG.unitCharge dvm) () R = 1
    rw [hc, treeLawVisitation_eq, hM]
    simp [Matrix.neumannSolve]
    rw [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk]; rfl)]; simp
  rw [drawnUses_apply, hv, hc, one_mul]
theorem dv_meets : dvG.MeetsCountConditions ![fun _ (p : Fin 2) => if p = 0 then 1 else 0, fun _ (p : Fin 2) => if p = 0 then 1 else 0] ![1 / 4, 1 / 4] (dvG.drawnUses false dvG.unitCharge dvm ()) := by
  intro i
  rw [dv_uses]
  change ∑ R : Unit, ∑ p : Fin 2, _ ≤ _
  fin_cases i <;> simp [Fin.sum_univ_two, dvm] <;> norm_num
def dsm (t : ℕ) : DiversityDivergence.doubleStayExitGraph.ProdFun := fun _ (p : Fin 2) => if p = 1 then ee t else 2 - ee t
theorem dsm_sv (t : ℕ) : DiversityDivergence.doubleStayExitGraph.IsShareVector (dsm t) := by
  have h := ee01 t
  refine ⟨fun R p => by unfold dsm; split_ifs <;> linarith [h.1, h.2], fun R => ?_⟩
  change ∑ p : Fin 2, (if p = 1 then ee t else 2 - ee t) = (DiversityDivergence.doubleStayExitGraph.n R : ℝ)
  rw [show DiversityDivergence.doubleStayExitGraph.n R = 2 from Fintype.card_fin 2, Fin.sum_univ_two]; simp
theorem dsm_lim : Tendsto (fun t => dsm t 0 (1 : Fin 2)) atTop (nhds 0) := ee_lim.congr fun t => by simp [dsm]

/-! ### linear objective -/
abbrev loG := ChapterVI.linearObjectiveGrammar
def loQ (ε : ℝ) : loG.ProdFun := ChapterVI.linearObjectiveLaw 3 ε
theorem lo_prop (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : loG.IsProperLaw (loQ ε) := by
  refine ⟨fun R (p : Bool) => ?_, fun R => ?_⟩
  · unfold loQ ChapterVI.linearObjectiveLaw
    by_cases hR : R = 0 <;> cases p <;> simp [hR] <;> linarith
  · change ∑ p : Bool, loQ ε R p = 1
    unfold loQ ChapterVI.linearObjectiveLaw
    by_cases hR : R = 0 <;> simp [hR]
theorem lo_sub (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : loG.IsSubcriticalLaw (loQ ε) := by
  have hne : ε ≠ 0 := h0.ne'
  refine subc (lo_prop ε h0 h1) ![3, 2/ε] (fun R => ?_) (fun R => ?_)
  · fin_cases R <;> simp; positivity
  · change 1 + ∑ p : Bool, loQ ε R p * ∑ S : Fin 2, ((cond p (if S = 1 then 1 else 0) 0 : ℕ) : ℝ) * ![3, 2/ε] S ≤ ![3, 2/ε] R
    unfold loQ ChapterVI.linearObjectiveLaw
    apply le_of_eq
    fin_cases R <;> simp [Fin.sum_univ_two] <;> field_simp <;> ring
theorem lo_vis (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : loG.treeLawVisitation (loQ ε) 0 = ![1, 2] := by
  have hne : ε ≠ 0 := h0.ne'
  have hnn := (lo_prop ε h0 h1).1
  have hM : ∀ R S : Fin 2, loG.meanMatrix (loQ ε) R S = if S = 1 then loQ ε R true else 0 := fun R S => by
    change ∑ p : Bool, loQ ε R p * ((cond p (if S = 1 then 1 else 0) 0 : ℕ) : ℝ) = _
    rw [Fintype.sum_bool]; split_ifs <;> simp_all
  have hr0 : (0:ℝ) < 1 - ε / 2 := by linarith
  have hsum := loG.summable_pow_meanMatrix_of_mulVec_le hnn (z := ![ε / (1 - ε / 2), 1])
    (ϑ := 1 - ε / 2)
    (fun R => by fin_cases R <;> simp [div_pos h0 hr0]) (by linarith) (fun R => by
      fin_cases R <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM] <;> simp [loQ, ChapterVI.linearObjectiveLaw, mul_div_cancel₀ _ hr0.ne'] <;> linarith)
  rw [treeLawVisitation_eq]
  refine (Matrix.eq_neumannSolve (Matrix.summable_transpose_pow_entry hsum) ?_).symm
  funext R
  have e : ∀ (R : Fin 2), (Matrix.of fun i j => loG.meanMatrix (loQ ε) j i).mulVec ![1, 2] R = ![0, 2] R := fun R => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, hM]
    fin_cases R <;> simp [loQ, ChapterVI.linearObjectiveLaw] <;> ring
  change ![(1:ℝ), 2] R = (Pi.single 0 1 : Fin 2 → ℝ) R + (Matrix.of fun i j => loG.meanMatrix (loQ ε) j i).mulVec ![1, 2] R
  rw [e]; fin_cases R <;> simp
def loM (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : Measure (loG.Derivation 0) := loG.derivationMeasure (loQ ε) (lo_prop ε h0 h1) 0
theorem loM_prob (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : IsProbabilityMeasure (loM ε h0 h1) :=
  isProbabilityMeasure_derivationMeasure (lo_prop ε h0 h1) (lo_sub ε h0 h1) 0
theorem loM_fin (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : loG.HasFiniteMeanSize (loM ε h0 h1) :=
  Skeleton.hasFiniteMeanSize_derivationMeasure (lo_prop ε h0 h1) (lo_sub ε h0 h1)
theorem loM_c (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : loG.expectedCountsUnder (loM ε h0 h1) = fun R p => ![1, 2] R * loQ ε R p := by
  rw [loM, expectedCountsUnder_derivationMeasure (lo_prop ε h0 h1) (lo_sub ε h0 h1), lo_vis ε h0 h1]
theorem loM_meets (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : loG.MeetsCountConditions ChapterVI.linearObjectiveSize (fun _ => 3) (loG.expectedCountsUnder (loM ε h0 h1)) := by
  intro i
  rw [loM_c]
  change ∑ R : Fin 2, ∑ p : Bool, (1:ℝ) * (![1, 2] R * loQ ε R p) ≤ 3
  simp [Fin.sum_univ_two, loQ, ChapterVI.linearObjectiveLaw]; linarith
theorem lo_half0 : (0:ℝ) < 1/2 := by norm_num
theorem lo_half1 : (1/2 : ℝ) ≤ 1 := by norm_num
theorem lo_val : (3:ℝ) - 1 - 1/2 ≤ ChapterVI.linValue loG ChapterVI.linearObjectiveLin (loG.expectedCountsUnder (loM (1/2) lo_half0 lo_half1)) := by
  rw [loM_c]
  change _ ≤ ∑ R : Fin 2, ∑ p : Bool, ChapterVI.linearObjectiveLin R p * (![1, 2] R * loQ (1/2) R p)
  simp [Fin.sum_univ_two, loQ, ChapterVI.linearObjectiveLaw, ChapterVI.linearObjectiveLin]; norm_num
theorem lo_one : loG.expectedCountsUnder (loM 1 one_pos le_rfl) 0 true = 1 := by
  rw [loM_c]; simp [loQ, ChapterVI.linearObjectiveLaw]
theorem lo_two : (2:ℝ) < 3 := by norm_num
theorem lo_circ : ChapterVI.linValue loG ChapterVI.linearObjectiveLin (ChapterVI.linearObjectiveCirculation 3) = 3 - 1 := by
  change ∑ R : Fin 2, ∑ p : Bool, ChapterVI.linearObjectiveLin R p * ChapterVI.linearObjectiveCirculation 3 R p = 3 - 1
  simp [Fin.sum_univ_two, ChapterVI.linearObjectiveLin, ChapterVI.linearObjectiveCirculation]

/-! ### path dependent wall, resolvent corpus -/
abbrev pdG := ChapterVI.pathDependentWallGrammar
theorem pd_adm : pdG.IsAdmissibleGrammar 0 pdG.unitCharge := by
  refine adm _ 0 _ (fun R => ?_) ?_ (fun _ _ => one_pos)
  · fin_cases R
    · exact .refl
    · exact .step .refl (0 : Fin 3) trivial (by change (1:ℕ) ≠ 0; decide)
    · exact .step .refl (1 : Fin 3) trivial (by change (1:ℕ) ≠ 0; decide)
  · have h : ∀ R : Fin 3, pdG.IsProductive R := fun R => by
      fin_cases R
      · exact .step (G := pdG) (2 : Fin 3) (fun S hS => absurd rfl hS)
      · exact .step (G := pdG) (1 : Fin 2) (fun S hS => absurd rfl hS)
      · exact .step (G := pdG) (1 : Fin 2) (fun S hS => absurd rfl hS)
    exact h
def pdQ : pdG.ProdFun := ChapterVI.pathDependentWallLaw (1/4) 0 0
theorem pdQ_pos : pdG.IsPositiveLaw pdQ := fun R p => by
  unfold pdQ ChapterVI.pathDependentWallLaw
  refine ite_pos (ite_pos (by norm_num) (by norm_num)) (ite_pos (ite_pos (by norm_num) (by norm_num)) (ite_pos (by norm_num) (by norm_num)))
where
  ite_pos {c : Prop} [Decidable c] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < if c then a else b := by
    split_ifs <;> assumption
theorem pdQ_prop : pdG.IsProperLaw pdQ := by
  refine ⟨fun R p => (pdQ_pos R p).le, fun R => ?_⟩
  unfold pdQ ChapterVI.pathDependentWallLaw
  fin_cases R
  · change ∑ p : Fin 3, (if p.val = 2 then 1 - 2 * (1/4 : ℝ) else 1/4) = 1
    rw [Fin.sum_univ_three]; simp; norm_num
  · change ∑ p : Fin 2, (if p.val = 0 then (1/2 : ℝ) - 0 else 1/2 + 0) = 1
    rw [Fin.sum_univ_two]; norm_num
  · change ∑ p : Fin 2, (if p.val = 0 then (1/2 : ℝ) - 0 else 1/2 + 0) = 1
    rw [Fin.sum_univ_two]; norm_num
def pdL : Measure (pdG.Derivation 0) := PricedGrammars.Skeleton.finishedRecordLaw pdG pdQ 0
instance : IsProbabilityMeasure pdL := (ChapterVI.finished_records pdG 0 _ pd_adm pdQ pdQ_prop pdQ_pos).2.2.1
def pdP : Measure (ℕ → pdG.Derivation 0) := Measure.infinitePi fun _ => pdL
instance : IsProbabilityMeasure pdP := by unfold pdP; infer_instance
theorem pd_data : pdG.IsDataSample pdP (fun i ω => ω i) pdL where
  hasLaw i := ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi (fun _ : ℕ => pdL) i).map_eq⟩
  indep := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ => pdL) (X := fun _ => id) (fun _ => measurable_id)
theorem pde_pos : ∀ t, 0 < (ee t, ee t).1 ∧ 0 < (ee t, ee t).2 := fun t => ⟨ee_pos t, ee_pos t⟩
theorem pde_lim : Tendsto (fun t => (ee t, ee t)) atTop (nhds 0) := by
  have := ee_lim.prodMk_nhds ee_lim; exact this
theorem pd_r : (1/4 : ℝ) ∈ Set.Ioo (0:ℝ) (1/2) := ⟨by norm_num, by norm_num⟩
abbrev reG := ChapterVI.resolventGraph
def reT : reG.Derivation 0 := leaf reG 0 false (fun _ => rfl)
def reC : reG.Corpus 0 := ⟨1, fun _ => reT, fun _ => 1, fun _ => one_pos⟩
theorem reC_count : reC.count = fun R (p : Bool) => if R = 0 ∧ p = false then 1 else 0 := by
  classical
  funext R p
  have h : DerivationLaw.derivProductionCount reG p reT = if R = 0 ∧ p = false then 1 else 0 := by
    rw [← VisitationNeumann.useCount_cast]
    by_cases hh : R = 0 ∧ p = false
    · rw [if_pos hh]; obtain ⟨rfl, rfl⟩ := hh
      rw [show Skeleton.Derivation.useCount (⟨0, false⟩ : (T : Fin 2) × reG.Production T) reT = 1 from uc_eq reG 0 (false : Bool) _]; simp
    · rw [if_neg hh]
      rw [show Skeleton.Derivation.useCount (⟨R, p⟩ : (T : Fin 2) × reG.Production T) reT = 0 from uc_ne reG _ 0 (false : Bool) _ (fun h => hh (by cases h; exact ⟨rfl, rfl⟩))]; simp
  change ∑ _i : Fin 1, (1:ℝ) * (DerivationLaw.derivProductionCount reG p reT).toReal = _
  rw [h, Fin.sum_univ_one, one_mul]
  by_cases hh : R = 0 ∧ p = false
  · rw [if_pos hh]; simp [hh]
  · rw [if_neg hh]; simp
    exact fun a b => hh ⟨a, b⟩

/-! ### tree skeleton -/
abbrev trG := ChapterVI.treeGrammar
def trT : trG.Derivation () := leaf trG () false (fun _ => rfl)
theorem tr_adm : trG.IsAdmissibleGrammar () trG.unitCharge :=
  adm _ () _ (fun _ => .refl) (prodT _ (fun _ => false) (fun _ _ => rfl)) (fun _ _ => one_pos)
theorem truth_sv : trG.IsShareVector ChapterVI.treeSkeletonTruthShares := by
  refine ⟨fun R (p : Bool) => by unfold ChapterVI.treeSkeletonTruthShares; cases p <;> norm_num, fun R => ?_⟩
  change ∑ p : Bool, cond p (1.44 : ℝ) 0.56 = (trG.n R : ℝ)
  rw [show trG.n R = 2 from Fintype.card_bool, Fintype.sum_bool]; norm_num
def trL : Measure (trG.Derivation ()) := trG.shareLaw false trG.unitCharge ChapterVI.treeSkeletonTruthShares ()
instance : IsProbabilityMeasure trL := isProbabilityMeasure_shareLaw tr_adm false truth_sv ()
def trP : Measure (ℕ → trG.Derivation ()) := Measure.infinitePi fun _ => trL
instance : IsProbabilityMeasure trP := by unfold trP; infer_instance
theorem tr_data : trG.IsDataSample trP (fun i ω => ω i) trL where
  hasLaw i := ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi (fun _ : ℕ => trL) i).map_eq⟩
  indep := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ => trL) (X := fun _ => id) (fun _ => measurable_id)
def trC : trG.Corpus () := ⟨1, fun _ => trT, fun _ => 1, fun _ => one_pos⟩
theorem trC_count : trC.count = fun _ (p : Bool) => bif p then 0 else 1 := by
  classical
  funext R p
  cases R
  have h : DerivationLaw.derivProductionCount trG p trT = bif p then 0 else 1 := by
    rw [← VisitationNeumann.useCount_cast]
    cases p
    · exact (congrArg Nat.cast (uc_eq trG () (false : Bool) (fun _ => rfl))).trans (by simp)
    · exact (congrArg Nat.cast (uc_ne trG _ () (false : Bool) (fun _ => rfl) (fun h => by cases h))).trans (by simp)
  change ∑ _i : Fin 1, (1:ℝ) * (DerivationLaw.derivProductionCount trG p trT).toReal = _
  rw [h, Fin.sum_univ_one, one_mul]; cases p <;> simp
def trm : ℕ → trG.ProdFun := fun t _ (p : Bool) => bif p then 2 - ee t else ee t
theorem trm_sv (t : ℕ) : trG.IsShareVector (trm t) := by
  have h := ee01 t
  refine ⟨fun R (p : Bool) => by unfold trm; cases p <;> simp <;> linarith [h.1, h.2], fun R => ?_⟩
  change ∑ p : Bool, (bif p then 2 - ee t else ee t) = (trG.n R : ℝ)
  rw [show trG.n R = 2 from Fintype.card_bool, Fintype.sum_bool]; simp
theorem trm_lim : Tendsto (fun k => trm k () false) atTop (nhds 0) := ee_lim
def trA : Set (trG.Derivation ()) := {τ | Skeleton.Derivation.useCount (⟨(), true⟩ : (_ : Unit) × Bool) τ = 0}
theorem tr_ne : trA.Nonempty := ⟨trT, uc_ne trG _ () (false : Bool) _ (fun h => by cases h)⟩
def trD : trG.ObservationData () := od trG trA tr_ne
theorem trD_c : ∀ i : Fin trD.size, (trD.obs i).carrier = trA := fun _ => rfl
theorem tr_fed (d : trG.ObservationData ()) : trG.IsFed trG.unitCharge d trG.equalShares :=
  trG.isFed_arm_of_isShareVector tr_adm false d isShareVector_equalShares
def trB : trG.BodyAssignment Unit := ⟨fun {R} (p : Bool) => match R, p with
  | (), true => ⟨[.ref ⟨(), (0 : Fin 2)⟩, .ref ⟨(), (1 : Fin 2)⟩], fun x => by
      obtain ⟨⟨⟩, i⟩ := x
      change Fin 2 at i
      fin_cases i <;> simp [Skeleton.BodyItem.ref?], by
      simp [Skeleton.BodyItem.ref?]⟩
  | (), false => ⟨[.token ()], fun x => (show Fin 0 from x.2).elim0, List.Pairwise.nil⟩⟩
theorem trB_t : (trB.body (R := ()) true).word = [Skeleton.BodySymbol.ref (), Skeleton.BodySymbol.ref ()] := rfl
theorem trB_f : (trB.body (R := ()) false).word = [Skeleton.BodySymbol.token ()] := rfl
theorem trB_y : trB.yield trT = [()] := by
  simp [trT, leaf, trB, Skeleton.BodyAssignment.yield, Skeleton.Body.fill, Skeleton.BodyItem.fill]
def trD2 : trG.ObservationData () := od trG (trB.stringObs () [()]) ⟨trT, trB_y⟩
theorem trD2_c : ∀ i : Fin trD2.size, (trD2.obs i).carrier = trB.stringObs () [()] := fun _ => rfl

/-! ### split and merge -/
abbrev smG := ChapterVI.splitMergeGrammar
def smQ : smG.ProdFun := fun b _ => ((Fintype.card (smG.Production b) : ℝ))⁻¹
theorem smQ_prop : smG.IsProperLaw smQ := by
  refine ⟨fun b p => by unfold smQ; positivity, fun b => ?_⟩
  have h : (Fintype.card (smG.Production b) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (smG.Production b) := Fintype.card_pos
    positivity
  simp [smQ, Finset.sum_const, h]
theorem smQ_sub : smG.IsSubcriticalLaw smQ := by
  refine subc smQ_prop (fun b => bif b then 1 else 3) (fun b => by cases b <;> simp) (fun b => ?_)
  cases b
  · change 1 + ∑ p : Unit, ((Fintype.card Unit : ℝ))⁻¹ * ∑ S : Bool, ((Bool.rec (motive := fun _ => ℕ) 0 2 S : ℕ) : ℝ) * (bif S then 1 else 3) ≤ 3
    simp [Fintype.sum_bool]; norm_num
  · change 1 + ∑ p : Bool, ((Fintype.card Bool : ℝ))⁻¹ * ∑ S : Bool, ((0 : ℕ) : ℝ) * (bif S then 1 else 3) ≤ 1
    simp
theorem sm_ex (cut : Bool) : ∃ m : smG.ProdFun, (smG.cutIf cut).IsGatedClosedShare m ∧ (smG.cutIf cut).repricedOutput (fun _ _ => 1) m = smQ :=
  (smG.exists_isGatedClosedShare_cutIf_repricedOutput_eq_iff (s := false) (γ := fun _ _ => 1)
    (SplitMergeWitness.skeleton_isAdmissibleGrammar (fun _ _ => one_pos)) cut smQ_prop).2 smQ_sub
def smm (cut : Bool) : smG.ProdFun := (sm_ex cut).choose
theorem smm_g (cut : Bool) : (smG.cutIf cut).IsGatedClosedShare (smm cut) := (sm_ex cut).choose_spec.1
def smD : smG.ObservationData false := od smG {ChapterVI.splitMergeTree false false, ChapterVI.splitMergeTree true true} ⟨_, Or.inl rfl⟩
theorem smD_c : ∀ i : Fin smD.size, (smD.obs i).carrier = {SplitMergeWitness.tree false false, SplitMergeWitness.tree true true} := fun _ => rfl
theorem sm_lik (cut : Bool) : (bif cut then smG.cutEmLikelihood (fun _ _ => 1) smD (smm cut) else smG.emLikelihood (fun _ _ => 1) smD (smm cut)) = 1 / 2 := by
  have h := SplitMergeWitness.arm_emLikelihood_agree cut (γ := fun _ _ => 1) (fun _ _ => one_pos) (smm_g cut) smD smD_c
  refine h.trans ?_
  have e : ∀ x : Bool, (smG.cutIf cut).repricedOutput (fun _ _ => 1) (smm cut) true x = 1 / 2 := fun x => by
    refine (congrFun (congrFun (sm_ex cut).choose_spec.2 true) x).trans ?_
    change ((Fintype.card Bool : ℝ))⁻¹ = 1 / 2
    simp
  refine (congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) (e false) (e true)).trans (by norm_num)
def smE : Fin 4 ≃ Bool × Bool := finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr finTwoEquiv)
def smD4 : smG.ObservationData false :=
  ⟨4, fun i => Skeleton.PartialObservation.singleton (ChapterVI.splitMergeTree (smE i).1 (smE i).2),
    fun i => if (smE i).1 = (smE i).2 then 173 / 500 else 77 / 500, fun i => by split_ifs <;> norm_num, by
    rw [Equiv.sum_comp smE (fun x : Bool × Bool => if x.1 = x.2 then (173:ℝ) / 500 else 77 / 500), Fintype.sum_prod_type]
    simp [Fintype.sum_bool]; norm_num⟩
theorem smD4_c : ∀ i : Fin smD4.size, (smD4.obs i).carrier = {SplitMergeWitness.tree (smE i).1 (smE i).2} := fun _ => rfl
theorem smD4_w : ∀ i : Fin smD4.size, smD4.weight i = if (smE i).1 = (smE i).2 then 173 / 500 else 77 / 500 := fun _ => rfl
def smM' : ChapterVI.splitMergeFine.ProdFun :=
  ((ChapterVI.witness_splitMergeGrammar_repricedMeasureAt_ne_forgottenLaw).2.2.2.1 false (fun _ _ => 1) (fun _ _ => one_pos)).choose
theorem smM'_sv : ChapterVI.splitMergeFine.IsShareVector smM' :=
  ((ChapterVI.witness_splitMergeGrammar_repricedMeasureAt_ne_forgottenLaw).2.2.2.1 false (fun _ _ => 1) (fun _ _ => one_pos)).choose_spec.1
theorem smM'_out : (ChapterVI.splitMergeFine.cutIf false).repricedOutput (fun _ _ => 1) smM' = ChapterVI.splitMergeFineRows :=
  ((ChapterVI.witness_splitMergeGrammar_repricedMeasureAt_ne_forgottenLaw).2.2.2.1 false (fun _ _ => 1) (fun _ _ => one_pos)).choose_spec.2

/-! ### count conditions trap -/
abbrev tpG := ChapterVI.trapSkeleton
def tpg : tpG.ProdFun := CountConditionsTrap.exists_drawnChart_eq_trapBase.choose
def tpm : tpG.ProdFun := CountConditionsTrap.exists_drawnChart_eq_trapBase.choose_spec.choose
theorem tp_spec : tpG.IsPositiveCharge tpg ∧ tpG.IsShareVector tpm ∧ tpG.drawnChart false tpg tpm = ChapterVI.trapBase :=
  CountConditionsTrap.exists_drawnChart_eq_trapBase.choose_spec.choose_spec
theorem tp_ex : ∃ μ : Measure (tpG.Derivation 0), IsProbabilityMeasure μ ∧
    tpG.UsesMeetCountConditions ChapterVI.trapConds ChapterVI.trapBounds μ ∧
    tpG.expectedCountsUnder μ = ChapterVI.trapNstar ∧
    InformationTheory.discreteRelEntropy μ (tpG.shareLaw false tpg tpm 0) =
      ENNReal.ofReal (tpG.countDivergence ChapterVI.trapBase ChapterVI.trapNstar) ∧
    ∀ ν : Measure (tpG.Derivation 0), IsProbabilityMeasure ν →
      tpG.UsesMeetCountConditions ChapterVI.trapConds ChapterVI.trapBounds ν →
      InformationTheory.discreteRelEntropy μ (tpG.shareLaw false tpg tpm 0) ≤
        InformationTheory.discreteRelEntropy ν (tpG.shareLaw false tpg tpm 0) :=
  (((ChapterVI.witness_trapSkeleton_closest_uses_eq_trapNstar).2.2.2.2.2.2.2.2 false tpg tpm tp_spec.1 tp_spec.2.1 tp_spec.2.2)).1
def tpmu : Measure (tpG.Derivation 0) := tp_ex.choose
def tpM : tpG.ProdFun := fun R (p : Bool) => if R = 0 then (bif p then 2 else 0) else if R = 1 then 1 else (bif p then 240/121 else 2/121)
theorem tpM_c : tpG.IsClosedShare tpM := by
  refine ⟨fun R (p : Bool) => ?_, fun R => ?_⟩
  · unfold tpM; fin_cases R <;> cases p <;> norm_num
  · have hn : (tpG.n R : ℝ) = 2 := by rw [show tpG.n R = 2 from Fintype.card_bool]; norm_num
    refine Eq.trans ?_ hn.symm
    refine (Fintype.sum_bool (fun p : Bool => tpM R p)).trans ?_
    unfold tpM; fin_cases R <;> simp <;> norm_num

/-! ### chapter VII -/
universe u
def puG : Skeleton PUnit.{u+1} where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem puG_adm (γ : puG.{u}.ProdFun) (hγ : puG.{u}.IsPositiveCharge γ) : puG.{u}.IsAdmissibleGrammar PUnit.unit γ :=
  ⟨fun _ => .refl, fun _ => .step (G := puG) (0 : Fin 2) (fun _ h => absurd rfl h), fun R _ p => hγ R p⟩
theorem cpre (c : Unit) : (d1 ((fun _ : Unit => ()) ⁻¹' {c})) = 1 := by
  have : (fun _ : Unit => ()) ⁻¹' {c} = Set.univ := by ext; simp
  rw [this]; simp [d1]
theorem cq (c : Unit) : d1 ((fun _ : Unit => ()) ⁻¹' {c}) = ((1 : NNReal) : ℝ≥0∞) := by rw [cpre]; simp
theorem cz (c : Unit) (h : d1 ((fun _ : Unit => ()) ⁻¹' {c}) = 0) : (1 : NNReal) = 0 := by rw [cpre] at h; exact absurd h one_ne_zero
theorem q1s : ∑ _c : Unit, (1 : NNReal) = 1 := by simp
theorem dd0 : InformationTheory.discDiv (fun _ : Unit => (1:ℝ≥0∞)) (fun c => d1 ((fun _ : Unit => ()) ⁻¹' {c})) = 0 := by
  have : (fun c : Unit => d1 ((fun _ : Unit => ()) ⁻¹' {c})) = fun _ => 1 := funext cpre
  rw [this]; simp [InformationTheory.discDiv, InformationTheory.klTerm]
  norm_num
theorem re0 : InformationTheory.discreteRelEntropy d1 d1 = 0 := by simp [InformationTheory.discreteRelEntropy_self]

def hP : puG.{0}.ProdFun := fun _ (_ : Fin 2) => 1 / 2
theorem hPp : puG.{0}.IsProperLaw hP :=
  ⟨fun _ _ => by unfold hP; norm_num, fun _ => by
    change ∑ _p : Fin 2, (1 / 2 : ℝ) = 1
    simp⟩
theorem hPs : puG.{0}.IsSubcriticalLaw hP := by
  refine subc (G := puG.{0}) hPp (fun _ => 1) (fun _ => zero_le_one) (fun R => ?_)
  change 1 + ∑ p : Fin 2, hP R p * ∑ _S : PUnit, ((0:ℕ):ℝ) * 1 ≤ 1
  simp
def nuU : Measure Unit := Measure.map (fun _ => ()) (puG.{0}.derivationMeasure hP hPp PUnit.unit)
instance : IsProbabilityMeasure nuU := by
  have := isProbabilityMeasure_derivationMeasure (G := puG.{0}) hPp hPs PUnit.unit
  unfold nuU; exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
theorem nu_sub : Skeleton.IsSubcriticalImage nuU :=
  ⟨PUnit, inferInstance, inferInstance, puG.{0}, hP, hPp, PUnit.unit, fun _ => (), hPs, rfl⟩
theorem nu_le (x : Unit) : nuU {x} ≤ ENNReal.ofReal (1 * (1/2 : ℝ) ^ (fun _ : Unit => 0) x) := by
  simp; exact prob_le_one
end
end HY.Store.A7

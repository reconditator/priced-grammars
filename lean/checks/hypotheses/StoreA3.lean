import StoreA2
/- StoreA3.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.A3
noncomputable section

/-! ### the split charges of chapter III -/
theorem tree_prod : BranchingDivergence.treeSkeleton.Productive := fun R =>
  .step (G := BranchingDivergence.treeSkeleton) false (fun S h => absurd rfl h)
def treeG (g : ℝ) : Unit → ℝ :=
  BranchingDivergence.treeSkeleton.chargedLfp (MaskLimitRows.branchSplit 1 g) BranchingDivergence.treeSkeleton.equalShares
theorem treeG_h (g : ℝ) (hg : 0 < g) : BranchingDivergence.treeSkeleton.IsNonnegFixedPoint
    (MaskLimitRows.branchSplit 1 g) BranchingDivergence.treeSkeleton.equalShares (treeG g) :=
  ChargedLfp.isNonnegFixedPoint_chargedLfp (fun _ (p : Bool) => by
    change 0 < if p then (1 : ℝ) else g
    split_ifs <;> positivity) isShareVector_equalShares.1 tree_prod
theorem stay_prod : SlopeGapWitness.skeleton.Productive := fun R =>
  .step (G := SlopeGapWitness.skeleton) (2 : Fin 3) (fun S h => absurd (by simp [SlopeGapWitness.skeleton]) h)
def stayG (g : ℝ) : Unit → ℝ :=
  SlopeGapWitness.skeleton.chargedLfp (MaskLimitRows.staySplit 1 g) SlopeGapWitness.skeleton.equalShares
theorem stayG_h (g : ℝ) (hg : 0 < g) : SlopeGapWitness.skeleton.IsNonnegFixedPoint
    (MaskLimitRows.staySplit 1 g) SlopeGapWitness.skeleton.equalShares (stayG g) :=
  ChargedLfp.isNonnegFixedPoint_chargedLfp (fun _ (p : Fin 3) => by
    change 0 < if p = 0 then (1 : ℝ) else g
    split_ifs <;> positivity) isShareVector_equalShares.1 stay_prod

/-! ### chains -/
abbrev uk (j : ℕ) : ℕ → Unit → ℕ := fun _ _ => j
def uQ (j : ℕ) : (CountableSkeleton.chain (fun _ => Unit) (uk j)).ProperLaw := ⟨fun _ => PMF.pure ()⟩
theorem uQ_mean (j n : ℕ) : CountableSkeleton.chainMean (uk j) (uQ j).rows n = j := by
  change ∑' p : Unit, (PMF.pure ()) p * ((j : ℕ) : ℝ≥0∞) = j
  rw [tsum_fintype]; simp
theorem uk_refs (j : ℕ) : (CountableSkeleton.chain (fun _ => Unit) (uk j)).RefsBoundedBy j := fun n p =>
  (Finsupp.degree_single _ _).le
theorem uQ_tendsto (j : ℕ) : Tendsto (CountableSkeleton.chainMean (uk j) (uQ j).rows) atTop (𝓝 j) := by
  simp_rw [show CountableSkeleton.chainMean (uk j) (uQ j).rows = fun _ => (j : ℝ≥0∞) from funext (uQ_mean j)]
  exact tendsto_const_nhds
theorem uQ_pos (j : ℕ) : CountableSkeleton.IsPositiveLaw (uQ j) := fun R p => by
  change 0 < (PMF.pure ()) p; simp
theorem two_inv_sum (n : ℕ) : ∑' (j : ℕ), (∏ i ∈ Finset.range j, CountableSkeleton.chainMean (uk 2) (uQ 2).rows (n + i))⁻¹ ≠ ⊤ := by
  simp_rw [uQ_mean, Finset.prod_const, Finset.card_range]
  simp_rw [ENNReal.inv_pow]
  rw [ENNReal.tsum_geometric]
  simp
theorem one_closed : (CountableSkeleton.chain (fun _ => Unit) (uk 1)).IsClosedShareProfile (fun _ _ => 1) := fun R => by
  rw [CountableSkeleton.shareScale_apply]
  change ∑' _ : Unit, (1 : ℝ≥0∞) = 1
  rw [tsum_fintype]; simp
theorem one_term (n : ℕ) : (CountableSkeleton.chain (fun _ => Unit) (uk 1)).terminalShare (fun _ _ => 1) n < 1 := by
  rw [CountableSkeleton.terminalShare]
  haveI : IsEmpty {p : (CountableSkeleton.chain (fun _ => Unit) (uk 1)).Production n // (CountableSkeleton.chain (fun _ => Unit) (uk 1)).IsTerminal p} :=
    ⟨fun p => by
      have h := p.2
      have h2 : (Finsupp.single (n+1) 1 : ℕ →₀ ℕ) = 0 := h
      simp at h2⟩
  rw [tsum_empty]; exact one_pos

abbrev bk (j : ℕ) : ℕ → Bool → ℕ := fun _ b => j * b.toNat
abbrev bC (j : ℕ) : CountableSkeleton ℕ := CountableSkeleton.chain (fun _ => Bool) (bk j)
def bQ (j : ℕ) : (bC j).ProperLaw := ⟨fun _ => PMF.uniformOfFintype Bool⟩
abbrev bγ : ℕ → Bool → ℝ≥0 := fun _ _ => 1
abbrev bm : ℕ → Bool → ℝ≥0∞ := fun _ _ => 1 / 2
theorem bC_prod (j : ℕ) : (bC j).Productive := fun R =>
  .step (G := bC j) (R := R) (false : Bool) (fun S h => absurd (by
    change (Finsupp.single (R + 1) (j * 0) : ℕ →₀ ℕ) S = 0; simp) h)
theorem bm_un (j : ℕ) : (bC j).IsUnnormalizedShares bm := fun R p => by simp
theorem bm_profile (j : ℕ) : (bC j).IsShareProfile bm := ⟨bm_un j, fun R => by
  rw [CountableSkeleton.shareScale_apply]; change ∑' _ : Bool, (1 / 2 : ℝ≥0∞) = 1
  rw [tsum_fintype]; simp [ENNReal.mul_inv_cancel]⟩
theorem bγ_floor (j : ℕ) : (bC j).HasPositiveRuleFloor bγ bm := by
  intro R; change ∑' _ : Bool, (1 / 2 : ℝ≥0∞) / ((1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤
  rw [tsum_fintype]; simp
theorem b_solved (j : ℕ) : (bC j).IsSolvedCharge bγ bm ((bC j).chargedLfp bγ bm) :=
  CountableSkeleton.isSolvedCharge_chargedLfp (bC_prod j) (bm_un j) (bγ_floor j)
theorem b_cfloor (j : ℕ) : (bC j).HasChargeFloor bγ := ⟨1, one_pos, fun _ _ => le_rfl⟩
theorem b_bdd (j : ℕ) : (bC j).IsBoundedCharge bγ := ⟨1, fun _ _ => le_rfl⟩
theorem b_refs (j : ℕ) : (bC j).RefsBoundedBy j := fun n p => by
  exact (Finsupp.degree_single _ _).le.trans ((Nat.mul_le_mul_left j (Bool.toNat_le p)).trans (mul_one j).le)
theorem b_mean (j n : ℕ) : CountableSkeleton.chainMean (bk j) (bQ j).rows n = 2⁻¹ * j := by
  change ∑' p : Bool, (PMF.uniformOfFintype Bool) p * (((j * p.toNat : ℕ)) : ℝ≥0∞) = _
  rw [tsum_fintype]; simp
theorem b_stop (j : ℕ) : (bC j).HasStopFloor (bQ j).rows := ⟨2⁻¹, by simp, fun R => by
  rw [CountableSkeleton.terminalShare]
  refine le_trans ?_ (ENNReal.le_tsum ⟨(false : Bool), ?_⟩)
  · change _ ≤ (PMF.uniformOfFintype Bool) false; simp
  · change (Finsupp.single (R+1) (j * 0) : ℕ →₀ ℕ) = 0; simp⟩
theorem c_mean (n : ℕ) : CountableSkeleton.chainMean (bk 2) (bQ 2).rows n = 1 := by
  rw [b_mean]; exact ENNReal.inv_mul_cancel (by simp) (by simp)
theorem c_fin : (bC 2).extinctionVector (bQ 2).rows 0 = 1 := by
  have h := ((Book.ChapterIX.chain_isFinishing_iff_tsum_inv_eq_top_of_hasStopFloor (bQ 2) (b_refs 2) (b_stop 2)).1).2 (fun n => by
    simp_rw [c_mean]; simp)
  exact congrFun h 0
theorem c_law (n i : ℕ) : CountableSkeleton.chainRefCountLaw (bk 2) (bQ 2).rows n i = 2⁻¹ * (if i = 0 then 1 else 0) + 2⁻¹ * (if i = 2 then 1 else 0) := by
  change ∑' p : Bool, (if 2 * p.toNat = i then (PMF.uniformOfFintype Bool) p else 0) = _
  rw [tsum_fintype]
  rcases i with _ | _ | _ | i <;> simp
theorem c_kers (n : ℕ) : VaryingGaltonWatson.kerstingSum (CountableSkeleton.chainRefCountLaw (bk 2) (bQ 2).rows) 0 n = n := by
  have hm : ∀ i, VaryingGaltonWatson.mean (CountableSkeleton.chainRefCountLaw (bk 2) (bQ 2).rows) i = 1 := fun i => by
    rw [VaryingGaltonWatson.mean, tsum_eq_single 2 (fun j hj => by
      rcases eq_or_ne j 0 with rfl | h <;> simp [c_law, *])]
    simp [c_law, ENNReal.mul_inv_cancel]
  have hs : ∀ i, VaryingGaltonWatson.secondFactorialMoment (CountableSkeleton.chainRefCountLaw (bk 2) (bQ 2).rows) i = 1 := fun i => by
    rw [VaryingGaltonWatson.secondFactorialMoment, tsum_eq_single 2 (fun j hj => by
      rcases eq_or_ne j 0 with rfl | h <;> simp [c_law, *])]
    simp [c_law, ENNReal.mul_inv_cancel]
  rw [VaryingGaltonWatson.kerstingSum]
  simp [hm, hs]
theorem c_crit : Tendsto (fun n ↦ (∏ i ∈ Finset.range n, CountableSkeleton.chainMean (bk 2) (bQ 2).rows (0 + i))⁻¹ /
    VaryingGaltonWatson.kerstingSum (CountableSkeleton.chainRefCountLaw (bk 2) (bQ 2).rows) 0 n) atTop (𝓝 0) := by
  simp_rw [c_mean, c_kers]
  simp only [Finset.prod_const_one, inv_one, one_div]
  exact ENNReal.tendsto_inv_nat_nhds_zero

/-! ### kernels on one point -/
def kc (a : ℝ≥0∞) : NonnegKernel Unit := fun _ _ => a
@[simp] theorem kc_apply (a : ℝ≥0∞) (i j : Unit) : kc a i j = a := rfl
abbrev K1 : NonnegKernel Unit := kc 1
abbrev Kh : NonnegKernel Unit := kc 2⁻¹
theorem u_smul (K : NonnegKernel Unit) (h : Unit → ℝ≥0∞) : K • h = fun _ => K () () * h () := by
  ext i; rw [NonnegKernel.smul_apply, tsum_fintype]; simp
theorem K1_smul (h : Unit → ℝ≥0∞) : K1 • h = h := by rw [u_smul]; ext; simp
theorem K1_tsmul (h : Unit → ℝ≥0∞) : K1.transpose • h = h := K1_smul h
theorem u_pow (a : ℝ≥0∞) (n : ℕ) : ((kc a) ^ n) () () = a ^ n := by
  induction n with
  | zero => simp [NonnegKernel.one_apply]
  | succ n ih => rw [pow_succ, NonnegKernel.mul_apply, tsum_fintype]; simp [ih, pow_succ]
theorem K1_doeblin : K1.IsDoeblin 1 1 (PMF.pure ()) := ⟨le_rfl, one_pos, fun i j => by simp⟩
def K1_perron : K1.BoundedPerronVector := ⟨1, 1, by rw [K1_smul, one_smul], ⟨1, one_pos, fun _ => by simp⟩, ⟨1, fun _ => by simp⟩⟩
theorem K1_sum (i : Unit) : ∑' j : Unit, K1 i j = 1 := by rw [tsum_fintype]; simp
theorem K1_irr : K1.IsIrreducible := fun i j => .single one_ne_zero
theorem Kh_irr : Kh.IsIrreducible := fun i j => .single (by simp)
theorem Kh_green : Kh.green () () ≠ ⊤ := by
  rw [NonnegKernel.green_apply, tsum_congr (fun n => u_pow 2⁻¹ n)]; rw [ENNReal.tsum_geometric]; simp
theorem K1_norm (o : Unit) : K1.convergenceNorm o ≠ ⊤ :=
  ((NonnegKernel.convergenceNorm_le_one_of_isExcessive (x := 1) (K1_smul 1).le (by simp) (by simp)).trans_lt ENNReal.one_lt_top).ne
theorem K1_rec (o : Unit) : K1.IsRRecurrent o :=
  K1_perron.isRRecurrent (by simp [K1_perron]) K1_doeblin (u := 1) (by rw [K1_tsmul]; exact (one_smul _ _).symm)
    (by rw [tsum_fintype]; simp [K1_perron]) one_ne_zero
theorem K0_smul {ι : Type*} (h : ι → ℝ≥0∞) : (0 : NonnegKernel ι) • h = 0 := by
  ext i; rw [NonnegKernel.smul_apply]; simp
theorem K0_green {ι : Type*} [DecidableEq ι] (i j : ι) : (0 : NonnegKernel ι).green i j = if i = j then 1 else 0 := by
  rw [NonnegKernel.green_apply, tsum_eq_single 0 (fun n hn => by rw [zero_pow hn]; rfl)]
  simp [NonnegKernel.one_apply]
theorem K0_ref : (0 : NonnegKernel Unit).IsMartinReference 1 := fun y => by
  rw [NonnegKernel.refGreen_apply, tsum_fintype]; simp [K0_green]
theorem K0_exc {ι : Type*} (h : ι → ℝ≥0∞) : (0 : NonnegKernel ι).IsExcessive h := by
  rw [NonnegKernel.IsExcessive, K0_smul]; exact fun _ => bot_le
theorem K0_harm {ι : Type*} : (0 : NonnegKernel ι).IsHarmonic 0 := K0_smul 0
theorem K0_part {ι : Type*} : (0 : NonnegKernel ι).harmonicPart 1 = 0 :=
  le_antisymm ((iInf_le _ 1).trans (by rw [pow_one, K0_smul])) (fun _ => bot_le)
theorem K0_pot {ι : Type*} (K : NonnegKernel ι) (i : ι) : K.potential 0 i ≠ ⊤ := by
  rw [NonnegKernel.potential]; simp [NonnegKernel.smul_apply]
abbrev bh : Bool → ℝ≥0∞ := fun b => if b then 1 else 0
theorem ray_ref : NonnegKernel.MartinReferenceWitness.natRayKernel.IsMartinReference (Pi.single 0 1) := fun y => by
  rw [NonnegKernel.refGreen_apply, tsum_eq_single 0 (fun j hj => by simp [hj])]
  simp [NonnegKernel.MartinReferenceWitness.natRayKernel_green_apply]
theorem ray_harm : NonnegKernel.MartinReferenceWitness.natRayKernel.IsHarmonic 1 := by
  ext i; rw [NonnegKernel.smul_apply]; simp [NonnegKernel.MartinReferenceWitness.natRayKernel_tsum_apply]
theorem ray_mass : ∑' o : ℕ, (Pi.single 0 1 : ℕ → ℝ≥0∞) o * (1 : ℕ → ℝ≥0∞) o ≠ ⊤ := by
  rw [tsum_eq_single 0 (fun j hj => by simp [hj])]; simp

/-! ### Galton--Watson on one type -/
abbrev gP : Unit → Type := fun _ => Unit
abbrev gc : (R : Unit) → gP R → Unit →₀ ℕ := fun _ _ => Finsupp.single () 2
abbrev gμ : (R : Unit) → Measure (gP R) := fun _ => onePoint
instance (R : Unit) : IsProbabilityMeasure (gμ R) := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
theorem g_meas : MarkedGaltonWatson.MeasurableChildren gc := fun _ _ => measurable_const
theorem g_mean : MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw gc gμ) = kc 2 := by
  funext R S
  rw [MultitypeGaltonWatson.meanKernel, MultitypeGaltonWatson.lmeanMatrix_apply, MarkedGaltonWatson.offspringLaw,
    lintegral_map (by fun_prop) (by fun_prop)]
  rw [show gμ R = Measure.dirac () from rfl, lintegral_dirac]
  simp [kc]
def g_perron : (MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw gc gμ)).BoundedPerronVector :=
  ⟨2, 1, by rw [g_mean, u_smul]; ext; simp, ⟨1, one_pos, fun _ => by simp⟩, ⟨1, fun _ => by simp⟩⟩
theorem g_doeblin : (MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw gc gμ)).IsDoeblin 1 1 (PMF.pure ()) := by
  rw [g_mean]; exact ⟨le_rfl, one_pos, fun i j => by rw [pow_one]; simp⟩
theorem g_left : (MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw gc gμ)).transpose • (1 : Unit → ℝ≥0∞) = g_perron.radius • 1 := by
  change _ = (2 : ℝ≥0∞) • (1 : Unit → ℝ≥0∞)
  rw [g_mean, u_smul]; ext; simp [NonnegKernel.transpose]
theorem g_sum : ∑' (S : Unit), (1 : Unit → ℝ≥0∞) S * g_perron.vec S = 1 := by rw [tsum_fintype]; simp [g_perron]
theorem g_rad : 1 < g_perron.radius := by simp [g_perron]
theorem g_avoid (S : Unit) : (MarkedGaltonWatson.markArrayLaw gμ) (MarkedGaltonWatson.AvoidsFrom gc Set.univ 0 S) ≤ 0 := by
  rw [show MarkedGaltonWatson.AvoidsFrom gc Set.univ 0 S = ∅ from ?_]
  · simp
  · ext ω
    simp only [MarkedGaltonWatson.AvoidsFrom, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => h 0 le_rfl [] (by simp) trivial

/-! ### recursive Markov chains -/
def rmc4 : RecursiveMarkovChain (Fin 4) Bool where
  routine v := decide (v = 0)
  kind v := if v = 0 then .call else if v = 1 then .ordinary else .outlet
  transition _ := (PMF.uniformOfFintype Bool).map fun b => if b then 2 else 3
  inlet _ := 1
  returnVertex _ _ := 0
  transition_routine v hv v' h := by
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    fin_cases v <;> simp at hv ⊢ <;> cases b <;> decide
  returnVertex_routine := by decide
theorem rmc4_fin : rmc4.FiniteReturns := fun _ _ => Set.toFinite _
theorem rmc4_ret (b : Bool) : rmc4.CanReturnBy 1 (if b then 2 else 3) :=
  .ordinary (w := if b then 2 else 3) (by decide) (by
    change (PMF.uniformOfFintype Bool).map _ _ ≠ 0
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
    exact ⟨b, by simp, rfl⟩) (.outlet (by cases b <;> decide))
def loop : RecursiveMarkovChain Unit Unit where
  routine _ := ()
  kind _ := .ordinary
  transition _ := PMF.pure ()
  inlet _ := ()
  returnVertex _ _ := ()
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl
theorem loop_none : loop.outlets (loop.routine ()) = ∅ := by
  ext x; simp [RecursiveMarkovChain.outlets, loop]
theorem loop_one : loop.AtMostOneOutlet := fun _ _ _ _ _ => rfl
def loopω : MarkedGaltonWatson.Sample loop.vertexSkeleton.Production := fun _ _ => ⟨(), Or.inl ⟨rfl, by simp [loop]⟩⟩
theorem loop_at (n : ℕ) : loop.callTree loopω () (List.replicate n false) = some () := by
  suffices H : ∀ n (ω : MarkedGaltonWatson.Sample loop.vertexSkeleton.Production), loop.callTreeAt (List.replicate n false) ω () = some () from H n _
  intro n
  induction n with
  | zero => intro ω; rfl
  | succ n ih => intro ω; exact ih _
theorem finite_tree {V : Type*} (σ : RecursiveMarkovChain.FiniteVertexTree V) : ∃ n, ∀ m, n ≤ m → σ.toVertexTree (List.replicate m false) = none := by
  induction σ with
  | empty => exact ⟨0, fun _ _ => rfl⟩
  | node v l r ihl ihr =>
    obtain ⟨n, hn⟩ := ihl
    refine ⟨n + 1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact hn m (by omega)
theorem loop_inf : loop.callTree loopω () ∉ Set.range RecursiveMarkovChain.FiniteVertexTree.toVertexTree := by
  rintro ⟨σ, hσ⟩
  obtain ⟨n, hn⟩ := finite_tree σ
  have h := hn n le_rfl
  rw [hσ, loop_at] at h; cases h
def oneω : MarkedGaltonWatson.Sample oneOutlet.vertexSkeleton.Production := fun _ _ => ⟨(), Or.inr ⟨by simp [oneOutlet], rfl⟩⟩
theorem one_tree : oneOutlet.callTree oneω () = (RecursiveMarkovChain.FiniteVertexTree.node () .empty .empty).toVertexTree := by
  funext a
  rcases a with _ | ⟨b, a⟩
  · rfl
  · cases b <;> rfl
theorem one_ret : oneOutlet.CanReturnBy () () := .outlet rfl
theorem one_only : oneOutlet.AtMostOneOutlet := fun _ _ _ _ _ => rfl
theorem one_fin : oneOutlet.FiniteReturns := fun _ _ => Set.toFinite _
def onePair : oneOutlet.ReturnPair := ⟨((), ()), one_ret⟩
theorem one_vprod : (oneOutlet.everyOutletSkeleton one_fin).Productive := fun R =>
  .step (G := oneOutlet.everyOutletSkeleton one_fin) (Classical.choice ((oneOutlet.everyOutletSkeleton one_fin).nonempty R)) (fun S h => absurd (by
    have H : ∀ v', (oneOutlet.everyOutletMult one_fin R v') S = 0 := fun v' => by
      simp [RecursiveMarkovChain.everyOutletMult, RecursiveMarkovChain.vertexMult, oneOutlet]
    exact H (Classical.choice ((oneOutlet.everyOutletSkeleton one_fin).nonempty R)).1) h)

/-! ### a child automaton with one state -/
def auto : ChildAutomaton Unit Unit := ⟨fun _ => Unit, fun _ => inferInstance, fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp, fun _ _ => 0, fun _ _ => none⟩
def autoRun : auto.Run () := .stop () rfl
theorem auto_run (j : Unit) (r : auto.Run j) : r = autoRun := by
  cases r with
  | stop t h => rfl
  | step t h r => cases h
theorem auto_mass (j : Unit) : ∑' r : auto.Run j, r.mass = 1 := by
  rw [tsum_eq_single autoRun (fun r hr => absurd (auto_run j r) hr)]
  simp [autoRun, ChildAutomaton.Run.mass, auto]

/-! ### small values -/
theorem bh_fin (i : Bool) : bh i ≠ ⊤ := by cases i <;> simp [bh]
theorem shannon_len (n : ℕ) (h : ((Fintype.card Bool : ℝ≥0∞))⁻¹ ^ n ≤ 2⁻¹) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · exfalso
    rw [pow_zero] at h
    exact absurd h (not_le.2 (by simp [ENNReal.inv_lt_one]))
  · exact h1

theorem es_leaf (S : Fin 3) (h : S ≠ 0) : Book.ChapterIV.equalSizes.IsProductive S :=
  .step (G := Book.ChapterIV.equalSizes) (Classical.arbitrary _) (fun T hT => absurd (by simp [h]) hT)
theorem es_prod (R : Fin 3) : Book.ChapterIV.equalSizes.IsProductive R := by
  by_cases h : R = 0
  · subst h
    refine .step (G := Book.ChapterIV.equalSizes) (0 : Fin 2) (fun T hT => es_leaf T ?_)
    rintro rfl; exact hT (by simp)
  · exact es_leaf R h
def es : Book.ChapterIV.equalSizes.Derivation 0 := someDerivation _ (es_prod 0)
theorem et_prod (R : Fin 5) : Book.ChapterIV.equalTotals.IsProductive R := by
  have h2 : Book.ChapterIV.equalTotals.IsProductive 2 :=
    .step (G := Book.ChapterIV.equalTotals) (0 : Fin 2) (fun T hT => absurd (by simp) hT)
  have h4 : Book.ChapterIV.equalTotals.IsProductive 4 :=
    .step (G := Book.ChapterIV.equalTotals) (0 : Fin 1) (fun T hT => absurd (by simp) hT)
  have h3 : Book.ChapterIV.equalTotals.IsProductive 3 :=
    .step (G := Book.ChapterIV.equalTotals) (0 : Fin 1) (fun T hT => by
      by_cases h : T = 4
      · exact h ▸ h4
      · exact absurd (by simp [h]) hT)
  have h1 : Book.ChapterIV.equalTotals.IsProductive 1 :=
    .step (G := Book.ChapterIV.equalTotals) (0 : Fin 1) (fun T hT => by
      by_cases h : T = 3
      · exact h ▸ h3
      · exact absurd (by simp [h]) hT)
  have h0 : Book.ChapterIV.equalTotals.IsProductive 0 :=
    .step (G := Book.ChapterIV.equalTotals) (0 : Fin 2) (fun T hT => by
      by_cases h : T = 1
      · exact h ▸ h1
      · exact absurd (by simp [h]) hT)
  fin_cases R
  exacts [h0, h1, h2, h3, h4]
def et0 : Book.ChapterIV.equalTotals.Derivation 0 :=
  .node (G := Book.ChapterIV.equalTotals) (0 : Fin 2) fun S _ => someDerivation _ (et_prod S)
def et1 : Book.ChapterIV.equalTotals.Derivation 0 :=
  .node (G := Book.ChapterIV.equalTotals) (1 : Fin 2) fun S _ => someDerivation _ (et_prod S)
def idT : Book.ChapterIV.identicalStays.Derivation 0 :=
  .node (G := Book.ChapterIV.identicalStays) (2 : Fin 3) fun S i => (Fin.elim0 (by simpa using i))
theorem tk_leaf (S : Fin 3) (h : S ≠ 0) : Book.ChapterIV.twoKindStayGrammar.IsProductive S :=
  .step (G := Book.ChapterIV.twoKindStayGrammar) (Classical.arbitrary _) (fun T hT => absurd (by simp [h]) hT)
def tk : Book.ChapterIV.twoKindStayGrammar.Derivation 0 :=
  .node (G := Book.ChapterIV.twoKindStayGrammar) (5 : Fin 6) fun S i =>
    if h : S = 0 then Fin.elim0 (by subst h; simpa using i) else someDerivation _ (tk_leaf S h)

/-! ### a one-counter pattern with no references -/
abbrev still : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Unit
  InteriorProduction _ := Unit
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ _ := 0
  interiorMult _ _ := 0
  neg_nBd_le_shift _ _ _ h := absurd rfl h
abbrev stillS := CountableSkeleton.oneCounter still
theorem still_sub (R : ℕ × Unit) (p q : stillS.Production R) : p = q := by
  obtain ⟨p, hp⟩ := p; obtain ⟨q, hq⟩ := q
  apply Subtype.ext
  rcases p with ⟨⟩ | ⟨⟩ <;> rcases q with ⟨⟩ | ⟨⟩ <;>
    first | rfl | (exfalso; have h := hp.trans hq.symm; simp at h)
theorem still_mult (R : ℕ × Unit) (p : stillS.Production R) : stillS.mult R p = 0 := by
  obtain ⟨p, hp⟩ := p
  rcases p with ⟨⟩ | ⟨⟩
  · rfl
  · ext S; rfl
theorem still_tsum (R : ℕ × Unit) (f : stillS.Production R → ℝ≥0∞) (p : stillS.Production R) : ∑' q, f q = f p :=
  tsum_eq_single p fun q hq => absurd (still_sub R q p) hq
def still1 : ∀ R, stillS.Production R → ℝ≥0∞ := fun _ _ => 1
def stillγ : ∀ R, stillS.Production R → ℝ≥0 := fun _ _ => 1
theorem still_un : stillS.IsUnnormalizedShares still1 := fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩
theorem still_scale (R : ℕ × Unit) : stillS.shareScale still1 R = 1 := by
  rw [CountableSkeleton.shareScale_apply]
  exact still_tsum R _ (Classical.choice (stillS.nonempty R))
theorem still_closed : stillS.IsClosedShareProfile still1 := still_scale
theorem still_profile : stillS.IsShareProfile still1 := ⟨still_un, still_scale⟩
theorem still_hom : still.IsShareHomogeneous stillγ still1 := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem still_pos : stillS.IsPositiveCharge stillγ := fun _ _ => one_pos
theorem still_prod : stillS.Productive := fun R =>
  .step (G := stillS) (Classical.choice (stillS.nonempty R)) (fun S h => absurd (by rw [still_mult]; rfl) h)
def stillLaw : stillS.ProperLaw := ⟨fun R => ⟨fun _ => 1, ENNReal.summable.hasSum_iff.mpr (still_scale R)⟩⟩
theorem still_rows (R : ℕ × Unit) (p : stillS.Production R) : stillLaw.rows R p = 1 := rfl
theorem still_lawhom : still.IsLawHomogeneous stillLaw := fun _ _ _ _ => rfl
theorem still_refs : stillS.RefsBoundedBy 1 := fun R p => by
  rw [CountableSkeleton.refCount, still_mult]; simp
theorem code_one : ∃ c, (1 : ℝ≥0∞) = ENNReal.ofFracCode c := ⟨some (1, 0), ofFrac_one.symm⟩
theorem mm_zero {V : Type*} (G : CountableSkeleton V) (Q : ∀ R, G.Production R → ℝ≥0∞) (h : ∀ R p, G.mult R p = 0) : G.meanMatrix Q = 0 := by
  funext R S
  rw [CountableSkeleton.meanMatrix_apply]
  exact ENNReal.tsum_eq_zero.2 fun p => by rw [h]; simp
theorem pot_zero {ι : Type*} (d : ι → ℝ≥0∞) : (0 : NonnegKernel ι).potential d = d := by
  funext i
  rw [NonnegKernel.potential, tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, K0_smul]; rfl), pow_zero, one_smul]
theorem still_mean : stillS.meanMatrix stillLaw.rows • (1 : ℕ × Unit → ℝ≥0∞) ≤ 1 := by
  rw [mm_zero _ _ still_mult, K0_smul]; exact fun _ => bot_le
theorem still_size : stillS.HasFiniteExpectedSize stillLaw.rows := fun R => by
  rw [CountableSkeleton.expectedSize, mm_zero _ _ still_mult, pot_zero]; simp
theorem still_single : still.IsSingleShift := fun _ _ _ _ h => absurd rfl h
theorem still_drift (n : ℕ) (hn : still.nBd ≤ n) (φ : Unit) :
    ∑ p, (still1 (n, φ) (still.interiorProd hn p)).toReal * (still.interiorShift p : ℝ) ≤ 0 := by
  have h : ∀ p, still.interiorShift (φ := φ) p = 0 := fun p => rfl
  simp [h]

/-! ### the skeleton of the pairs of the chain with one outlet -/
abbrev oneS := oneOutlet.returnPairSkeleton
theorem one_step (r : oneOutlet.ReturnPair) (s : Option Unit) (h : oneOutlet.IsReturnStep r.1.1 r.1.2 s) : s = none := by
  rcases s with _ | w
  · rfl
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
theorem one_mult (r : oneOutlet.ReturnPair) (p : oneS.Production r) : oneS.mult r p = 0 := by
  obtain ⟨s, h⟩ := p
  obtain rfl := one_step r s h
  ext q; rfl
theorem one_psub (r : oneOutlet.ReturnPair) (p q : oneS.Production r) : p = q :=
  Subtype.ext ((one_step r _ p.2).trans (one_step r _ q.2).symm)
abbrev oneγ : ∀ r, oneS.Production r → ℝ≥0 := fun _ _ => 1
theorem one_charge (r : oneOutlet.ReturnPair) : oneS.expectedCharge oneγ oneOutlet.pairLaw.rows r ≠ ⊤ := by
  rw [CountableSkeleton.expectedCharge, mm_zero _ _ one_mult, pot_zero, CountableSkeleton.chargePerNode]
  simp only [ENNReal.coe_one, mul_one]
  rw [show ∑' p, oneOutlet.pairLaw.rows r p = 1 from (oneOutlet.pairLaw.productionLaw r).tsum_coe]
  exact ENNReal.one_ne_top
theorem one_returning (v : Unit) : oneOutlet.returningCharge oneγ v ≠ ⊤ := by
  rw [RecursiveMarkovChain.returningCharge]
  haveI : Fintype {x // oneOutlet.CanReturnBy v x} := Fintype.ofFinite _
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun x _ => ENNReal.mul_ne_top ?_ (one_charge _)
  exact ((ENNReal.le_tsum x.1).trans (oneOutlet.tsum_returnProb_le_one v)).trans_lt ENNReal.one_lt_top |>.ne
theorem one_cf : oneS.HasChargeFloor oneγ := ⟨1, one_pos, fun _ _ => le_rfl⟩
theorem one_pcf : oneS.HasPerRuleChargeFloor oneγ := fun _ => ⟨1, one_pos, fun _ => le_rfl⟩
def one_ex := (Book.ChapterIX.existsUnique_shares_chart_eq_pairLaw one_cf one_charge).1.choose_spec.1
def one_sp := (Book.ChapterIX.existsUnique_shares_chart_eq_pairLaw one_cf one_charge).1.choose
theorem crit_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (Q : G.ProdFun) (R : V)
    (h0 : G.meanMatrix Q = 0) : G.criticalHeight Q R = 0 := by
  classical
  rw [Skeleton.criticalHeight]
  refine (Finset.sup_eq_bot_iff _ _).2 fun C hC => ?_
  rw [Finset.mem_filter] at hC
  obtain ⟨-, ⟨⟨-, h⟩, -⟩, -⟩ := hC
  exfalso
  rw [h0] at h
  have h1 : (Matrix.blockOn (0 : Matrix V V ℝ) C).map Complex.ofReal = 0 := by
    ext; simp [Matrix.blockOn]
  rw [h1, spectrum.spectralRadius_zero] at h
  exact zero_ne_one h
theorem one_height : oneOutlet.returnHeight () () = 0 := by
  rw [RecursiveMarkovChain.returnHeight, dif_pos one_ret]
  have h0 : oneOutlet.finiteReturnPairSkeleton.meanMatrix oneOutlet.finitePairLaw = 0 := by
    ext r s
    rw [Skeleton.meanMatrix_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [show oneOutlet.finiteReturnPairSkeleton.mult r p s = 0 from DFunLike.congr_fun (one_mult r p) s]
    simp
  have h1 := crit_zero _ _ ⟨((), ()), one_ret⟩ h0
  convert h1
theorem one_top : oneOutlet.topReturnHeight () = 0 := by
  rw [RecursiveMarkovChain.topReturnHeight]; simp [one_height]
def oneD (x : {x // oneOutlet.CanReturnBy () x}) : oneS.Derivation (oneOutlet.startPair () x) :=
  .node (G := oneS) (Classical.choice (oneS.nonempty _)) fun S i => Fin.elim0 (by rw [one_mult] at i; exact i)
def oneRuns : Fin 1 → (x : {x // oneOutlet.CanReturnBy () x}) × oneS.Derivation (oneOutlet.startPair () x) :=
  fun _ => ⟨⟨(), one_ret⟩, oneD _⟩

/-! ### the one-counter pattern `R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | a | ⟨R_{n-1}⟩` -/
def triMult : Fin 3 → (ℤ × Unit) →₀ ℕ := ![Finsupp.single (1, ()) 2, 0, Finsupp.single (-1, ()) 1]
abbrev tri : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Fin 2
  InteriorProduction _ := Fin 3
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ p := if p = 0 then Finsupp.single (1, ()) 1 else 0
  interiorMult _ := triMult
  neg_nBd_le_shift _ p y hy := by
    fin_cases p
    · have h : y = (1, ()) := by
        by_contra h
        exact hy (Finsupp.single_eq_of_ne h)
      rw [h]; norm_num
    · exact absurd rfl hy
    · have h : y = (-1, ()) := by
        by_contra h
        exact hy (Finsupp.single_eq_of_ne h)
      rw [h]; norm_num
abbrev triS := CountableSkeleton.oneCounter tri
abbrev halfR := OneCounterPattern.OneCounterFinishingWitness.halfRow
/-- the row `q + d/(i+1)` at the interior level `i + 1` -/
def W (q d : Fin 3 → ℝ) (i : ℕ) (p : Fin 3) : ℝ := q p + d p / ((i : ℝ) + 1)
structure Good (q d : Fin 3 → ℝ) : Prop where
  pos : ∀ i p, 0 < W q d i p
  sum : ∀ i, ∑ p, W q d i p = 1
def triRows (q d : Fin 3 → ℝ) : ∀ R, triS.Production R → ℝ≥0∞ :=
  fun R s => Sum.elim (fun b => halfR b) (fun p => ENNReal.ofReal (W q d (R.1 - 1) p)) s.1
theorem triRows_sum {q d : Fin 3 → ℝ} (h : Good q d) (R : ℕ × Unit) : ∑' s, triRows q d R s = 1 := by
  obtain ⟨n, ⟨⟩⟩ := R
  by_cases hn : n < 1
  · rw [← (tri.boundaryEquiv hn ()).tsum_eq]
    exact halfR.tsum_coe
  · rw [← (tri.interiorEquiv (not_lt.1 hn) ()).tsum_eq, tsum_fintype]
    change ∑ p : Fin 3, ENNReal.ofReal (W q d (n - 1) p) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (h.pos _ p).le, h.sum, ENNReal.ofReal_one]
def triLaw {q d : Fin 3 → ℝ} (h : Good q d) : triS.ProperLaw :=
  ⟨fun R => ⟨triRows q d R, ENNReal.summable.hasSum_iff.mpr (triRows_sum h R)⟩⟩
theorem tri_pos {q d : Fin 3 → ℝ} (h : Good q d) : CountableSkeleton.IsPositiveLaw (triLaw h) := by
  rintro R ⟨s, hs⟩
  change 0 < triRows q d R ⟨s, hs⟩
  rcases s with b | p
  · exact pos_iff_ne_zero.2 (OneCounterPattern.OneCounterFinishingWitness.halfRow_ne_zero b)
  · exact ENNReal.ofReal_pos.2 (h.pos _ p)
theorem tri_hom {q : Fin 3 → ℝ} (h : Good q 0) : tri.IsLawHomogeneous (triLaw h) := fun n hn φ p => by
  change ENNReal.ofReal (W q 0 _ p) = ENNReal.ofReal (W q 0 _ p)
  simp [W]
theorem tri_prod : triS.Productive := by
  rintro ⟨n, ⟨⟩⟩
  by_cases hn : n < 1
  · exact .step (G := triS) (tri.boundaryEquiv hn () (1 : Fin 2)) fun S h => absurd rfl h
  · exact .step (G := triS) (tri.interiorEquiv (not_lt.1 hn) () (1 : Fin 3)) fun S h => absurd rfl h
theorem mm_ne {V : Type*} (G : CountableSkeleton V) (Q : ∀ R, G.Production R → ℝ≥0∞) {R S : V} (p : G.Production R)
    (h1 : Q R p ≠ 0) (h2 : G.mult R p S ≠ 0) : G.meanMatrix Q R S ≠ 0 := by
  rw [CountableSkeleton.meanMatrix_apply]
  intro h
  have := ENNReal.tsum_eq_zero.1 h p
  rcases mul_eq_zero.1 this with h | h
  · exact h1 h
  · exact h2 (by exact_mod_cast h)
theorem tri_irr {q d : Fin 3 → ℝ} (h : Good q d) : (triS.meanMatrix (triLaw h).rows).IsIrreducible := by
  refine OneCounterPattern.OneCounterFinishingWitness.isIrreducible_of_adjacent (fun n => ?_) fun n => ?_
  · rcases n with _ | n
    · refine mm_ne triS _ (tri.boundaryEquiv (n := 0) one_pos () (0 : Fin 2)) (tri_pos h _ _).ne' ?_
      change (Finsupp.single (1, ()) 1 : (ℕ × Unit) →₀ ℕ) (0 + 1, ()) ≠ 0
      simp
    · refine mm_ne triS _ (tri.interiorProd (n := n + 1) (Nat.le_add_left 1 n) (φ := ()) (0 : Fin 3)) (tri_pos h _ _).ne' ?_
      rw [OneCounterPattern.mult_interiorProd_apply]
      change (Finsupp.single (1, ()) 2 : (ℤ × Unit) →₀ ℕ) _ ≠ 0
      rw [Finsupp.single_apply_ne_zero]
      exact ⟨by simp, two_ne_zero⟩
  · refine mm_ne triS _ (tri.interiorProd (n := n + 1) (Nat.le_add_left 1 n) (φ := ()) (2 : Fin 3)) (tri_pos h _ _).ne' ?_
    rw [OneCounterPattern.mult_interiorProd_apply]
    change (Finsupp.single (-1, ()) 1 : (ℤ × Unit) →₀ ℕ) _ ≠ 0
    rw [Finsupp.single_apply_ne_zero]
    exact ⟨by simp, one_ne_zero⟩
theorem tri_nd : ¬ tri.IsDegenerateInterior := fun h => by
  have h1 : (Finsupp.single ((1 : ℤ), ()) 2).degree = 1 := h () (0 : Fin 3)
  rw [Finsupp.degree_single] at h1; omega
theorem tri_up : ∃ p y, tri.interiorMult () p y ≠ 0 ∧ 0 < y.1 :=
  ⟨(0 : Fin 3), (1, ()), by change (Finsupp.single ((1 : ℤ), ()) 2) (1, ()) ≠ 0; simp, one_pos⟩
abbrev Q3 : Type := (φ : Unit) → tri.InteriorProduction φ → ℝ
abbrev C3 (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]
theorem tri_lim {q d : Fin 3 → ℝ} (h : Good q d) (p : Fin 3) : Tendsto (fun i : ℕ => (i : ℝ) *
    (((triLaw h).rows (i + tri.nBd, ()) (tri.interiorProd (Nat.le_add_left _ _) p)).toReal - q p)) atTop (𝓝 (d p)) := by
  have e : ∀ i : ℕ, (i : ℝ) * (((triLaw h).rows (i + tri.nBd, ()) (tri.interiorProd (Nat.le_add_left _ _) p)).toReal - q p)
      = d p * ((i : ℝ) / ((i : ℝ) + 1)) := fun i => by
    change (i : ℝ) * ((ENNReal.ofReal (W q d i p)).toReal - q p) = _
    rw [ENNReal.toReal_ofReal (h.pos i p).le, W]; ring
  simp_rw [e]
  simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (d p)
theorem tri_lim0 {q : Fin 3 → ℝ} (h : Good q 0) (p : Fin 3) : Tendsto (fun i : ℕ =>
    ((triLaw h).rows (i + tri.nBd, ()) (tri.interiorProd (Nat.le_add_left _ _) p)).toReal) atTop (𝓝 (q p)) := by
  have e : ∀ i : ℕ, ((triLaw h).rows (i + tri.nBd, ()) (tri.interiorProd (Nat.le_add_left _ _) p)).toReal = q p := fun i => by
    change (ENNReal.ofReal (W q 0 i p)).toReal = _
    rw [ENNReal.toReal_ofReal (h.pos i p).le, W]; simp
  simp_rw [e]; exact tendsto_const_nhds
theorem tri_big {q : Fin 3 → ℝ} (h : Good q 0) (p : Fin 3) : (fun i : ℕ => (i : ℝ) *
    (((triLaw h).rows (i + tri.nBd, ()) (tri.interiorProd (Nat.le_add_left _ _) p)).toReal - q p) - (0 : Fin 3 → ℝ) p) =O[atTop]
      fun i : ℕ => (i : ℝ) ^ (-(1 : ℝ)) := by
  have e : ∀ i : ℕ, (i : ℝ) * (((triLaw h).rows (i + tri.nBd, ()) (tri.interiorProd (Nat.le_add_left _ _) p)).toReal - q p) - (0 : Fin 3 → ℝ) p = 0 := fun i => by
    change (i : ℝ) * ((ENNReal.ofReal (W q 0 i p)).toReal - q p) - 0 = _
    rw [ENNReal.toReal_ofReal (h.pos i p).le, W]; simp
  simp_rw [e]; exact Asymptotics.isBigO_zero _ _
theorem s0 : (tri.interiorMult () (0 : Fin 3)) = Finsupp.single (1, ()) 2 := rfl
theorem s1 : (tri.interiorMult () (1 : Fin 3)) = 0 := rfl
theorem s2 : (tri.interiorMult () (2 : Fin 3)) = Finsupp.single (-1, ()) 1 := rfl
theorem t0 : triMult 0 = Finsupp.single (1, ()) 2 := rfl
theorem t1 : triMult 1 = 0 := rfl
theorem t2 : triMult 2 = Finsupp.single (-1, ()) 1 := rfl
theorem sup1 : (Finsupp.single ((1 : ℤ), ()) 2 : (ℤ × Unit) →₀ ℕ).support = {(1, ())} := Finsupp.support_single_ne_zero _ two_ne_zero
theorem sup2 : (Finsupp.single ((-1 : ℤ), ()) 1 : (ℤ × Unit) →₀ ℕ).support = {(-1, ())} := Finsupp.support_single_ne_zero _ one_ne_zero
theorem tri_refs (r : Fin 3 → ℝ) : tri.refsOf (fun _ => r) = 2 * r 0 + r 2 := by
  refine (Fin.sum_univ_three _).trans ?_
  rw [s0, s1, s2]; simp; ring
theorem tri_drift (r : Fin 3 → ℝ) : tri.driftOf (fun _ => r) = 2 * r 0 - r 2 := by
  refine (Fin.sum_univ_three _).trans ?_
  rw [s0, s1, s2, sup1, sup2]; simp; ring
theorem tri_exp (r : Fin 3 → ℝ) (z : ℝ) : KilledStripWalk.expMean (fun _ => r) tri.interiorMult Set.univ z (fun _ => 1) () = 2 * r 0 * z + r 2 * z⁻¹ := by
  refine (Fin.sum_univ_three _).trans ?_
  simp only [t0, t1, t2, sup1, sup2, Set.mem_univ, Finset.filter_true]; simp; ring
theorem tri_crit (r : Fin 3 → ℝ) (z : ℝ) : ∑ p : Fin 3, r p * ∑ y ∈ (tri.interiorMult () p).support, ((tri.interiorMult () p y : ℕ) : ℝ) * ((y.1 : ℝ) * z ^ y.1)
    = 2 * r 0 * z - r 2 * z⁻¹ := by
  rw [Fin.sum_univ_three, s0, s1, s2, sup1, sup2]; simp; ring
/-- the four rows -/
def qA := C3 (1/8) (3/4) (1/8)
def qD := C3 (2/5) (2/5) (1/5)
def qN := C3 (1/4) (1/4) (1/2)
def dN := C3 (-1/8) (1/8) 0
def qZ := C3 (1/6) (1/12) (3/4)
def dZ := C3 (1/24) (-1/24) 0
theorem inv_le (i : ℕ) : 0 < ((i : ℝ) + 1)⁻¹ ∧ ((i : ℝ) + 1)⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])⟩
theorem gA : Good qA 0 := ⟨fun i p => by fin_cases p <;> simp [W, qA] , fun i => by simp [Fin.sum_univ_three, W, qA]; norm_num⟩
theorem gD : Good qD 0 := ⟨fun i p => by fin_cases p <;> simp [W, qD] , fun i => by simp [Fin.sum_univ_three, W, qD]; norm_num⟩
theorem gN : Good qN dN := ⟨fun i p => by
  have := inv_le i
  fin_cases p <;> simp only [W, qN, dN, div_eq_mul_inv] <;> simp <;> linarith , fun i => by simp only [Fin.sum_univ_three, W, qN, dN]; simp; ring⟩
theorem gZ : Good qZ dZ := ⟨fun i p => by
  have := inv_le i
  fin_cases p <;> simp only [W, qZ, dZ, div_eq_mul_inv] <;> simp <;> linarith , fun i => by simp only [Fin.sum_univ_three, W, qZ, dZ]; simp; ring⟩
theorem triA_loc (o : ℕ × Unit) : triS.localRate (triLaw gA).rows o < 1 := by
  refine lt_of_le_of_lt (NonnegKernel.convergenceNorm_le_of_smul_le (x := fun _ => 1) (r := 2⁻¹) (fun R => ?_) one_ne_zero ENNReal.one_ne_top)
    (by simp [ENNReal.inv_lt_one])
  obtain ⟨n, ⟨⟩⟩ := R
  rw [CountableSkeleton.meanMatrix_smul_apply]
  have h8 : ENNReal.ofReal (1/8) * 2 + ENNReal.ofReal (1/8) ≤ 2⁻¹ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  by_cases hn : n < 1
  · rw [← (tri.boundaryEquiv hn ()).tsum_eq, tsum_fintype, Fin.sum_univ_two]
    change halfR 0 * ∑ S ∈ (Finsupp.single (1, ()) 1 : (ℕ × Unit) →₀ ℕ).support, ((Finsupp.single (1, ()) 1 : (ℕ × Unit) →₀ ℕ) S : ℝ≥0∞) * 1 + halfR 1 * ∑ S ∈ (0 : (ℕ × Unit) →₀ ℕ).support, _ ≤ _
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, OneCounterPattern.OneCounterFinishingWitness.halfRow_apply]
    simp [ENNReal.ofReal_inv_of_pos]
  · have hb := not_lt.1 hn
    rw [← (tri.interiorEquiv hb ()).tsum_eq, tsum_fintype]
    have e : ∀ p : Fin 3, (triLaw gA).rows (n, ()) (tri.interiorEquiv hb () p) *
        ∑ S ∈ (triS.mult (n, ()) (tri.interiorEquiv hb () p)).support, ((triS.mult (n, ()) (tri.interiorEquiv hb () p) S : ℕ) : ℝ≥0∞) * 1
        = ENNReal.ofReal (qA p) * ∑ y ∈ (tri.interiorMult () p).support, ((tri.interiorMult () p y : ℕ) : ℝ≥0∞) * 1 := fun p => by
      have := tri.sum_interiorMultAt (φ := ()) hb p (fun _ => 1)
      rw [OneCounterPattern.interiorEquiv_apply, OneCounterPattern.mult_interiorProd, this]
      congr 1
      change ENNReal.ofReal (W qA 0 _ p) = _
      simp [W]
    rw [Finset.sum_congr rfl fun p _ => e p]
    refine (Fin.sum_univ_three _).trans_le ?_
    rw [s0, s1, s2, sup1, sup2]
    simpa [qA] using h8
theorem triAll {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := fun i => by fin_cases i <;> assumption
theorem tri_step (c : (φ : Unit) → Fin 3 → (ℤ × Unit) →₀ ℕ) : True := trivial
theorem tri_cycle : KilledStripWalk.HasUpCycle tri.interiorMult () :=
  ⟨1, one_pos, .single ⟨(0 : Fin 3), by change (Finsupp.single ((1 : ℤ), ()) 2) _ ≠ 0; simp⟩⟩
theorem tri_class {P : Unit → Type} (c : ∀ φ, P φ → (ℤ × Unit) →₀ ℕ) (φ : Unit) : φ ∈ KilledStripWalk.indexClass c () := ⟨⟨0, .refl⟩, ⟨0, .refl⟩⟩
theorem tri_classU {P : Unit → Type} (c : ∀ φ, P φ → (ℤ × Unit) →₀ ℕ) : KilledStripWalk.indexClass c () = Set.univ :=
  Set.eq_univ_of_forall fun φ => tri_class c φ
theorem tri_nonunary : ¬ KilledStripWalk.IsUnaryOn tri.interiorMult (KilledStripWalk.indexClass tri.interiorMult ()) := fun h => by
  have h1 := h () (tri_class _ _) (0 : Fin 3)
  rw [tri_classU] at h1
  simp only [t0, sup1, Set.mem_univ, Finset.filter_true] at h1
  simp at h1
theorem walk_unary : KilledStripWalk.IsUnaryOn OneCounterPattern.OneCounterWalkWitness.killedWalkPattern.interiorMult
    (KilledStripWalk.indexClass OneCounterPattern.OneCounterWalkWitness.killedWalkPattern.interiorMult ()) := fun φ _ p => by
  rw [tri_classU]
  simp only [Set.mem_univ, Finset.filter_true]
  rw [Finsupp.support_single_ne_zero _ one_ne_zero]; simp
theorem walk_cycle : KilledStripWalk.HasUpCycle OneCounterPattern.OneCounterWalkWitness.killedWalkPattern.interiorMult () :=
  ⟨1, one_pos, .single ⟨(0 : Fin 2), by change (Finsupp.single ((1 : ℤ), ()) 1) _ ≠ 0; simp⟩⟩
theorem tri_cycleZ : KilledStripWalk.HasUpCycle (tri.supportMult (fun _ => qZ)) () :=
  ⟨1, one_pos, .single ⟨⟨(0 : Fin 3), by change 0 < qZ 0; simp [qZ]⟩, by change (Finsupp.single ((1 : ℤ), ()) 2) _ ≠ 0; simp⟩⟩
theorem memBU {α β : Type*} (i : DecidableEq β) (s : Finset α) (f : α → Finset β) (b : β) :
    b ∈ @Finset.biUnion α β i s f ↔ ∃ a ∈ s, b ∈ f a := Finset.mem_biUnion
theorem mem_refs (y : ℤ × Unit) : y ∈ tri.interiorRefs () ↔ y = (1, ()) ∨ y = (-1, ()) := by
  classical
  rw [OneCounterPattern.interiorRefs]
  refine (memBU _ _ _ _).trans ?_
  constructor
  · rintro ⟨p, -, hp⟩
    fin_cases p
    · exact Or.inl (Finset.mem_singleton.1 (sup1 ▸ hp))
    · exact absurd hp (by change y ∉ (0 : (ℤ × Unit) →₀ ℕ).support; simp)
    · exact Or.inr (Finset.mem_singleton.1 (sup2 ▸ hp))
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 3), Finset.mem_univ _, by change _ ∈ (Finsupp.single ((1 : ℤ), ()) 2 : (ℤ × Unit) →₀ ℕ).support; rw [sup1]; simp⟩
    · exact ⟨(2 : Fin 3), Finset.mem_univ _, by change _ ∈ (Finsupp.single ((-1 : ℤ), ()) 1 : (ℤ × Unit) →₀ ℕ).support; rw [sup2]; simp⟩
theorem refs_eq : (tri.interiorRefs ()).filter (fun y => y.2 = ()) = {(1, ()), (-1, ())} := by
  ext y; simp [mem_refs]
theorem mean_up (r : Fin 3 → ℝ) : tri.refMean (fun _ => r) () (1, ()) = 2 * r 0 := by
  refine (Fin.sum_univ_three _).trans ?_
  rw [s0, s1, s2]; simp; ring
theorem mean_dn (r : Fin 3 → ℝ) : tri.refMean (fun _ => r) () (-1, ()) = r 2 := by
  refine (Fin.sum_univ_three _).trans ?_
  rw [s0, s1, s2]; simp
theorem tri_mat (r : Fin 3 → ℝ) (z : ℝ) (φ ψ : Unit) : tri.expMatrix (fun _ => r) z φ ψ = 2 * r 0 * z + r 2 * z⁻¹ := by
  rw [OneCounterPattern.expMatrix, refs_eq, Finset.sum_pair (by simp), mean_up, mean_dn]; simp
theorem tri_smat (r : Fin 3 → ℝ) (z : ℝ) (φ ψ : Unit) : tri.shiftExpMatrix (fun _ => r) z φ ψ = 2 * r 0 * z - r 2 * z⁻¹ := by
  rw [OneCounterPattern.shiftExpMatrix, refs_eq, Finset.sum_pair (by simp), mean_up, mean_dn]; simp; ring

theorem oD1 : tri.refsOf (fun _ => qD) = 1 := by rw [tri_refs]; simp [qD]; norm_num
theorem oD2 : 0 < tri.driftOf (fun _ => qD) := by rw [tri_drift]; simp [qD]; norm_num
theorem oD3 : ∃ p : Fin 3, 0 < qD p ∧ 1 < (tri.interiorMult () p).degree :=
  ⟨0, by simp [qD], by rw [s0, Finsupp.degree_single]; norm_num⟩
theorem oD4 : tri.refsOf (fun _ => 0) ≠ tri.driftOf (fun _ => qD) := by
  change tri.refsOf (fun _ => (0 : Fin 3 → ℝ)) ≠ _
  rw [tri_refs]; simpa using oD2.ne
theorem oN1 : tri.refsOf (fun _ => qN) = 1 := by rw [tri_refs]; simp [qN]; norm_num
theorem oN2 : tri.driftOf (fun _ => qN) = 0 := by rw [tri_drift]; simp [qN]; norm_num
theorem oN3 : tri.refsOf (fun _ => dN) < 0 := by rw [tri_refs]; simp [dN]; norm_num
theorem oN4 : ∃ (p : Fin 3) (y : ℤ × Unit), qN p ≠ 0 ∧ tri.interiorMult () p y ≠ 0 ∧ y.1 ≠ 0 :=
  ⟨0, (1, ()), by simp [qN], by rw [s0]; simp, one_ne_zero⟩
theorem oZ1 : ∑ p : Fin 3, qZ p * ∑ y ∈ (tri.interiorMult () p).support, ((tri.interiorMult () p y : ℕ) : ℝ) * ((y.1 : ℝ) * (3/2 : ℝ) ^ y.1) = 0 := by
  rw [tri_crit]; simp [qZ]; norm_num
theorem oZ2 : ∃ (p : Fin 3) (y : ℤ × Unit), qZ p ≠ 0 ∧ tri.interiorMult () p y ≠ 0 ∧ y.1 ≠ 0 :=
  ⟨0, (1, ()), by simp [qZ], by rw [s0]; simp, one_ne_zero⟩
theorem oZ3 : KilledStripWalk.expMean (fun _ => qZ) tri.interiorMult Set.univ (3/2) (fun _ => 1) () = 1 := by
  rw [tri_exp]; simp [qZ]; norm_num
theorem oZ4 : 0 < KilledStripWalk.expMean (fun _ => dZ) tri.interiorMult Set.univ (3/2) (fun _ => 1) () := by
  rw [tri_exp]; simp [dZ]
theorem oZa : 2 * qZ 0 * (3/2) + qZ 2 * (3/2)⁻¹ = 1 := by simp [qZ]; norm_num
theorem oZb : 2 * qZ 0 * (3/2) - qZ 2 * (3/2)⁻¹ = 0 := by simp [qZ]; norm_num
theorem oZc : 2 * dZ 0 * (3/2) + dZ 2 * (3/2)⁻¹ = 1/8 := by simp [dZ]; norm_num
theorem oA : KilledStripWalk.expMean (fun _ => qA) tri.interiorMult Set.univ 1 (fun _ => 1) () < 1 := by
  rw [tri_exp]; simp [qA]; norm_num
theorem oU : ∃ (p : Fin 3) (y : ℤ × Unit), 0 < (tri.interiorRow (triLaw gA).rows () p).toReal ∧ tri.interiorMult () p y ≠ 0 ∧ 0 < y.1 :=
  ⟨0, (1, ()), by
    change 0 < (ENNReal.ofReal (W qA 0 _ 0)).toReal
    rw [ENNReal.toReal_ofReal (gA.pos _ _).le]; exact gA.pos _ _, by rw [s0]; simp, one_pos⟩

section walk
open OneCounterPattern.OneCounterFinishingWitness OneCounterPattern.OneCounterWalkWitness
theorem up_irr : ((CountableSkeleton.oneCounter killedWalkPattern).meanMatrix upDriftLaw.rows).IsIrreducible :=
  isIrreducible_walkLaw_half seven_tenths_pos seven_tenths_lt_one
theorem up_pos : CountableSkeleton.IsPositiveLaw upDriftLaw := isPositiveLaw_walkLaw_half seven_tenths_pos seven_tenths_lt_one
theorem up_loc' : (CountableSkeleton.oneCounter killedWalkPattern).localRate upDriftLaw.rows (0, ()) ≤ 1 :=
  (upDrift_witness.2.2.2.2 (0, ())).2.trans (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal sqrt_twentyOne_div_five_lt_one.le)
theorem up_loc1 : (CountableSkeleton.oneCounter killedWalkPattern).localRate upDriftLaw.rows (0, ()) ≤ 1 := up_loc'
theorem up_loc : (CountableSkeleton.oneCounter killedWalkPattern).localRate upDriftLaw.rows (0, ()) ≤
    ENNReal.ofReal (killedWalkPattern.interiorMeanMin upDriftLaw.rows ()) := by
  rw [upDrift_witness.2.2.2.1, ENNReal.ofReal_one]; exact up_loc'
theorem up_drift : 0 < killedWalkPattern.interiorDrift upDriftLaw.rows () := by
  rw [upDrift_witness.2.2.1]; norm_num
theorem up_ne (p : Fin 2) : (killedWalkPattern.interiorMult () p) (killedShift p, ()) ≠ 0 := by
  change (Finsupp.single (killedShift p, ()) 1 : (ℤ × Unit) →₀ ℕ) _ ≠ 0; simp
theorem up_nt : ¬ ∃ p : Fin 2, killedWalkPattern.interiorMult () p = 0 := fun ⟨p, h⟩ => up_ne p (by rw [h]; rfl)
theorem up_up : ∃ p y, killedWalkPattern.interiorMult () p y ≠ 0 ∧ 0 < y.1 := ⟨(0 : Fin 2), _, up_ne 0, one_pos⟩
theorem up_profile : (CountableSkeleton.oneCounter killedWalkPattern).IsShareProfile upDriftLaw.rows :=
  ⟨fun R p => ⟨up_pos R p, PMF.apply_ne_top _ _⟩, fun R => by
    rw [CountableSkeleton.shareScale_apply]; exact (upDriftLaw.productionLaw R).tsum_coe⟩
end walk
theorem one_visit : CountableSkeleton.Derivation.visitCount onePair (oneRuns 0).2 ≠ 0 := by
  change CountableSkeleton.Derivation.visitCount onePair (CountableSkeleton.Derivation.node (G := oneS) (R := onePair) _ _) ≠ 0
  rw [CountableSkeleton.Derivation.visitCount, CountableSkeleton.Derivation.statisticSum]
  erw [CountableSkeleton.Derivation.nodeSum_node']
  simp

instance one_ne : Nonempty {x // oneOutlet.CanReturnBy () x} := ⟨⟨(), one_ret⟩⟩
theorem mZ1 (φ : Unit) : ∑ ψ : Unit, tri.expMatrix (fun _ => qZ) (3/2) φ ψ * (fun _ : Unit => (1 : ℝ)) ψ = (fun _ : Unit => (1 : ℝ)) φ := by
  rw [Fintype.sum_unique, tri_mat, oZa, mul_one]
theorem mZ2 (ψ : Unit) : ∑ φ : Unit, (fun _ : Unit => (1 : ℝ)) φ * tri.expMatrix (fun _ => qZ) (3/2) φ ψ = (fun _ : Unit => (1 : ℝ)) ψ := by
  rw [Fintype.sum_unique, tri_mat, oZa, mul_one]
theorem mZ3 : ∑ φ : Unit, (fun _ : Unit => (1 : ℝ)) φ * ∑ ψ : Unit, tri.shiftExpMatrix (fun _ => qZ) (3/2) φ ψ * (fun _ : Unit => (1 : ℝ)) ψ = 0 := by
  rw [Fintype.sum_unique, Fintype.sum_unique, tri_smat, oZb]; simp
theorem mZ4 : ∑ φ : Unit, (fun _ : Unit => (1 : ℝ)) φ * ∑ ψ : Unit, tri.expMatrix (fun _ => dZ) (3/2) φ ψ * (fun _ : Unit => (1 : ℝ)) ψ ≠ 0 := by
  rw [Fintype.sum_unique, Fintype.sum_unique, tri_mat, oZc]; norm_num

theorem shannon_pos {c : Bool → List Bool} {A B E : Prop} {D : Bool → Prop}
    (h : A ∧ B ∧ (∀ i : Bool, ((Fintype.card Bool : ℝ≥0∞))⁻¹ ^ (c i).length ≤ 2⁻¹ ∧ D i) ∧ E) : 0 < (c true).length :=
  shannon_len _ (h.2.2.1 true).1
def pickR {V : Type} {a b c d e f g h i : Prop} {y : V → ℝ≥0∞} {x : ℝ≥0∞}
    (H : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ ∃ R, y R = x) : V := H.2.2.2.2.2.2.2.2.2.choose

end
end HY.Store.A3

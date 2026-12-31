import StoreT0
import Store13
import StoreN
import StoreA2
import StoreA1
import StoreA3
/- StoreA5.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.A5
noncomputable section

/-! ### Galton--Watson, critical, on one type -/
abbrev cP : Unit → Type := fun _ => Bool
abbrev cc : (R : Unit) → cP R → Unit →₀ ℕ := fun _ x => Finsupp.single () (2 * x.toNat)
def cm : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
instance : IsProbabilityMeasure cm := ⟨by
  rw [cm, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
abbrev cμ : (R : Unit) → Measure (cP R) := fun _ => cm
theorem cm_int (f : Bool → ℝ≥0∞) : ∫⁻ x, f x ∂cm = 2⁻¹ * (f false + f true) := by
  rw [cm, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul]
theorem c_meas : MarkedGaltonWatson.MeasurableChildren cc := fun _ _ => measurable_of_finite _
theorem c_bd (R : Unit) (x : cP R) : (cc R x).degree ≤ 2 := by cases x <;> simp
theorem c_mean : MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw cc cμ) = A3.kc 1 := by
  funext R S
  rw [MultitypeGaltonWatson.meanKernel, MultitypeGaltonWatson.lmeanMatrix_apply, MarkedGaltonWatson.offspringLaw,
    lintegral_map (by fun_prop) (measurable_of_finite _)]
  rw [cm_int]
  simp [ENNReal.inv_mul_cancel]
def c_perron : (MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw cc cμ)).BoundedPerronVector :=
  ⟨1, 1, by rw [c_mean, A3.u_smul]; ext; simp, ⟨1, one_pos, fun _ => by simp⟩, ⟨1, fun _ => by simp⟩⟩
theorem c_doeblin : (MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw cc cμ)).IsDoeblin 1 1 (PMF.pure ()) := by
  rw [c_mean]; exact A3.K1_doeblin
theorem c_left : (MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw cc cμ)).transpose • (1 : Unit → ℝ≥0∞) = 1 := by
  rw [c_mean]; exact A3.K1_tsmul 1
theorem c_sum : ∑' (S : Unit), (1 : Unit → ℝ≥0∞) S * c_perron.vec S = 1 := by rw [tsum_fintype]; simp [c_perron]
theorem c_floor : ∃ m q, 0 < q ∧ ∀ R : Unit, q ≤ (⇑(MarkedGaltonWatson.weightedGenFun cc cμ 1))^[m] 0 R := by
  refine ⟨1, 2⁻¹, by simp, fun R => ?_⟩
  change 2⁻¹ ≤ ∫⁻ x, _ ∂cm
  rw [cm_int]
  simp
/-! the mark kernel -/
abbrev hw : (R : Unit) → cP R → ℝ≥0∞ := fun _ _ => 2⁻¹
abbrev hc : (R : Unit) → cP R → Unit →₀ ℕ := fun _ x => Finsupp.single () x.toNat
theorem h_sum (R : Unit) : ∑' p : cP R, hw R p = 1 := by
  rw [tsum_fintype, Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two
theorem h_mean : MultitypeGaltonWatson.markMeanKernel hw hc = A3.kc 2⁻¹ := by
  funext R S
  rw [MultitypeGaltonWatson.markMeanKernel, tsum_fintype, Fintype.sum_bool]
  simp
def h_perron : (MultitypeGaltonWatson.markMeanKernel hw hc).BoundedPerronVector :=
  ⟨2⁻¹, 1, by rw [h_mean, A3.u_smul]; ext; simp, ⟨1, one_pos, fun _ => by simp⟩, ⟨1, fun _ => by simp⟩⟩
theorem h_left : (MultitypeGaltonWatson.markMeanKernel hw hc).transpose • (1 : Unit → ℝ≥0∞) = h_perron.radius • 1 := by
  change _ = (2⁻¹ : ℝ≥0∞) • (1 : Unit → ℝ≥0∞)
  rw [h_mean, A3.u_smul]; ext; simp [NonnegKernel.transpose]
theorem h_one : ∑' (S : Unit), (1 : Unit → ℝ≥0∞) S * h_perron.vec S = 1 := by rw [tsum_fintype]; simp [h_perron]
theorem h_lt : h_perron.radius < 1 := by simp [h_perron]
theorem h_ne : h_perron.radius ≠ 0 := by simp [h_perron]

/-! ### analysis -/
def eS : PowerSeries ℝ≥0∞ := PowerSeries.mk fun k => ENNReal.ofReal ((k.factorial : ℝ)⁻¹)
def oS : PowerSeries ℝ≥0∞ := PowerSeries.mk fun _ => 1
theorem eS_fin (z : ℝ≥0∞) (hz : z < ⊤) : eS.evalENNReal z ≠ ⊤ := by
  lift z to ℝ≥0 using hz.ne
  have h := (Real.summable_pow_div_factorial (z : ℝ)).tsum_ofReal_ne_top
  convert h using 1
  rw [PowerSeries.evalENNReal]
  refine tsum_congr fun k => ?_
  rw [eS, PowerSeries.coeff_mk, div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
theorem eS_freq : ∃ᶠ k in atTop, PowerSeries.coeff k eS ≠ 0 :=
  (Eventually.of_forall fun k => by
    rw [eS, PowerSeries.coeff_mk]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne').frequently
theorem zS_lim (a : PowerSeries ℝ≥0∞) :
    Tendsto (fun k => PowerSeries.coeff k (0 : PowerSeries ℝ≥0∞) / PowerSeries.coeff k a) atTop (𝓝 0) := by
  simp
theorem oS_fin (z : ℝ≥0∞) (hz : z < 1) : oS.evalENNReal z ≠ ⊤ := by
  rw [PowerSeries.evalENNReal]
  simp only [oS, PowerSeries.coeff_mk, one_mul]
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hz).ne'
theorem oS_top : oS.evalENNReal 1 = ⊤ := by
  rw [PowerSeries.evalENNReal]
  simp [oS, ENNReal.tsum_const_eq_top_of_ne_zero]
theorem bsum (f : Bool → ℝ) (a : ℝ) (h : f true + f false = a) : HasSum f a := by
  rw [← h, ← Fintype.sum_bool]; exact hasSum_fintype _
theorem d_ev (s : ℝ) : ∑' n, A2.delta0 n * s ^ n = 1 := by
  rw [tsum_eq_single 0 (fun n hn => by simp [A2.delta0, hn])]; simp [A2.delta0]
theorem d_one : ∑' n, A2.delta0 n ≤ 1 := by
  rw [tsum_eq_single 0 (fun n hn => by simp [A2.delta0, hn])]; simp [A2.delta0]
theorem d_gf (s : ℝ) (_ : 0 ≤ s) (_ : s < 1) : ∑' n, A2.delta0 n * s ^ n =
    ∑' i : Bool, (1 / 2 : ℝ) * (s ^ (0 : ℕ) * (∑' n, A2.delta0 n * s ^ n) ^ (if i then 2 else 0 : ℕ)) := by
  rw [d_ev, tsum_fintype, Fintype.sum_bool]; norm_num

/-! ### recursive Markov chains -/
def cr : RecursiveMarkovChain (Fin 3) Unit where
  routine _ := ()
  kind := ![.ordinary, .call, .outlet]
  transition _ := PMF.ofFintype ![0, 2⁻¹, 2⁻¹] (by simp [Fin.sum_univ_three, ENNReal.inv_two_add_inv_two])
  inlet _ := 0
  returnVertex _ _ := 0
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl
open RecursiveMarkovChain in
theorem cr_two {x : Fin 3} (h : cr.kind x = .outlet) : x = 2 := by
  fin_cases x
  · cases h
  · cases h
  · rfl
theorem cr2 : cr.CanReturnBy 2 2 := .outlet rfl
theorem cr0 : cr.CanReturnBy 0 2 := .ordinary (w := 2) rfl (by simp [cr]) cr2
theorem cr1 : cr.CanReturnBy 1 2 := .call (x' := 2) rfl ⟨rfl, rfl⟩ cr0 cr0
theorem cr_sum (v : Fin 3) (f : Fin 3 → ℝ≥0∞) : ∑' x, cr.returnProb v x * f x = cr.returnProb v 2 * f 2 :=
  tsum_eq_single _ fun x hx => by
    rw [RecursiveMarkovChain.returnProb_eq_zero fun h => hx (cr_two h.kind), zero_mul]
theorem cr_p2 : cr.returnProb 2 2 = 1 := by
  rw [RecursiveMarkovChain.returnProb_outlet (𝔠 := cr) (v := 2) rfl, if_pos rfl]
theorem cr_p1 : cr.returnProb 1 2 = cr.returnProb 0 2 * cr.returnProb 0 2 := by
  rw [RecursiveMarkovChain.returnProb_call (𝔠 := cr) (c := 1) rfl]
  exact cr_sum 0 fun _ => cr.returnProb 0 2
theorem cr_p0 : cr.returnProb 0 2 = 1 := by
  have h : cr.returnProb 0 2 = 2⁻¹ * cr.returnProb 1 2 + 2⁻¹ * cr.returnProb 2 2 := by
    conv_lhs => rw [RecursiveMarkovChain.returnProb_ordinary (𝔠 := cr) (v := 0) rfl]
    rw [tsum_fintype, Fin.sum_univ_three]
    simp [cr]
  rw [cr_p1, cr_p2] at h
  have hne := RecursiveMarkovChain.returnProb_ne_top (𝔠 := cr) 0 2
  generalize cr.returnProb 0 2 = y at h hne
  lift y to ℝ≥0 using hne
  have h2 : (y : ℝ) = 2⁻¹ * (y * y) + 2⁻¹ * 1 := by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_one, ENNReal.coe_toReal] at this
  have h3 : ((y : ℝ) - 1) ^ 2 = 0 := by linear_combination -2 * h2
  have h4 : (y : ℝ) = 1 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]
  exact_mod_cast h4
abbrev crG := cr.finiteReturnPairSkeleton
def ra : cr.ReturnPair := ⟨(0, 2), cr0⟩
def rb : cr.ReturnPair := ⟨(1, 2), cr1⟩
def rc : cr.ReturnPair := ⟨(2, 2), cr2⟩
theorem r_all (r : cr.ReturnPair) : r = ra ∨ r = rb ∨ r = rc := by
  obtain ⟨⟨v, x⟩, h⟩ := r
  obtain rfl := cr_two h.kind
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
theorem ab : ra ≠ rb := fun h => by have := congrArg (fun r => r.1.1) h; revert this; decide
theorem ac : ra ≠ rc := fun h => by have := congrArg (fun r => r.1.1) h; revert this; decide
theorem bc : rb ≠ rc := fun h => by have := congrArg (fun r => r.1.1) h; revert this; decide
def pa1 : crG.Production ra := ⟨some 1, Or.inl ⟨rfl, by simp [cr, ra], cr1⟩⟩
theorem ma1 (s : cr.ReturnPair) : crG.mult ra pa1 s = if s = rb then 1 else 0 := by
  change (cr.returnMult 0 2 (some 1)) s.1 = _
  rw [RecursiveMarkovChain.returnMult_ordinary rfl, Finsupp.single_apply]
  by_cases h : s = rb
  · subst h; simp [rb]
  · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
theorem ma_other (p : crG.Production ra) (hp : p ≠ pa1) : crG.mult ra p rb = 0 := by
  obtain ⟨_ | w, h⟩ := p
  · exact absurd h (by simp [RecursiveMarkovChain.IsReturnStep, ra, cr])
  · change (cr.returnMult 0 2 (some w)) (1, 2) = _
    rw [RecursiveMarkovChain.returnMult_ordinary rfl, Finsupp.single_apply, if_neg]
    intro h'
    have hw : w = 1 := congrArg Prod.fst h'
    subst hw
    exact hp rfl
theorem ma_self (p : crG.Production ra) : crG.mult ra p ra = 0 := by
  obtain ⟨_ | w, h⟩ := p
  · rfl
  · change (cr.returnMult 0 2 (some w)) (0, 2) = _
    rw [RecursiveMarkovChain.returnMult_ordinary rfl, Finsupp.single_apply, if_neg]
    intro h'
    have hw : w = 0 := congrArg Prod.fst h'
    subst hw
    rcases h with h | h
    · exact h.2.1 (by simp [cr, ra])
    · exact absurd h.1 (by simp [cr, ra])
theorem mb (p : crG.Production rb) (s : cr.ReturnPair) : crG.mult rb p s = if s = ra then 2 else 0 := by
  obtain ⟨_ | w, h⟩ := p
  · exact absurd h (by simp [RecursiveMarkovChain.IsReturnStep, rb, cr])
  · have hw : w = 2 := by
      rcases h with h | h
      · exact absurd h.1 (by simp [cr, rb])
      · exact cr_two h.2.1.1
    subst hw
    change (cr.returnMult 1 2 (some 2)) s.1 = _
    rw [RecursiveMarkovChain.returnMult_call rfl]
    change (Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 1 : Fin 3 × Fin 3 →₀ ℕ) s.1 = _
    rw [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h : s = ra
    · subst h; simp [ra]
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm), add_zero]
theorem mcz (p : crG.Production rc) (s : cr.ReturnPair) : crG.mult rc p s = 0 := by
  obtain ⟨_ | w, h⟩ := p
  · rfl
  · rcases h with h | h
    · exact absurd h.1 (by simp [cr, rc])
    · exact absurd h.1 (by simp [cr, rc])
abbrev crM := crG.meanMatrix cr.finitePairLaw
theorem la1 : cr.finitePairLaw ra pa1 = 1 / 2 := by
  have h := RecursiveMarkovChain.pairLaw_rows_ordinary (𝔠 := cr) (v := 0) (w := 1) (x := 2) rfl cr0 pa1.2
  have h' : cr.finitePairLaw ra pa1 = (cr.transition 0 1 * cr.returnProb 1 2 / cr.returnProb 0 2).toReal :=
    congrArg ENNReal.toReal h
  rw [h', cr_p1, cr_p0]
  simp [cr]
theorem Mab : crM ra rb = 1 / 2 := by
  change crG.meanMatrix cr.finitePairLaw _ _ = _
  rw [Skeleton.meanMatrix_apply, Finset.sum_eq_single pa1]
  · rw [la1, ma1, if_pos rfl]; norm_num
  · intro p _ hp; rw [ma_other p hp]; simp
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Maa : crM ra ra = 0 := by
  change crG.meanMatrix cr.finitePairLaw _ _ = _
  rw [Skeleton.meanMatrix_apply]
  exact Finset.sum_eq_zero fun p _ => by rw [ma_self p]; simp
theorem Mb (s : cr.ReturnPair) : crM rb s = if s = ra then 2 else 0 := by
  change crG.meanMatrix cr.finitePairLaw _ _ = _
  rw [Skeleton.meanMatrix_apply]
  simp_rw [mb]
  rw [← Finset.sum_mul, RecursiveMarkovChain.isProperLaw_finitePairLaw.2 rb]
  split_ifs <;> simp
theorem Mc (s : cr.ReturnPair) : crM rc s = 0 := by
  change crG.meanMatrix cr.finitePairLaw _ _ = _
  rw [Skeleton.meanMatrix_apply]
  exact Finset.sum_eq_zero fun p _ => by rw [mcz p]; simp
theorem crM_nn (i j : cr.ReturnPair) : 0 ≤ crM i j :=
  Skeleton.meanMatrix_nonneg _ RecursiveMarkovChain.isProperLaw_finitePairLaw.1 i j
theorem sum3 (f : cr.ReturnPair → ℝ) : ∑ r, f r = f ra + f rb + f rc := by
  classical
  have h : (Finset.univ : Finset cr.ReturnPair) = {ra, rb, rc} := by
    ext r; simpa using r_all r
  rw [h, Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton, add_assoc]
theorem crClass [DecidableEq cr.ReturnPair] : IsCriticalClass crM {ra, rb} := by
  have hR1 : ∀ i j, 0 < crM i j → Matrix.Reachable crM i j := fun i j h => ⟨1, one_pos, by rwa [pow_one]⟩
  have hR2 : ∀ i k j, 0 < crM i k → 0 < crM k j → Matrix.Reachable crM i j := fun i k j h h' => ⟨2, two_pos, by
    rw [pow_two, Matrix.mul_apply]
    exact Finset.sum_pos' (fun _ _ => mul_nonneg (crM_nn _ _) (crM_nn _ _)) ⟨k, Finset.mem_univ _, mul_pos h h'⟩⟩
  have hab : 0 < crM ra rb := by rw [Mab]; norm_num
  have hba : 0 < crM rb ra := by rw [Mb, if_pos rfl]; norm_num
  refine ⟨⟨⟨ra, by simp⟩, ?_, ?_⟩, ?_⟩
  · rintro i (rfl | rfl) j (rfl | rfl)
    · exact hR2 _ _ _ hab hba
    · exact hR1 _ _ hab
    · exact hR1 _ _ hba
    · exact hR2 _ _ _ hba hab
  · rintro v ⟨c, -, k, hk, hpos⟩ -
    rcases r_all v with rfl | rfl | rfl
    · simp
    · simp
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_zero fun s _ => by rw [Mc, zero_mul]] at hpos
      exact lt_irrefl _ hpos
  · have : Nonempty cr.ReturnPair := ⟨ra⟩
    have h := Matrix.spectralRadius_blockOn_class (M := crM) (C := {ra, rb}) (rho := 1)
      (u := fun i => if i = ra then 2 else if i = rb then 1 else 0) crM_nn ⟨ra, by simp⟩ one_pos
      (by
        rintro i (rfl | rfl)
        · simp
        · simp [ab.symm])
      (fun i hi => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
        simp [hi.1, hi.2])
      (by
        funext j
        simp only [Matrix.vecMul, dotProduct, sum3, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.blockOn, Matrix.of_apply]
        rcases r_all j with rfl | rfl | rfl <;>
          simp [ab, ac, bc, ab.symm, ac.symm, bc.symm, Maa, Mab, Mb] <;> norm_num)
    rw [h, ENNReal.ofReal_one]
theorem one_le_crit {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {C : Set V} (h1 : IsCriticalClass (G.meanMatrix Q) C) (h2 : ∀ R ∈ C, G.extinctionVector Q R = 1) {R : V} (hR : R ∈ C) :
    1 ≤ G.criticalHeight Q R := by
  rw [Skeleton.criticalHeight_of_mem_isFinishingCriticalClass hQ ⟨h1, h2⟩ hR]
  exact one_le_classHeight (Skeleton.meanMatrix_nonneg _ hQ.1) h1
theorem cr_height : 1 ≤ cr.returnHeight 0 2 := by
  classical
  rw [RecursiveMarkovChain.returnHeight, dif_pos cr0]
  have h := one_le_crit (G := crG) (Q := cr.finitePairLaw) RecursiveMarkovChain.isProperLaw_finitePairLaw crClass
    (fun R _ => RecursiveMarkovChain.extinctionVector_finitePairLaw R) (R := ra) (by simp)
  convert h <;> rfl
theorem cr_top : 1 ≤ cr.topReturnHeight 0 :=
  cr_height.trans (Finset.le_sup (f := cr.returnHeight 0) (Finset.mem_univ 2))

theorem loop_out : 0 < A3.loop.outcomeProb (A3.loop.pair () none) := by
  have : IsEmpty (A3.loop.outlets (A3.loop.routine ())) := ⟨fun x => (Set.ext_iff.1 A3.loop_none x.1).1 x.2⟩
  have h : A3.loop.pair () none = ⟨((), none), trivial⟩ := by rw [RecursiveMarkovChain.pair]; split <;> rfl
  rw [h, RecursiveMarkovChain.outcomeProb]
  simp
def loopR : ↑{R | 0 < A3.loop.outcomeProb R} := ⟨⟨((), none), trivial⟩, by
  have h : A3.loop.pair () none = ⟨((), none), trivial⟩ := by rw [RecursiveMarkovChain.pair]; split <;> rfl
  exact h ▸ loop_out⟩
theorem one_prod : oneOutlet.vertexSkeleton.Productive := fun R =>
  .step (G := oneOutlet.vertexSkeleton) (Classical.choice (oneOutlet.vertexSkeleton.nonempty R)) (fun S h => absurd rfl h)
theorem one_ext (v : Unit) : 0 < oneOutlet.vertexSkeleton.extinctionVector oneOutlet.vertexLaw.rows v :=
  RecursiveMarkovChain.isPositiveLaw_vertexLaw.extinctionVector_pos (one_prod v)
theorem loop_ext : A3.loop.vertexSkeleton.extinctionVector A3.loop.vertexLaw.rows () = 0 := by
  by_contra h
  have h1 := CountableSkeleton.isProductive_of_extinctionVector_ne_zero h
  have key : ∀ R, A3.loop.vertexSkeleton.IsProductive R → False := fun R hR => by
    induction hR with
    | step p _ ih => exact ih () (by change (Finsupp.single p.1 1 : Unit →₀ ℕ) () ≠ 0; simp)
  exact key _ h1
/-- one vertex, a call whose callee has no outlet -/
def calls : RecursiveMarkovChain Unit Unit where
  routine _ := ()
  kind _ := .call
  transition _ := PMF.pure ()
  inlet _ := ()
  returnVertex _ _ := ()
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl
theorem calls_one : calls.AtMostOneOutlet := fun _ _ _ _ _ => rfl
theorem calls_none : calls.outlets (calls.routine (calls.inlet ())) = ∅ := by
  ext x; simp [RecursiveMarkovChain.outlets, calls]
abbrev sc : RecursiveMarkovChain (Fin 4) Unit := RecursiveMarkovChain.SelfCallWitness.chain (1 / 2) (by norm_num) (by norm_num)
theorem sc_one : sc.AtMostOneOutlet := RecursiveMarkovChain.SelfCallWitness.atMostOneOutlet
theorem sc_mem : (3 : Fin 4) ∈ sc.outlets (sc.routine (sc.inlet 1)) := RecursiveMarkovChain.SelfCallWitness.mem_outlets
/-- one vertex that loops with probability one half, or leaves by the outlet -/
def ex2 : RecursiveMarkovChain (Fin 2) Unit where
  routine _ := ()
  kind := ![.ordinary, .outlet]
  transition _ := PMF.uniformOfFintype (Fin 2)
  inlet _ := 0
  returnVertex _ _ := 0
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl
theorem ex2_prod1 : ex2.vertexSkeleton.IsProductive 1 :=
  .step (G := ex2.vertexSkeleton) (⟨1, Or.inr ⟨by simp [ex2], rfl⟩⟩ : ex2.vertexSkeleton.Production 1) (fun S h => absurd rfl h)
theorem ex2_prod : ex2.vertexSkeleton.Productive := fun R => by
  fin_cases R
  · exact .step (G := ex2.vertexSkeleton) (⟨1, Or.inl ⟨rfl, by simp [ex2]⟩⟩ : ex2.vertexSkeleton.Production 0) (fun S h => by
      have h' : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) S ≠ 0 := h
      rw [Finsupp.single_apply] at h'
      by_cases hS : 1 = S
      · exact hS ▸ ex2_prod1
      · simp [hS] at h')
  · exact ex2_prod1
theorem ex2_ext (v : Fin 2) : 0 < ex2.vertexSkeleton.extinctionVector ex2.vertexLaw.rows v :=
  RecursiveMarkovChain.isPositiveLaw_vertexLaw.extinctionVector_pos (ex2_prod v)
abbrev ex2C : Finset (Fin 2) := component ex2.finiteVertexSkeleton 0
theorem ex2_cyc : ex2C ∈ Condensation.cycComponents ex2.finiteVertexSkeleton :=
  (mem_cycComponents _ _).2 ⟨0, fun h => h.2 ⟨(⟨0, Or.inl ⟨rfl, by simp [ex2]⟩⟩ : ex2.finiteVertexSkeleton.Production 0), by
    change (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 ≠ 0; simp⟩, rfl⟩
theorem ex2_cyc' (i : DecidableEq (Fin 2)) : ex2C ∈ @Condensation.cycComponents (Fin 2) _ i ex2.finiteVertexSkeleton := by
  rw [Subsingleton.elim i (instDecidableEqFin 2)]; exact ex2_cyc
theorem ex2_mem : (0 : Fin 2) ∈ ex2C := by simp [ex2C, component]
theorem ordinary_of {V Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt} {v x : V}
    (h0 : 𝔠.returnProb v x ≠ 0) (h1 : 𝔠.returnProb v x < 1) : ∃ u, 𝔠.kind u = .ordinary := by
  by_contra hno
  push Not at hno
  have hc := RecursiveMarkovChain.canReturnBy_of_returnProb_ne_zero h0
  have hw : 𝔠.returnWeightTable = fun _ _ => 1 := by
    funext r p
    rw [RecursiveMarkovChain.returnWeightTable, RecursiveMarkovChain.returnWeight.eq_def]
    split
    · rfl
    · rw [if_neg (hno _)]
  have hm : ∀ {r} (τ : 𝔠.returnPairSkeleton.Derivation r), 𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ = 1 := by
    intro r τ
    induction τ with
    | node p ch ih => rw [CountableSkeleton.derivMass_node]; simp only [ih]; simp [hw]
  have h := RecursiveMarkovChain.extinctionVector_returnWeightTable (𝔠 := 𝔠) ⟨(v, x), hc⟩
  rw [← CountableSkeleton.tsum_derivMass] at h
  change _ = 𝔠.returnProb v x at h
  rcases isEmpty_or_nonempty (𝔠.returnPairSkeleton.Derivation ⟨(v, x), hc⟩) with he | ⟨⟨τ⟩⟩
  · rw [tsum_empty] at h; exact h0 h.symm
  · have := ENNReal.le_tsum (f := fun τ => 𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ) τ
    rw [h] at this
    exact absurd ((hm τ).ge.trans this) (not_le.2 h1)
theorem shareV {𝔡 : Fin 3 → RecursiveMarkovChain (Fin 6) Unit} {a b c d e : Prop}
    (H : a ∧ b ∧ c ∧ d ∧ (fun i => (𝔡 i).returnProb 0 5) = ![ENNReal.ofReal (1 / 8), ENNReal.ofReal (3 / 8), ENNReal.ofReal (4 / 7)] ∧ e) :
    ∃ u, (𝔡 0).kind u = .ordinary := by
  have h : (𝔡 0).returnProb 0 5 = ENNReal.ofReal (1 / 8) := congrFun H.2.2.2.2.1 0
  refine ordinary_of (v := 0) (x := 5) ?_ ?_
  · rw [h]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  · rw [h, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
theorem fst3 {a b r : Prop} (H : a ∧ b ∧ r) : a := H.1
theorem snd3 {a b r : Prop} (H : a ∧ b ∧ r) : b := H.2.1

/-! ### codes -/
open Nat.Partrec in
theorem exNH : ∃ c : Code, ∀ n, ¬ (c.eval n).Dom := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 Nat.Partrec.none
  exact ⟨c, fun n => by rw [hc]; exact fun h => h⟩
def nh : Nat.Partrec.Code := exNH.choose
theorem nh_spec (n : ℕ) : ¬ (nh.eval n).Dom := exNH.choose_spec n
theorem zh1 : CountableSkeleton.HaltingChainWitness.halted .zero 0 1 = true := by
  simp [CountableSkeleton.HaltingChainWitness.halted, Nat.Partrec.Code.evaln]
theorem zh0 (n : ℕ) (h : n < 1) : CountableSkeleton.HaltingChainWitness.halted .zero 0 n = false := by
  obtain rfl : n = 0 := by omega
  simp [CountableSkeleton.HaltingChainWitness.halted, Nat.Partrec.Code.evaln]
theorem semi_one : ENNReal.IsUpperSemicomputable fun _ : Unit => (1 : ℝ≥0∞) :=
  ⟨fun _ _ => some (1, 0), (Computable.const _ : Computable fun _ : Unit × ℕ => (some (1, 0) : FracCode)), fun _ => by
    simp only [ofFrac_one, ciInf_const]⟩
theorem frac3 : ((3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (some (3, 0)) := by simp [ENNReal.ofFracCode]
theorem frac1 : ((1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (some (1, 0)) := by rw [ofFrac_one]; simp

/-! ### skeletons in general -/
theorem prof {V : Type*} (G : CountableSkeleton V) : ∃ m, G.IsShareProfile m :=
  (CountableSkeleton.exists_isShareProfile_inv_two_le (G := G) fun R => Classical.choice (G.nonempty R)).imp fun _ h => h.1
def sp {V : Type*} (G : CountableSkeleton V) : ∀ R, G.Production R → ℝ≥0∞ := (prof G).choose
theorem sp_h {V : Type*} (G : CountableSkeleton V) : G.IsShareProfile (sp G) := (prof G).choose_spec
def lw {V : Type*} (G : CountableSkeleton V) : G.ProperLaw := (sp_h G).rootChoiceLaw
def fz (bs : ℕ) (c : ℝ≥0) (N : ℕ) : ℕ → ℝ≥0∞ :=
  OrderHom.lfp ((CountableSkeleton.SolvedChargeContinuumWitness.passChain bs).layerPhiAtShares
    (CountableSkeleton.SolvedChargeContinuumWitness.passCharge c) CountableSkeleton.SolvedChargeContinuumWitness.halfShares (Set.Ici N) 1)
theorem fz_h (bs : ℕ) (c : ℝ≥0) (N : ℕ) : ((CountableSkeleton.SolvedChargeContinuumWitness.passChain bs).layerPhiAtShares
    (CountableSkeleton.SolvedChargeContinuumWitness.passCharge c) CountableSkeleton.SolvedChargeContinuumWitness.halfShares (Set.Ici N) 1) (fz bs c N) = fz bs c N :=
  OrderHom.map_lfp _
def vz (N : ℕ) : ℕ → ℝ≥0∞ :=
  OrderHom.lfp ((CountableSkeleton.SolvedChargeContinuumWitness.passChain 1).layerPhiAtShares
    CountableSkeleton.VanishingStopGrowWitness.vanishingCharge CountableSkeleton.VanishingStopGrowWitness.vanishingShares (Set.Ici N) 1)
theorem vz_h (N : ℕ) : ((CountableSkeleton.SolvedChargeContinuumWitness.passChain 1).layerPhiAtShares
    CountableSkeleton.VanishingStopGrowWitness.vanishingCharge CountableSkeleton.VanishingStopGrowWitness.vanishingShares (Set.Ici N) 1) (vz N) = vz N :=
  OrderHom.map_lfp _
def x3 (bs : ℕ) (c : ℝ≥0) : ℕ → ℝ≥0∞ := (CountableSkeleton.SolvedChargeContinuumWitness.passChain bs).chargedLfp
  (CountableSkeleton.SolvedChargeContinuumWitness.passCharge c) CountableSkeleton.SolvedChargeContinuumWitness.halfShares
theorem x3_h (bs : ℕ) (c : ℝ≥0) (hc : c ≠ 0) : (CountableSkeleton.SolvedChargeContinuumWitness.passChain bs).IsSolvedCharge
  (CountableSkeleton.SolvedChargeContinuumWitness.passCharge c) CountableSkeleton.SolvedChargeContinuumWitness.halfShares (x3 bs c) :=
  CountableSkeleton.SolvedChargeContinuumWitness.isSolvedCharge_least hc
def passPres : CountableSkeleton.ComputablePresentation fun _ : Unit => CountableSkeleton.MergeWitness.passRule where
  refLists _ _ := [[], [()]]
  computable_rows := (Computable.const _ : Computable fun _ : Unit × Unit => ([[], [()]] : List (List Unit)))
  prodEquiv _ _ := finTwoEquiv.symm
  mult_eq _ _ p := by cases p <;> simp [finTwoEquiv]

/-! ### single witnesses -/
theorem root_ne : (9 / 10 - √(17 / 100)) / (16 / 10) ≠ (9 / 10 + √(17 / 100)) / (16 / 10) := by
  have h : 0 < √(17 / 100 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  intro h'
  rw [div_left_inj' (by norm_num)] at h'
  linarith
theorem choQ : ∃ Q : RecursiveMarkovChain.ChosenOutletWitness.chain.vertexSkeleton.ProperLaw,
    (∀ p : RecursiveMarkovChain.ChosenOutletWitness.chain.vertexSkeleton.Production 0, Q.rows 0 p =
      if p.1 = 5 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else if RecursiveMarkovChain.ChosenOutletWitness.chain.callReturnMult p.1 = Finsupp.single 3 1 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else ((9 / 10 : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ p : RecursiveMarkovChain.ChosenOutletWitness.chain.vertexSkeleton.Production 6, Q.rows 6 p =
      if p.1 = RecursiveMarkovChain.ChosenOutletWitness.chosen then ((1 / 10 : ℝ≥0) : ℝ≥0∞) else ((9 / 10 : ℝ≥0) : ℝ≥0∞)) := by
  obtain ⟨first, hc⟩ := RecursiveMarkovChain.ChosenOutletWitness.exists_chosen_eq
  exact ⟨_, RecursiveMarkovChain.ChosenOutletWitness.law_rows_zero_six hc⟩
def climbT := Book.ChapterIX.witness_climbSkeleton_coreRuleDoublingLaw_isCell4.1
def coup := CountableSkeleton.CoupledPassStopChainsWitness.exists_not_le_isSolvedCharge_keptShares_crossCut
def loops := Book.ChapterIX.witness_manyLoops_halvingShares_chargedLfp_not_solved.1.2.2.2.2.2.2.1
def fcap := Book.ChapterIX.witness_flatCap_flatLaw_cap_engages.2.2.2.2.1
theorem loss : (0 : CountableSkeleton.WallMassLossWitness.lossSkeleton.Production none → ℝ≥0∞) ∈
    CountableSkeleton.WallMassLossWitness.lossSkeleton.dialLimitSet CountableSkeleton.WallMassLossWitness.lossSkeleton.unitCharge
      CountableSkeleton.WallMassLossWitness.lossLaw none := by
  rw [Book.ChapterIX.witness_lossSkeleton_dialLimitSet_eq_singleton_zero.1.2.2.2.2.2.2.1]; rfl
theorem flr : ∃ p : ℝ, Tendsto (fun N => ∏ j ∈ Finset.range N, (1 - RecursiveMarkovChain.FloorlessProgram.qc 1 (0 + j) / 2)) atTop (𝓝 p) :=
  ⟨_, (Book.ChapterIX.witness_floorlessProgram_nonReturn_tendsto_prod 1 one_ne_zero 0).1⟩
def halt0 : CountableSkeleton.BranchingPairWitness.branchingPair.Derivation 0 :=
  .node (G := CountableSkeleton.BranchingPairWitness.branchingPair) (R := 0) false fun S i => Fin.elim0 i
def bblk : CriticalPair.branchOrHalt.toCountableSkeleton.Block {()} () :=
  CountableSkeleton.blockEquivOfMult {()} (fun _ _ _ => rfl) (Classical.choice (CriticalPair.branchOrHalt.toCountableSkeleton.nonempty ()))
theorem osc (φ : BoundedContinuousFunction ℝ ℝ) : Tendsto (fun k : ℕ =>
      (∫ ω in {ω | MarkedGaltonWatson.generation CountableSkeleton.OscillatingTailWitness.oscillating.mult (id k) 0 ω ≠ ∅},
          φ ((MarkedGaltonWatson.generation CountableSkeleton.OscillatingTailWitness.oscillating.mult (id k) 0 ω).card / (0 : ℕ → ℝ) (id k))
            ∂CountableSkeleton.OscillatingTailWitness.oscLaw.productionArrayLaw) /
        (CountableSkeleton.OscillatingTailWitness.oscLaw.productionArrayLaw
          {ω | MarkedGaltonWatson.generation CountableSkeleton.OscillatingTailWitness.oscillating.mult (id k) 0 ω ≠ ∅}).toReal)
      atTop (𝓝 (∫ y, φ y ∂((⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ))) := by
  have h := (CountableSkeleton.OscillatingTailWitness.tendsto_setIntegral_comp_card_generation_div_sub (0 : ℕ → ℝ) (φ := φ) (M := ‖φ‖)
    (fun x => φ.norm_coe_le_norm x)).add_const (φ 0)
  rw [zero_add] at h
  have h2 : ∫ y, φ y ∂((⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) = φ 0 := integral_dirac _ _
  rw [h2]
  refine h.congr fun k => ?_
  simp

/-! ### findings -/
open BlockDepthWitness in
theorem det1 (b : detourC.Block {0} 1) : b = detourBlock := by
  cases b with
  | node p ch =>
    have hp : p = (⟨0, by decide⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hp
    exact congrArg (CountableSkeleton.Derivation.node (G := detourC.killedRegion {0}) _)
      (funext fun S => funext fun i => (Fin.cast (killedMult_detour S) i).elim0)
open BlockDepthWitness in
theorem detour_block_impossible (blk : detourC.Block {0} 0) (h1 : blk ≠ stopBlock) (h2 : blk ≠ branchBlock) : False := by
  cases blk with
  | node p ch =>
    have hp : p = (⟨0, by decide⟩ : Fin 2) ∨ p = (⟨1, by decide⟩ : Fin 2) := by
      revert p; exact fun p _ _ _ => (by decide : ∀ p : Fin 2, p = ⟨0, by decide⟩ ∨ p = ⟨1, by decide⟩) p
    rcases hp with rfl | rfl
    · refine h2 (congrArg (CountableSkeleton.Derivation.node (G := detourC.killedRegion {0}) _) (funext fun S => funext fun i => ?_))
      by_cases hS : S = 1
      · subst hS
        rw [dif_pos rfl]
        exact det1 _
      · exact (Fin.cast (by rw [killedMult_branch, Finsupp.single_apply, if_neg (Ne.symm hS)]) i).elim0
    · exact h1 (congrArg (CountableSkeleton.Derivation.node (G := detourC.killedRegion {0}) _)
        (funext fun S => funext fun i => (Fin.cast (killedMult_stop S) i).elim0))

section Capped
open CountableSkeleton CountableSkeleton.LabeledCopy CountableSkeleton.CappedCounterWitness
def comb : ℕ → binaryLoop.Derivation ()
  | 0 => leaf
  | k + 1 => binaryNode leaf (comb k)
theorem comb_count (k : ℕ) : (comb k).nodeCount = 2 * k + 1 := by
  induction k with
  | zero => exact nodeCount_leaf
  | succ k ih => rw [comb, nodeCount_binaryNode, nodeCount_leaf, ih]; ring
abbrev capT := maskedTable binaryLoop (fun _ => ℕ) halfLaw.rows (cappedSizeStep binaryLoop 3) () fun _ => 1
theorem cap_le {v : ℕ} (h : counterCopy.extinctionVector capT (some ⟨(), v⟩) ≠ 0) : v ≤ 3 := by
  classical
  rw [extinctionVector_maskedTable_some] at h
  by_contra hv
  refine h (ENNReal.tsum_eq_zero.2 fun τ => if_neg fun he => hv ?_)
  rw [evalState_cappedSizeStep] at he
  rw [← he]; exact min_le_right _ _
theorem prod_ne {x : Copy} {p : counterCopy.Production x} (h : counterCopy.productiveTable capT x p ≠ 0) (y : Copy)
    (hy : counterCopy.mult x p y ≠ 0) : counterCopy.extinctionVector capT y ≠ 0 := by
  classical
  intro h0
  refine h ?_
  rw [productiveTable, if_pos]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hy) (by change counterCopy.extinctionVector capT y ^ _ = 0; rw [h0, zero_pow hy])
theorem fin_none : Finite {p : counterCopy.Production none // counterCopy.productiveTable capT none p ≠ 0} := by
  refine Finite.of_injective (β := Fin 4) (fun p => ⟨p.1.down, Nat.lt_succ_of_le (cap_le (prod_ne p.2 (some ⟨(), p.1.down⟩) (by
    rw [rootedCopy_mult_none, Finsupp.single_eq_same]; exact one_ne_zero)))⟩) ?_
  rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩ h
  have : a = b := congrArg Fin.val h
  subst this; rfl
theorem fin_some (x : Σ _ : Unit, ℕ) : Finite {p : counterCopy.Production (some x) // counterCopy.productiveTable capT (some x) p ≠ 0} := by
  have hle : ∀ (p : {p : counterCopy.Production (some x) // counterCopy.productiveTable capT (some x) p ≠ 0}) z, p.1.2 z ≤ 3 := fun p z => by
    refine cap_le (prod_ne p.2 (some ⟨(), p.1.2 z⟩) ?_)
    change (copyMult binaryLoop (fun _ => ℕ) p.1) _ ≠ 0
    rw [copyMult, Finsupp.finset_sum_apply]
    intro h0
    have := (Finset.sum_eq_zero_iff.1 h0) z (Finset.mem_univ z)
    rw [show refTarget binaryLoop (fun _ => ℕ) p.1 z = some ⟨(), p.1.2 z⟩ from rfl, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  refine Finite.of_injective (β := Σ p : Bool, ((z : Σ S : (binaryLoop.mult () p).support, Fin (binaryLoop.mult () p S)) → Fin 4))
    (fun p => ⟨p.1.1, fun z => ⟨p.1.2 z, Nat.lt_succ_of_le (hle p z)⟩⟩) ?_
  rintro ⟨⟨a, f⟩, ha⟩ ⟨⟨b, g⟩, hb⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  change a = b at h1
  subst h1
  have : f = g := funext fun z => congrArg Fin.val (congrFun (eq_of_heq h2) z)
  subst this; rfl
theorem capped_merge_impossible
    (hs : counterCopy.extinctionVector (sizeTable binaryLoop halfLaw.rows () fun _ => 1) none ≠ 0)
    (hs' : counterCopy.extinctionVector
      (maskedTable binaryLoop (fun _ => ℕ) halfLaw.rows (cappedSizeStep binaryLoop 3) ()
        fun _ => 1) none ≠ 0) (π : _ → _) (g : _)
    (h : (constrainedGrammar halfLaw.rows (sizeStep binaryLoop) () (fun _ => 1) hs).IsBisimulationMerge
        (constrainedGrammar halfLaw.rows (cappedSizeStep binaryLoop 3) () (fun _ => 1) hs')
        (counterCopy.liveStart _ none) π g) : False := by
  classical
  have hfin : ∀ y, Finite ((constrainedGrammar halfLaw.rows (cappedSizeStep binaryLoop 3) () (fun _ => 1) hs').Production y) := by
    rintro ⟨_ | x, hx⟩
    · exact fin_none
    · exact fin_some x
  have hinf : Infinite ((constrainedGrammar halfLaw.rows (sizeStep binaryLoop) () (fun _ => 1) hs).Production
      (counterCopy.liveStart _ none)) := by
    have hne : ∀ k : ℕ, counterCopy.productiveTable (sizeTable binaryLoop halfLaw.rows () fun _ => 1) none (ULift.up (2 * k + 1)) ≠ 0 := fun k => by
      change (if (counterCopy.mult none (ULift.up (2 * k + 1))).prod
        (fun S k => counterCopy.extinctionVector (sizeTable binaryLoop halfLaw.rows () fun _ => 1)
          S ^ k) = 0 then 0 else (1 : ℝ≥0∞)) ≠ 0
      rw [rootedCopy_mult_none, Finsupp.prod_single_index (by simp), pow_one,
        extinctionVector_maskedTable_some, if_neg (evalProb_ne_zero_of_nodeCount (comb k) (comb_count k))]
      exact one_ne_zero
    refine Infinite.of_injective (fun k : ℕ => (⟨ULift.up (2 * k + 1), hne k⟩ : (constrainedGrammar halfLaw.rows (sizeStep binaryLoop) () (fun _ => 1) hs).Production (counterCopy.liveStart _ none))) fun a b hab => ?_
    have := congrArg (fun p => ULift.down p.1) hab
    change 2 * a + 1 = 2 * b + 1 at this
    omega
  have := hfin (π (counterCopy.liveStart _ none))
  exact not_injective_infinite_finite _ (h.bijective (counterCopy.liveStart _ none)).1
end Capped

end
end HY.Store.A5

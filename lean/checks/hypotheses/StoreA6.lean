import StoreT0
import Store13
import StoreN
import StoreA2
import StoreA1
import StoreA3
import StoreA5
/- StoreA6.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.A6
noncomputable section

open PricedGrammars.Book
/-! ### laws of finite grammars -/
def pm {V : Type} [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (h : G.IsProperLaw Q) (h' : G.IsSubcriticalLaw Q) (s : V) :
    ProbabilityMeasure (G.Derivation s) := ⟨G.derivationMeasure Q h s, isProbabilityMeasure_derivationMeasure h h' s⟩
theorem dv_ne {V : Type} [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (h : G.IsProperLaw Q) (h' : G.IsSubcriticalLaw Q) (s : V) :
    Nonempty (G.Derivation s) :=
  @nonempty_of_isProbabilityMeasure _ _ (G.derivationMeasure Q h s) (isProbabilityMeasure_derivationMeasure h h' s)
def dv {V : Type} [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (h : G.IsProperLaw Q) (h' : G.IsSubcriticalLaw Q) (s : V) :
    G.Derivation s := Classical.choice (dv_ne h h' s)
theorem sub_of {V : Type} [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (z : V → ℝ) (hz : ∀ R, 0 ≤ z R)
    (h : ∀ R, 1 + ∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * z S ≤ z R) : G.IsSubcriticalLaw Q := by
  refine (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ.1).2 ⟨z, hz, fun R => ?_⟩
  rw [PricedGrammars.Skeleton.mulVec_meanMatrix_apply]; exact h R
theorem strata_pos {V : Type} [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (h : G.IsPositiveLaw Q) {s : V} (τ : G.Derivation s) :
    0 < G.strataSum Q s (DerivationLaw.nodeCount τ) 1 := by
  unfold PricedGrammars.Skeleton.strataSum
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
  rw [if_pos rfl, ENNReal.rpow_one]
  exact ENNReal.ofReal_pos.2 (RootConditioning.prob_pos h τ)
theorem th3 {a b c d : Prop} (h : a ∧ b ∧ c ∧ d) : c := h.2.2.1
theorem th2 {a b c : Prop} (h : a ∧ b ∧ c) : b := h.2.1
theorem one_pos_charge {V : Type} [Fintype V] {G : PricedGrammars.Skeleton V} : G.IsPositiveCharge (fun _ _ => 1) := fun _ _ => one_pos

/-- two rules, two productions each -/
def r2 (p q : ℝ) : Fin 2 → Fin 2 → ℝ := fun R e => if R = 0 then (if e.val = 0 then p else 1 - p) else (if e.val = 0 then q else 1 - q)
theorem r2_nn {p q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h2 : 0 ≤ q) (h3 : q ≤ 1) (R e : Fin 2) : 0 ≤ r2 p q R e := by
  unfold r2; split_ifs <;> linarith
theorem r2_pos {p q : ℝ} (h0 : 0 < p) (h1 : p < 1) (h2 : 0 < q) (h3 : q < 1) (R e : Fin 2) : 0 < r2 p q R e := by
  unfold r2; split_ifs <;> linarith
theorem r2_sum (p q : ℝ) (R : Fin 2) : ∑ e : Fin 2, r2 p q R e = 1 := by
  rw [Fin.sum_univ_two]; fin_cases R <;> simp [r2]
theorem r2_00 (p q : ℝ) : r2 p q 0 0 = p := by simp [r2]
theorem r2_10 (p q : ℝ) : r2 p q 1 0 = q := by simp [r2]
theorem r2_row0 (p q : ℝ) (e : Fin 2) : r2 p q 0 e = if e.val = 0 then p else 1 - p := by simp [r2]
theorem r2_row1 (p q : ℝ) (e : Fin 2) : r2 p q 1 e = if e.val = 0 then q else 1 - q := by simp [r2]

abbrev cm := ChapterV.coarsestMergeStartGrammar
abbrev fd := ChapterV.forcedDensityGrammar
abbrev nc := ChapterV.noChoiceFallGrammar
abbrev rs := ChapterV.rigidSeriesGrammar
abbrev sl := ChapterV.selfLoopTailGrammar
abbrev pl := ChapterV.passLoopGrammar
abbrev tb := ChapterV.tiedBranchGrammar
abbrev es := ChapterV.evenSizeTieGrammar
abbrev ct := ChapterV.chainTruncationGrammar
abbrev fe := ChapterV.forcedExponentGrammar

theorem cm_p {p q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h2 : 0 ≤ q) (h3 : q ≤ 1) : cm.IsProperLaw (r2 p q) := ⟨r2_nn h0 h1 h2 h3, r2_sum p q⟩
theorem cm_s {p q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/2) (h2 : 0 ≤ q) (h3 : q ≤ 1/2) : cm.IsSubcriticalLaw (r2 p q) := by
  refine sub_of (cm_p h0 (by linarith) h2 (by linarith)) (fun _ => 3) (fun _ => by norm_num) fun R => ?_
  fin_cases R
  · change 1 + ∑ e : Fin 2, _ ≤ (3 : ℝ); simp [r2, Fin.sum_univ_two]; linarith
  · change 1 + ∑ e : Fin 2, _ ≤ (3 : ℝ); simp [r2, Fin.sum_univ_two]; linarith
theorem h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
theorem h2' : (1 / 2 : ℝ) ≤ 1 := by norm_num
theorem hp2 : (0 : ℝ) < 1 / 2 := by norm_num
theorem hp2' : (1 / 2 : ℝ) < 1 := by norm_num
theorem fd_p : fd.IsProperLaw (r2 (1/2) (1/2)) := ⟨r2_nn h2 h2' h2 h2', r2_sum _ _⟩
theorem fd_q : fd.IsPositiveLaw (r2 (1/2) (1/2)) := r2_pos hp2 hp2' hp2 hp2'
theorem fd_s : fd.IsSubcriticalLaw (r2 (1/2) (1/2)) := by
  refine sub_of fd_p ![4, 2] (fun R => by fin_cases R <;> norm_num) fun R => ?_
  fin_cases R
  · change 1 + ∑ e : Fin 2, _ ≤ (4 : ℝ); simp [r2, Fin.sum_univ_two]; try norm_num
  · change 1 + ∑ e : Fin 2, _ ≤ (2 : ℝ); simp [r2, Fin.sum_univ_two]; try norm_num
theorem nc_p : nc.IsProperLaw (r2 (1/2) (1/2)) := ⟨r2_nn h2 h2' h2 h2', r2_sum _ _⟩
theorem nc_s : nc.IsSubcriticalLaw (r2 (1/2) (1/2)) := by
  refine sub_of nc_p ![4, 1] (fun R => by fin_cases R <;> norm_num) fun R => ?_
  fin_cases R
  · change 1 + ∑ e : Fin 2, _ ≤ (4 : ℝ); simp [r2, Fin.sum_univ_two]; try norm_num
  · change 1 + ∑ e : Fin 2, _ ≤ (1 : ℝ); simp [r2, Fin.sum_univ_two]; try norm_num
theorem nc_half (e : Fin 2) : r2 (1/2) (1/2) 1 e = 1 / 2 := by rw [r2_row1]; split_ifs <;> norm_num
theorem nc_c : {0} ∈ Condensation.cycComponents nc := Laps.NoChoiceFallWitness.compA.2
theorem rs_p {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : rs.IsProperLaw (r2 p p) := ⟨r2_nn h0 h1 h0 h1, r2_sum _ _⟩
theorem rs_q : rs.IsPositiveLaw (r2 (1/2) (1/2)) := r2_pos hp2 hp2' hp2 hp2'
theorem rs_s : rs.IsSubcriticalLaw (r2 (1/2) (1/2)) := by
  refine sub_of (rs_p h2 h2') ![5, 2] (fun R => by fin_cases R <;> norm_num) fun R => ?_
  fin_cases R
  · change 1 + ∑ e : Fin 2, _ ≤ (5 : ℝ); simp [r2, Fin.sum_univ_two]; try norm_num
  · change 1 + ∑ e : Fin 2, _ ≤ (2 : ℝ); simp [r2, Fin.sum_univ_two]; try norm_num
theorem rs_r (e : Fin 2) (R : Fin 2) : r2 (3/5) (3/5) R e = if e.val = 0 then 3 / 5 else 2 / 5 := by
  fin_cases R <;> simp only [r2] <;> split_ifs <;> first | rfl | norm_num at *
theorem rs_prod : rs.Productive := fun R => .step (show rs.Production R from (1 : Fin 2)) fun S hS => by
  have h1 : rs.IsProductive (1 : Fin 2) := .step (show rs.Production 1 from (1 : Fin 2)) fun S hS => by simp at hS
  fin_cases R <;> fin_cases S <;> simp at hS <;> exact h1
theorem rs_ret (R : Fin 2) : ∃ ρ : rs.CompletedReturn {R} R, 0 < ρ.size :=
  exists_pos_completedReturn_of_mem_cycComponents rs_prod
    (show {R} ∈ Condensation.cycComponents rs from by
      have h : Condensation.cycComponents rs = {{0}, {1}} := RigidSeriesWitness.cycComponents_eq
      rw [h]; fin_cases R <;> simp) (Finset.mem_singleton_self R)
theorem sl_p {p q : ℝ} (h0 : 0 < p) (h1 : p < 1) (h2 : 0 < q) (h3 : q < 1) : sl.IsProperLaw (r2 p q) := ⟨r2_nn h0.le h1.le h2.le h3.le, r2_sum _ _⟩
theorem sl_q {p q : ℝ} (h0 : 0 < p) (h1 : p < 1) (h2 : 0 < q) (h3 : q < 1) : sl.IsPositiveLaw (r2 p q) := r2_pos h0 h1 h2 h3
theorem sl_s {p q : ℝ} (h0 : 0 < p) (h1 : p < 1) (h2 : 0 < q) (h3 : q < 1) : sl.IsSubcriticalLaw (r2 p q) :=
  SelfLoopTailWitness.isSubcriticalLaw_of_isPositiveLaw _ (sl_p h0 h1 h2 h3) (sl_q h0 h1 h2 h3)
def slQ : sl.ProdFun := r2 (1/2) (1/2)
theorem slQ_p : sl.IsProperLaw slQ := sl_p hp2 hp2' hp2 hp2'
theorem slQ_q : sl.IsPositiveLaw slQ := sl_q hp2 hp2' hp2 hp2'
theorem slQ_s : sl.IsSubcriticalLaw slQ := sl_s hp2 hp2' hp2 hp2'
theorem sl_m : ∃ m : sl.ProdFun, sl.IsShareVector m ∧ (∀ e : sl.Production 0, sl.chart (fun _ _ => 1) m 0 e = if e.val = 0 then 1/2 else 1 - 1/2) ∧
    ∀ e : sl.Production 1, sl.chart (fun _ _ => 1) m 1 e = if e.val = 0 then 1/4 else 1 - 1/4 := by
  obtain ⟨m, h, h', -⟩ := SelfLoopTailWitness.exists_isShareVector_chart_split (fun _ _ => 1) (fun _ _ => one_pos)
  refine ⟨m, h, fun e => (h' 0 e).trans ?_, fun e => (h' 1 e).trans ?_⟩
  · rw [if_pos rfl]; split_ifs <;> norm_num
  · rw [if_neg (by decide)]; split_ifs <;> norm_num
def slD : sl.ProdFun := r2 (9/10) (1 - 1/10^30)
theorem slD_p : sl.IsProperLaw slD := sl_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem slD_s : sl.IsSubcriticalLaw slD := sl_s (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem slD_0 : slD 0 = ![9 / 10, 1 / 10] := by funext e; fin_cases e <;> norm_num [slD, r2]
theorem slD_1 : slD 1 = ![1 - 1 / 10 ^ 30, 1 / 10 ^ 30] := by funext e; fin_cases e <;> norm_num [slD, r2]
def plQ : pl.ProdFun := r2 (3/10) (1/2)
theorem plQ_p : pl.IsProperLaw plQ := ⟨r2_nn (by norm_num) (by norm_num) h2 h2', r2_sum _ _⟩
theorem plQ_0 (e : pl.Production 0) : plQ 0 e = if e.val = 0 then 3 / 10 else 7 / 10 := (r2_row0 _ _ e).trans (by split_ifs <;> norm_num)
theorem plQ_1 (e : pl.Production 1) : plQ 1 e = 1 / 2 := nc_half e
theorem plQ_s : pl.IsSubcriticalLaw plQ := PassLoopWitness.isSubcriticalLaw plQ_0 plQ_1
def plC : pl.CycComponent := ⟨{0, 1}, by
  have h : Condensation.cycComponents pl = {{0, 1}} := PassLoopWitness.cycComponents_eq
  rw [h]; exact Finset.mem_singleton_self _⟩

def ctQ : ct.ProdFun := fun _ => ![99 / 100, 1 / 100]
theorem ctQ_q : ct.IsPositiveLaw ctQ := fun _ e => by
  change Fin 2 at e; fin_cases e <;> norm_num [ctQ]
theorem ctQ_p : ct.IsProperLaw ctQ := ⟨fun R e => (ctQ_q R e).le, fun _ => by
  change ∑ e : Fin 2, _ = (1 : ℝ); rw [Fin.sum_univ_two]; norm_num [ctQ]⟩
theorem ctQ_s : ct.IsSubcriticalLaw ctQ := by
  refine sub_of ctQ_p (fun _ => 100) (fun _ => by norm_num) fun R => ?_
  change 1 + ∑ e : Fin 2, _ ≤ (100 : ℝ); simp [ctQ, Fin.sum_univ_two]; try norm_num

def esQ : es.ProdFun := fun R _ => if R = 0 then 1/2 else if R = 1 then 1/2 else if R = 2 then 1/3 else 1
theorem esQ_q : es.IsPositiveLaw esQ := fun R e => by unfold esQ; split_ifs <;> norm_num
theorem esQ_p : es.IsProperLaw esQ := ⟨fun R e => (esQ_q R e).le, fun R => by
  fin_cases R
  · change ∑ e : Fin 2, (1/2 : ℝ) = 1; norm_num
  · change ∑ e : Fin 2, (1/2 : ℝ) = 1; norm_num
  · change ∑ e : Fin 3, (1/3 : ℝ) = 1; norm_num
  · change ∑ e : Fin 1, (1 : ℝ) = 1; norm_num⟩
theorem esQ_s : es.IsSubcriticalLaw esQ := by
  refine sub_of esQ_p ![4, 3, 3, 1] (fun R => by fin_cases R <;> norm_num) fun R => ?_
  fin_cases R
  · change 1 + ∑ e : Fin 2, _ ≤ (4 : ℝ); simp [esQ, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]; try norm_num
  · change 1 + ∑ e : Fin 2, _ ≤ (3 : ℝ); simp [esQ, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]; try norm_num
  · change 1 + ∑ e : Fin 3, _ ≤ (3 : ℝ); rw [Fin.sum_univ_three]; simp [esQ, Fin.sum_univ_four]; try norm_num
  · change 1 + ∑ e : Fin 1, _ ≤ (1 : ℝ); simp [esQ, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]; try norm_num

def feQ : fe.ProdFun := fun R e => if R = 0 then 1/2 else if R = 1 then (if e.val ≤ 1 then 3/10 else 2/5) else 1
theorem feQ_p : fe.IsProperLaw feQ := ⟨fun R e => by unfold feQ; split_ifs <;> norm_num, fun R => by
  fin_cases R
  · change ∑ e : Fin 2, (1/2 : ℝ) = 1; norm_num
  · change ∑ e : Fin 3, (if e.val ≤ 1 then 3/10 else 2/5 : ℝ) = 1; rw [Fin.sum_univ_three]; norm_num
  · change ∑ e : Fin 1, (1 : ℝ) = 1; norm_num⟩

def tbQ (a b : ℝ) : tb.ProdFun := fun R e => if R = 0 then 1/2 else if R = 1 then (if e.val = 0 then a else 1 - a)
  else (if e.val ≤ 1 then b / 2 else (1 - b) / 3)
theorem tbQ_q {a b : ℝ} (h0 : 0 < a) (h1 : a ≤ 1/2) (h2 : 0 < b) (h3 : b ≤ 1/2) : tb.IsPositiveLaw (tbQ a b) := fun R e => by
  unfold tbQ; split_ifs <;> linarith
theorem tbQ_p {a b : ℝ} (h0 : 0 < a) (h1 : a ≤ 1/2) (h2 : 0 < b) (h3 : b ≤ 1/2) : tb.IsProperLaw (tbQ a b) := ⟨fun R e => (tbQ_q h0 h1 h2 h3 R e).le, fun R => by
  fin_cases R
  · change ∑ e : Fin 2, (1/2 : ℝ) = 1; norm_num
  · change ∑ e : Fin 2, (if e.val = 0 then a else 1 - a : ℝ) = 1; rw [Fin.sum_univ_two]; simp
  · change ∑ e : Fin 5, (if e.val ≤ 1 then b / 2 else (1 - b) / 3 : ℝ) = 1; rw [Fin.sum_univ_five]; norm_num; ring⟩
theorem tbQ_s {a b : ℝ} (h0 : 0 < a) (h1 : a ≤ 1/2) (h2 : 0 < b) (h3 : b ≤ 1/2) : tb.IsSubcriticalLaw (tbQ a b) := by
  refine sub_of (tbQ_p h0 h1 h2 h3) ![3, 2, 2] (fun R => by fin_cases R <;> norm_num) fun R => ?_
  fin_cases R
  · change 1 + ∑ e : Fin 2, _ ≤ (3 : ℝ); simp [tbQ, Fin.sum_univ_succ]; try norm_num
  · change 1 + ∑ e : Fin 2, _ ≤ (2 : ℝ); simp [tbQ, Fin.sum_univ_succ]; try linarith
  · change 1 + ∑ e : Fin 5, _ ≤ (2 : ℝ); simp [tbQ, Fin.sum_univ_succ]; try linarith
theorem tbQ_0 (a b : ℝ) (e : tb.Production 0) : tbQ a b 0 e = if e.val = 0 then 1/2 else 1 - 1/2 := by
  simp only [tbQ, if_true]; split_ifs <;> norm_num
theorem tbQ_1 (a b : ℝ) (e : tb.Production 1) : tbQ a b 1 e = if e.val = 0 then a else 1 - a := by simp [tbQ]
theorem tbQ_2 (a b : ℝ) (e : tb.Production 2) : tbQ a b 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3 := by simp [tbQ]
theorem q0 : (0 : ℝ) < 1/4 := by norm_num
theorem q1 : (1/4 : ℝ) ≤ 1/2 := by norm_num
/-- `a = 1/2 > b = 1/4` -/
def tA : tb.ProdFun := tbQ (1/2) (1/4)
theorem tA_p : tb.IsProperLaw tA := tbQ_p hp2 le_rfl q0 q1
theorem tA_q : tb.IsPositiveLaw tA := tbQ_q hp2 le_rfl q0 q1
theorem tA_s : tb.IsSubcriticalLaw tA := tbQ_s hp2 le_rfl q0 q1
/-- `a = 1/4 < b = 1/2` -/
def tB : tb.ProdFun := tbQ (1/4) (1/2)
theorem tB_p : tb.IsProperLaw tB := tbQ_p q0 q1 hp2 le_rfl
theorem tB_q : tb.IsPositiveLaw tB := tbQ_q q0 q1 hp2 le_rfl
theorem tB_s : tb.IsSubcriticalLaw tB := tbQ_s q0 q1 hp2 le_rfl
/-- the tie `a = b = 1/2` -/
def tC : tb.ProdFun := tbQ (1/2) (1/2)
theorem tC_p : tb.IsProperLaw tC := tbQ_p hp2 le_rfl hp2 le_rfl
theorem tC_q : tb.IsPositiveLaw tC := tbQ_q hp2 le_rfl hp2 le_rfl
theorem tC_s : tb.IsSubcriticalLaw tC := tbQ_s hp2 le_rfl hp2 le_rfl
def tm : tb.ProdFun := tb.chartInv (fun _ _ => 1) tA
theorem tm_h : tb.IsShareVector tm := ChargedChartBijection.isShareVector_chartInv (fun _ _ => one_pos) tA_p tA_q tA_s
theorem tm_c : tb.chart (fun _ _ => 1) tm = tA := ChargedChartBijection.chart_chartInv (fun _ _ => one_pos) tA_p tA_q tA_s
theorem tm_1 (e : tb.Production 1) : tb.chart (fun _ _ => 1) tm 1 e = if e.val = 0 then 1/2 else 1 - 1/2 := by rw [tm_c]; exact tbQ_1 _ _ e
theorem tm_2 (e : tb.Production 2) : tb.chart (fun _ _ => 1) tm 2 e = if e.val ≤ 1 then (1/4) / 2 else (1 - 1/4) / 3 := by rw [tm_c]; exact tbQ_2 _ _ e

abbrev pc := ChapterV.parityComponentGrammar
def pcQ : pc.ProdFun := ParityComponentWitness.stayRows (1/2) (1/2)
theorem pcQ_p : pc.IsProperLaw pcQ := ParityComponentWitness.isProperLaw_stayRows h2 h2' h2 h2'
theorem pcQ_q : pc.IsPositiveLaw pcQ := ParityComponentWitness.isPositiveLaw_stayRows hp2 hp2' hp2 hp2'
theorem pcQ_s : pc.IsSubcriticalLaw pcQ := ParityComponentWitness.isSubcriticalLaw_stayRows h2 hp2' h2 hp2'
theorem pcQ_1 (e : pc.Production 1) (h : e.val = 0) : pcQ 1 e = 1/2 := by simp [pcQ, ParityComponentWitness.stayRows, h]
theorem pcQ_3 (e : pc.Production 3) (h : e.val = 0) : pcQ 3 e = 1/2 := by simp [pcQ, ParityComponentWitness.stayRows, h]
theorem pc_m : ∃ m : pc.ProdFun, pc.IsShareVector m ∧ (∀ e : pc.Production 1, e.val = 0 → pc.chart (fun _ _ => 1) m 1 e = 1/2) ∧
    ∀ e : pc.Production 3, e.val = 0 → pc.chart (fun _ _ => 1) m 3 e = 1/2 :=
  ParityComponentWitness.exists_isShareVector_chart_stays (fun _ _ => 1) (fun _ _ => one_pos) (1/2) (1/2) hp2 hp2' hp2 hp2'

/-! ### three sizes -/
def tsQ (L k : ℕ) [NeZero L] (p : ℝ) : (ChapterV.threeSizesGrammar 1 1 L k).ProdFun := fun R e =>
  if R = 0 then (if e.val = 0 then 1 - p else p) else if R = 1 then 1/2 else if R = 2 then 1 / L else 1
theorem tsQ_0 (L k : ℕ) [NeZero L] (p : ℝ) : tsQ L k p 0 = ![1 - p, p] := by
  funext e; change Fin 2 at e; fin_cases e <;> simp [tsQ]
theorem tsQ_1 (L k : ℕ) [NeZero L] (p : ℝ) : tsQ L k p 1 = ![1 / 2, 1 / 2] := by
  funext e; change Fin 2 at e; fin_cases e <;> simp [tsQ]
theorem tsQ_2 (L k : ℕ) [NeZero L] (p : ℝ) (j) : tsQ L k p 2 j = 1 / L := by simp [tsQ]
theorem tsQ_p (L k : ℕ) [NeZero L] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (ChapterV.threeSizesGrammar 1 1 L k).IsProperLaw (tsQ L k p) :=
  ⟨fun R e => by unfold tsQ; split_ifs <;> first | linarith | positivity, fun R => by
    fin_cases R
    · change ∑ e : Fin 2, (if e.val = 0 then 1 - p else p : ℝ) = 1; rw [Fin.sum_univ_two]; simp
    · change ∑ e : Fin 2, (1/2 : ℝ) = 1; norm_num
    · change ∑ e : Fin L, (1 / L : ℝ) = 1
      have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      simp [this]
    · change ∑ e : Fin 1, (1 : ℝ) = 1; norm_num⟩
theorem tsQ_s (L k : ℕ) [NeZero L] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (ChapterV.threeSizesGrammar 1 1 L k).IsSubcriticalLaw (tsQ L k p) :=
  ThreeSizesSweepWitness.isSubcriticalLaw_of_isProperLaw (tsQ_p L k h0 h1)
instance nzM : NeZero (10 ^ 6 : ℕ) := ⟨by norm_num⟩
instance nzL : NeZero (13 * 10 ^ 6 : ℕ) := ⟨by norm_num⟩
theorem e12 : (0 : ℝ) < 1 / 10 ^ 12 := by norm_num
theorem e12' : (1 / 10 ^ 12 : ℝ) ≤ 1 := by norm_num
theorem ts_1 (K L k : ℕ) [NeZero L] (hK : 0 < K) : ∃ τ : (ChapterV.threeSizesGrammar K 3 L k).Derivation 0, DerivationLaw.nodeCount τ = 1 :=
  ⟨ThreeSizesSweepWitness.deriv (K := K) (M := 3) (L := L) (k := k) (.inl ⟨0, hK⟩), ThreeSizesSweepWitness.nodeCount_deriv _⟩
theorem ts_2 (K L k : ℕ) [NeZero L] : ∃ τ : (ChapterV.threeSizesGrammar K 3 L k).Derivation 0, DerivationLaw.nodeCount τ = 2 :=
  ⟨ThreeSizesSweepWitness.deriv (K := K) (M := 3) (L := L) (k := k) (.inr (.inl 0)), ThreeSizesSweepWitness.nodeCount_deriv _⟩

/-! ### the ramp and its readings on one point -/
abbrev dU : Measure Unit := Measure.dirac ()
def uL : ℕ → ProbabilityMeasure Unit := fun _ => ⟨dU, inferInstance⟩
def uF : Occupancy.DrawFamily Unit Unit := Occupancy.DrawFamily.single dU 0
theorem uF_h : ∀ k ∈ uF.stages, IsProbabilityMeasure (uF.law k) := fun _ _ => (inferInstance : IsProbabilityMeasure dU)
theorem enc_one (s : Set Unit) : ∀ y : Unit, (id ⁻¹' {y} ∩ s).encard ≤ ((1 : ℕ) : ℕ∞) := fun y => by
  rw [Nat.cast_one]; exact Set.encard_le_one_iff.2 fun _ _ _ _ => rfl
def wD : ℕ → ProbabilityMeasure (RampBaseUniformWitness.twoWordSkeleton.Derivation ()) := fun _ => ⟨Measure.dirac (RampBaseUniformWitness.word true), inferInstance⟩
theorem ev_ne (τ : RampBaseUniformWitness.twoWordSkeleton.Derivation ()) : ∃ p, τ = RampBaseUniformWitness.word p := by
  cases τ with
  | node p ch => exact ⟨p, by unfold RampBaseUniformWitness.word; congr 1; funext _ i; exact Fin.elim0 i⟩
theorem ev_pos (τ : RampBaseUniformWitness.twoWordSkeleton.Derivation ()) : (OneSizeStageWitness.evenBase : Measure _) {τ} ≠ 0 := by
  obtain ⟨p, rfl⟩ := ev_ne τ
  rw [OneSizeStageWitness.evenBase_word]; simp
theorem ev_eq (τ τ' : RampBaseUniformWitness.twoWordSkeleton.Derivation ()) : (OneSizeStageWitness.evenBase : Measure _) {τ} = (OneSizeStageWitness.evenBase : Measure _) {τ'} := by
  obtain ⟨p, rfl⟩ := ev_ne τ
  obtain ⟨p', rfl⟩ := ev_ne τ'
  rw [OneSizeStageWitness.evenBase_word, OneSizeStageWitness.evenBase_word]
def gS : ℕ → ℝ → ℝ≥0∞ := fun _ β => if β = 1 then 1 else 0
def gT : WideningGrid.Tuple := ⟨1, 1, 1/10, 1/10, 1/10, 1/10⟩
theorem gT_mem : gT ∈ A2.grid.gridTuples 10 := by
  have hl : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hK : A2.grid.K 10 = 10 := by change ⌈(10 : ℝ)⌉₊ = 10; exact_mod_cast Nat.ceil_natCast 10
  have ha : A2.grid.aMin 10 = 10⁻¹ := rfl
  have hb : A2.grid.aMax 10 = 10 := rfl
  have o1 : WideningGrid.OnLattice 10 (1/10) := ⟨1, by norm_num⟩
  have o2 : WideningGrid.OnLattice 10 1 := ⟨10, by norm_num⟩
  rw [WideningGrid.mem_gridTuples_iff, hK, ha, hb]
  refine ⟨by norm_num, ⟨le_rfl, ?_⟩, ⟨by norm_num [gT], by norm_num [gT]⟩, ⟨by norm_num [gT], by norm_num [gT]⟩, ⟨by norm_num [gT], by norm_num [gT]⟩,
    ⟨by norm_num [gT], by norm_num [gT]⟩, ⟨by norm_num [gT], by norm_num [gT]⟩, o1, o2, o1, o1, o1⟩
  rw [div_inv_eq_mul]; norm_num [gT]; linarith
theorem gT_q : WideningGrid.Qualifies gS 10 gT := by
  have h1 : Real.exp ((1/10 + 1/10 : ℝ) * ((1 : ℕ) : ℝ)) ≤ 10 :=
    (Real.exp_le_exp.2 (by norm_num)).trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 10)
  refine ⟨?_, ?_, ?_, h1, ?_⟩
  · unfold gS; split_ifs <;> simp
  · unfold gS; split_ifs <;> simp
  · simp [gS, gT]
  · have e1 : gS gT.n (gT.β - gT.u) = 0 := by norm_num [gS, gT]
    have e2 : gS gT.n (gT.β + gT.u') = 0 := by norm_num [gS, gT]
    unfold WideningGrid.epsPlus WideningGrid.epsMinus
    rw [e1, e2]; simp

theorem ent0 : InformationTheory.discreteRelEntropy dU dU ≤ ENNReal.ofReal 0 := by
  rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv_self_eq_zero]; exact zero_le
/-! ### countable grammars -/
open CountableSkeleton CountableSkeleton.SolvedChargeContinuumWitness in
theorem four_ex : ∃ x : ℕ → ℝ≥0∞, (passChain 1).IsSolvedCharge (passCharge 4) halfShares x ∧
    (passChain 1).chargedLfp (passCharge 4) halfShares 0 < x 0 ∧ x 0 < ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0 := by
  have hlt := chargedLfp_zero_lt_gfp_zero (bs := 1) (c := 4) (by norm_num) one_ne_zero
  obtain ⟨v, h1, h2⟩ := exists_between hlt
  obtain ⟨z, hz, hz0, -⟩ := exists_isSolvedCharge_passStop (by simp) (by simp)
      (passCharge_pos (by norm_num : (4 : ℝ≥0) ≠ 0)) halfShares_pos_ne_top (isSolvedCharge_least (by norm_num))
      (isSolvedCharge_greatest (by norm_num)) h1.le h2.le
  exact ⟨z, hz, hz0 ▸ h1, hz0 ▸ h2⟩
def xL : ℕ → ℝ≥0∞ := (CountableSkeleton.SolvedChargeContinuumWitness.passChain 1).chargedLfp (CountableSkeleton.SolvedChargeContinuumWitness.passCharge 4) CountableSkeleton.SolvedChargeContinuumWitness.halfShares
def xG : ℕ → ℝ≥0∞ := ((CountableSkeleton.SolvedChargeContinuumWitness.passChain 1).chargedPhiAtShares (CountableSkeleton.SolvedChargeContinuumWitness.passCharge 4) CountableSkeleton.SolvedChargeContinuumWitness.halfShares).gfp
theorem xL_h : (CountableSkeleton.SolvedChargeContinuumWitness.passChain 1).IsSolvedCharge (CountableSkeleton.SolvedChargeContinuumWitness.passCharge 4) CountableSkeleton.SolvedChargeContinuumWitness.halfShares xL :=
  CountableSkeleton.SolvedChargeContinuumWitness.isSolvedCharge_least (by norm_num)
theorem xG_h : (CountableSkeleton.SolvedChargeContinuumWitness.passChain 1).IsSolvedCharge (CountableSkeleton.SolvedChargeContinuumWitness.passCharge 4) CountableSkeleton.SolvedChargeContinuumWitness.halfShares xG :=
  CountableSkeleton.SolvedChargeContinuumWitness.isSolvedCharge_greatest (by norm_num)
theorem xLG (n : ℕ) : xL n ≤ xG n := (show xL ≤ xG from OrderHom.lfp_le_gfp _) n
theorem xLG0 : xL 0 < xG 0 := four_ex.choose_spec.2.1.trans four_ex.choose_spec.2.2
theorem pc4_pos (n : ℕ) (b : Bool) : 0 < CountableSkeleton.SolvedChargeContinuumWitness.passCharge 4 n b :=
  CountableSkeleton.SolvedChargeContinuumWitness.passCharge_pos (by norm_num) n b

abbrev ps := CountableSkeleton.passStop
def psP : Measure (ℕ → ps.Derivation 0) := Measure.infinitePi fun _ => (ps.derivPMF CountableSkeleton.InexactChainWitness.halfLaw.rows (CountableSkeleton.InexactChainWitness.extinctionVector_halfLaw 0)).toMeasure
theorem ps_law (i : ℕ) : ProbabilityTheory.HasLaw (fun ω : ℕ → ps.Derivation 0 => ω i)
    (ps.derivPMF CountableSkeleton.InexactChainWitness.halfLaw.rows (CountableSkeleton.InexactChainWitness.extinctionVector_halfLaw 0)).toMeasure psP :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
theorem ps_ind : Pairwise fun i j => ProbabilityTheory.IndepFun (fun ω : ℕ → ps.Derivation 0 => ω i) (fun ω => ω j) psP := fun i j hij =>
  (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => (ps.derivPMF CountableSkeleton.InexactChainWitness.halfLaw.rows
    (CountableSkeleton.InexactChainWitness.extinctionVector_halfLaw 0)).toMeasure) (X := fun _ ω => ω) fun _ => measurable_id).indepFun hij
def hq (n : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (n + 1)
theorem hq_pos (n : ℕ) : 0 < hq n := ENNReal.pow_pos (by simp) _
theorem hq_sum : ∑' n, hq n = 1 := ENNReal.tsum_inv_two_pow_add_one
theorem hq_top : ∑' n, hq n ≠ ⊤ := by rw [hq_sum]; exact ENNReal.one_ne_top
def slv {V : Type*} (G : CountableSkeleton V) (m : ∀ R, G.Production R → ℝ≥0∞) : V → ℝ≥0∞ := G.chargedLfp G.unitCharge m
theorem slv_h {V : Type*} {G : CountableSkeleton V} (hG : G.Productive) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) :
    G.IsSolvedCharge G.unitCharge m (slv G m) := CountableSkeleton.isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm G.hasChargeFloor_unitCharge
theorem slv_keep : ps.IsSolvedCharge ps.unitCharge (CountableSkeleton.keepChainShares hq) (slv ps (CountableSkeleton.keepChainShares hq)) :=
  slv_h CountableSkeleton.passStop_productive (CountableSkeleton.isShareProfile_keepChainShares hq_pos hq_top)
theorem ps_row (R : ({0} : Set ℕ)) : ps.rowMass (ps.pricingOutput ps.unitCharge (A5.sp ps) (slv ps (A5.sp ps))) {0} R = 1 :=
  CountableSkeleton.rowMass_pricingOutput_chargedLfp_eq_one _ CountableSkeleton.passStop_productive (A5.sp_h ps) ps.hasChargeFloor_unitCharge R
open CountableSkeleton.ComputableValueWitness in
def lvG : ℕ → Bool → ℝ≥0 := fun _ b => cond b (levelPassCharge 1 (3/16)).toNNReal (levelStopCharge 1 (3/16)).toNNReal
open CountableSkeleton.ComputableValueWitness in
theorem lvG_f (n : ℕ) : ((lvG n false : ℝ≥0) : ℝ) = levelStopCharge 1 (3/16) :=
  Real.coe_toNNReal _ (by norm_num [levelStopCharge, levelStopShare, levelPassShare])
open CountableSkeleton.ComputableValueWitness in
theorem lvG_t (n : ℕ) : ((lvG n true : ℝ≥0) : ℝ) = levelPassCharge 1 (3/16) :=
  Real.coe_toNNReal _ (by norm_num [levelPassCharge])
open CountableSkeleton.ComputableValueWitness in
def lvM : ℕ → Bool → ℝ≥0∞ := fun _ b => cond b (ENNReal.ofReal (levelPassShare (3/16))) (ENNReal.ofReal (levelStopShare (3/16)))
theorem low_top {V : Type*} {G : CountableSkeleton V} {γ m A y} : G.IsLowerCutOutputBound γ m A y (fun _ => ⊤) := fun _ => ⟨le_top, fun _ _ => le_top⟩
theorem up_top {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {A : ∀ R, Set (G.Production R)} {x y : V → ℝ≥0∞}
    {a d : Prop} (H : a ∧ G.IsUnnormalizedShares m ∧ G.IsSolvedCharge γ m x ∧ G.IsSolvedCharge γ (G.keptShares m A) y ∧ d) :
    G.IsUpperCutOutputBound γ m A x (fun _ => ⊤) := by
  obtain ⟨-, hm, hx, hy, -⟩ := H
  have key : ∀ R, 1 - ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p ≠ 0 := fun R h0 => by
    have hsum : ∑' p, G.pricingOutput γ m x R p = 1 := CountableSkeleton.tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)
    have hsplit : ∑' p, (A R).indicator (G.pricingOutput γ m x R) p + ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p = 1 := by
      rw [← ENNReal.tsum_add, ← hsum]
      exact tsum_congr fun p => congrFun (Set.indicator_self_add_compl (A R) (G.pricingOutput γ m x R)) p
    have h1 : ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p = 1 :=
      le_antisymm (hsplit ▸ le_add_self) (tsub_eq_zero_iff_le.1 h0)
    rw [h1] at hsplit
    have h2 : ∑' p, (A R).indicator (G.pricingOutput γ m x R) p = 0 := by
      have : ∑' p, (A R).indicator (G.pricingOutput γ m x R) p + 1 = 0 + 1 := by rw [hsplit, zero_add]
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 this
    have h3 : ∀ p, p ∉ A R := fun p hp => by
      have h4 := ENNReal.tsum_eq_zero.1 h2 p
      rw [Set.indicator_of_mem hp] at h4
      have h5 : G.prodCharge γ x p ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.2 fun S _ =>
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx.ne_top S)⟩
      exact (ENNReal.div_ne_zero.2 ⟨mul_ne_zero (hm R p).1.ne' (hx.pos R).ne', h5⟩) h4
    refine hy.ne_top R ?_
    rw [← congrFun hy.fixed R]
    change (∑' p, G.keptShares m A R p / G.prodCharge γ y p)⁻¹ = ⊤
    rw [ENNReal.inv_eq_top, ENNReal.tsum_eq_zero]
    intro p
    rw [CountableSkeleton.keptShares, Set.indicator_of_notMem (h3 p), ENNReal.zero_div]
  exact fun R => ⟨by rw [ENNReal.top_mul (key R)]; exact le_top, fun S _ => by rw [ENNReal.top_mul (key R)]⟩
def gPMF : PMF ℕ := ⟨fun n => if n = 0 then 0 else 2⁻¹ ^ n, by
  rw [ENNReal.summable.hasSum_iff, tsum_eq_zero_add' ENNReal.summable]
  simpa using ENNReal.tsum_inv_two_pow_add_one⟩
theorem gPMF_0 : gPMF 0 = 0 := (if_pos rfl : (if (0 : ℕ) = 0 then (0 : ℝ≥0∞) else 2⁻¹ ^ 0) = 0)
theorem gPMF_s (n : ℕ) (h : 0 < n) : gPMF n ≠ 0 := by
  change (if n = 0 then (0 : ℝ≥0∞) else 2⁻¹ ^ n) ≠ 0
  rw [if_neg h.ne']; exact (ENNReal.pow_pos (by simp) _).ne'
open PathDependentWallWitness in
def pw : ℝ → skeleton.ProdFun := fun ε => law (1/4) ε (1 * ε)
open PathDependentWallWitness in
theorem pw_t : Tendsto pw (𝓝[>] 0) (𝓝 (law (1/4) 0 0)) := by
  have h : Continuous pw := continuous_pi fun R => continuous_pi fun p => by
    unfold pw law; repeat' apply Continuous.if_const
    all_goals fun_prop
  have h0 : pw 0 = law (1/4) 0 0 := by unfold pw; rw [mul_zero]
  rw [← h0]; exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
open PathDependentWallWitness in
theorem pw_s : ∀ᶠ t in 𝓝[>] (0 : ℝ), skeleton.IsProperLaw (pw t) ∧ skeleton.IsSubcriticalLaw (pw t) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with t ht
  have := isSafe_law (r := 1/4) (by norm_num) (by norm_num) ht.1 ht.2 (by linarith [ht.1] : 0 < 1 * t) (by linarith [ht.2] : 1 * t < 1/2)
  exact ⟨this.1, this.2.2⟩
open PathDependentWallWitness in
def pwa : skeleton.Production 0 → ℝ := fun p => if p.val = 0 then 3 * 1 / (1 + 1) else if p.val = 1 then 3 / (1 + 1) else 0
open PathDependentWallWitness in
theorem pw_c : MapClusterPt pwa (𝓝[>] (0 : ℝ)) fun t p => skeleton.chartInv skeleton.unitCharge (pw t) 0 p :=
  (tendsto_pi_nhds.2 fun p => (segment_limit_set.{0} (r := 1/4) (by norm_num) (by norm_num)).1 1 one_pos p).mapClusterPt
theorem ret33 : RecursiveMarkovChain.ReturnProbOneNeededWitness.first.CanReturnBy 3 3 := .outlet rfl
theorem ret33' : RecursiveMarkovChain.ReturnProbOneNeededWitness.first.IsReturnStep 3 3 none := rfl
theorem pch_zero {V : Type*} {G : CountableSkeleton V} (y : V → ℝ≥0∞) {R : V} (p : G.Production R) (h : G.mult R p = 0) :
    G.prodCharge G.unitCharge y p = 1 := by
  unfold CountableSkeleton.prodCharge; rw [h]; simp [CountableSkeleton.unitCharge]
theorem pch_one {V : Type*} {G : CountableSkeleton V} (y : V → ℝ≥0∞) {R S : V} (p : G.Production R) (h : G.mult R p = Finsupp.single S 1) :
    G.prodCharge G.unitCharge y p = 1 + y S := by
  unfold CountableSkeleton.prodCharge; rw [h, Finsupp.support_single_ne_zero _ one_ne_zero]; simp [CountableSkeleton.unitCharge]
def rly : Option ℕ → ℝ≥0∞ := fun R => if R = none then 4 else 2
theorem rly_s (n : ℕ) : rly (some n) = 2 := rfl
open CountableSkeleton CountableSkeleton.RootlessFlowWitness in
theorem rl_le : rootlessSkeleton.expectedCharge rootlessSkeleton.unitCharge rootlessLaw.rows ≤ rly := by
  refine expectedCharge_le_of_le fun R => ?_
  rw [chargePerNode_add_meanMatrix_smul_apply]
  match R with
  | none =>
    calc _ = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * 3 := tsum_congr fun k => by
            refine congrArg₂ (· * ·) rfl ((pch_one (G := rootlessSkeleton) (R := none) rly k (S := some k) rfl).trans ?_)
            rw [rly_s]; norm_num
      _ = 3 := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_inv_two_pow_add_one, one_mul]
      _ ≤ 4 := by norm_num
  | some 0 =>
    calc _ = ∑' _ : Fin 1, (1 : ℝ≥0∞) * 1 := tsum_congr fun k => congrArg₂ (· * ·) rfl (pch_zero (G := rootlessSkeleton) (R := some 0) rly k rfl)
      _ ≤ 2 := by simp
  | some (n + 1) =>
    calc _ ≤ ∑' p : Fin 2, (2⁻¹ : ℝ≥0∞) * (![1, 3] : Fin 2 → ℝ≥0∞) p := ENNReal.tsum_le_tsum fun p => by
            refine mul_le_mul' (le_of_eq rfl) ?_
            rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) p with h | h
            · rw [h]; exact (pch_zero (G := rootlessSkeleton) rly (R := some (n + 1)) (show Fin 2 from 0) rfl).le
            · rw [h]; refine (pch_one (G := rootlessSkeleton) rly (R := some (n + 1)) (S := some n) (show Fin 2 from 1) rfl).le.trans ?_
              rw [rly_s]; norm_num
      _ = 2 := by
            rw [tsum_fintype, Fin.sum_univ_two]
            change (2⁻¹ : ℝ≥0∞) * 1 + 2⁻¹ * 3 = 2
            rw [← mul_add, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
            norm_num
      _ ≤ 2 := le_rfl
open CountableSkeleton CountableSkeleton.RootlessFlowWitness in
def rlx : Option ℕ → ℝ≥0∞ := rootlessSkeleton.expectedCharge rootlessSkeleton.unitCharge rootlessLaw.rows
theorem rlx_top (R : Option ℕ) : rlx R ≠ ⊤ := ne_top_of_le_ne_top (by unfold rly; split_ifs <;> norm_num) (rl_le R)
open CountableSkeleton CountableSkeleton.RootlessFlowWitness in
theorem rlx_sol : rootlessSkeleton.IsCountSystemSolution rootlessSkeleton.unitCharge
    (fun R p => rootlessSkeleton.treeLawVisitation rootlessLaw.rows none R * rootlessLaw.rows R p) rlx := by
  refine (isCountSystemSolution_expectedUses_iff _ (fun R => ?_) (fun R => ?_) _).2 (expectedCharge_eq _ _)
  · rw [treeLawVisitation_rootlessLaw]; exact (visitFn_pos R).ne'
  · rw [treeLawVisitation_rootlessLaw]; exact visitFn_ne_top R
theorem rl_zero : (CountableSkeleton.RootlessFlowWitness.rootlessSkeleton.meanMatrix CountableSkeleton.RootlessFlowWitness.rootlessLaw.rows).IsHarmonic 0 := by
  first
  | (funext R; simp [NonnegKernel.smul_apply])
  | (intro R; simp [NonnegKernel.smul_apply])
theorem split_path : CountableSkeleton.ProductionPathNotNecessaryWitness.splitPassChain.IsProductionPath id (fun _ => some true) := fun n => by
  simp
theorem supp {t : Fin 5 → Fin 5 → ℝ≥0∞} {a b c d e : Prop} (H : a ∧ b ∧ c ∧ d ∧ t 0 3 = ENNReal.ofReal (3/7) ∧ e) : t 0 3 ≠ 0 := by
  rw [H.2.2.2.2.1]; simp
abbrev tS := CountableSkeleton.LeastFixedPointWitness.terminalSkeleton
theorem tS_prod : tS.Productive := fun _ => .step (show tS.Production () from (0 : ℕ)) fun S hS => absurd rfl hS
def tmP : ∀ R, tS.Production R → ℝ≥0∞ := tS.pricingOutput tS.unitCharge (A5.sp tS) (tS.chargedLfp tS.unitCharge (A5.sp tS))
theorem tmP_e : tS.extinctionVector tmP () = 1 :=
  congrFun (CountableSkeleton.safe_pricing_finishing_of_hasChargeFloor tS_prod (A5.sp_h tS) tS.hasChargeFloor_unitCharge).2.2.2.2 ()
open CountableSkeleton CountableSkeleton.HeavyTerminalProductionsWitness in
theorem hc_prod : (choiceChain natProductionEnumeration).Productive := fun r => .step none fun S hS => absurd rfl hS
open CountableSkeleton CountableSkeleton.HeavyTerminalProductionsWitness in
def hcX : natProductionEnumeration.ChainRule → ℝ≥0∞ := (choiceChain natProductionEnumeration).chargedLfp passChainCharge (A5.sp _)
open CountableSkeleton CountableSkeleton.HeavyTerminalProductionsWitness in
theorem hcX_h : (choiceChain natProductionEnumeration).IsSolvedCharge passChainCharge (A5.sp _) hcX :=
  isSolvedCharge_chargedLfp_of_hasChargeFloor hc_prod (A5.sp_h _) passChain_expectedCharge_eq_top.2.2.2.1
theorem enc_fin (N : ℕ) : {R : ℕ × ℕ × ℕ | Encodable.encode R ≤ N}.Finite :=
  Set.Finite.preimage (Encodable.encode_injective.injOn) (Set.finite_Iic N)
def tl : ∀ R, CountableSkeleton.RankDecreasingFloorWitness.twoLevels.Production R → ℝ≥0∞ := fun _ (k : ℕ) => 3 * 4⁻¹ ^ (k + 1)
theorem i4 : (1 - 4⁻¹ : ℝ≥0∞) = 3 * 4⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_sub_of_le (by simp) (by finiteness)]
  norm_num
theorem tl_h : CountableSkeleton.RankDecreasingFloorWitness.twoLevels.IsShareProfile tl := by
  refine ⟨fun R k => ⟨?_, ?_⟩, fun R => ?_⟩
  · exact ENNReal.mul_pos (by norm_num) (ENNReal.pow_pos (by simp) _).ne'
  · exact ENNReal.mul_ne_top (by norm_num) (by finiteness)
  · change ∑' k : ℕ, (3 : ℝ≥0∞) * 4⁻¹ ^ (k + 1) = 1
    simp_rw [pow_succ, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_right_comm, i4]
    exact ENNReal.mul_inv_cancel (by simp) (by finiteness)
theorem tl_f : CountableSkeleton.RankDecreasingFloorWitness.twoLevels.HasPositiveRuleFloor CountableSkeleton.RankDecreasingFloorWitness.charge tl := fun R => by
  have h0 : ∀ k : ℕ, tl R k / (CountableSkeleton.RankDecreasingFloorWitness.charge R k : ℝ≥0∞) ≤ 3 * 2⁻¹ ^ (k + 1) := fun k => by
    have h1 : (4⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
    have h3 : (2⁻¹ : ℝ≥0∞) ^ k ≤ CountableSkeleton.RankDecreasingFloorWitness.charge R k := by
      cases R
      · change (2⁻¹ : ℝ≥0∞) ^ k ≤ ((2⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)
        rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero]; exact le_rfl
      · simp only [CountableSkeleton.RankDecreasingFloorWitness.charge, if_true, ENNReal.coe_one]
        exact pow_le_one₀ zero_le (by simp)
    calc tl R k / (CountableSkeleton.RankDecreasingFloorWitness.charge R k : ℝ≥0∞) ≤ tl R k / 2⁻¹ ^ k := ENNReal.div_le_div_left h3 _
      _ ≤ _ := by
        refine ENNReal.div_le_of_le_mul ?_
        change (3 : ℝ≥0∞) * 4⁻¹ ^ (k + 1) ≤ _
        rw [h1, mul_pow, ← mul_assoc]
        exact mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le (by simp) (Nat.le_succ k))
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h0)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_inv_two_pow_add_one]; norm_num
theorem ss_refl : RecursiveMarkovChain.TwoLoopsWitness.loop.SameSteps RecursiveMarkovChain.TwoLoopsWitness.loop :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩
open RecursiveMarkovChain.TwoOutletWitness in
theorem ret3 : ∃ p : chain.outcomeSkeleton.Production (chain.pair 1 none), p.1 = some 3 := by
  refine ⟨⟨some 3, ?_⟩, rfl⟩
  have h : (chain.pair 1 none).1.1 = 1 := RecursiveMarkovChain.pair_fst _ _
  rw [h]; exact mem_outlets_three _
theorem vne {V : Nat.Partrec.Code → Set Bool} {q : Prop} (H : (∀ c, (V c).Finite ∧ (V c).Nonempty) ∧ q) (c : Nat.Partrec.Code) : (V c).Nonempty := (H.1 c).2
theorem slQ_le : slQ 0 1 ≤ slQ 0 0 := by norm_num [slQ, r2]
def cmP : ℕ → cm.ProdFun := fun n => r2 (1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2))
theorem cm01 (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
theorem cmP_p (n : ℕ) : cm.IsProperLaw (cmP n) := cm_p (cm01 n).1.le (cm01 n).2.le (by linarith [(cm01 n).2]) (by linarith [(cm01 n).1])
theorem cmP_q (n : ℕ) : cm.IsPositiveLaw (cmP n) := r2_pos (cm01 n).1 (cm01 n).2 (by linarith [(cm01 n).2]) (by linarith [(cm01 n).1])
theorem cm_t : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
theorem cmP_0 : Tendsto (fun n => cmP n 0 0) atTop (𝓝 0) := cm_t.congr fun n => (r2_00 _ _).symm
theorem cmP_1 : Tendsto (fun n => cmP n 1 0) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub cm_t
  rw [sub_zero] at h
  exact h.congr fun n => (r2_10 _ _).symm
theorem pool_top : ps.SolvesAllExitExport (fun _ _ => 1) (fun _ => ⊤) := fun n _ => by
  unfold CountableSkeleton.allExitExport
  have h1 : ps.walkCount (fun _ _ => 1) (fun _ => ⊤) n = ⊤ := by
    refine top_le_iff.1 (le_trans ?_ (ENNReal.le_tsum (true : Bool)))
    simp [CountableSkeleton.exportBelow]
  rw [h1]; simp
theorem tw_prod : CountableSkeleton.TwoRayWalkWitness.twoRayWalk.Productive := fun n =>
  .step (show CountableSkeleton.TwoRayWalkWitness.twoRayWalk.Production n from (0 : Fin 3)) fun S hS => absurd (by
    simp [CountableSkeleton.TwoRayWalkWitness.shifts, Finsupp.equivMapDomain_apply]) hS

end
end HY.Store.A6

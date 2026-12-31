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
/- StoreD1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.D1
noncomputable section

theorem cmm : boomC.meanMatrix critLaw.rows = 1 := by
  funext R S
  have e : ∀ p, critLaw.rows R p = 2⁻¹ := fun p => by
    change ENNReal.ofReal (critRows R p) = _
    rw [B8.cr_h, one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [CountableSkeleton.meanMatrix_apply]
  simp only [e]
  refine (tsum_fintype (α := ℝ≥0∞) (β := Fin 2) _).trans ((Fin.sum_univ_two (M := ℝ≥0∞) _).trans ?_)
  rw [show boomC.mult R (0 : Fin 2) S = 2 from rfl, show boomC.mult R (1 : Fin 2) S = 0 from rfl, show (1 : NonnegKernel Unit) R S = 1 from NonnegKernel.one_apply_self _]
  simp [ENNReal.inv_mul_cancel]
theorem cpow (n : ℕ) (R S : Unit) : (boomC.meanMatrix critLaw.rows ^ n) R S = 1 := by
  rw [cmm, one_pow]; exact NonnegKernel.one_apply_self _
theorem cloc (R : Unit) : boomC.localRate critLaw.rows R = 1 := by
  unfold CountableSkeleton.localRate NonnegKernel.convergenceNorm
  simp [cpow]
theorem c1s (f : Unit → ℝ≥0∞) : boomC.meanMatrix critLaw.rows • f = f := by rw [cmm, one_smul]
def cPv : (boomC.meanMatrix critLaw.rows).BoundedPerronVector := ⟨1, 1, by rw [c1s, one_smul], ⟨1, one_pos, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩
theorem clb (R : Unit) : boomC.IsLightBlock critLaw.rows R :=
  cPv.hasTabooGap (n := 1) (c := 1) ENNReal.one_ne_top one_ne_zero one_ne_zero fun i => (cpow 1 i R).ge
theorem cde : (boomC.meanMatrix critLaw.rows).IsDoeblin 1 1 (PMF.pure ()) := ⟨le_rfl, one_pos, fun i j => by rw [cpow]; simp⟩
theorem crr : (boomC.meanMatrix critLaw.rows).toMatrix.realRadius = 1 := by
  have h : (boomC.meanMatrix critLaw.rows).toMatrix = branchOrHalt.meanMatrix critRows :=
    Skeleton.toMatrix_meanMatrix_toCountableSkeleton critRows_proper.1
  rw [h, show critRows = boomRows (1/2) from rfl, boom_radius (by norm_num)]; norm_num
theorem amm {a : ℝ} (h : branchOrHalt.IsProperLaw (boomRows a)) (ha : 0 ≤ a) (i j : Unit) :
    boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows i j = ENNReal.ofReal (2 * a) := by
  have e : boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows = _ := Skeleton.meanMatrix_toCountableSkeleton h.1
  rw [e, NonnegKernel.ofMatrix_apply, boom_mean_apply]
theorem ams {a : ℝ} (h : branchOrHalt.IsProperLaw (boomRows a)) (ha : 0 ≤ a) (f : Unit → ℝ≥0∞) :
    boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows • f = ENNReal.ofReal (2 * a) • f := by
  refine funext fun R => ?_
  rw [NonnegKernel.smul_apply, tsum_fintype]
  exact (Fintype.sum_unique _).trans (by rw [amm h ha]; rfl)
theorem amt {a : ℝ} (h : branchOrHalt.IsProperLaw (boomRows a)) (ha : 0 ≤ a) (f : Unit → ℝ≥0∞) :
    (boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows).transpose • f = ENNReal.ofReal (2 * a) • f := by
  refine funext fun R => ?_
  rw [NonnegKernel.smul_apply, tsum_fintype]
  refine (Fintype.sum_unique _).trans ?_
  change boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows () R * f () = _
  rw [amm h ha]; rfl
def sPv : (boomC.meanMatrix subLaw.rows).BoundedPerronVector := ⟨ENNReal.ofReal (2 * (1/4)), 1, ams subRows_proper (by norm_num) _, ⟨1, one_pos, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩
theorem sP1 : sPv.radius < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
theorem sP0 : sPv.radius ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
theorem sde : (boomC.meanMatrix subLaw.rows).IsDoeblin 1 sPv.radius (PMF.pure ()) := ⟨le_rfl, pos_iff_ne_zero.2 sP0, fun i j => by
  rw [pow_one]; refine le_trans (le_of_eq ?_) (amm subRows_proper (by norm_num) i j).ge
  simp [sPv]⟩
/-! the critical law at shares (3/2, 1/2), charge one: solved charge one -/
def mc : ∀ R, boomC.Production R → ℝ≥0∞ := fun _ (p : Fin 2) => if p = 0 then 3 * 2⁻¹ else 2⁻¹
theorem pc (x : Unit → ℝ≥0∞) : boomC.prodCharge boomCCharge x (R := ()) (0 : Fin 2) = 1 + 2 * x () ∧
    boomC.prodCharge boomCCharge x (R := ()) (1 : Fin 2) = 1 := by
  have key : ∀ p : Fin 2, ∑ S ∈ (boomC.mult () p).support, ((boomC.mult () p S : ℕ) : ℝ≥0∞) * x S = ((boomC.mult () p () : ℕ) : ℝ≥0∞) * x () := by
    intro p
    rw [Finset.sum_subset (Finset.subset_univ _) (fun S _ h => by rw [Finsupp.notMem_support_iff.1 h, Nat.cast_zero, zero_mul])]
    simp
  constructor <;> unfold CountableSkeleton.prodCharge <;> rw [key]
  · rw [show boomC.mult () (0 : Fin 2) () = 2 from rfl]; simp [boomCCharge]
  · rw [show boomC.mult () (1 : Fin 2) () = 0 from rfl]; simp [boomCCharge]
theorem mc_fix : boomC.chargedPhiAtShares boomCCharge mc (fun _ => 1) = fun _ => 1 := by
  funext R
  change (∑' p : Fin 2, mc R p / boomC.prodCharge boomCCharge (fun _ => 1) (R := R) p)⁻¹ = 1
  refine ENNReal.inv_eq_one.2 ((tsum_fintype (α := ℝ≥0∞) (β := Fin 2) _).trans ((Fin.sum_univ_two (M := ℝ≥0∞) _).trans ?_))
  rw [(pc _).1, (pc _).2]
  change 3 * 2⁻¹ / (1 + 2 * 1) + 2⁻¹ / 1 = (1 : ℝ≥0∞)
  rw [mul_one, show (1 : ℝ≥0∞) + 2 = 3 by norm_num, div_one, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, ENNReal.inv_two_add_inv_two]
theorem mc_sh : boomC.IsUnnormalizedShares mc := fun R (p : Fin 2) => by
  change 0 < (if p = 0 then _ else _) ∧ (if p = 0 then _ else _) ≠ (⊤ : ℝ≥0∞)
  split <;> constructor <;> simp [ENNReal.mul_eq_top, pos_iff_ne_zero]
theorem mc_solved : boomC.IsSolvedCharge boomCCharge mc (fun _ => 1) :=
  ⟨fun _ => one_pos, fun _ => ENNReal.one_ne_top, mc_fix⟩
theorem mc_lfp : boomC.chargedLfp boomCCharge mc = fun _ => 1 :=
  (mc_solved.eq_chargedLfp_of_refsBoundedBy boomC_refs_two ⟨1, one_pos, fun _ _ => le_rfl⟩ (C := 1) (fun _ _ => le_rfl) (by simp)).symm
theorem mc_chart : boomC.chart boomCCharge mc = critLaw.rows := by
  funext R (p : Fin 2)
  have e : critLaw.rows R p = 2⁻¹ := by
    change ENNReal.ofReal (critRows R p) = _
    rw [B8.cr_h, one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [e]
  change mc R p * boomC.chargedLfp boomCCharge mc R / boomC.prodCharge boomCCharge (boomC.chargedLfp boomCCharge mc) (R := R) p = 2⁻¹
  rw [mc_lfp, mul_one]
  obtain rfl : R = () := rfl
  have h0 : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
  have h01 : p = 0 ∨ p = 1 := h0 p
  rcases h01 with rfl | rfl
  · rw [(pc _).1]; change 3 * 2⁻¹ / (1 + 2 * 1) = (2⁻¹ : ℝ≥0∞)
    rw [mul_one, show (1 : ℝ≥0∞) + 2 = 3 by norm_num, ENNReal.div_eq_inv_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · rw [(pc _).2]; change 2⁻¹ / 1 = (2⁻¹ : ℝ≥0∞); rw [div_one]
theorem boomC_fl (m : ∀ R, boomC.Production R → ℝ≥0∞) (h : ∀ R p, m R p ≠ ⊤) : boomC.HasPositiveRuleFloor boomCCharge m := fun R => by
  refine ne_of_eq_of_ne (tsum_fintype (α := ℝ≥0∞) (β := Fin 2) _) (ENNReal.sum_ne_top.2 fun p _ => ?_)
  refine ne_of_eq_of_ne ?_ (h R p)
  change m R p / ((1 : ℝ≥0) : ℝ≥0∞) = _
  rw [ENNReal.coe_one, div_one]
/-! three stopping productions at two rules -/
def K3 : CountableSkeleton Bool where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0
def kg : ∀ R, K3.Production R → ℝ≥0 := fun _ (p : Fin 3) => (p : ℕ) + 1
def km : ∀ R, K3.Production R → ℝ≥0∞ := fun _ _ => 3⁻¹
def kA : ∀ R, K3.Production R → ℝ≥0∞ := fun R (p : Fin 3) => if R = true then ![3⁻¹ + 6⁻¹, 3⁻¹ - 6⁻¹, 3⁻¹] p else 3⁻¹
def kB : ∀ R, K3.Production R → ℝ≥0∞ := fun R (p : Fin 3) => if R = true then ![3⁻¹ - 6⁻¹, 3⁻¹ + 6⁻¹, 3⁻¹] p else 3⁻¹
theorem k_pc (x : Bool → ℝ≥0∞) {R : Bool} (p : K3.Production R) : K3.prodCharge kg x p = (kg R p : ℝ≥0∞) := by
  unfold CountableSkeleton.prodCharge
  rw [show K3.mult R p = 0 from rfl]; simp
theorem k_phi (m : ∀ R, K3.Production R → ℝ≥0∞) (x : Bool → ℝ≥0∞) :
    K3.chargedPhiAtShares kg m x = fun R => (∑' p, m R p / (kg R p : ℝ≥0∞))⁻¹ := by
  funext R
  change (∑' p, m R p / K3.prodCharge kg x p)⁻¹ = _
  simp only [k_pc]
theorem k_lfp (m : ∀ R, K3.Production R → ℝ≥0∞) : K3.chargedLfp kg m = fun R => (∑' p, m R p / (kg R p : ℝ≥0∞))⁻¹ := by
  have h : K3.chargedPhiAtShares kg m (K3.chargedLfp kg m) = K3.chargedLfp kg m := OrderHom.map_lfp _
  rw [← h, k_phi]
theorem s3 {R : Bool} (f : Fin 3 → ℝ≥0∞) : (∑' p : K3.Production R, f p) = f 0 + f 1 + f 2 := by
  change (∑' p : Fin 3, f p) = _
  rw [tsum_fintype, Fin.sum_univ_three]
theorem k_sum (m : ∀ R, K3.Production R → ℝ≥0∞) (R : Bool) :
    ∑' p, m R p / (kg R p : ℝ≥0∞) = m R (0 : Fin 3) / 1 + m R (1 : Fin 3) / 2 + m R (2 : Fin 3) / 3 := by
  refine (s3 (R := R) fun p => m R p / (kg R p : ℝ≥0∞)).trans ?_
  have h1 : ((kg R (1 : Fin 3) : ℝ≥0) : ℝ≥0∞) = 2 := by
    change ((((1 : ℕ) : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) = 2; norm_num
  have h2 : ((kg R (2 : Fin 3) : ℝ≥0) : ℝ≥0∞) = 3 := by
    change ((((2 : ℕ) : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) = 3; norm_num
  have h0 : ((kg R (0 : Fin 3) : ℝ≥0) : ℝ≥0∞) = 1 := by
    change ((((0 : ℕ) : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) = 1; norm_num
  rw [h0, h1, h2]
theorem kg1 (R : Bool) (p : K3.Production R) : (1 : ℝ≥0) ≤ kg R p := le_add_self
theorem kg3 (R : Bool) (p : K3.Production R) : (kg R p : ℝ≥0∞) ≤ 3 := by
  have h : kg R p ≤ 3 := by
    have : (p : Fin 3).val ≤ 2 := Nat.le_of_lt_succ (p : Fin 3).isLt
    change (((p : Fin 3).val : ℝ≥0) + 1) ≤ 3
    calc (((p : Fin 3).val : ℝ≥0) + 1) ≤ 2 + 1 := by gcongr; exact_mod_cast this
      _ = 3 := by norm_num
  exact_mod_cast h
theorem k_fin (m : ∀ R, K3.Production R → ℝ≥0∞) (h : ∀ R p, m R p ≠ ⊤) : K3.HasPositiveRuleFloor kg m := fun R => by
  change (∑' p : Fin 3, m R p / (kg R p : ℝ≥0∞)) ≠ ⊤
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun p _ => ?_
  exact ENNReal.div_ne_top (h R p) (by exact_mod_cast (lt_of_lt_of_le one_pos (kg1 R p)).ne')
theorem k_profile_bounds (m : ∀ R, K3.Production R → ℝ≥0∞) (h : ∀ R, ∑' p, m R p = 1) (R : Bool) :
    1 ≤ K3.chargedLfp kg m R ∧ K3.chargedLfp kg m R ≤ 3 := by
  rw [k_lfp]
  constructor
  · refine ENNReal.one_le_inv.2 ((ENNReal.tsum_le_tsum fun p => ?_).trans (h R).le)
    refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
    exact_mod_cast kg1 R p
  · have : (3 : ℝ≥0∞)⁻¹ ≤ ∑' p, m R p / (kg R p : ℝ≥0∞) := by
      have e : (3 : ℝ≥0∞)⁻¹ = ∑' p, m R p / 3 := by
        simp only [ENNReal.div_eq_inv_mul]; rw [ENNReal.tsum_mul_left, h R, mul_one]
      rw [e]; exact ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_left (kg3 R p) _
    exact (ENNReal.inv_le_inv.2 this).trans_eq (inv_inv _)
theorem third3 : (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 1 := by
  have : (3 : ℝ≥0∞) * 3⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [← this]; ring
theorem six3 : (6 : ℝ≥0∞)⁻¹ < 3⁻¹ := ENNReal.inv_lt_inv.2 (by norm_num)
theorem km_sum (R : Bool) : ∑' p, km R p = 1 := by
  refine (s3 (R := R) (km R)).trans ?_; exact third3
theorem swap3 : (3 : ℝ≥0∞)⁻¹ + 6⁻¹ + (3⁻¹ - 6⁻¹) + 3⁻¹ = 1 := by
  rw [add_assoc (3 : ℝ≥0∞)⁻¹ 6⁻¹, add_tsub_cancel_of_le six3.le, third3]
theorem kA_sum (R : Bool) : ∑' p, kA R p = 1 := by
  refine (s3 (R := R) (kA R)).trans ?_
  cases R
  · exact third3
  · exact swap3
theorem kB_sum (R : Bool) : ∑' p, kB R p = 1 := by
  refine (s3 (R := R) (kB R)).trans ?_
  cases R
  · exact third3
  · change (3⁻¹ - 6⁻¹) + (3⁻¹ + 6⁻¹) + (3 : ℝ≥0∞)⁻¹ = 1
    rw [add_comm (3⁻¹ - 6⁻¹ : ℝ≥0∞)]; exact swap3
theorem km_sh : K3.IsUnnormalizedShares km := fun _ _ => by
  change 0 < (3 : ℝ≥0∞)⁻¹ ∧ (3 : ℝ≥0∞)⁻¹ ≠ ⊤
  simp
theorem km_prof : K3.IsShareProfile km := ⟨km_sh, km_sum⟩
theorem tA : CountableSkeleton.IsShareTransfer km kA (R := true) (0 : Fin 3) (1 : Fin 3) 6⁻¹ where
  ne := by change (0 : Fin 3) ≠ 1; decide
  pos := ENNReal.inv_pos.2 (by norm_num)
  lt_giver := six3
  receiver := rfl
  giver := rfl
  row_eq T hT r := by
    change (if T = true then _ else _) = _
    rw [if_neg hT]; rfl
  rival_eq r h0 h1 := by
    have H : ∀ r : Fin 3, r ≠ 0 → r ≠ 1 → kA true r = km true r := fun r h0 h1 => by
      have e : ∀ r : Fin 3, r ≠ 0 → r ≠ 1 → r = 2 := by decide
      rw [e r h0 h1]; rfl
    exact H r h0 h1
theorem tB : CountableSkeleton.IsShareTransfer km kB (R := true) (1 : Fin 3) (0 : Fin 3) 6⁻¹ where
  ne := by change (1 : Fin 3) ≠ 0; decide
  pos := ENNReal.inv_pos.2 (by norm_num)
  lt_giver := six3
  receiver := rfl
  giver := rfl
  row_eq T hT r := by
    change (if T = true then _ else _) = _
    rw [if_neg hT]; rfl
  rival_eq r h0 h1 := by
    have H : ∀ r : Fin 3, r ≠ 1 → r ≠ 0 → kB true r = km true r := fun r h0 h1 => by
      have e : ∀ r : Fin 3, r ≠ 1 → r ≠ 0 → r = 2 := by decide
      rw [e r h0 h1]; rfl
    exact H r h0 h1
theorem k_solved (m : ∀ R, K3.Production R → ℝ≥0∞) (h : ∀ R, ∑' p, m R p = 1) :
    K3.IsSolvedCharge kg m (K3.chargedLfp kg m) :=
  ⟨fun R => lt_of_lt_of_le one_pos (k_profile_bounds m h R).1,
    fun R => ne_top_of_le_ne_top (by norm_num) (k_profile_bounds m h R).2, OrderHom.map_lfp _⟩
theorem k_lt (R : Bool) (x : Bool → ℝ≥0∞) : K3.prodCharge kg x (R := R) (0 : Fin 3) < K3.prodCharge kg x (R := R) (1 : Fin 3) := by
  refine lt_of_eq_of_lt (k_pc x _) (lt_of_lt_of_eq ?_ (k_pc x _).symm)
  have : kg R (0 : Fin 3) < kg R (1 : Fin 3) := by
    change (((0 : ℕ) : ℝ≥0) + 1) < ((1 : ℕ) : ℝ≥0) + 1; norm_num
  exact_mod_cast this
theorem k_margin : 0 < K3.tangentMargin kg km (K3.chargedLfp kg km) := by
  refine lt_of_lt_of_le one_pos (le_iInf fun R => le_of_eq ?_)
  have hs := k_solved km km_sum
  have e : ∀ p : K3.Production R, K3.pricingOutput kg km (K3.chargedLfp kg km) R p * kg R p / K3.prodCharge kg (K3.chargedLfp kg km) p
      = K3.pricingOutput kg km (K3.chargedLfp kg km) R p := fun p => by
    rw [k_pc]
    refine ENNReal.mul_div_cancel_right ?_ ENNReal.coe_ne_top
    exact_mod_cast (lt_of_lt_of_le one_pos (kg1 R p)).ne'
  simp only [e]
  have f : ∀ p : K3.Production R, K3.pricingOutput kg km (K3.chargedLfp kg km) R p = K3.chargedLfp kg km R * (km R p / (kg R p : ℝ≥0∞)) := fun p => by
    change km R p * K3.chargedLfp kg km R / K3.prodCharge kg (K3.chargedLfp kg km) p = _
    rw [k_pc, mul_comm, mul_div_assoc]
  rw [tsum_congr f]
  rw [ENNReal.tsum_mul_left]
  have g : K3.chargedLfp kg km R = (∑' p, km R p / (kg R p : ℝ≥0∞))⁻¹ := congrFun (k_lfp km) R
  rw [g]
  refine (ENNReal.inv_mul_cancel ?_ (k_fin km (fun _ _ => (km_sh _ _).2) R)).symm
  intro h
  have := (k_profile_bounds km km_sum R).2
  rw [g, h, ENNReal.inv_zero] at this
  exact absurd (top_le_iff.1 this) (by norm_num)
theorem k_quarter (R : Bool) : 4⁻¹ * K3.chargedLfp kg km R ≤ K3.chargedLfp kg kA R := by
  refine le_trans ?_ (k_profile_bounds kA kA_sum R).1
  refine (mul_le_mul_right (k_profile_bounds km km_sum R).2 _).trans ?_
  refine (mul_le_mul_left (ENNReal.inv_le_inv.2 (show (3 : ℝ≥0∞) ≤ 4 by norm_num)) _).trans_eq ?_
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
theorem k_floor : K3.HasChargeFloor kg := ⟨1, one_pos, kg1⟩
theorem k_bdd : km ∈ K3.boundedChargeProfiles kg :=
  ⟨km_prof, lt_of_le_of_lt (iSup_le fun R => (k_profile_bounds km km_sum R).2) (by norm_num)⟩
theorem k_top (m : ∀ R, K3.Production R → ℝ≥0∞) (h : ∀ R, ∑' p, m R p = 1) (R : Bool) : K3.chargedLfp kg m R ≠ ⊤ :=
  ne_top_of_le_ne_top (by norm_num) (k_profile_bounds m h R).2
theorem k_prod : K3.Productive := fun _ => .step (0 : Fin 3) fun _ h => absurd rfl h
/-! lumping by the identity on one rule -/
theorem lm {a : ℝ} (h : branchOrHalt.IsProperLaw (boomRows a)) (ha : 0 ≤ a) :
    (boomC.lumpedMeanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows id).toMatrix = Matrix.of fun _ _ => 2 * a := by
  ext i j
  have e : boomC.lumpedMeanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows id i j =
      boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows i j := by
    unfold CountableSkeleton.lumpedMeanMatrix CountableSkeleton.classCountMean
    rw [dif_pos ⟨i, rfl⟩, CountableSkeleton.meanMatrix_apply]
    generalize (_ : ∃ R, id R = i).choose = R
    obtain rfl : R = i := rfl
    simp [Finsupp.mapDomain_id]
  rw [NonnegKernel.toMatrix_apply, e, amm h ha, ENNReal.toReal_ofReal (by linarith)]
  rfl
def uPv : (boomC.meanMatrix superLaw.rows).BoundedPerronVector := ⟨ENNReal.ofReal (2 * (3/4)), 1, ams superRows_proper (by norm_num) _, ⟨1, one_pos, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩
theorem uP1 : 1 < uPv.radius := ENNReal.one_lt_ofReal.2 (by norm_num)
theorem upw (n : ℕ) (R S : Unit) : (boomC.meanMatrix superLaw.rows ^ n) R S = uPv.radius ^ n := by
  induction n generalizing R S with
  | zero => rw [pow_zero, pow_zero]; exact NonnegKernel.one_apply_self _
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_fintype]
    refine (Fintype.sum_unique _).trans ?_
    rw [ih]; exact (congrArg _ (amm superRows_proper (by norm_num) _ _)).trans (pow_succ _ _).symm
theorem uloc (R : Unit) : 1 < boomC.localRate superLaw.rows R := by
  refine uP1.trans_le ?_
  unfold CountableSkeleton.localRate NonnegKernel.convergenceNorm
  simp only [upw]
  refine le_limsup_of_frequently_le ?_ 
  refine (eventually_ne_atTop 0).frequently.mono fun n hn => ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 hn), ENNReal.rpow_one]
theorem hrow (R : Unit) (p : haltK.Production R) : haltKLaw.rows R p = 1 := by
  have h := haltKLaw.tsum_rows R
  rwa [tsum_eq_single p fun q hq => absurd (Subsingleton.elim (α := Unit) q p) hq] at h
theorem hm0' (R : Unit) (p : haltK.Production R) : haltK.mult R p = 0 := Finsupp.ext fun _ => rfl
theorem hpc1 (x : Unit → ℝ≥0∞) {R : Unit} (p : haltK.Production R) : haltK.prodCharge haltKCharge x p = 1 := by
  unfold CountableSkeleton.prodCharge
  rw [hm0']; simp [haltKCharge]
theorem hlfp : haltK.chargedLfp haltKCharge haltKShares = fun _ => 1 := by
  have h : haltK.chargedPhiAtShares haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares)
      = haltK.chargedLfp haltKCharge haltKShares := OrderHom.map_lfp _
  rw [← h]; funext R
  change (∑' p : haltK.Production R, haltKShares R p / haltK.prodCharge haltKCharge _ p)⁻¹ = 1
  rw [tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq, hpc1]
  simp [haltKShares]
theorem hsolved1 : haltK.IsSolvedCharge haltKCharge haltKShares (fun _ => 1) := hlfp ▸ haltK_lfp
theorem hchart : haltK.chart haltKCharge haltKShares = haltKLaw.rows := by
  funext R p
  change haltKShares R p * haltK.chargedLfp haltKCharge haltKShares R / haltK.prodCharge haltKCharge _ p = _
  rw [hpc1, hrow, hlfp]; simp [haltKShares]
theorem hmm0 : haltK.meanMatrix haltKLaw.rows = 0 := by
  funext R S
  rw [CountableSkeleton.meanMatrix_apply]
  simp [hm0']
theorem hext : haltK.extinctionVector haltKLaw.rows () = 1 := by
  rw [← haltK.generatingMap_extinctionVector]
  change (∑' p : haltK.Production (), haltKLaw.rows () p * (haltK.mult () p).prod fun S k => haltK.extinctionVector haltKLaw.rows S ^ k) = 1
  refine (tsum_congr fun p => ?_).trans (haltKLaw.tsum_rows ())
  rw [hm0', Finsupp.prod_zero_index, mul_one]
theorem crit_ns : ¬ boomC.IsSafeLaw critLaw := fun h => h.2 () (by
  unfold CountableSkeleton.expectedSize NonnegKernel.potential
  simp [cmm])
/-! one rule, productions with 0, 1 and 2 references, each with probability 1/3 -/
def B3 : CountableSkeleton Unit where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ p := Finsupp.single () (p : Fin 3).val
def b3 : B3.ProperLaw := ⟨fun _ => (PMF.uniformOfFintype (Fin 3) : PMF (Fin 3))⟩
theorem b3r (R : Unit) (p : B3.Production R) : b3.rows R p = 3⁻¹ := by
  change (PMF.uniformOfFintype (Fin 3)) (show Fin 3 from p) = 3⁻¹
  rw [PMF.uniformOfFintype_apply]; simp
theorem b3s {R : Unit} (f : Fin 3 → ℝ≥0∞) : (∑' p : B3.Production R, f p) = f 0 + f 1 + f 2 := by
  change (∑' p : Fin 3, f p) = _
  rw [tsum_fintype, Fin.sum_univ_three]
theorem b3mm : B3.meanMatrix b3.rows = 1 := by
  funext R S
  rw [CountableSkeleton.meanMatrix_apply, show (1 : NonnegKernel Unit) R S = 1 from NonnegKernel.one_apply_self _]
  simp only [b3r]
  obtain rfl : S = () := rfl
  refine (b3s (R := R) fun p => 3⁻¹ * ((Finsupp.single () (p : ℕ) : Unit →₀ ℕ) () : ℝ≥0∞)).trans ?_
  simp only [Finsupp.single_eq_same]
  change 3⁻¹ * ((0 : ℕ) : ℝ≥0∞) + 3⁻¹ * ((1 : ℕ) : ℝ≥0∞) + 3⁻¹ * ((2 : ℕ) : ℝ≥0∞) = 1
  rw [Nat.cast_zero, Nat.cast_one, Nat.cast_two, mul_zero, zero_add, ← mul_add, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
theorem b3fin : B3.HasFiniteProductions := fun _ => show Finite (Fin 3) from inferInstance
theorem b3lm : (B3.lumpedMeanMatrix b3.rows id).toMatrix = Matrix.of fun _ _ => (1 : ℝ) := by
  ext i j
  have e : B3.lumpedMeanMatrix b3.rows id i j = B3.meanMatrix b3.rows i j := by
    unfold CountableSkeleton.lumpedMeanMatrix CountableSkeleton.classCountMean
    rw [dif_pos ⟨i, rfl⟩, CountableSkeleton.meanMatrix_apply]
    generalize (_ : ∃ R, id R = i).choose = R
    obtain rfl : R = i := rfl
    simp [Finsupp.mapDomain_id]
  rw [NonnegKernel.toMatrix_apply, e, b3mm, show (1 : NonnegKernel Unit) i j = 1 from NonnegKernel.one_apply_self _]
  rfl
/-! the one-by-one real matrix with entry `c` -/
theorem mV (c : ℝ) : (Matrix.of fun _ _ : Unit => c).mulVec (fun _ => (1 : ℝ)) = c • fun _ => (1 : ℝ) := by
  funext i; simp [Matrix.mulVec, dotProduct]
theorem vM (c : ℝ) : Matrix.vecMul (fun _ => (1 : ℝ)) (Matrix.of fun _ _ : Unit => c) = c • fun _ => (1 : ℝ) := by
  funext i; simp [Matrix.vecMul, dotProduct]
theorem mP {c : ℝ} (h : 0 < c) : (Matrix.of fun _ _ : Unit => c).IsPrimitive :=
  ⟨fun _ _ => h.le, 1, one_pos, fun i j => by simpa using h⟩
theorem mI {c : ℝ} (h : 0 < c) : (Matrix.of fun _ _ : Unit => c).IsIrreducible := Matrix.IsPrimitive.isIrreducible (mP h)
theorem resI : ((boomC.meanMatrix critLaw.rows).restrict ↑({()} : Finset Unit)).IsIrreducible := fun i j => by
  refine .single ?_
  change boomC.meanMatrix critLaw.rows (i : Unit) (j : Unit) ≠ 0
  rw [cmm, show (i : Unit) = (j : Unit) from rfl, NonnegKernel.one_apply_self]; exact one_ne_zero
def cPvD : (boomC.meanMatrix critLaw.rows).BoundedPerronVector := cPv
def uPvD : (boomC.meanMatrix superLaw.rows).BoundedPerronVector := uPv
theorem sloc : boomC.localRate subLaw.rows () < 1 := by
  have h : ∀ n, (boomC.meanMatrix subLaw.rows ^ n) () () = sPv.radius ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact NonnegKernel.one_apply_self _
    | succ n ih =>
      rw [pow_succ, NonnegKernel.mul_apply, tsum_fintype]
      refine (Fintype.sum_unique _).trans ?_
      rw [pow_succ]; change (boomC.meanMatrix subLaw.rows ^ n) () () * boomC.meanMatrix subLaw.rows () () = _
      rw [ih]; exact congrArg _ (amm subRows_proper (by norm_num) () ())
  refine lt_of_le_of_lt ?_ sP1
  unfold CountableSkeleton.localRate NonnegKernel.convergenceNorm
  simp only [h]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  refine (Filter.eventually_ne_atTop 0).mono fun n hn => ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 hn), ENNReal.rpow_one]
theorem ext_pos {V : Type*} {G : CountableSkeleton V} {Q : ∀ R, G.Production R → ℝ≥0∞} {x : V} (p : G.Production x) (hp : Q x p ≠ 0)
    (h : ∀ y, G.mult x p y ≠ 0 → G.extinctionVector Q y ≠ 0) : G.extinctionVector Q x ≠ 0 := by
  rw [← G.generatingMap_extinctionVector, CountableSkeleton.generatingMap_apply]
  intro h0
  rcases mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h0 p) with h1 | h1
  · exact hp h1
  · obtain ⟨S, hS, h2⟩ := Finset.prod_eq_zero_iff.1 h1
    exact h S (Finsupp.mem_support_iff.1 hS) (pow_eq_zero_iff (Finsupp.mem_support_iff.1 hS) |>.1 h2)
theorem slb : boomC.IsLightBlock subLaw.rows () :=
  sPv.hasTabooGap (n := 1) (c := sPv.radius) ENNReal.ofReal_ne_top one_ne_zero sP0 fun _ => by
    rw [pow_one]; exact (amm subRows_proper (by norm_num) _ _).ge
theorem sq (R : Unit) : 0 < boomC.extinctionVector superLaw.rows R := by
  refine pos_iff_ne_zero.2 (ext_pos (show Fin 2 from 1) (superLaw_positive R (show Fin 2 from 1)).ne' fun y hy => absurd (show (if ((1 : Fin 2) : ℕ) = 0 then 2 else 0) = 0 from if_neg (by decide)) hy)
theorem uM : (boomC.lumpedMeanMatrix superLaw.rows id).toMatrix = Matrix.of fun _ _ : Unit => 2 * (3 / 4 : ℝ) := lm superRows_proper (by norm_num)
theorem uLI : (boomC.lumpedMeanMatrix superLaw.rows id).IsIrreducible := fun i j => by
  refine .single ?_
  intro h
  have := congrFun (congrFun uM i) j
  rw [NonnegKernel.toMatrix_apply, h] at this
  norm_num at this
theorem uR : 1 < (boomC.lumpedMeanMatrix superLaw.rows id).toMatrix.realRadius := by
  have h : (boomC.lumpedMeanMatrix superLaw.rows id).toMatrix = branchOrHalt.meanMatrix superRows := by
    have e : (boomC.meanMatrix superLaw.rows).toMatrix = branchOrHalt.meanMatrix superRows :=
      Skeleton.toMatrix_meanMatrix_toCountableSkeleton superRows_proper.1
    rw [← e]; ext i j
    rw [uM, NonnegKernel.toMatrix_apply, show boomC.meanMatrix superLaw.rows i j = _ from amm superRows_proper (by norm_num) i j,
      ENNReal.toReal_ofReal (by norm_num)]; rfl
  rw [h, show superRows = boomRows (3/4) from rfl, boom_radius (by norm_num)]; norm_num
theorem uMV : (boomC.lumpedMeanMatrix superLaw.rows id).toMatrix.mulVec (fun _ => 1) = (2 * (3 / 4) : ℝ) • fun _ => 1 := by rw [uM, mV]
theorem uFin (a b : Unit) : boomC.lumpedMeanMatrix superLaw.rows id a b ≠ ⊤ := fun h => by
  have := congrFun (congrFun uM a) b
  rw [NonnegKernel.toMatrix_apply, h] at this
  norm_num at this
theorem cM : (boomC.lumpedMeanMatrix critLaw.rows id).toMatrix = Matrix.of fun _ _ : Unit => 2 * (1 / 2 : ℝ) := lm critRows_proper (by norm_num)
theorem cLI : (boomC.lumpedMeanMatrix critLaw.rows id).IsIrreducible := fun i j => by
  refine .single ?_
  intro h
  have := congrFun (congrFun cM i) j
  rw [NonnegKernel.toMatrix_apply, h] at this
  norm_num at this
theorem cFin (a b : Unit) : boomC.lumpedMeanMatrix critLaw.rows id a b ≠ ⊤ := fun h => by
  have := congrFun (congrFun cM a) b
  rw [NonnegKernel.toMatrix_apply, h] at this
  norm_num at this
theorem sM : (boomC.lumpedMeanMatrix subLaw.rows id).toMatrix = Matrix.of fun _ _ : Unit => 2 * (1 / 4 : ℝ) := lm subRows_proper (by norm_num)
theorem sLP : (boomC.lumpedMeanMatrix subLaw.rows id).toMatrix.IsPrimitive := by rw [sM]; exact mP (by norm_num)
theorem sMV : (boomC.lumpedMeanMatrix subLaw.rows id).toMatrix.mulVec (fun _ => 1) = (2 * (1 / 4) : ℝ) • fun _ => 1 := by rw [sM, mV]
theorem sVM : Matrix.vecMul (fun _ => 1) (boomC.lumpedMeanMatrix subLaw.rows id).toMatrix = (2 * (1 / 4) : ℝ) • fun _ => 1 := by rw [sM, vM]
theorem bLI : (B3.lumpedMeanMatrix b3.rows id).toMatrix.IsIrreducible := by rw [b3lm]; exact mI one_pos
theorem bMV : (B3.lumpedMeanMatrix b3.rows id).toMatrix.mulVec (fun _ => 1) = fun _ => 1 := by rw [b3lm, mV, one_smul]
theorem bVM : Matrix.vecMul (fun _ => 1) (B3.lumpedMeanMatrix b3.rows id).toMatrix = fun _ => 1 := by rw [b3lm, vM, one_smul]
theorem bnl : ∃ R p, 0 < b3.rows R p ∧ 2 ≤ B3.refCount p := by
  refine ⟨(), (2 : Fin 3), ?_, ?_⟩
  · refine lt_of_lt_of_eq ?_ (b3r _ _).symm; simp
  · change 2 ≤ (Finsupp.single () (2 : ℕ)).degree
    rw [Finsupp.degree_single]
def bL : B3.Derivation () := .node (G := B3) (R := ()) (0 : Fin 3) fun _ i => absurd i.isLt (by
  change ¬ _ < (Finsupp.single () (0 : ℕ)) _; simp)
def bU : B3.Derivation () := .node (G := B3) (R := ()) (1 : Fin 3) fun _ _ => bL
theorem bst (n : ℕ) (τ : B3.Derivation ()) (h : τ.nodeCount = n) (h2 : B3.derivMass b3.rows τ ≠ 0) : 0 < B3.strataSum b3.rows () n 1 := by
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
  rw [if_pos h, ENNReal.rpow_one]; exact pos_iff_ne_zero.2 h2
theorem bm {R : Unit} (τ : B3.Derivation R) : B3.derivMass b3.rows τ ≠ 0 := by
  induction τ with
  | node p c ih =>
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun S _ => Finset.prod_ne_zero_iff.2 fun i _ => ih S i)
    rw [b3r]; simp
theorem bl1 : bL.nodeCount = 1 := by
  change 1 + ∑ S ∈ (Finsupp.single () (0 : ℕ)).support, _ = 1
  simp
theorem bu2 : bU.nodeCount = 2 := by
  change 1 + ∑ S ∈ (Finsupp.single () (1 : ℕ)).support, ∑ _i : Fin (B3.mult () (1 : Fin 3) S), bL.nodeCount = 2
  rw [Finsupp.support_single_ne_zero () one_ne_zero, Finset.sum_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin, bl1,
    show B3.mult () (1 : Fin 3) () = 1 from Finsupp.single_eq_same]
  rfl
theorem baper (R : Unit) : ∃ n, 0 < B3.strataSum b3.rows R n 1 ∧ 0 < B3.strataSum b3.rows R (n + 1) 1 := by
  obtain rfl : R = () := rfl
  exact ⟨1, bst 1 bL bl1 (bm _), bst 2 bU bu2 (bm _)⟩
theorem baper2 : ∀ a : Unit, ∃ n, 0 < ((b3.lumpedLaw id).offspringSystem (CountableSkeleton.ProperLaw.hasFiniteProductions_lumpedSkeleton b3fin b3 id)).treeCoeff a n ∧
    0 < ((b3.lumpedLaw id).offspringSystem (CountableSkeleton.ProperLaw.hasFiniteProductions_lumpedSkeleton b3fin b3 id)).treeCoeff a (n + 1) := by
  intro a
  obtain ⟨n, h1, h2⟩ := baper a
  have hl : B3.IsLumpable b3.rows id := by
    intro R S h c
    obtain rfl : R = S := h
    rfl
  rw [hl.strataSum_eq_ofReal_treeCoeff_lumpedLaw b3fin a] at h1 h2
  exact ⟨n, ENNReal.ofReal_pos.1 h1, ENNReal.ofReal_pos.1 h2⟩
theorem brefs : boomC.Refs () () := ⟨(0 : Fin 2), show (2 : ℕ) ≠ 0 by decide⟩
theorem hnorefs (R S : Unit) : ¬ haltK.Refs R S := fun ⟨p, h⟩ => h (by rw [hm0']; rfl)
theorem h0harm (Q : ∀ R, haltK.Production R → ℝ≥0∞) : (haltK.meanMatrix Q).IsHarmonic (fun _ => 0) := by
  unfold NonnegKernel.IsHarmonic
  funext R; simp [NonnegKernel.smul_apply]
theorem po : haltK.pricingOutput haltKCharge haltKShares (fun _ => 1) = haltKLaw.rows := by
  rw [← hlfp]; exact hchart
theorem hg0 (R : Unit) : (haltK.meanMatrix haltKLaw.rows).green () R ≠ 0 := by
  unfold NonnegKernel.green
  refine (lt_of_lt_of_le one_pos (le_trans ?_ (ENNReal.le_tsum 0))).ne'
  rw [pow_zero]; exact (NonnegKernel.one_apply_self _).ge
theorem hgt (R : Unit) : (haltK.meanMatrix haltKLaw.rows).green () R ≠ ⊤ := by
  unfold NonnegKernel.green
  rw [hmm0, tsum_eq_single 0 (fun n hn => by rw [zero_pow hn]; rfl), pow_zero, show (1 : NonnegKernel Unit) () R = 1 from NonnegKernel.one_apply_self _]
  exact ENNReal.one_ne_top
theorem hs0 (R : Unit) : (haltK.meanMatrix (haltK.pricingOutput haltKCharge haltKShares (fun _ => 1))).green () R ≠ 0 := by
  rw [po]; exact hg0 R
theorem hst (R : Unit) : (haltK.meanMatrix (haltK.pricingOutput haltKCharge haltKShares (fun _ => 1))).green () R ≠ ⊤ := by
  rw [po]; exact hgt R
theorem hsum0 (R : Unit) : ∑' _i : Unit, (0 : ℝ≥0∞) = haltK.harmonicPart haltKCharge haltKShares (fun _ => 1) R := by
  unfold CountableSkeleton.harmonicPart
  rw [po, hmm0, NonnegKernel.harmonicPart_apply, tsum_zero]
  exact (le_antisymm (iInf_le_of_le 1 (by simp [NonnegKernel.smul_apply])) bot_le).symm
theorem htend (R : Unit) : Filter.Tendsto (fun N => (haltK.meanMatrix (haltK.pricingOutput haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares)) ^ N • (1 : Unit → ℝ≥0∞)) R) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ((Filter.eventually_ne_atTop 0).mono fun n hn => ?_)
  dsimp only
  rw [hlfp, po, hmm0, zero_pow hn]
  simp [NonnegKernel.smul_apply]
theorem phi0 (R : Unit) : (boomC.chargedPhiAtShares boomCCharge mc) (fun _ => 1) R ≠ 0 := by rw [mc_fix]; exact one_ne_zero
theorem phit (R : Unit) : (boomC.chargedPhiAtShares boomCCharge mc) (fun _ => 1) R ≠ ⊤ := by rw [mc_fix]; exact ENNReal.one_ne_top
theorem ptop : boomC.prodCharge boomCCharge (fun _ => ⊤) (R := ()) (0 : Fin 2) = ⊤ := by
  rw [(pc _).1]; simp [ENNReal.mul_top]
theorem ctr (u : Unit → ℝ≥0∞) : (boomC.meanMatrix critLaw.rows).transpose • u = u := by
  rw [cmm]
  refine funext fun R => ?_
  change ∑' S, (1 : NonnegKernel Unit) S R * u S = u R
  rw [tsum_fintype]; simp [NonnegKernel.one_apply]
theorem huv1 : ∑' R : Unit, (1 : ℝ≥0∞) * cPvD.vec R = 1 := by
  rw [tsum_fintype]; simp [cPvD, cPv]
theorem hbdd : haltKShares ∈ haltK.boundedChargeProfiles haltKCharge :=
  ⟨haltKShares_profile, by rw [hlfp]; exact lt_of_le_of_lt (iSup_le fun _ => le_rfl) ENNReal.one_lt_top⟩
theorem phiC (x y : Unit → ℝ≥0∞) : haltK.chargedPhiAtShares haltKCharge haltKShares x = haltK.chargedPhiAtShares haltKCharge haltKShares y := by
  funext R
  change (∑' p : haltK.Production R, haltKShares R p / haltK.prodCharge haltKCharge x p)⁻¹ = (∑' p : haltK.Production R, haltKShares R p / haltK.prodCharge haltKCharge y p)⁻¹
  simp only [hpc1]
theorem hgfp : OrderHom.gfp (haltK.chargedPhiAtShares haltKCharge haltKShares) = haltK.chargedLfp haltKCharge haltKShares := by
  have h : haltK.chargedPhiAtShares haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares)
      = haltK.chargedLfp haltKCharge haltKShares := OrderHom.map_lfp _
  exact (OrderHom.map_gfp _).symm.trans ((phiC _ _).trans h)
theorem hbr : ∀ᶠ R in Filter.cofinite, (⇑(haltK.chargedPhiAtShares haltKCharge haltKShares))^[1] ⊤ R ≤ 1 * (⇑(haltK.chargedPhiAtShares haltKCharge haltKShares))^[1] 0 R := by
  rw [Function.iterate_one, phiC ⊤ 0]
  exact Filter.Eventually.of_forall fun _ => (one_mul _).ge
theorem hterm (R : Unit) : haltK.IsTerminal (show haltK.Production R from (default : halt.Production R)) := by
  first
    | exact hm0' _ _
    | (intro S; rw [hm0']; rfl)
theorem htt (i : Unit) : CountableSkeleton.FamilyOfALawWitness.powerSkeleton.globalRate CountableSkeleton.FamilyOfALawWitness.inverseSquareLaw.rows i = ⊤ :=
  top_le_iff.1 (CountableSkeleton.FamilyOfALawWitness.localRate_inverseSquareLaw.ge.trans (NonnegKernel.convergenceNorm_le_rowGrowthRate _ _))
theorem pTop : CountableSkeleton.FamilyOfALawWitness.powerSkeleton.lumpedMeanMatrix CountableSkeleton.FamilyOfALawWitness.inverseSquareLaw.rows id () () = ⊤ := by
  have e : CountableSkeleton.FamilyOfALawWitness.powerSkeleton.lumpedMeanMatrix CountableSkeleton.FamilyOfALawWitness.inverseSquareLaw.rows id () () =
      CountableSkeleton.FamilyOfALawWitness.powerSkeleton.meanMatrix CountableSkeleton.FamilyOfALawWitness.inverseSquareLaw.rows () () := by
    unfold CountableSkeleton.lumpedMeanMatrix CountableSkeleton.classCountMean
    rw [dif_pos ⟨(), rfl⟩, CountableSkeleton.meanMatrix_apply]
    generalize (_ : ∃ R, id R = ()).choose = R
    obtain rfl : R = () := rfl
    simp [Finsupp.mapDomain_id]
  rw [e, CountableSkeleton.FamilyOfALawWitness.meanMatrix_inverseSquareLaw]
  all_goals simp
theorem pLI : (CountableSkeleton.FamilyOfALawWitness.powerSkeleton.lumpedMeanMatrix CountableSkeleton.FamilyOfALawWitness.inverseSquareLaw.rows id).IsIrreducible := fun i j =>
  .single (by
    obtain rfl : i = () := rfl
    obtain rfl : j = () := rfl
    rw [pTop]; exact ENNReal.top_ne_zero)
theorem hrb0 : haltK.RefsBoundedBy 0 := fun R p => by
  unfold CountableSkeleton.refCount; rw [hm0']; simp
theorem uDn : ∃ (n : ℕ) (c : ℝ≥0∞) (d : PMF Unit), (boomC.meanMatrix superLaw.rows).IsDoeblin n c d :=
  ⟨1, uPv.radius, PMF.pure (), le_rfl, pos_iff_ne_zero.2 (ENNReal.ofReal_pos.2 (by norm_num)).ne', fun i j => by
    rw [pow_one]; refine le_trans (le_of_eq ?_) (amm superRows_proper (by norm_num) i j).ge
    simp [uPv]⟩
def c4V : Type := CountableSkeleton.PhaseCellOccupancyWitness.exists_isCell4.choose
def c4G : CountableSkeleton c4V := CountableSkeleton.PhaseCellOccupancyWitness.exists_isCell4.choose_spec.choose
def c4Q : c4G.ProperLaw := CountableSkeleton.PhaseCellOccupancyWitness.exists_isCell4.choose_spec.choose_spec.choose
theorem c4s : c4G.Productive ∧ c4G.HasFiniteProductions ∧ CountableSkeleton.IsPositiveLaw c4Q ∧ (c4G.meanMatrix c4Q.rows).IsIrreducible ∧ c4G.IsCell4 c4Q.rows :=
  CountableSkeleton.PhaseCellOccupancyWitness.exists_isCell4.choose_spec.choose_spec.choose_spec
theorem c4p : CountableSkeleton.IsPositiveLaw c4Q := c4s.2.2.1
theorem c4i : (c4G.meanMatrix c4Q.rows).IsIrreducible := c4s.2.2.2.1
theorem c4c : c4G.IsCell4 c4Q.rows := c4s.2.2.2.2
theorem hdisc (R : Unit) : haltK.discountedExpectedCharge haltKCharge haltKLaw.rows 1 R ≠ ⊤ := by
  unfold CountableSkeleton.discountedExpectedCharge
  rw [inv_one, one_smul, one_smul]
  exact haltKLaw_mem.2 R
theorem hlayer : (haltK.layerPhiAtShares haltKCharge haltKShares ∅ (fun _ => 0)) (fun _ => 1) = fun _ => 1 := by
  funext R
  have h := congrFun hsolved1.fixed R
  simp [CountableSkeleton.layerPhiAtShares, h]
theorem sub_mem : subLaw ∈ boomC.lawsOfFiniteExpectedCharge boomCCharge := by
  refine ⟨subLaw_positive, fun R => ?_⟩
  have hd : boomC.chargePerNode boomCCharge subLaw.rows = fun _ => 1 := by
    funext S
    unfold CountableSkeleton.chargePerNode
    refine (tsum_congr fun p => ?_).trans (subLaw.tsum_rows S)
    simp [boomCCharge]
  have h : ∀ n, boomC.meanMatrix subLaw.rows ^ n • (fun _ : Unit => (1 : ℝ≥0∞)) = fun _ => sPv.radius ^ n := by
    intro n
    induction n with
    | zero => funext S; simp [NonnegKernel.smul_apply, NonnegKernel.one_apply]
    | succ n ih =>
      rw [pow_succ, mul_smul, show boomC.meanMatrix subLaw.rows • (fun _ : Unit => (1 : ℝ≥0∞)) = sPv.radius • fun _ => 1 from ams subRows_proper (by norm_num) _]
      funext S
      have := congrFun ih S
      rw [NonnegKernel.smul_apply] at this ⊢
      simp only [Pi.smul_apply, smul_eq_mul, mul_one] at this ⊢
      rw [ENNReal.tsum_mul_right, pow_succ]
      congr 1
  change ∑' n, (boomC.meanMatrix subLaw.rows ^ n • boomC.chargePerNode boomCCharge subLaw.rows) R ≠ ⊤
  rw [hd]
  simp only [h]
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt sP1).ne'
theorem h00 {ι : Type*} [Countable ι] (K : NonnegKernel ι) : K.IsHarmonic (fun _ => 0) := by
  unfold NonnegKernel.IsHarmonic
  funext R; simp [NonnegKernel.smul_apply]
theorem hfec : haltK.HasFiniteExpectedCharge haltKCharge haltKLaw.rows := haltKLaw_mem.2
theorem mv0 (M : Matrix Unit Unit ℝ) : M.mulVec (fun _ => 0) = (1 : ℝ) • fun _ => 0 := by
  rw [one_smul]; exact Matrix.mulVec_zero M
theorem fl_halt (m : ∀ R, haltK.Production R → ℝ≥0∞) (h : ∀ R p, m R p ≠ ⊤) : haltK.HasPositiveRuleFloor haltKCharge m := fun R => by
  rw [tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq]
  exact ENNReal.div_ne_top (h R _) (by simp [haltKCharge])
theorem lfh (R : Unit) (p : haltK.Production R) : haltK.lawFamily haltKCharge haltKLaw (fun _ => 1) R p ≠ ⊤ := by
  unfold CountableSkeleton.lawFamily
  rw [hpc1]
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.one_ne_top) one_ne_zero
theorem lf_crit (R : Unit) (p : boomC.Production R) : boomC.lawFamily boomCCharge critLaw (fun _ => 1) R p ≠ ⊤ := by
  unfold CountableSkeleton.lawFamily
  refine ENNReal.div_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ?_) one_ne_zero
  unfold CountableSkeleton.prodCharge
  exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.one_ne_top⟩
def L1 : CountableSkeleton Unit where
  Production _ := Fin 2
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ p := if (p : Fin 2) = 0 then Finsupp.single () 1 else 0
theorem l1m0 : L1.mult () (0 : Fin 2) = Finsupp.single () 1 := rfl
theorem l1m1 : L1.mult () (1 : Fin 2) = 0 := rfl
open Classical in
theorem l1lin : ∀ U ∈ L1.component (), ∀ (p : L1.Production U), Finsupp.degree (Finsupp.filter (fun x => x ∈ L1.component ()) (L1.mult U p)) ≤ 1 := by
  intro U _ p
  have h : ∀ q : Fin 2, (Finsupp.degree (L1.mult U q)) ≤ 1 := fun q => by
    have e : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
    rcases e q with rfl | rfl
    · rw [show L1.mult U (0 : Fin 2) = Finsupp.single () 1 from l1m0, Finsupp.degree_single]
    · rw [show L1.mult U (1 : Fin 2) = 0 from l1m1, map_zero]; exact zero_le_one
  refine le_trans (Finsupp.degree_mono ?_) (h p)
  intro x
  rw [Finsupp.filter_apply]
  split <;> simp
theorem l1stay : L1.IsStay (R := ()) (0 : Fin 2) := ⟨(), by rw [l1m0, Finsupp.single_eq_same]; exact one_ne_zero, by
  first
    | exact .refl
    | exact Relation.ReflTransGen.refl
    | exact CountableSkeleton.Reach.refl _⟩
theorem hexit (p : haltK.Production ()) : haltK.IsExit p := fun ⟨S, h, _⟩ => h (by rw [hm0']; rfl)
theorem l1exit : L1.IsExit (R := ()) (1 : Fin 2) := fun ⟨S, h, _⟩ => h (by rw [l1m1]; rfl)
theorem l1er : () ∈ L1.exitRuleSet () := ⟨⟨.refl, .refl⟩, (1 : Fin 2), l1exit⟩
def hF : haltK.Fragment () := CountableSkeleton.Fragment.ofProduction (G := haltK) (R := ()) (default : halt.Production ())
def hT : haltK.Derivation () := .node (G := haltK) (R := ()) (default : halt.Production ()) fun S i => absurd i.isLt (fun h => Nat.not_lt_zero _ (lt_of_lt_of_eq h (by rw [hm0']; rfl)))
theorem hmatch : hF.Matches hT := by
  refine ⟨fun s => ?_, ?_⟩
  · obtain ⟨⟨⟨T, h⟩, i⟩, _⟩ := s
    exact absurd h (by rw [hm0']; exact Finset.notMem_empty T)
  · exact congrArg (CountableSkeleton.Derivation.node _) (funext fun S => funext fun i => absurd i.isLt (fun h => Nat.not_lt_zero _ (lt_of_lt_of_eq h (by rw [hm0']; rfl))))
theorem kz {V : Type*} (G : CountableSkeleton V) (V0 : Set V) (R : V) (p : G.Production R) (S : V) (h : ∀ x, x ∉ V0 → G.mult R p x = 0) :
    (G.killedRegion V0).mult R p S = 0 := by
  classical
  change (Finsupp.filter (fun x => x ∉ V0) (G.mult R p)) S = 0
  rw [Finsupp.filter_apply]
  split
  · exact h S ‹_›
  · rfl
theorem l1unit : CountableSkeleton.FragmentSystem.unitRel (G := L1) (fun _ => Set.univ) (CountableSkeleton.FragmentSystem.oneNode L1) ⟨(), trivial⟩ ⟨(), trivial⟩ :=
  (CountableSkeleton.FragmentSystem.unitRel_oneNode_iff _ _ _).2 ⟨(0 : Fin 2), trivial, l1m0⟩
/-! the pass/stop chain: the mean matrix of the law (1/2, 1/2) -/
theorem psne (n : ℕ) : CountableSkeleton.passStop.meanMatrix CountableSkeleton.InexactChainWitness.halfLaw.rows n (n + 1) ≠ 0 := by
  rw [CountableSkeleton.meanMatrix_apply]
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum true))
  refine pos_iff_ne_zero.2 (mul_ne_zero ?_ ?_)
  · rw [CountableSkeleton.InexactChainWitness.halfLaw_rows]; simp
  · have : CountableSkeleton.passStop.mult n true = Finsupp.single (n + 1) 1 := by
      first | rfl | simp [CountableSkeleton.passStop, CountableSkeleton.chain]
    rw [this]; simp
theorem psg (R : ℕ) : (CountableSkeleton.passStop.meanMatrix CountableSkeleton.InexactChainWitness.halfLaw.rows).green 0 R ≠ 0 := by
  refine (NonnegKernel.green_apply_ne_zero_iff _ _ _).2 ?_
  induction R with
  | zero => exact .refl
  | succ n ih => exact ih.tail (psne n)
theorem psfin : CountableSkeleton.passStop.HasFiniteExpectedCharge CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.halfLaw.rows := fun n => by
  rw [CountableSkeleton.InexactChainWitness.expectedCharge_halfLaw]; exact ENNReal.ofNat_ne_top
theorem psharm : (CountableSkeleton.passStop.meanMatrix CountableSkeleton.InexactChainWitness.halfLaw.rows).IsHarmonic (fun n => 2 ^ n) :=
  (CountableSkeleton.InexactChainWitness.isHarmonic_halfLaw_iff _).2 fun n => by simp
theorem psbd : ∃ ξ ∈ NonnegKernel.minimalMartinBoundary (CountableSkeleton.passStop.meanMatrix CountableSkeleton.InexactChainWitness.halfLaw.rows) (Pi.single 0 1),
    NonnegKernel.martinKernelAt 0 ξ ≠ 0 := by
  have hr : NonnegKernel.IsMartinReference (CountableSkeleton.passStop.meanMatrix CountableSkeleton.InexactChainWitness.halfLaw.rows) (Pi.single 0 1) :=
    CountableSkeleton.isMartinReference_single_meanMatrix (G := CountableSkeleton.passStop) (γ := CountableSkeleton.passStop.unitCharge)
      (by intro R p; exact one_pos) (Q := CountableSkeleton.InexactChainWitness.halfLaw) psfin (s := 0) psg
  have hmin : NonnegKernel.IsMinimalHarmonic (CountableSkeleton.passStop.meanMatrix CountableSkeleton.InexactChainWitness.halfLaw.rows) (fun n => 2 ^ n) := by
    refine ⟨psharm, fun h => ?_, fun n => ENNReal.pow_ne_top ENNReal.ofNat_ne_top, fun v hv _ => ⟨v 0, funext fun n => ?_⟩⟩
    · have := congrFun h 0; simp at this
    · rw [(CountableSkeleton.InexactChainWitness.isHarmonic_halfLaw_iff _).1 hv n, Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨ξ, hξ, he⟩ := hmin.exists_mem_minimalMartinBoundary hr (by
    rw [tsum_eq_single 0 (fun n hn => by rw [Pi.single_eq_of_ne hn, zero_mul]), Pi.single_eq_same, pow_zero, one_mul])
  refine ⟨ξ, hξ, ?_⟩
  rw [← congrFun he 0]; simp
theorem psbd64 : ∃ ξ ∈ NonnegKernel.minimalMartinBoundary (CountableSkeleton.passStop.meanMatrix (CountableSkeleton.passStop.pricingOutput CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.shares CountableSkeleton.InexactChainWitness.solvedCharge)) (Pi.single 0 1),
    NonnegKernel.martinKernelAt 0 ξ ≠ 0 := by
  rw [CountableSkeleton.InexactChainWitness.pricingOutput_solvedCharge]; exact psbd
theorem po88 : CountableSkeleton.passStop.pricingOutput CountableSkeleton.passStop.unitCharge
      (CountableSkeleton.passStop.lawFamily CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.halfLaw (CountableSkeleton.passStop.expectedCharge CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.halfLaw.rows + fun _ => 0))
      (CountableSkeleton.passStop.expectedCharge CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.halfLaw.rows + fun _ => 0)
    = CountableSkeleton.InexactChainWitness.halfLaw.rows := by
  have e : (CountableSkeleton.passStop.expectedCharge CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.halfLaw.rows + fun _ => 0) = fun _ => 2 := by
    funext n; rw [Pi.add_apply, add_zero, CountableSkeleton.InexactChainWitness.expectedCharge_halfLaw]
  rw [e]
  funext n p
  have h0 : CountableSkeleton.passStop.prodCharge CountableSkeleton.passStop.unitCharge (fun _ => 2) p ≠ 0 := by
    unfold CountableSkeleton.prodCharge
    exact (lt_of_lt_of_le one_pos (le_trans (by simp [CountableSkeleton.unitCharge]) le_self_add)).ne'
  have ht : CountableSkeleton.passStop.prodCharge CountableSkeleton.passStop.unitCharge (fun _ => 2) p ≠ ⊤ := by
    unfold CountableSkeleton.prodCharge
    exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top⟩
  unfold CountableSkeleton.pricingOutput CountableSkeleton.lawFamily
  rw [ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.mul_div_cancel_right h0 ht]
  rfl
theorem psbd88 : ∃ ξ ∈ NonnegKernel.minimalMartinBoundary (CountableSkeleton.passStop.meanMatrix (CountableSkeleton.passStop.pricingOutput CountableSkeleton.passStop.unitCharge
      (CountableSkeleton.passStop.lawFamily CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.halfLaw (CountableSkeleton.passStop.expectedCharge CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.halfLaw.rows + fun _ => 0))
      (CountableSkeleton.passStop.expectedCharge CountableSkeleton.passStop.unitCharge CountableSkeleton.InexactChainWitness.halfLaw.rows + fun _ => 0))) (Pi.single 0 1),
    NonnegKernel.martinKernelAt 0 ξ ≠ 0 := by
  rw [po88]; exact psbd
theorem psskip (R : ℕ) (p : CountableSkeleton.passStop.Production R) (S : ℕ) (h : (CountableSkeleton.passStop.mult R p) S ≠ 0) : S = R + 1 := by
  cases p
  · have : CountableSkeleton.passStop.mult R false = 0 := by
      first | rfl | simp [CountableSkeleton.passStop, CountableSkeleton.chain]
    rw [this] at h; exact absurd rfl h
  · have : CountableSkeleton.passStop.mult R true = Finsupp.single (R + 1) 1 := by
      first | rfl | simp [CountableSkeleton.passStop, CountableSkeleton.chain]
    rw [this] at h
    exact (Finsupp.single_apply_ne_zero.1 h).1
theorem psreach (R : ℕ) : Relation.ReflTransGen (fun R S => ∃ p, CountableSkeleton.InexactChainWitness.halfLaw.rows R p ≠ 0 ∧ (CountableSkeleton.passStop.mult R p) S ≠ 0) 0 R := by
  induction R with
  | zero => exact .refl
  | succ n ih =>
    refine ih.tail ⟨true, by rw [CountableSkeleton.InexactChainWitness.halfLaw_rows]; simp, ?_⟩
    have : CountableSkeleton.passStop.mult n true = Finsupp.single (n + 1) 1 := by
      first | rfl | simp [CountableSkeleton.passStop, CountableSkeleton.chain]
    rw [this]; simp
/-! the boundary walk at the equal shares -/
theorem bwI : (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.meanMatrix (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.pricingOutput CountableSkeleton.BoundaryWalkWitness.boundaryWalk.unitCharge CountableSkeleton.BoundaryWalkWitness.third
    (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.chargedLfp CountableSkeleton.BoundaryWalkWitness.boundaryWalk.unitCharge CountableSkeleton.BoundaryWalkWitness.third))).IsIrreducible := by
  have up := CountableSkeleton.BoundaryWalkWitness.meanMatrix_succ_ne_zero
  have dn : ∀ n, CountableSkeleton.BoundaryWalkWitness.boundaryWalk.meanMatrix (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.pricingOutput CountableSkeleton.BoundaryWalkWitness.boundaryWalk.unitCharge CountableSkeleton.BoundaryWalkWitness.third
      (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.chargedLfp CountableSkeleton.BoundaryWalkWitness.boundaryWalk.unitCharge CountableSkeleton.BoundaryWalkWitness.third)) (n + 1) n ≠ 0 := by
    intro n
    rw [CountableSkeleton.meanMatrix_apply]
    refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum (0 : Fin 3)))
    have hbody : CountableSkeleton.BoundaryWalkWitness.boundaryWalk.mult (n + 1) (0 : Fin 3) n = 1 := by
      simp [CountableSkeleton.BoundaryWalkWitness.dest]
    rw [hbody, Nat.cast_one, mul_one]
    exact CountableSkeleton.pricingOutput_pos (by simp [CountableSkeleton.BoundaryWalkWitness.third])
      (CountableSkeleton.BoundaryWalkWitness.isSolvedCharge_third.pos _) CountableSkeleton.BoundaryWalkWitness.isSolvedCharge_third.ne_top
  intro i j
  have U : ∀ k a, Relation.TransGen (fun a b => CountableSkeleton.BoundaryWalkWitness.boundaryWalk.meanMatrix (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.pricingOutput CountableSkeleton.BoundaryWalkWitness.boundaryWalk.unitCharge CountableSkeleton.BoundaryWalkWitness.third
      (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.chargedLfp CountableSkeleton.BoundaryWalkWitness.boundaryWalk.unitCharge CountableSkeleton.BoundaryWalkWitness.third)) a b ≠ 0) a (a + (k + 1)) := by
    intro k a
    induction k with
    | zero => exact .single (up a)
    | succ k ih => exact ih.tail (up _)
  have D : ∀ k a, Relation.TransGen (fun a b => CountableSkeleton.BoundaryWalkWitness.boundaryWalk.meanMatrix (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.pricingOutput CountableSkeleton.BoundaryWalkWitness.boundaryWalk.unitCharge CountableSkeleton.BoundaryWalkWitness.third
      (CountableSkeleton.BoundaryWalkWitness.boundaryWalk.chargedLfp CountableSkeleton.BoundaryWalkWitness.boundaryWalk.unitCharge CountableSkeleton.BoundaryWalkWitness.third)) a b ≠ 0) (a + (k + 1)) a := by
    intro k a
    induction k with
    | zero => exact .single (dn a)
    | succ k ih => exact .head (dn _) ih
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
    exact U k i
  · subst h; exact (U 0 i).trans (D 0 i)
  · obtain ⟨k, rfl⟩ : ∃ k, i = j + (k + 1) := ⟨i - j - 1, by omega⟩
    exact D k j
/-! the pass/stop chain with stop and pass shares 1/2 and pass charge 4⁻ⁿ: two solved charges -/
abbrev cpG : CountableSkeleton ℕ := CountableSkeleton.chain (fun _ => Bool) (CountableSkeleton.CoupledPassStopChainsWitness.sideRefs false)
abbrev cpg := CountableSkeleton.CoupledPassStopChainsWitness.sideCharge false
abbrev cpm := CountableSkeleton.CoupledPassStopChainsWitness.halfShares
def cpx : ℕ → ℝ≥0∞ := cpG.chargedLfp cpg cpm
theorem cpF : cpG.HasPositiveRuleFloor cpg cpm := fun R => by
  refine ne_of_eq_of_ne (tsum_bool _) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
  all_goals
    refine ENNReal.div_ne_top (by simp [cpm, CountableSkeleton.CoupledPassStopChainsWitness.halfShares]) ?_
    simp [cpg, CountableSkeleton.CoupledPassStopChainsWitness.sideCharge, CountableSkeleton.CoupledPassStopChainsWitness.passCharge]
theorem cpmult (k : ℕ) (b : Bool) (S : ℕ) (h : cpG.mult k b S ≠ 0) : S = k + 1 ∧ b = true := by
  cases b
  · have : cpG.mult k false = 0 := by
      first | rfl | simp [CountableSkeleton.chain, CountableSkeleton.CoupledPassStopChainsWitness.sideRefs]
    rw [this] at h; exact absurd rfl h
  · have : cpG.mult k true = Finsupp.single (k + 1) 1 := by
      first | rfl | simp [CountableSkeleton.chain, CountableSkeleton.CoupledPassStopChainsWitness.sideRefs]
    rw [this] at h
    exact ⟨(Finsupp.single_apply_ne_zero.1 h).1, rfl⟩
theorem cpW : cpG.IsSingleExitExhaustion cpm (fun k => Set.Iio (k+1)) (fun k => k+1) 0 where
  finite k := Set.finite_Iio _
  mono a b h x hx := lt_of_lt_of_le hx (Nat.succ_le_succ h)
  exhaust R := ⟨R, Nat.lt_succ_self R⟩
  exitPoint_notMem k := Set.notMem_Iio.2 le_rfl
  exitPoint_mem_succ k := Nat.lt_succ_self (k + 1)
  single_exit k R hR p _ S h := by
    obtain ⟨rfl, -⟩ := cpmult R p S h
    rcases (Nat.succ_le_of_lt (show R < k + 1 from hR)).lt_or_eq with h' | h'
    · exact .inl h'
    · exact .inr h'
  start_mem := Nat.zero_lt_one
  reach R := by
    induction R with
    | zero => exact .refl
    | succ n ih =>
      refine ih.tail ⟨true, by simp [cpm, CountableSkeleton.CoupledPassStopChainsWitness.halfShares], ?_⟩
      have : cpG.mult n true = Finsupp.single (n + 1) 1 := by
        first | rfl | simp [CountableSkeleton.chain, CountableSkeleton.CoupledPassStopChainsWitness.sideRefs]
      rw [this]; simp
theorem cpfix : cpG.chargedPhiAtShares cpg cpm (cpG.chargedPhiAtShares cpg cpm).gfp = (cpG.chargedPhiAtShares cpg cpm).gfp :=
  OrderHom.map_gfp _
theorem cpY : cpG.IsSolvedCharge cpg cpm (cpG.chargedPhiAtShares cpg cpm).gfp := by
  have hlt := CountableSkeleton.CoupledPassStopChainsWitness.chargedLfp_lt_gfp_side false
  have hstop : ∀ (x : ℕ → ℝ≥0∞) (R : ℕ), cpG.prodCharge cpg x (R := R) false = 1 := fun x R => by
    unfold CountableSkeleton.prodCharge
    have : cpG.mult R false = 0 := by
      first | rfl | simp [CountableSkeleton.chain, CountableSkeleton.CoupledPassStopChainsWitness.sideRefs]
    rw [this]; simp [cpg, CountableSkeleton.CoupledPassStopChainsWitness.sideCharge]
  have hup : ∀ (x : ℕ → ℝ≥0∞) (R : ℕ), cpG.chargedPhiAtShares cpg cpm x R ≤ 2 := fun x R => by
    change (∑' p, cpm R p / cpG.prodCharge cpg x p)⁻¹ ≤ 2
    refine (ENNReal.inv_le_inv.2 (le_trans ?_ (ENNReal.le_tsum false))).trans_eq (inv_inv _)
    rw [hstop, div_one]; exact le_rfl
  have hlo : ∀ R, 0 < (cpG.chargedPhiAtShares cpg cpm).gfp R := fun R => by
    have h0 : 0 < cpG.chargedPhiAtShares cpg cpm 0 R := by
      change 0 < (∑' p, cpm R p / cpG.prodCharge cpg 0 p)⁻¹
      refine ENNReal.inv_pos.2 ?_
      have : ∀ p, cpG.prodCharge cpg 0 (R := R) p = (cpg R p : ℝ≥0∞) := fun p => by
        unfold CountableSkeleton.prodCharge; simp
      simp only [this]
      exact cpF R
    refine lt_of_lt_of_le h0 ?_
    have : cpG.chargedPhiAtShares cpg cpm 0 ≤ (cpG.chargedPhiAtShares cpg cpm).gfp := by
      rw [← cpfix]; exact (cpG.chargedPhiAtShares cpg cpm).monotone bot_le
    exact this R
  refine ⟨hlo, fun R => ?_, cpfix⟩
  refine ne_top_of_le_ne_top (ENNReal.ofNat_ne_top (n := 2)) ?_
  rw [← cpfix]; exact hup _ R
theorem cpS : cpG.IsSolvedCharge cpg cpm cpx :=
  CountableSkeleton.isSolvedCharge_chargedLfp_of_isSolvedCharge cpF cpY
theorem cpA : cpx 0 < (⨅ N, OrderHom.lfp (cpG.layerPhiAtShares cpg cpm {R | N < id R} fun _ => ⊤)) 0 :=
  lt_of_lt_of_le (CountableSkeleton.CoupledPassStopChainsWitness.chargedLfp_lt_gfp_side false)
    (cpY.le_iInf_lfp_layerPhiAtShares_top cpF (e := id) (fun N => Set.finite_Iic N) 0)
theorem avoid1 : ∃ τ : halt.Derivation (), Skeleton.Derivation.AvoidsChild (fun _ _ _ _ => False) τ := by
  refine ⟨haltTreeAt (), ?_⟩
  unfold haltTreeAt
  exact .node _ _ (fun S i => i.elim0) (fun _ _ _ _ h => h)
theorem hMt (R S : Unit) : haltK.meanMatrix haltKLaw.rows R S ≠ ⊤ := by
  rw [hmm0]; exact ENNReal.zero_ne_top
theorem hcpn (R : Unit) : haltK.chargePerNode haltKCharge haltKLaw.rows R ≠ ⊤ := by
  change (∑' p : haltK.Production R, haltKLaw.rows R p * (haltKCharge R p : ℝ≥0∞)) ≠ ⊤
  haveI : Subsingleton (haltK.Production R) := inferInstanceAs (Subsingleton (halt.Production ()))
  rw [tsum_eq_single (show haltK.Production R from (default : halt.Production ())) (fun p hp => absurd (Subsingleton.elim p _) hp), hrow]
  simp [haltKCharge]
theorem hsafe : haltK.IsSafeLaw haltKLaw := ⟨haltKLaw_positive, fun R => by
  rw [← CountableSkeleton.expectedCharge_unitCharge]
  exact hfec R⟩
theorem hwf : haltK.IsClassWF := haltK.isClassWF_of_finite
theorem hpair : haltK.IsSolvedPair haltKCharge haltKShares (fun _ => 1) := ⟨haltKShares_unnormalized, hsolved1⟩
theorem hss (R : Unit) : haltK.shareScale haltKShares R ≤ 1 := (haltKShares_profile.2 R).le
theorem boomRefs : boomC.HasBoundedRefs := ⟨2, fun _ (p : Fin 2) => by
  change (boomC.mult _ p).degree ≤ 2
  fin_cases p <;> · rw [Finsupp.degree_eq_sum]; simp [Finsupp.equivFunOnFinite]; try exact le_rfl⟩
theorem boomProd : boomC.Productive := fun _ => by
  exact isProductive_toCountableSkeleton_iff.2 (branchOrHalt_productive _)
theorem gm1 : boomC.generatingMap critLaw.rows (fun _ => 1) = fun _ => 1 := by
  funext R
  rw [CountableSkeleton.generatingMap_apply]
  have h : ∀ p : boomC.Production R, (boomC.mult R p).prod (fun _ k => (1 : ℝ≥0∞) ^ k) = 1 := fun p => by
    simp [Finsupp.prod]
  rw [tsum_congr fun p => by rw [h p, mul_one]]
  exact (critLaw.productionLaw R).tsum_coe
theorem lid {V : Type*} {G : CountableSkeleton V} (Q : ∀ R, G.Production R → ℝ≥0∞) : G.IsLumpable Q id := by
  intro R R' h c
  obtain rfl : R = R' := h
  rfl
theorem hlm (a b : Unit) : haltK.lumpedMeanMatrix haltKLaw.rows id a b ≠ ⊤ := by
  rw [N.lump_apply, hmm0]
  exact ENNReal.zero_ne_top
theorem hlv : (haltK.lumpedMeanMatrix haltKLaw.rows id).toMatrix.mulVec (fun _ => (0 : ℝ)) = (1 : ℝ) • fun _ => (0 : ℝ) := by
  exact (Matrix.mulVec_zero _).trans (smul_zero (A := Unit → ℝ) (1 : ℝ)).symm
theorem hne (R : Unit) : ∃ p, haltKShares R p ≠ 0 := by
  exact ⟨(default : halt.Production ()), one_ne_zero⟩
theorem hpl : haltK.IsPricingLumpable haltKCharge haltKShares id := by
  intro R R' h x
  obtain rfl : R = R' := h
  rfl
theorem hharm : (haltK.meanMatrix haltKLaw.rows).IsHarmonic 0 := by
  rw [hmm0]; exact A3.K0_harm
theorem hrf1 : haltK.HasPositiveRuleFloor haltKCharge (haltK.lawFamily haltKCharge haltKLaw (fun _ => 1)) := fun R => by
  haveI : Subsingleton (haltK.Production R) := inferInstanceAs (Subsingleton (halt.Production ()))
  refine ne_of_eq_of_ne (tsum_eq_single (show haltK.Production R from (default : halt.Production ())) (fun p hp => absurd (Subsingleton.elim p _) hp)) ?_
  have c : haltK.prodCharge haltKCharge (fun _ => 1) (R := R) (default : halt.Production ()) = 1 := hpc1 _ _
  unfold CountableSkeleton.lawFamily
  refine ENNReal.div_ne_top (ENNReal.div_ne_top (ENNReal.mul_ne_top (ne_of_eq_of_ne (hrow _ _) ENNReal.one_ne_top) (ne_of_eq_of_ne c ENNReal.one_ne_top)) one_ne_zero) one_ne_zero
theorem hobs1 (c : haltK.Corpus ()) : ∀ (R : Unit), c.ruleCount R ≠ 0 → ∀ (p : haltK.Production R), c.count R p ≠ 0 := by
  intro R h p
  haveI : Subsingleton (haltK.Production R) := inferInstanceAs (Subsingleton (halt.Production ()))
  intro h0
  apply h
  unfold CountableSkeleton.Corpus.ruleCount CountableSkeleton.ruleMass
  exact ENNReal.tsum_eq_zero.2 fun q => (Subsingleton.elim q p) ▸ h0
theorem bMt (R S : Unit) : boomC.meanMatrix critLaw.rows R S ≠ ⊤ := by
  have h := cpow 1 R S
  rw [pow_one] at h
  exact ne_of_eq_of_ne h ENNReal.one_ne_top
theorem bcpn (R : Unit) : boomC.chargePerNode boomCCharge critLaw.rows R ≠ ⊤ := by
  change (∑' p : boomC.Production R, critLaw.rows R p * (boomCCharge R p : ℝ≥0∞)) ≠ ⊤
  refine ne_of_eq_of_ne (tsum_fintype (α := ℝ≥0∞) (β := Fin 2) _) (ENNReal.sum_ne_top.2 fun p _ => ?_)
  refine ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top
  exact (critLaw.productionLaw R).apply_ne_top p
theorem bfl : boomC.HasPerRuleChargeFloor boomCCharge := fun _ => ⟨1, one_pos, fun _ => le_rfl⟩
theorem bhRF : boomC.HasPositiveRuleFloor boomCCharge (boomC.lawFamily boomCCharge critLaw (fun _ => 1)) := by
  refine boomC_fl _ fun R p => ?_
  unfold CountableSkeleton.lawFamily
  refine ENNReal.div_ne_top (ENNReal.mul_ne_top ((critLaw.productionLaw R).apply_ne_top p) ?_) one_ne_zero
  unfold CountableSkeleton.prodCharge
  exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.one_ne_top⟩
end
end HY.Store.D1

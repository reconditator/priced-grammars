import Store13
/- StoreA1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open MultitypeGaltonWatson
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.A1
noncomputable section
def sys (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (e : Fin n → ℕ) : MonotonePolySystem Unit where
  Monomial _ := Fin n
  monomialFintype _ := inferInstance
  coeff _ k := c k
  coeff_nonneg _ k := hc k
  exponent _ k _ := e k
def quad : MonotonePolySystem Unit := sys 3 (fun _ => 1/3) (fun _ => by norm_num) (fun k => k.val)
def lin : MonotonePolySystem Unit := sys 2 (fun _ => 1/2) (fun _ => by norm_num) ![0, 1]
def sup : MonotonePolySystem Unit := sys 2 ![1/4, 3/4] (fun i => by fin_cases i <;> norm_num) ![0, 2]
def one1 : Unit → ℝ := fun _ => 1
theorem quad_eval (y : Unit → ℝ) (R) : quad.evalReal y R = (1 + y () + y () ^ 2) / 3 := by
  show ∑ k : Fin 3, (1/3 : ℝ) * ∏ S : Unit, y S ^ (k.val) = _
  simp [Fin.sum_univ_three]; ring
theorem quad_prob : quad.IsProbabilistic := by
  funext R; rw [quad_eval]; norm_num
theorem lin_prob : lin.IsProbabilistic := by
  funext R
  show ∑ k : Fin 2, (1/2 : ℝ) * ∏ S : Unit, (1:ℝ) ^ (![0,1] k) = 1
  norm_num [Fin.sum_univ_two]
theorem sup_prob : sup.IsProbabilistic := by
  funext R
  show ∑ k : Fin 2, (![1/4, 3/4] k : ℝ) * ∏ S : Unit, (1:ℝ) ^ (![0,2] k) = 1
  norm_num [Fin.sum_univ_two]
instance (R : Unit) : IsProbabilityMeasure (quad.offspringMeasure R) := quad.isProbabilityMeasure_offspringMeasure quad_prob R
instance (R : Unit) : IsProbabilityMeasure (lin.offspringMeasure R) := lin.isProbabilityMeasure_offspringMeasure lin_prob R
instance (R : Unit) : IsProbabilityMeasure (sup.offspringMeasure R) := sup.isProbabilityMeasure_offspringMeasure sup_prob R
theorem quad_mean : quad.meanMatrix = matOne := by
  ext i j
  show ∑ k : Fin 3, (1/3 : ℝ) * ((k.val : ℕ) : ℝ) = 1
  norm_num [Fin.sum_univ_three]
theorem lin_mean : lin.meanMatrix = matHalf := by
  ext i j
  show ∑ k : Fin 2, (1/2 : ℝ) * (((![0,1] k : ℕ)) : ℝ) = 1/2
  norm_num [Fin.sum_univ_two]
theorem sup_mean_apply (i j) : sup.meanMatrix i j = 3/2 := by
  show ∑ k : Fin 2, (![1/4, 3/4] k : ℝ) * (((![0,2] k : ℕ)) : ℝ) = 3/2
  norm_num [Fin.sum_univ_two]
theorem sup_irr : sup.meanMatrix.IsIrreducible :=
  (show sup.meanMatrix.IsPrimitive from ⟨fun i j => by rw [sup_mean_apply]; norm_num, 1, one_pos, fun i j => by rw [pow_one, sup_mean_apply]; norm_num⟩).isIrreducible
theorem sup_radius : spectralRadius ℂ (sup.meanMatrix.map Complex.ofReal) = ENNReal.ofReal (3/2) := by
  have h : sup.meanMatrix.realRadius = 3/2 := by
    rw [Matrix.realRadius_unit (by rw [sup_mean_apply]; norm_num), sup_mean_apply]
  have h2 : (spectralRadius ℂ (sup.meanMatrix.map Complex.ofReal)).toReal = 3/2 := h
  rw [← h2, ENNReal.ofReal_toReal]
  intro e; rw [e] at h2; norm_num at h2
theorem sup_radius_gt : 1 < spectralRadius ℂ (sup.meanMatrix.map Complex.ofReal) := by
  rw [sup_radius]; exact ENNReal.one_lt_ofReal.2 (by norm_num)
theorem sup_ext (R) : 0 < sup.extinctionProb R ∧ sup.extinctionProb R < 1 := by
  have hle : sup.leastSolution ≤ fun _ => ENNReal.ofReal (1/3) := by
    apply OrderHom.lfp_le
    intro S
    show ∑ k : Fin 2, ENNReal.ofReal (![1/4, 3/4] k : ℝ) * ∏ T : Unit, (ENNReal.ofReal (1/3)) ^ (![0,2] k) ≤ _
    have e3 : ENNReal.ofReal (1/3) = 3⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos three_pos, ENNReal.ofReal_ofNat]
    have e4 : ENNReal.ofReal (1/4) = 4⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos four_pos, ENNReal.ofReal_ofNat]
    have e : (4⁻¹ + ENNReal.ofReal (3/4) * 3⁻¹ ^ 2 : ℝ≥0∞) = ENNReal.ofReal (1/3) := by
      rw [← e4, ← e3, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    simp [Fin.sum_univ_two, e]
  have hge : ENNReal.ofReal (1/4) ≤ sup.leastSolution R := by
    have h := congrFun (OrderHom.map_lfp sup.evalHom) R
    show _ ≤ OrderHom.lfp sup.evalHom R
    rw [← h]
    show _ ≤ ∑ k : Fin 2, ENNReal.ofReal (![1/4, 3/4] k : ℝ) * ∏ T : Unit, (OrderHom.lfp sup.evalHom T) ^ (![0,2] k)
    simp [Fin.sum_univ_two]
  have hne : sup.leastSolution R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle R)
  have h1 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne).2 hge
  have h2 := (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 (hle R)
  rw [ENNReal.toReal_ofReal (by norm_num)] at h1 h2
  exact ⟨lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩
theorem sup_extvec (R : Unit) : 0 < extinctionVector sup.offspringMeasure R := by
  rw [MonotonePolySystem.extinctionVector_offspringMeasure]; exact (sup_ext R).1
theorem quad_nl : ∃ R k, 0 < quad.coeff R k ∧ 2 ≤ ∑ S, quad.exponent R k S :=
  ⟨(), (2 : Fin 3), by show (0:ℝ) < 1/3; norm_num, by show 2 ≤ ∑ S : Unit, (2 : Fin 3).val; simp⟩
theorem quad_jac : (1:ℝ) • quad.jacobian one1 = matOne := by
  ext i j
  rw [one_smul]
  show ∑ k : Fin 3, (1/3 : ℝ) * ((k.val : ℝ) * ((1:ℝ) ^ (k.val - 1) * ∏ T ∈ Finset.univ.erase j, (1:ℝ) ^ k.val)) = 1
  norm_num [Fin.sum_univ_three]
theorem quad_jac_irr : ((1:ℝ) • quad.jacobian one1).IsIrreducible := quad_jac ▸ matOne_irreducible
theorem quad_fix (R : Unit) : 1 * quad.evalReal one1 R = one1 R := by rw [quad_eval]; norm_num [one1]
theorem quad_sup (R : Unit) : 1 * quad.evalReal one1 R ≤ one1 R := (quad_fix R).le
theorem quad_left : Matrix.vecMul one1 ((1:ℝ) • quad.jacobian one1) = one1 := by
  rw [quad_jac]; funext j; simp [Matrix.vecMul, dotProduct, matOne, one1]
theorem quad_right : ((1:ℝ) • quad.jacobian one1).mulVec one1 = one1 := by
  rw [quad_jac]; funext j; simp [Matrix.mulVec, dotProduct, matOne, one1]
theorem quad_bord (w : Unit → ℂ) (h : w - (((1:ℝ) • quad.jacobian one1).map Complex.ofReal).mulVec w + ((fun S => (one1 S : ℂ)) ⬝ᵥ w) • (fun S => (one1 S : ℂ)) = 0) : w = 0 := by
  rw [quad_jac] at h
  funext u
  have := congrFun h u
  simpa [Matrix.mulVec, dotProduct, matOne, one1] using this
theorem quad_hess : 0 < one1 ⬝ᵥ quad.hessian one1 one1 := by
  have : quad.hessian one1 one1 () = 2/3 := by
    show ∑ k : Fin 3, (1/3 : ℝ) * (∏ S : Unit, (1:ℝ) ^ k.val) * ((∑ S : Unit, (k.val : ℝ) * 1 / 1) ^ 2 - ∑ S : Unit, (k.val : ℝ) * 1 ^ 2 / 1 ^ 2) = 2/3
    norm_num [Fin.sum_univ_three]
  simp [dotProduct, one1] at this ⊢; rw [this]; norm_num
theorem quad_hev : 0 < one1 ⬝ᵥ quad.evalReal one1 := by
  have h : quad.evalReal one1 () = 1 := by rw [quad_eval]; norm_num [one1]
  simp [dotProduct, h, one1]
theorem quad_dot : one1 ⬝ᵥ one1 ≠ 0 := by simp [dotProduct, one1]
theorem one1_dot : one1 ⬝ᵥ one1 = 1 := by simp [dotProduct, one1]
theorem one1_pos (S : Unit) : 0 < one1 S := one_pos
theorem quad_puiseux : ∃ r > 0, ∃ h : ℂ → Unit → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
      h 0 = (fun S => -(Real.sqrt (2 * (one1 ⬝ᵥ quad.evalReal one1) / (one1 ⬝ᵥ quad.hessian one1 one1)) * one1 S : ℂ)) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) r, (fun S => (one1 S : ℂ)) + u • h u =
        (((1:ℝ) : ℂ) * (1 - u ^ 2)) • quad.evalComplex ((fun S => (one1 S : ℂ)) + u • h u) :=
  MonotonePolySystem.exists_puiseux_branch_of_bordered (F := quad) one_pos one1_pos quad_fix quad_left quad_right quad_bord quad_hess quad_hev quad_dot
def pr : ℝ := quad_puiseux.choose
def ph : ℂ → Unit → ℂ := quad_puiseux.choose_spec.2.choose
theorem pr_pos : 0 < pr := quad_puiseux.choose_spec.1
theorem ph_an : AnalyticOnNhd ℂ ph (Metric.ball 0 pr) := quad_puiseux.choose_spec.2.choose_spec.1
theorem ph_cont : ContinuousAt ph 0 := (ph_an 0 (Metric.mem_ball_self pr_pos)).continuousAt
theorem ph_zero : ph 0 = (fun S => -(Real.sqrt (2 * (one1 ⬝ᵥ quad.evalReal one1) / (one1 ⬝ᵥ quad.hessian one1 one1)) * one1 S : ℂ)) := quad_puiseux.choose_spec.2.choose_spec.2.1
theorem ph_ev : ∀ᶠ (u : ℂ) in nhds 0, (fun S => (one1 S : ℂ)) + u • ph u = (((1:ℝ):ℂ) * (1 - u ^ 2)) • quad.evalComplex ((fun S => (one1 S : ℂ)) + u • ph u) :=
  Filter.eventually_of_mem (Metric.ball_mem_nhds 0 pr_pos) quad_puiseux.choose_spec.2.choose_spec.2.2
theorem quad_det (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ ((1:ℝ):ℂ)) : (1 - z • quad.jacobianComplex (quad.treeFunction z)).det ≠ 0 := by
  have hfix := (MonotonePolySystem.treeFunction_eq_smul_evalComplex (F := quad) (ρ := 1) (τ := one1) zero_le_one (fun _ => zero_le_one) quad_sup (z := z) hz.le).1
  have h0 := congrFun hfix ()
  set y := quad.treeFunction z () with hy
  have he : quad.evalComplex (quad.treeFunction z) () = (1 + y + y^2)/3 := by
    show ∑ k : Fin 3, ((1/3 : ℝ) : ℂ) * ∏ S : Unit, (quad.treeFunction z S) ^ k.val = _
    simp [Fin.sum_univ_three, ← hy]; ring
  have hj : quad.jacobianComplex (quad.treeFunction z) () () = (1 + 2*y)/3 := by
    show ∑ k : Fin 3, ((1/3 : ℝ) : ℂ) * ((k.val : ℂ) * ((quad.treeFunction z ()) ^ (k.val - 1) * ∏ T ∈ (Finset.univ : Finset Unit).erase (), (quad.treeFunction z T) ^ k.val)) = _
    simp [Fin.sum_univ_three, ← hy]; ring
  rw [Pi.smul_apply, he, smul_eq_mul] at h0
  rw [Matrix.det_unique]
  show 1 - z * quad.jacobianComplex (quad.treeFunction z) () () ≠ 0
  rw [hj]
  intro h
  have h1 : (y - 1) * (y + 1) = 0 := by linear_combination (-(y^2) - y - 1) * h + (1 + 2*y) * (-1) * h0 * (-1)
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have : y = 1 := by linear_combination h2
    rw [this] at h h0
    exact hz1 (by push_cast; linear_combination -h)
  · have : y = -1 := by linear_combination h2
    rw [this] at h0
    have : z = -3 := by linear_combination -3 * h0
    rw [this] at hz; norm_num at hz
theorem quad_tc1 : 0 < quad.treeCoeff () 1 ∧ 0 < quad.treeCoeff () 2 := by
  have h : ∀ j, quad.treeIterate (j+1) () = Polynomial.X * (Polynomial.C (1/3) + Polynomial.C (1/3) * quad.treeIterate j () + Polynomial.C (1/3) * quad.treeIterate j () ^ 2) := by
    intro j
    rw [MonotonePolySystem.treeIterate_succ]
    show Polynomial.X * ∑ k : Fin 3, Polynomial.C (1/3 : ℝ) * ∏ S : Unit, quad.treeIterate j S ^ k.val = _
    simp [Fin.sum_univ_three]
  have h0 : quad.treeIterate 0 () = 0 := by simp
  have h1 : quad.treeIterate 1 () = Polynomial.X * Polynomial.C (1/3) := by rw [h 0, h0]; simp
  constructor
  · show 0 < (quad.treeIterate 2 ()).coeff 1
    rw [h 1, h1, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C, pow_two]
  · show 0 < (quad.treeIterate 3 ()).coeff 2
    rw [h 2, h 1, h1, Polynomial.coeff_X_mul]
    simp [Polynomial.coeff_C, Polynomial.coeff_X, pow_two, mul_add, add_mul, mul_assoc]
theorem quad_aper (R : Unit) : ∃ n, 0 < quad.treeCoeff R n ∧ 0 < quad.treeCoeff R (n+1) := ⟨1, quad_tc1⟩
theorem quad_rot (R : Unit) : ∃ m m', 0 < quad.treeCoeff R m ∧ 0 < quad.treeCoeff R m' ∧ (-1 : ℂ) ^ m ≠ (-1) ^ m' :=
  ⟨1, 2, quad_tc1.1, quad_tc1.2, by norm_num⟩
/- heavy laws -/
def g (n : ℕ) : ℝ := 1 / (n:ℝ)^2
theorem g_sum : Summable g := Real.summable_one_div_nat_pow.2 one_lt_two
def T : ℝ := ∑' n, g n
theorem g_nonneg (n) : 0 ≤ g n := by unfold g; positivity
theorem T_pos : 0 < T := g_sum.tsum_pos g_nonneg 1 (by norm_num [g])
def kk (n : ℕ) : ℕ := if n = 0 then 0 else 2^n
def f (W : ℝ) (n : ℕ) : ℝ := if n = 0 then W else g n / 2^n
theorem f_nonneg {W} (hW : 0 ≤ W) (n) : 0 ≤ f W n := by
  unfold f; split
  · exact hW
  · exact div_nonneg (g_nonneg _) (by positivity)
theorem f_le (n) : f 0 n ≤ g n / 2 := by
  unfold f; split
  · subst n; norm_num [g]
  · exact div_le_div_of_nonneg_left (g_nonneg _) two_pos (le_self_pow₀ one_le_two (by assumption))
theorem f_sum0 : Summable (f 0) := Summable.of_nonneg_of_le (f_nonneg le_rfl) f_le (g_sum.div_const 2)
theorem f_sum {W : ℝ} : Summable (f W) := by
  have : Summable (fun n => f 0 n + if n = 0 then W else 0) := f_sum0.add (hasSum_ite_eq 0 W).summable
  refine this.congr fun n => ?_
  unfold f; split <;> simp
def Z (W : ℝ) : ℝ := ∑' n, f W n
theorem Z_eq {W : ℝ} : Z W = W + Z 0 := by
  unfold Z
  have : ∀ n, f W n = f 0 n + if n = 0 then W else 0 := fun n => by unfold f; split <;> simp
  rw [tsum_congr this, Summable.tsum_add f_sum0 (hasSum_ite_eq 0 W).summable, tsum_ite_eq, add_comm]
theorem Z0_pos : 0 < Z 0 := f_sum0.tsum_pos (f_nonneg le_rfl) 1 (by norm_num [f, g])
theorem Z0_le : Z 0 ≤ T / 2 := by
  unfold Z T; rw [← tsum_div_const]; exact Summable.tsum_le_tsum f_le f_sum0 (g_sum.div_const 2)
theorem Z_pos {W} (hW : 0 ≤ W) : 0 < Z W := by rw [Z_eq]; linarith [Z0_pos]
theorem f_kk {W : ℝ} (n) : f W n * kk n = g n := by
  unfold f kk; split
  · subst n; simp [g]
  · push_cast; field_simp
def hp (W : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (f W n / Z W)
theorem hp_sum {W} (hW : 0 ≤ W) : ∑' n, hp W n = 1 := by
  unfold hp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (f_nonneg hW n) (Z_pos hW).le) (f_sum.div_const _), tsum_div_const]
  show ENNReal.ofReal (Z W / Z W) = 1
  rw [div_self (Z_pos hW).ne', ENNReal.ofReal_one]
def P (W : ℝ) (hW : 0 ≤ W) : PMF ℕ := ⟨hp W, ENNReal.summable.hasSum_iff.2 (hp_sum hW)⟩
def hμ (W : ℝ) (hW : 0 ≤ W) : Unit → Measure (Unit → ℕ) := fun _ => (P W hW).toMeasure.map (fun n _ => kk n)
instance (W hW) (R : Unit) : IsProbabilityMeasure (hμ W hW R) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
def hm (W : ℝ) : ℝ := T / Z W
def hM (W : ℝ) : Matrix Unit Unit ℝ := fun _ _ => hm W
theorem hm_pos {W} (hW : 0 ≤ W) : 0 < hm W := div_pos T_pos (Z_pos hW)
theorem h_mean (W) (hW : 0 ≤ W) : HasMeanMatrix (hμ W hW) (hM W) := by
  refine ⟨fun _ _ => (hm_pos hW).le, fun R S => ?_⟩
  show ∫⁻ x, (x S : ℝ≥0∞) ∂((P W hW).toMeasure.map (fun n _ => kk n)) = ENNReal.ofReal (hm W)
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_countable']
  have : ∀ n, (kk n : ℝ≥0∞) * (P W hW).toMeasure {n} = ENNReal.ofReal (g n / Z W) := by
    intro n
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
    show (kk n : ℝ≥0∞) * ENNReal.ofReal (f W n / Z W) = _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← f_kk (W := W) n]
    congr 1; ring
  rw [tsum_congr this, ← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (g_nonneg n) (Z_pos hW).le) (g_sum.div_const _), tsum_div_const]
  rfl
theorem h_not (W) (hW : 0 ≤ W) : ¬ ∀ R : Unit, Summable fun k : ℕ => (k : ℝ) * Real.log k * (hμ W hW R).real {x | ∑ S, x S = k} := by
  intro h
  have h1 := (h ()).comp_injective (i := fun n : ℕ => 2^(n+1)) (fun a b e => by
    have := Nat.pow_right_injective le_rfl e; omega)
  have hv : ∀ n : ℕ, (hμ W hW ()).real {x | ∑ S, x S = 2^(n+1)} = f W (n+1) / Z W := by
    intro n
    have hs : (fun n (_ : Unit) => kk n) ⁻¹' {x | ∑ S, x S = 2^(n+1)} = {n+1} := by
      ext m
      simp only [Set.preimage_setOf_eq, Finset.univ_unique, Finset.sum_singleton, Set.mem_setOf_eq, Set.mem_singleton_iff]
      unfold kk; split
      · subst m
        have : 0 < 2^(n+1) := Nat.two_pow_pos _
        constructor <;> intro h <;> omega
      · constructor
        · exact fun e => Nat.pow_right_injective le_rfl e
        · intro e; rw [e]
    have : (hμ W hW ()) {x | ∑ S, x S = 2^(n+1)} = hp W (n+1) := by
      show ((P W hW).toMeasure.map (fun n _ => kk n)) _ = _
      rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet, hs,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      rfl
    rw [measureReal_def, this, hp, ENNReal.toReal_ofReal (div_nonneg (f_nonneg hW _) (Z_pos hW).le)]
  have h2 : Summable fun n : ℕ => (Real.log 2 / Z W) * (1 / ((n+1 : ℕ) : ℝ)) := by
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [hv]
    have hz := (Z_pos hW).ne'
    have e : f W (n+1) = 1 / ((n+1 : ℕ):ℝ)^2 / 2^(n+1) := by simp [f, g]
    rw [e]
    push_cast
    rw [Real.log_pow]
    push_cast
    field_simp
  have h3 := (summable_mul_left_iff (div_ne_zero (Real.log_pos one_lt_two).ne' (Z_pos hW).ne')).1 h2
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h3)
theorem T2 : (0:ℝ) ≤ 2 * T := by linarith [T_pos]
def Msup : Matrix Unit Unit ℝ := hM 0
def Msub : Matrix Unit Unit ℝ := hM (2*T)
theorem Msup_gt : 1 < hm 0 := by
  unfold hm; rw [lt_div_iff₀ Z0_pos]; linarith [Z0_le, T_pos]
theorem Msub_lt : hm (2*T) < 1 := by
  unfold hm; rw [div_lt_one (Z_pos T2), Z_eq]; linarith [Z0_pos, T_pos]
theorem hM_radius {W} (hW : 0 ≤ W) : (hM W).realRadius = hm W := Matrix.realRadius_unit (hm_pos hW).le
theorem hM_irr {W} (hW : 0 ≤ W) : (hM W).IsIrreducible :=
  (show (hM W).IsPrimitive from ⟨fun _ _ => (hm_pos hW).le, 1, one_pos, fun _ _ => by rw [pow_one]; exact hm_pos hW⟩).isIrreducible
theorem unit_eig (M : Matrix Unit Unit ℝ) (h : 0 ≤ M () ()) : Matrix.vecMul one1 M = M.realRadius • one1 := by
  rw [Matrix.realRadius_unit h]; funext j; simp [Matrix.vecMul, dotProduct, one1]
theorem unit_eigr (M : Matrix Unit Unit ℝ) (h : 0 ≤ M () ()) : M.mulVec one1 = M.realRadius • one1 := by
  rw [Matrix.realRadius_unit h]; funext j; simp [Matrix.mulVec, dotProduct, one1]
/- survival limits -/
def clin : ℝ := (antitone_tendsto_sum_mul_measureReal_generationVector_ne_zero_div_pow (μ := lin.offspringMeasure) matHalf
  (lin_mean ▸ lin.hasMeanMatrix_offspringMeasure) (by rw [matHalf_radius]; norm_num) one1 (fun _ => zero_le_one)
  (unit_eig _ (matHalf_nonneg _ _))).2.choose
theorem clin_t : Tendsto (fun n => (∑ R, one1 R * (fun R n => (offspringArrayLaw lin.offspringMeasure).real {ω | generationVector (Pi.single R 1) n ω ≠ 0}) R n) / matHalf.realRadius ^ n) atTop (nhds clin) :=
  (antitone_tendsto_sum_mul_measureReal_generationVector_ne_zero_div_pow (μ := lin.offspringMeasure) matHalf
  (lin_mean ▸ lin.hasMeanMatrix_offspringMeasure) (by rw [matHalf_radius]; norm_num) one1 (fun _ => zero_le_one)
  (unit_eig _ (matHalf_nonneg _ _))).2.choose_spec.2
theorem lin_log : ∀ R : Unit, Summable fun k : ℕ => (k : ℝ) * Real.log k * (lin.offspringMeasure R).real {x | ∑ S, x S = k} := by
  intro R
  exact MonotonePolySystem.summable_mul_log_measureReal_offspringMeasure lin R
theorem lin_HM : HasMeanMatrix lin.offspringMeasure matHalf := lin_mean ▸ lin.hasMeanMatrix_offspringMeasure
theorem quad_HM : HasMeanMatrix quad.offspringMeasure matOne := quad_mean ▸ quad.hasMeanMatrix_offspringMeasure
theorem sup_HM : HasMeanMatrix sup.offspringMeasure sup.meanMatrix := sup.hasMeanMatrix_offspringMeasure
/- residue series -/
def b : ℕ → ℝ
  | 0 => 1
  | n+1 => b n * ((n:ℝ) - 1/2) / (n+1)
def a (n : ℕ) : ℝ := if n = 0 then 0 else - b n
def G (w : ℂ) : ℂ := 1 - (1 - w).sqrt
end
end HY.Store.A1
namespace HY.Store.A1
noncomputable section
theorem grows : MultitypeGaltonWatson.GrowsAtOrder matOne 1 (fun _ _ => 1) 1 0 := by
  have hr : matOne.ownRate () = 1 := by rw [unit_ownRate, matOne_radius]
  have hh : DepthTail.ownHeight matOne () = 1 :=
    PricedGrammars.BranchOrLeaveWitness.ownHeight_eq_one matOne_nonneg (fun T h => (h (Subsingleton.elim _ _)).elim) (matOne_pos _ _)
  refine ⟨Filter.Eventually.of_forall fun n => ⟨fun S _ => Or.inr ⟨hr, hh.le⟩, (), one_ne_zero, hr, hh⟩, fun r => ⟨one1, fun _ => zero_le_one, ⟨(), one_pos⟩, fun _ => ?_⟩⟩
  simp [one1]
theorem matOne_class : matOne.IsClass Set.univ :=
  ⟨⟨(), trivial⟩, (Matrix.isIrreducible_iff_stronglyConnectedOn_univ matOne_nonneg).1 matOne_irreducible, fun _ _ _ => trivial⟩
theorem matOne_block : matOne.blockOn Set.univ = matOne := by
  ext i j; simp [Matrix.blockOn]
theorem matOne_comp : matOne.componentRadius (Finset.univ : Finset Unit) ≤ 1 := by
  show (matOne.blockOn ((Finset.univ : Finset Unit) : Set Unit)).realRadius ≤ 1
  rw [Finset.coe_univ, matOne_block, matOne_radius]
theorem ratOne : (Matrix.map (fun _ _ => 1 : Matrix Unit Unit ℚ) Rat.cast : Matrix Unit Unit ℝ) = matOne := by
  ext i j; show ((1:ℚ):ℝ) = 1; exact Rat.cast_one
theorem sup_sq (R S : Unit) : ∫⁻ (x : Unit → ℕ), (x S : ℝ≥0∞) ^ 2 ∂sup.offspringMeasure R ≠ ⊤ := by
  rw [MonotonePolySystem.lintegral_offspringMeasure]
  refine ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
theorem b_nonpos (n : ℕ) : b (n+1) ≤ 0 := by
  induction n with
  | zero => norm_num [b]
  | succ n ih =>
    rw [b]
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ih ?_) (by positivity)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    push_cast; linarith
theorem a_nonneg (n) : 0 ≤ a n := by
  unfold a; split
  · exact le_rfl
  · rename_i h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact neg_nonneg.2 (b_nonpos m)
theorem choose_b (n : ℕ) : Ring.choose (1/2 : ℂ) n * (-1)^n = (b n : ℂ) := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    have h := Ring.choose_smul_choose (1/2 : ℂ) (n := n+1) (k := n) (Nat.le_succ n)
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul] at h
    have hn : ((n:ℂ)+1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have h2 : Ring.choose (1/2 : ℂ) (n+1) = Ring.choose (1/2 : ℂ) n * (1/2 - n) / (n+1) := by
      rw [eq_div_iff hn, ← h]; push_cast; ring
    rw [b, h2, pow_succ]
    push_cast
    rw [← ih]; ring
theorem b_hasSum (w : ℂ) (hw : ‖w‖ < 1) : HasSum (fun n => (b n : ℂ) * w^n) ((1 - w).sqrt) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1/2 : ℂ))).hasSum (y := -w) (by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_neg, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hw)
  have e : (1 - w).sqrt = (1 + (0 + -w)) ^ (1/2 : ℂ) := by
    show (1-w) ^ (2⁻¹ : ℂ) = _
    rw [one_div, zero_add, ← sub_eq_add_neg]
  rw [e]
  refine h.congr_fun fun n => ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, ← choose_b, neg_pow w]
  ring
theorem a_hasSum (w : ℂ) (hw : ‖w‖ < 1) : HasSum (fun n => (a n : ℂ) * w^n) (1 - (1 - w).sqrt) := by
  have h := ((hasSum_ite_eq 0 (1:ℂ)).sub (b_hasSum w hw))
  refine h.congr_fun fun n => ?_
  unfold a
  split
  · subst n; simp [b]
  · simp
theorem a_sum : Summable a := by
  refine summable_of_sum_range_le (c := 1) a_nonneg fun N => ?_
  have hx : ∀ x ∈ Set.Ico (0:ℝ) 1, ∑ n ∈ Finset.range N, a n * x^n ≤ 1 := by
    intro x hx
    have h := a_hasSum (x:ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2)
    have e : (1 - (x:ℂ)).sqrt = ((Real.sqrt (1-x) : ℝ) : ℂ) := by
      show (1-(x:ℂ)) ^ (2⁻¹ : ℂ) = _
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by linarith [hx.2])]; push_cast; rw [one_div]
    rw [e] at h
    have h' : HasSum (fun n => a n * x^n) (1 - Real.sqrt (1-x)) := by
      rw [← Complex.hasSum_ofReal]; push_cast; exact h
    exact (sum_le_hasSum _ (fun n _ => mul_nonneg (a_nonneg n) (pow_nonneg hx.1 n)) h').trans (by linarith [Real.sqrt_nonneg (1-x)])
  have hc : Tendsto (fun x : ℝ => ∑ n ∈ Finset.range N, a n * x^n) (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ n ∈ Finset.range N, a n * 1^n)) :=
    ((continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
  simp only [one_pow, mul_one] at hc
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x h
  exact hx x ⟨h.1.le, h.2⟩
theorem G_an (R θ : ℝ) (hθ : 0 < θ) : AnalyticOnNhd ℂ G (Complex.deltaDomain R θ) := by
  intro z hz
  have hs : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have him : z.im = 0 := by simpa using h2
    have hre : 1 ≤ z.re := by simpa using h1
    have e : z - 1 = ((z.re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    have := hz.2.2
    rw [e, Complex.arg_ofReal_of_nonneg (by linarith), abs_zero] at this
    linarith
  exact analyticAt_const.sub ((Complex.analyticAt_sqrt hs).comp (analyticAt_const.sub analyticAt_id))
theorem G_res : Set.EqOn G (Complex.residueSeries a 1 0) (Metric.ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  unfold Complex.residueSeries G
  simp only [zero_add, one_mul]
  exact (a_hasSum w hw).tsum_eq.symm
theorem G_sing (s : Set ℂ) : (fun w => G w - (1 - ((1:ℝ):ℂ) * (1 - w).sqrt)) =O[nhdsWithin 1 s] fun w => 1 - w := by
  have e : (fun w => G w - (1 - ((1:ℝ):ℂ) * (1 - w).sqrt)) = fun _ => 0 := by funext z; simp [G]
  rw [e]; exact Asymptotics.isBigO_zero _ _
theorem quad_crit : DepthTail.IsCriticalClass quad.meanMatrix Set.univ := by
  rw [quad_mean]
  refine ⟨matOne_class, ?_⟩
  rw [matOne_block]
  exact (Matrix.spectralRadius_eq_one_iff_realRadius _).2 matOne_radius
theorem matOne_ownRate : matOne.ownRate () = 1 := by rw [unit_ownRate, matOne_radius]
theorem matOne_height : DepthTail.ownHeight matOne () = 1 :=
  PricedGrammars.BranchOrLeaveWitness.ownHeight_eq_one matOne_nonneg (fun T h => (h (Subsingleton.elim _ _)).elim) (matOne_pos _ _)
theorem quad_height (c : Unit) : DepthTail.ruleHeight quad.meanMatrix c = 1 := by
  have h := matOne_height
  unfold DepthTail.ownHeight at h
  rw [matOne_ownRate, inv_one, one_smul] at h
  rw [quad_mean]; exact h
theorem quad_per (c₀ : (Set.univ : Set Unit)) : (quad.meanMatrix.submatrix Subtype.val Subtype.val).IsPeriod c₀ 1 := by
  have h : (quad.meanMatrix.submatrix (Subtype.val : ↥(Set.univ : Set Unit) → Unit) Subtype.val).IsPrimitive := by
    refine ⟨fun i j => ?_, 1, one_pos, fun i j => ?_⟩
    · rw [quad_mean]; exact matOne_nonneg i.1 j.1
    · rw [pow_one, quad_mean]; exact matOne_pos i.1 j.1
  exact (h.isIrreducible_and_isPeriod_one c₀).2
def M3 : Matrix (Fin 3) (Fin 3) ℝ := (BranchOrStopWitness.branchOrStop FixedVectorsWitness.table).meanMatrix (BranchOrStopWitness.branchLaw FixedVectorsWitness.table)
theorem sw_ex : ∃ w, DepthTail.IsLeadingVectorFamily (branchOrHalt.meanMatrix superRows) 1 () w := by
  obtain ⟨w, _, h, _⟩ := PricedGrammars.Skeleton.exists_leadingLimits (G := branchOrHalt) superRows superRows_proper (R := ()) (superRows_ownRate_gt ()) (H := 1) one_pos (superRows_period () 1)
  exact ⟨w, h⟩
def sw : Set Unit → Unit → ℝ := sw_ex.choose
theorem sw_spec : DepthTail.IsLeadingVectorFamily (branchOrHalt.meanMatrix superRows) 1 () sw := sw_ex.choose_spec
theorem sw_class : DepthTail.IsLeadingCyclicClass (branchOrHalt.meanMatrix superRows) 1 () Set.univ := by
  have hc : (branchOrHalt.meanMatrix superRows).IsClass Set.univ :=
    ⟨⟨(), trivial⟩, (Matrix.isIrreducible_iff_stronglyConnectedOn_univ superRows_irreducible.nonneg).1 superRows_irreducible, fun _ _ _ => trivial⟩
  refine ⟨by rwa [pow_one], Set.univ, ⟨hc, ?_, ⟨(), trivial, Or.inl rfl⟩⟩, le_rfl, fun c _ => rfl⟩
  have e : (branchOrHalt.meanMatrix superRows).blockOn Set.univ = branchOrHalt.meanMatrix superRows := by
    ext i j; simp [Matrix.blockOn]
  rw [e, unit_ownRate]
theorem sw_height : DepthTail.ownHeight (branchOrHalt.meanMatrix superRows) () = 1 :=
  PricedGrammars.BranchOrLeaveWitness.ownHeight_eq_one superRows_irreducible.nonneg (fun T h => (h (Subsingleton.elim _ _)).elim)
    (by rw [superRows, boom_mean_apply]; norm_num)
theorem tw_ex : ∃ w, DepthTail.IsLeadingVectorFamily M3 1 (0 : Fin 3) w := by
  have h := FixedVectorsWitness.exists_fixed_ne_smul_leadingVector
  have h1 : M3.ownRate 0 = 3/2 := h.1
  obtain ⟨w, _, h2, _⟩ := PricedGrammars.Skeleton.exists_leadingLimits (G := BranchOrStopWitness.branchOrStop FixedVectorsWitness.table) (BranchOrStopWitness.branchLaw FixedVectorsWitness.table) (BranchOrStopWitness.isProperLaw_branchLaw _) (R := 0) (show 1 < M3.ownRate 0 by rw [h1]; norm_num) (H := 1) one_pos h.2.2.1
  exact ⟨w, h2⟩
def tw : Set (Fin 3) → Fin 3 → ℝ := tw_ex.choose
theorem tw_spec : DepthTail.IsLeadingVectorFamily M3 1 (0 : Fin 3) tw := tw_ex.choose_spec
theorem tw_class : DepthTail.IsLeadingCyclicClass M3 1 (0 : Fin 3) {0} := FixedVectorsWitness.exists_fixed_ne_smul_leadingVector.2.2.2.1
theorem tw_height : 1 < DepthTail.ownHeight M3 (0 : Fin 3) := by
  have h : DepthTail.ownHeight M3 (0 : Fin 3) = 2 := FixedVectorsWitness.exists_fixed_ne_smul_leadingVector.2.1
  omega
end
end HY.Store.A1
namespace HY.Store.A1
noncomputable section
theorem matOne_eig (i : Unit) : (matOne *ᵥ one1) i = 1 * one1 i := by
  simp [Matrix.mulVec, dotProduct, matOne, one1]
theorem matOne_eigs : matOne *ᵥ one1 = (1:ℝ) • one1 := by funext i; exact matOne_eig i
theorem matOne_ge (i : Unit) : 0 * one1 i ≤ (matOne *ᵥ one1) i := by rw [matOne_eig]; simp [one1]
theorem sup_eig : sup.meanMatrix *ᵥ one1 = (3/2 : ℝ) • one1 := by
  funext j
  have h := sup_mean_apply () ()
  cases j
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, one1, smul_eq_mul]
  exact congrArg (· * (1:ℝ)) h
theorem hM_eig (W : ℝ) : hM W *ᵥ one1 = hm W • one1 := by
  funext j; simp [Matrix.mulVec, dotProduct, hM, one1]
theorem empty_hfin (C : Finset Empty) : ¬ (constSystem Empty).IsFinalComponent C := by
  rintro ⟨⟨R, _⟩, _⟩; exact R.elim
def d0u : ProbabilityMeasure (Unit → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
def d0 : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
theorem d0u_ae : ∀ᵐ (x : Unit → ℝ) ∂(d0u : Measure (Unit → ℝ)), 0 ≤ x := by
  show ∀ᵐ x ∂Measure.dirac (0 : Unit → ℝ), 0 ≤ x
  rw [ae_dirac_eq]; exact le_refl (0 : Unit → ℝ)
theorem d0_ae : ∀ᵐ (x : ℝ) ∂(d0 : Measure ℝ), 0 ≤ x := by
  show ∀ᵐ x ∂Measure.dirac (0 : ℝ), 0 ≤ x
  rw [ae_dirac_eq]; exact le_refl (0 : ℝ)
theorem nz (x : Fin 3 → ℝ) (h : ∀ (w : Set (Fin 3) → Fin 3 → ℝ), DepthTail.IsLeadingVectorFamily M3 1 (0 : Fin 3) w → ¬∃ t : ℝ, x = t • w {0}) : ∃ T, x T ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h tw tw_spec ⟨0, by funext T; simp [hc T]⟩
theorem alt_prod : ∀ R, PricedGrammars.YaglomWitness.alternatingPair.IsProductive R := fun _ =>
  Skeleton.IsProductive.step (1 : Fin 2) fun S h => absurd (by simp) h
theorem started_prod : ∀ R, PricedGrammars.StartedPairWitness.startedPair.IsProductive R := fun _ =>
  Skeleton.IsProductive.step (1 : Fin 2) fun S h => absurd (by simp) h
theorem box_inner (m : ShareBoxBoundaryWitness.skeleton.ProdFun) (h : m = ShareBoxBoundaryWitness.innerShares 1) (R : Fin 2) :
    m R ∈ RowPolytope.boxRows (ShareBoxBoundaryWitness.innerLower R) (ShareBoxBoundaryWitness.innerUpper R) 2 := by
  subst h
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases R <;> norm_num [ShareBoxBoundaryWitness.innerShares, ShareBoxBoundaryWitness.innerLower, ShareBoxBoundaryWitness.innerUpper]
  · show ∑ i : Fin 2, ShareBoxBoundaryWitness.innerShares 1 R i = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> norm_num [ShareBoxBoundaryWitness.innerShares]
theorem inner_ne : ShareBoxBoundaryWitness.innerShares 1 ≠ ShareBoxBoundaryWitness.innerShares (2 * √7 / 5) := by
  intro h
  have h1 := congrFun (congrFun h 1) (0 : Fin 2)
  change (1:ℝ) = 2 * √7 / 5 at h1
  have h2 : √7 = 5/2 := by linarith
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  rw [h2] at h3; norm_num at h3
theorem lean_box (R : Fin 2) : ShareBoxBoundaryWitness.leanShares 1 R ∈ RowPolytope.boxRows (ShareBoxBoundaryWitness.leanLower R) (ShareBoxBoundaryWitness.leanUpper R) 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases R <;> fin_cases i <;> norm_num [ShareBoxBoundaryWitness.leanShares, ShareBoxBoundaryWitness.leanLower, ShareBoxBoundaryWitness.leanUpper]
  · show ∑ i : Fin 2, ShareBoxBoundaryWitness.leanShares 1 R i = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> norm_num [ShareBoxBoundaryWitness.leanShares]
theorem lean_ne (t : ℝ) (ht : t ≠ 1) : ShareBoxBoundaryWitness.leanShares 1 ≠ ShareBoxBoundaryWitness.leanShares t := by
  intro h
  have h1 := congrFun (congrFun h 0) (0 : Fin 2)
  change (1:ℝ) = t at h1
  exact ht h1.symm
theorem lean_solved (t : ℝ) (x : Fin 2 → ℝ) (hx : x = ![2 / (t / 3 + (2 - t) / (11/4)), 2]) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    ShareBoxBoundaryWitness.IsSolvedWithFixedRow ShareBoxBoundaryWitness.leanCharge (ShareBoxBoundaryWitness.leanShares t) 1 (fun _ => 1/2) x := by
  subst hx
  have hd : 0 < t / 3 + (2 - t) / (11/4) := by
    rcases lt_or_ge 0 t with h | h
    · exact add_pos_of_pos_of_nonneg (by linarith) (div_nonneg (by linarith) (by norm_num))
    · have : t = 0 := le_antisymm h ht0
      subst this; norm_num
  have hm0 : ∀ i : Fin 2, TiedRowsWitness.skeleton.mult 0 i 1 = if (i:ℕ) = 0 then 1 else 0 := by decide
  have hm00 : ∀ i : Fin 2, TiedRowsWitness.skeleton.mult 0 i 0 = 0 := by decide
  have hm1 : ∀ (i : Fin 2) (S : Fin 2), TiedRowsWitness.skeleton.mult 1 i S = 0 := by decide
  refine ⟨fun R => ?_, fun R hR => ?_, ?_⟩
  · fin_cases R
    · exact (div_pos two_pos hd).le
    · norm_num
  · have hR0 : R = 0 := by revert hR; fin_cases R <;> simp
    subst hR0
    show (2:ℕ) / ∑ p : Fin 2, ShareBoxBoundaryWitness.leanShares t 0 p * (TiedRowsWitness.skeleton.prodCharge ShareBoxBoundaryWitness.leanCharge _ (R := 0) p)⁻¹ = _
    simp [Fin.sum_univ_two, Skeleton.prodCharge, hm0, hm00, ShareBoxBoundaryWitness.leanShares, ShareBoxBoundaryWitness.leanCharge]
    norm_num [div_eq_mul_inv]
  · show (2:ℝ) = ∑ p : Fin 2, (1/2 : ℝ) * TiedRowsWitness.skeleton.prodCharge ShareBoxBoundaryWitness.leanCharge _ (R := 1) p
    simp [Fin.sum_univ_two, Skeleton.prodCharge, hm1, ShareBoxBoundaryWitness.leanCharge]
    norm_num
def mt (t : ℕ) : PricedGrammars.Book.ChapterI.witnessRowSum.ProdFun := fun R p =>
  if PricedGrammars.Book.ChapterI.witnessRowSumFace R p = 0 then 1/((t:ℝ)+2) else 2 - 1/((t:ℝ)+2)
theorem face_vals (R p) : PricedGrammars.Book.ChapterI.witnessRowSumFace R p = 0 ∨ PricedGrammars.Book.ChapterI.witnessRowSumFace R p = 2 := by
  unfold PricedGrammars.Book.ChapterI.witnessRowSumFace; split_ifs <;> simp
theorem mt_lim : Tendsto mt atTop (nhds PricedGrammars.Book.ChapterI.witnessRowSumFace) := by
  have h : Tendsto (fun t : ℕ => 1/((t:ℝ)+2)) atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp]; push_cast; ring
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
  have h2 : Tendsto (fun t : ℕ => 2 - 1/((t:ℝ)+2)) atTop (nhds 2) := by simpa using h.const_sub 2
  unfold mt
  rcases face_vals R p with e | e
  · simpa only [e, if_true] using h
  · simpa only [e, two_ne_zero, if_false] using h2
theorem mt_share (t : ℕ) : PricedGrammars.Book.ChapterI.witnessRowSum.IsShareVector (mt t) := by
  have h0 : 0 < 1/((t:ℝ)+2) := by positivity
  have h1 : 1/((t:ℝ)+2) ≤ 1/2 := div_le_div_of_nonneg_left zero_le_one two_pos (by have : (0:ℝ) ≤ t := Nat.cast_nonneg t; linarith)
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold mt; split_ifs <;> linarith
  · show ∑ p : Fin 2, mt t R p = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> simp [mt, PricedGrammars.Book.ChapterI.witnessRowSumFace]
theorem mt_un (t : ℕ) : PricedGrammars.Book.ChapterI.witnessRowSum.IsUnnormalizedShares (mt t) := share_unnormalized _ (mt_share t)
end
end HY.Store.A1
namespace HY.Store.A1
noncomputable section
theorem recharged_prod0 : PricedGrammars.Book.ChapterI.rechargedSetGrammar.IsProductive 0 :=
  Skeleton.IsProductive.step (⟨0, by decide⟩) fun S h => absurd (by revert S; decide) h
end
end HY.Store.A1
namespace HY.Store.A1
theorem refusal_prod : PricedGrammars.Book.ChapterI.refusalSkeleton.Productive := by
  have h1 : PricedGrammars.Book.ChapterI.refusalSkeleton.IsProductive 1 := Skeleton.IsProductive.step (1 : Fin 2) fun S h => absurd (by revert S; decide) h
  have h2 : PricedGrammars.Book.ChapterI.refusalSkeleton.IsProductive 2 := Skeleton.IsProductive.step (1 : Fin 2) fun S h => absurd (by revert S; decide) h
  intro R
  fin_cases R
  · refine Skeleton.IsProductive.step (0 : Fin 2) fun S h => ?_
    have : S = 1 := by revert h; revert S; decide
    exact this ▸ h1
  · exact h1
  · exact h2
theorem startedPair_classes_false (C C' : Set (Fin 3))
    (a : DepthTail.IsCriticalClass (StartedPairWitness.startedPair.meanMatrix StartedPairWitness.startedPairLaw) C)
    (b : DepthTail.IsCriticalClass (StartedPairWitness.startedPair.meanMatrix StartedPairWitness.startedPairLaw) C')
    (hne : C ≠ C') : False := by
  rw [StartedPairWitness.meanMatrix_startedPairLaw] at a b
  exact hne (((StartedPairWitness.isCriticalClass_iff C).1 a).trans ((StartedPairWitness.isCriticalClass_iff C').1 b).symm)
end HY.Store.A1

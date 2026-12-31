/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.Classical.Analysis.CriticalStepRecursion
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# The derivation near its root, given that it reaches depth `n`, where derivations finish

For a proper law whose derivations all finish, condition on a node at depth `n` and let `n → ∞`. The
production of the root and the census of generation `m` then converge, at every positive critical
height of the root. In the limit the probability that the census of generation `m` is `j` is its
probability under the law times `⟨j, κ⟩ / κ_R`, `κ` the tail vector of the root's critical height,
and generation `m` keeps a rule where `κ` is positive.

## Main results

* `PricedGrammars.DepthTail.IsTailVector.tendsto_cond_no_rule_of_height` — given that generation `n`
  is not empty, generation `m` holds a rule where `κ` is positive with a probability tending to one.
* `PricedGrammars.Skeleton.exists_isTailVector_of_finish` — the tail vectors of a grammar whose
  derivations finish.
* `PricedGrammars.Skeleton.tendsto_root_cond_lt_height_tailVector` — the production of the root.
* `PricedGrammars.Skeleton.tendsto_cond_derivCensus_tailVector` — the census of generation `m`.

## Modeling decisions

* "Every derivation finishes" is that the derivations from each rule have total mass one.
* A node at depth `n` is height greater than `n`; conditioning is the ratio of two masses.

## Scope

* Finite skeletons and proper laws whose derivations finish; rules where the tail vector is
  positive; a fixed generation `m`, without a rate.
-/

@[expose] public section

open Filter MonotonePolySystem MeasureTheory ProbabilityTheory MultitypeGaltonWatson
  PricedGrammars.DepthTail
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- The tail vector at critical height `k + 1` is also the limit of `n ^ (2 ^ (-k)) (1 - 𝔉^n(0)_R)`,
at a rule of critical height at most `k + 1`. -/
theorem IsTailVector.tendsto_rpow_mul {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector F k κ) {R : V}
    (hR : ruleHeight F.meanMatrix R ≤ k + 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) * (1 - F.evalReal^[n] 0 R)) atTop
      (𝓝 (κ R)) := by
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ ((1 / 2 : ℝ) ^ k)) atTop
      (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const
      (p := (1 / 2 : ℝ) ^ k) (Or.inr (pow_pos one_half_pos k).le)
    rwa [Real.one_rpow] at this
  have h4 := h3.mul (hκ.tendsto R hR)
  rw [one_mul] at h4
  refine h4.congr fun n => ?_
  rw [Real.decayScale, Real.div_rpow (Nat.cast_nonneg n) (by positivity),
    Real.rpow_neg (by positivity)]
  have := (Real.rpow_pos_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    ((1 / 2 : ℝ) ^ k)).ne'
  field_simp

/-- **Generation `m` keeps the critical height of the root.** At a rule `R` with `κ_R > 0`, given
that generation `n` is not empty, the probability that generation `m` holds no rule `S` with
`κ_S > 0` tends to zero as `n → ∞`, at every fixed `m`. Here the system is probabilistic and `κ` is
its tail vector at critical height `k + 1`. -/
theorem IsTailVector.tendsto_cond_no_rule_of_height
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (hF : F.IsProbabilistic) {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector F k κ) (R : V) (hR : 0 < κ R) (m : ℕ) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | ∀ S, 0 < κ S → generationVector (Pi.single R 1) m ω S = 0}) atTop (𝓝 0) := by
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hRd := ((hκ.pos_iff R).1 hR).2
  have hpos : ∀ᶠ n in atTop, (offspringArrayLaw F.offspringMeasure)
      {ω | generationVector (Pi.single R 1) n ω ≠ 0} ≠ 0 := by
    filter_upwards [(hκ.tendsto R hRd).eventually (lt_mem_nhds hR)] with n hn
    have hy : 0 < 1 - F.evalReal^[n] 0 R := by
      by_contra hcon
      have : (1 - F.evalReal^[n] 0 R) / Real.decayScale ((1 / 2 : ℝ) ^ k) n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (Real.decayScale_pos _ n).le
      linarith
    intro h0
    have := measureReal_generationVector_ne_zero_single F.offspringMeasure R n
    rw [measureReal_def, h0, ENNReal.toReal_zero, hg] at this
    linarith
  have hb : HasSum (fun j : V → ℕ => ((fun S => (j S : ℝ)) ⬝ᵥ κ) *
      (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R 1) m ω = j} / κ R) 1 := by
    have h := (hasSum_dotProduct_mul_measureReal_generationVector (F := F) R κ m).div_const (κ R)
    rwa [hκ.pow_mulVec_apply hF m hRd, div_self hR.ne'] at h
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_
    (tendsto_tsum_abs_cond_generationVector hF hκ R hR m)
  filter_upwards [hpos] with n hn
  have := cond_isProbabilityMeasure (μ := offspringArrayLaw F.offspringMeasure) hn
  have hA := hasSum_indicator_measureReal_eq ((offspringArrayLaw F.offspringMeasure)[|{ω |
    generationVector (Pi.single R 1) n ω ≠ 0}]) (measurable_generationVector (Pi.single R 1) m)
    {j : V → ℕ | ∀ S, 0 < κ S → j S = 0}
  have ha := hasSum_indicator_measureReal_eq ((offspringArrayLaw F.offspringMeasure)[|{ω |
    generationVector (Pi.single R 1) n ω ≠ 0}]) (measurable_generationVector (Pi.single R 1) m)
    Set.univ
  rw [Set.indicator_univ] at ha
  have hsum := (ha.summable.sub hb.summable).abs
  refine hasSum_le (fun j => ?_) hA hsum.hasSum
  by_cases hj : j ∈ {j : V → ℕ | ∀ S, 0 < κ S → j S = 0}
  · rw [Set.indicator_of_mem hj]
    have hbj : (fun S => (j S : ℝ)) ⬝ᵥ κ = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      rcases (hκ.nonneg S).eq_or_lt with h0 | h1
      · rw [← h0, mul_zero]
      · change ((j S : ℕ) : ℝ) * κ S = 0
        rw [hj S h1]; simp
    rw [hbj, zero_mul, zero_div, sub_zero]
    exact le_abs_self _
  · rw [Set.indicator_of_notMem hj]
    exact abs_nonneg _

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

open scoped Classical in
/-- When every derivation of a proper law finishes, its offspring system has spectral radius at
most one and every critical class has a branching production. -/
theorem radius_le_one_and_branching_of_finish {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q)
    (hmass : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) :
    spectralRadius ℂ ((G.offspringSystem Q hQ.1).meanMatrix.map Complex.ofReal) ≤ 1 ∧
    ∀ C, DepthTail.IsCriticalClass (G.offspringSystem Q hQ.1).meanMatrix C → ∃ R ∈ C, ∃ k,
      0 < (G.offspringSystem Q hQ.1).coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then (G.offspringSystem Q hQ.1).exponent R k S else 0 := by
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  have hls := (Skeleton.forall_mass_rowsLaw_eq_one_iff hQ).1 hmass
  have hnf : ∀ C : Finset V, ¬ (G.offspringSystem Q hQ.1).IsFinalComponent C := by
    intro C hCf
    obtain ⟨x, hx⟩ := hCf.1
    have hxC : x ∈ C := by
      have := Matrix.self_mem_sccClass (G.offspringSystem Q hQ.1).meanMatrix x
      rw [← hx] at this
      exact Finset.mem_coe.1 this
    have h0 := (G.offspringSystem Q hQ.1).leastSolution_eq_zero_of_isFinalComponent hCf hxC
    rw [hls] at h0
    exact one_ne_zero h0
  exact ⟨((G.offspringSystem Q hQ.1).leastSolution_eq_one_iff hF hnf).1 hls,
    fun C hC => exists_two_le_of_leastSolution_eq_one hls hC⟩

/-- **The tail vector of a grammar whose derivations finish**, at critical height `k + 1`: a vector
`κ` with `n ^ (2 ^ (-k)) Q_R(height > n) → κ_R` at every rule of critical height at most `k + 1`,
positive exactly at critical height `k + 1`. Here `Q` is a proper law. -/
theorem exists_isTailVector_of_finish {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hmass : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) (k : ℕ) :
    ∃ κ : V → ℝ, IsTailVector (G.offspringSystem Q hQ.1) k κ ∧
      (∀ R, 0 < κ R ↔ ruleHeight (G.meanMatrix Q) R = k + 1) ∧
      ∀ R, ruleHeight (G.meanMatrix Q) R ≤ k + 1 →
        Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
            DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop (𝓝 (κ R)) := by
  obtain ⟨κ, hκ⟩ := exists_isTailVector (Skeleton.isProbabilistic_offspringSystem hQ)
    (radius_le_one_and_branching_of_finish Q hQ hmass).1
      (radius_le_one_and_branching_of_finish Q hQ hmass).2 k
  refine ⟨κ, hκ, fun R => hκ.pos_iff_ruleHeight_eq R, fun R hR => ?_⟩
  refine (hκ.tendsto_rpow_mul hR).congr fun n => ?_
  rw [Skeleton.toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ hmass n R]

open scoped Classical in
/-- **The production of the root, given a node at depth `n`.** `Q` is a proper law whose
derivations all finish, `κ` the tail vector at critical height `k + 1`, `R` a rule with `κ_R >
0` and `p` a production of `R`: the probability that the root applies `p`, given a node at depth
`n`, tends to `Q(p|R) · Σ_S c_p(S) κ_S / κ_R`. -/
theorem tendsto_root_cond_lt_height_tailVector {G : Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hmass : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V} (hR : 0 < κ R)
    (p : G.Production R) :
    Tendsto (fun n : ℕ =>
        (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧ n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 (Q R p * (∑ S, (G.mult R p S : ℝ) * κ S) / κ R)) := by
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF0 : F.IsProbabilistic := Skeleton.isProbabilistic_offspringSystem hQ
  have h0 : ∀ m S, 0 ≤ F.evalReal^[m] 0 S := fun m S => F.iterate_evalReal_nonneg m S
  have h1 : ∀ m S, F.evalReal^[m] 0 S ≤ 1 := fun m S => F.iterate_evalReal_le_one hF0 m S
  have hRd := ((hκ.pos_iff R).1 hR).2
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = Real.decayScale ((1 / 2 : ℝ) ^ k) := ⟨_, rfl⟩
  have hs0 : ∀ n, 0 < s n := fun n => by rw [hs]; exact Real.decayScale_pos _ n
  have hsl : Tendsto s atTop (𝓝 0) := by
    rw [hs]; exact Real.tendsto_decayScale_zero (pow_pos one_half_pos k)
  have hid : ∀ i : ℕ,
      (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧ i + 1 < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if i + 1 < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      Q R p * (1 - ∏ S, (1 - (1 - F.evalReal^[i] 0 S)) ^ G.mult R p S) /
        (1 - F.evalReal^[i + 1] 0 R) := by
    intro i
    rw [Skeleton.tsum_root_lt_height_rowsLaw hQ hmass p i,
      Skeleton.toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ hmass, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hQ.1 R p)]
    have hprod : ∏ S, ENNReal.ofReal (F.evalReal^[i] 0 S) ^ G.mult R p S =
        ENNReal.ofReal (∏ S, F.evalReal^[i] 0 S ^ G.mult R p S) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (h0 i S) _]
      exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (h0 i S) _).symm
    have hle : ∏ S, F.evalReal^[i] 0 S ^ G.mult R p S ≤ 1 :=
      Finset.prod_le_one (fun S _ => pow_nonneg (h0 i S) _) fun S _ =>
        pow_le_one₀ (h0 i S) (h1 i S)
    rw [hprod, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hle) ENNReal.one_ne_top,
      ENNReal.toReal_one,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun S _ => pow_nonneg (h0 i S) _)]
    simp only [sub_sub_cancel]
    rfl
  rw [← tendsto_add_atTop_iff_nat 1]
  rcases (hQ.1 R p).eq_or_lt with hq0 | hq
  · rw [← hq0, zero_mul, zero_div]
    refine tendsto_const_nhds.congr fun i => ?_
    rw [hid, ← hq0, zero_mul, zero_div]
  · have hlimS : ∀ S ∈ Finset.univ, G.mult R p S ≠ 0 →
        Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / s n) atTop (𝓝 (κ S)) := fun S _ hS => by
      have := hκ.tendsto S
        (Nat.le_of_lt_succ (ruleHeight_lt_of_apply_ne_zero F.meanMatrix_nonneg (k := k + 2) (by
            omega)
        (meanMatrix_pos_of_exponent_ne_zero (F := F) (i := p) hq hS).ne'))
      rwa [← hs] at this
    have hnum : Tendsto (fun n => (1 - ∏ S, (1 - (1 - F.evalReal^[n] 0 S)) ^ G.mult R p S) / s n)
        atTop (𝓝 (∑ S, (G.mult R p S : ℝ) * κ S)) := by
      simp only [sub_sub_cancel]
      exact Finset.tendsto_one_sub_prod_pow_div Finset.univ (G.mult R p)
        (fun S hS hne => tendsto_one_of_tendsto_one_sub_div hs0 hsl (hlimS S hS hne)) hlimS
    have hden : Tendsto (fun i => (1 - F.evalReal^[i + 1] 0 R) / s i) atTop (𝓝 (κ R)) := by
      have ha := (hκ.tendsto R hRd).comp (tendsto_add_atTop_nat 1)
      have hb := ha.mul (Real.tendsto_decayScale_succ_div ((1 / 2 : ℝ) ^ k))
      rw [mul_one] at hb
      refine hb.congr fun n => ?_
      simp only [Function.comp_apply, hs]
      have := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) (n + 1)).ne'
      have := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) n).ne'
      field_simp
    have h := ((tendsto_const_nhds (x := Q R p)).mul hnum).div hden hR.ne'
    refine h.congr fun i => ?_
    simp only [Pi.div_apply]
    rw [hid, ← mul_div_assoc, div_div_div_cancel_right₀ (hs0 i).ne']

open scoped Classical in
/-- **Generation `m`, given a node at depth `n`.** `Q` is a proper law whose derivations all
finish, `κ` the tail vector at critical height `k + 1`, `R` a rule with `κ_R > 0`: the law of
the census of generation `m` given a node at depth `n` converges, at every value and in total
variation, to `j ↦ ⟨j, κ⟩ Q_R(gen_m = j) / κ_R`; the differences are summable at every `n`. -/
theorem tendsto_cond_derivCensus_tailVector {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hmass : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) (R : V) (hR : 0 < κ R)
    (m : ℕ) :
    let condMass : (V → ℕ) → ℕ → ℝ := fun j n =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
          DerivationLaw.derivCensus τ m = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
            else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : (V → ℕ) → ℝ := fun j => ((fun S => (j S : ℝ)) ⬝ᵥ κ) *
      (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ m = j then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / κ R
    (∀ j : V → ℕ, Tendsto (condMass j) atTop (𝓝 (lim j))) ∧
    (∀ n : ℕ, Summable fun j : V → ℕ => |condMass j n - lim j|) ∧
    Tendsto (fun n => ∑' j : V → ℕ, |condMass j n - lim j|) atTop (𝓝 0) := by
  intro condMass lim
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure hF
  have hRd := ((hκ.pos_iff R).1 hR).2
  refine ⟨fun j => ?_, fun n => ?_, ?_⟩
  · exact ((IsTailVector.tendsto_cond_generationVector hκ R hR m j).congr'
      ((eventually_ge_atTop m).mono fun n hn =>
        (Skeleton.toReal_div_toReal_tsum_lt_height_eq_cond hQ hmass hn R j).symm)).mono_right
      (le_of_eq (congrArg 𝓝 (congrArg (fun x => ((fun S => (j S : ℝ)) ⬝ᵥ κ) * x / κ R)
        (congrArg ENNReal.toReal
          (Skeleton.tsum_ite_derivCensus_eq_measure hQ hmass R m j)).symm)))
  · have hsplit : ∑' j : V → ℕ, (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
        DerivationLaw.derivCensus τ m = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
          else 0) =
        ∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0 := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun τ => ?_
      by_cases hτ : n < DerivationLaw.height τ
      · rw [tsum_eq_single (DerivationLaw.derivCensus τ m) fun j hj => if_neg fun h' =>
          hj h'.2.symm, if_pos ⟨hτ, rfl⟩, if_pos hτ]
      · simp [hτ]
    have hle : (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) ≤ 1 := by
      calc _ ≤ ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ :=
            ENNReal.tsum_le_tsum fun τ => by split_ifs <;> simp
        _ = 1 := hmass R
    refine summable_abs_iff.2 (Summable.sub (Summable.div_const (ENNReal.summable_toReal ?_) _)
      ?_)
    · rw [hsplit]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    · refine ((hasSum_dotProduct_mul_measureReal_generationVector (F := G.offspringSystem Q hQ.1) R
        κ
        m).summable.div_const (κ R)).congr fun j => ?_
      change _ = ((fun S => (j S : ℝ)) ⬝ᵥ κ) * (∑' τ : G.Derivation R,
        if DerivationLaw.derivCensus τ m = j then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / κ R
      rw [Skeleton.tsum_ite_derivCensus_eq_measure hQ hmass R m j]
      rfl
  · exact (IsTailVector.tendsto_tsum_abs_cond_generationVector hF hκ R hR m).congr'
      ((eventually_ge_atTop m).mono fun n hn => tsum_congr fun j =>
        congrArg₂ (fun a b => |a - b|)
          (Skeleton.toReal_div_toReal_tsum_lt_height_eq_cond hQ hmass hn R j).symm
          (congrArg (fun x => ((fun S => (j S : ℝ)) ⬝ᵥ κ) * x / κ R)
            (congrArg ENNReal.toReal
              (Skeleton.tsum_ite_derivCensus_eq_measure hQ hmass R m j)).symm))

end PricedGrammars.Skeleton

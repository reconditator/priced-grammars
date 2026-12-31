/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.IndependentDrawsCountSystem
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Integration
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.Countable.PooledConsistency

/-!
# The count frequencies of independent draws

Draw finished derivations from a start `s` independently from a law `Q` that finishes from `s`. This
module proves that, almost surely, the lower limit of the count frequency of a production, at a rule
the law visits from `s`, is at least the probability of the production, with no hypothesis on the
expected visits or on any expected charge.

## Main results

* `CountableSkeleton.ae_rows_le_liminf_countFreq` — almost surely the probability of a production of
  a visited rule is at most the lower limit of its count frequency.
* `CountableSkeleton.exists_ae_eventually_mul_le_visits` — almost surely, from some `n` on, a
  visited rule is visited at least `c n` times in the first `n` draws, for a constant `c > 0`;
  pairwise independence suffices.
* `CountableSkeleton.lintegral_useProd_drawCounts_le_one` — a product of factors over the uses of
  `n` draws has a mean of at most one, when at every rule the factors have a mean of at most one
  under the row of the law.

## Modeling decisions

* **The data model**: random derivations `Y i` from `s`, jointly independent, each with the law
  `CountableSkeleton.derivPMF` of `Q`; `CountableSkeleton.drawCounts` is the vector of the uses of
  the first `n`, in the natural numbers.
* **The comparison** is between the law and rows that differ from it at one rule, the row times the
  factors. These rows serve the estimate only; no grammar receives them.

## Scope

* Only the lower limit is treated here. The expected visits to the rule may be infinite.

## Tags

count frequencies, independent draws, exponential bound, lower limit
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Multiplicative factors along a derivation -/

/-- The product over the uses of a count vector of a factor for each production. -/
def IntegerCounts.useProd (w : ∀ R, G.Production R → ℝ≥0∞) (N : G.IntegerCounts) : ℝ≥0∞ :=
  N.prod fun q k => w q.1 q.2 ^ k

theorem IntegerCounts.useProd_add (w : ∀ R, G.Production R → ℝ≥0∞) (N M : G.IntegerCounts) :
    (N + M).useProd w = N.useProd w * M.useProd w := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem IntegerCounts.useProd_sum (w : ∀ R, G.Production R → ℝ≥0∞) {ι : Type*} (s : Finset ι)
    (f : ι → G.IntegerCounts) : (∑ i ∈ s, f i).useProd w = ∏ i ∈ s, (f i).useProd w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Finsupp.prod_zero_index
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, IntegerCounts.useProd_add, ih]

theorem IntegerCounts.useProd_single (w : ∀ R, G.Production R → ℝ≥0∞)
    (q : Σ R, G.Production R) (k : ℕ) :
    IntegerCounts.useProd w (Finsupp.single q k : G.IntegerCounts) = w q.1 q.2 ^ k :=
  Finsupp.prod_single_index (h := fun (q : Σ R, G.Production R) (k : ℕ) => w q.1 q.2 ^ k)
    (pow_zero _)

/-- The mass of a derivation under a row function with a factor on each production is the mass
times the product of the factors over the uses. -/
theorem derivMass_mul_useProd (Q w : ∀ R, G.Production R → ℝ≥0∞) {R : V} (τ : G.Derivation R) :
    G.derivMass (fun R p => Q R p * w R p) τ = G.derivMass Q τ * τ.useVector.useProd w := by
  induction τ with
  | node p ch ih =>
    rw [derivMass_node, derivMass_node, Derivation.useVector_node, IntegerCounts.useProd_add,
      IntegerCounts.useProd_sum]
    simp_rw [IntegerCounts.useProd_sum, ih, prod_mul_distrib]
    rw [IntegerCounts.useProd_single, pow_one]
    ring

/-! ### The factors at one production -/

open Classical in
/-- The factor `a` at the production `p`, `b` at the other productions of its rule, `1`
elsewhere. -/
def oneProductionFactor {R : V} (p : G.Production R) (a b : ℝ≥0∞) : ∀ T, G.Production T → ℝ≥0∞ :=
  fun T q => if (⟨T, q⟩ : Σ T, G.Production T) = ⟨R, p⟩ then a else if T = R then b else 1

/-- The product of the factors over the uses of a count vector, from the uses of `p` and the visits
of `R`; the factor `b` at the uses of `p` stands on both sides, so that nothing is divided. -/
theorem useProd_oneProductionFactor_mul {R : V} (p : G.Production R) (a b : ℝ≥0∞)
    (N : G.IntegerCounts) :
    IntegerCounts.useProd (oneProductionFactor p a b) N * b ^ N ⟨R, p⟩ =
      a ^ N ⟨R, p⟩ * b ^ N.visits R := by
  classical
  induction N using Finsupp.induction_linear with
  | zero => simp [IntegerCounts.useProd, IntegerCounts.visits, IntegerCounts.split_zero]
  | add N M hN hM =>
    rw [IntegerCounts.useProd_add, Finsupp.add_apply, IntegerCounts.visits_add, pow_add, pow_add,
      pow_add]
    calc _ = (IntegerCounts.useProd (oneProductionFactor p a b) N * b ^ N ⟨R, p⟩) *
          (IntegerCounts.useProd (oneProductionFactor p a b) M * b ^ M ⟨R, p⟩) := by ring
      _ = _ := by rw [hN, hM]; ring
  | single x k =>
    obtain ⟨T, q⟩ := x
    have hv : IntegerCounts.visits (Finsupp.single ⟨T, q⟩ k : G.IntegerCounts) R =
        if T = R then k else 0 := by
      have h1 : (Finsupp.single ⟨T, q⟩ k : G.IntegerCounts) = k • IntegerCounts.oneUse q := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have h2 : ∀ k : ℕ, IntegerCounts.visits (k • IntegerCounts.oneUse q) R =
          k * IntegerCounts.visits (IntegerCounts.oneUse q) R := fun k => by
        induction k with
        | zero => simp [IntegerCounts.visits, IntegerCounts.split_zero]
        | succ k ih => rw [succ_nsmul, IntegerCounts.visits_add, ih, add_mul, one_mul]
      rw [h1, h2]
      split_ifs with h
      · subst h
        rw [IntegerCounts.visits_single_self, mul_one]
      · rw [IntegerCounts.visits_single_of_ne (Ne.symm h), mul_zero]
    rw [IntegerCounts.useProd_single, hv, oneProductionFactor,
      Finsupp.single_apply]
    by_cases h : (⟨T, q⟩ : Σ T, G.Production T) = ⟨R, p⟩
    · have hT : T = R := (Sigma.mk.inj_iff.1 h).1
      simp only [h, hT, if_true]
    · by_cases hT : T = R
      · simp only [h, hT, if_true, if_false, pow_zero, mul_one, one_mul]
      · simp only [h, hT, if_false, pow_zero, mul_one, one_pow]

/-- **The comparison rows are probability rows**: for `t` in `[0, 1]`, with the factor
`1 - t (1 - q)` at a production of probability `q` and `1 + t q` at the others of its rule, every
row still sums to one. -/
theorem tsum_rows_mul_oneProductionFactor (Q : G.ProperLaw) {R : V} (p : G.Production R) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (T : V) :
    ∑' q, Q.rows T q * oneProductionFactor p
      (ENNReal.ofReal (1 - t * (1 - (Q.rows R p).toReal)))
      (ENNReal.ofReal (1 + t * (Q.rows R p).toReal)) T q = 1 := by
  classical
  by_cases hT : T = R
  · subst hT
    set q := (Q.rows T p).toReal with hq
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    have hple : Q.rows T p ≤ 1 := (Q.productionLaw T).coe_le_one p
    have hq1 : q ≤ 1 := by
      rw [hq, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hple
    have hpq : Q.rows T p = ENNReal.ofReal q := (ENNReal.ofReal_toReal (Q.rows_ne_top T p)).symm
    have hrest : ∑' r, (if r = p then 0 else Q.rows T r) = ENNReal.ofReal (1 - q) := by
      have h2 := ENNReal.tsum_eq_add_tsum_ite (f := fun r => Q.rows T r) p
      rw [Q.tsum_rows, hpq] at h2
      rw [ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one, h2,
        ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    rw [ENNReal.tsum_eq_add_tsum_ite p]
    have h3 : ∀ r, (if r = p then 0 else Q.rows T r * oneProductionFactor p
        (ENNReal.ofReal (1 - t * (1 - q))) (ENNReal.ofReal (1 + t * q)) T r) =
        (if r = p then 0 else Q.rows T r) * ENNReal.ofReal (1 + t * q) := fun r => by
      by_cases hr : r = p
      · simp [hr]
      · simp [hr, oneProductionFactor]
    rw [tsum_congr h3, ENNReal.tsum_mul_right, hrest, hpq]
    simp only [oneProductionFactor, if_true]
    rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add
      (mul_nonneg hq0 (by nlinarith)) (mul_nonneg (by linarith) (by nlinarith)),
      ← ENNReal.ofReal_one]
    congr 1
    ring
  · have h2 : ∀ q, oneProductionFactor p (ENNReal.ofReal (1 - t * (1 - (Q.rows R p).toReal)))
        (ENNReal.ofReal (1 + t * (Q.rows R p).toReal)) T q = 1 := fun q => by
      rw [oneProductionFactor, if_neg fun h => hT (Sigma.mk.inj_iff.1 h).1, if_neg hT]
    simp_rw [h2, mul_one]
    exact Q.tsum_rows T

/-- **From a bound on the product of the factors to the frequency**: for `t` in `(0, 1/2]`, where
the product of the factors over `n` draws is below `exp (t² c n)` and the visits `W` are at least
`c n`, the uses of a production of probability `q` are at least `W (q - 4 t)`. -/
theorem uses_ge_of_factor_lt {q t c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht0 : 0 < t)
    (ht1 : t ≤ 1 / 2) {n U W : ℕ} (hW : c * n ≤ W)
    (h : (1 - t * (1 - q)) ^ U * (1 + t * q) ^ W < Real.exp (t ^ 2 * c) ^ n * (1 + t * q) ^ U) :
    (W : ℝ) * (q - 4 * t) ≤ U := by
  have ha : 0 < 1 - t * (1 - q) := by nlinarith
  have hb : 0 < 1 + t * q := by nlinarith
  have hlog := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  have hla : -(t * (1 - q)) - 2 * t ^ 2 ≤ Real.log (1 - t * (1 - q)) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ha)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ ha]
    have h1 : 0 ≤ t * (1 - q) := by nlinarith
    have h2 : t * (1 - q) ≤ t := by nlinarith
    nlinarith [mul_nonneg h1 (sub_nonneg.2 h2), sq_nonneg t, mul_nonneg ht0.le h1]
  have hlb : t * q - t ^ 2 ≤ Real.log (1 + t * q) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hb)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ hb]
    have h1 : 0 ≤ t * q := by positivity
    have h2 : t * q ≤ t := by nlinarith
    nlinarith [mul_nonneg h1 (sub_nonneg.2 h2), sq_nonneg t, mul_nonneg ht0.le h1]
  have hlb' : Real.log (1 + t * q) ≤ t * q := by
    have := Real.log_le_sub_one_of_pos hb
    linarith
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have key : t * ((W : ℝ) * (q - t)) < t * (t * (c * n) + U * (1 + 2 * t)) := by
    nlinarith [mul_le_mul_of_nonneg_left hla hU, mul_le_mul_of_nonneg_left hlb hW0,
      mul_le_mul_of_nonneg_left hlb' hU]
  have key' := lt_of_mul_lt_mul_left key ht0.le
  have hUW : (W : ℝ) * (q - 2 * t) ≤ U * (1 + 2 * t) := by nlinarith
  by_cases hs : q - 4 * t ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hW0 hs).trans hU
  · push Not at hs
    have h1 : (W : ℝ) * (q - 4 * t) * (1 + 2 * t) ≤ W * (q - 2 * t) := by
      have : (q - 4 * t) * (1 + 2 * t) ≤ q - 2 * t := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right (h1.trans hUW) (by linarith)

/-! ### The draws -/

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → G.Derivation s}
  (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)

include hm hlaw hind in
/-- The product of the factors over the uses of `n` independent draws has a mean of at most one,
when at every rule the probabilities times the factors sum to at most one. Here the draws are of a
law that finishes from the start. -/
theorem lintegral_useProd_drawCounts_le_one {w : ∀ R, G.Production R → ℝ≥0∞}
    (hw : ∀ R, ∑' p, Q.rows R p * w R p ≤ 1) (n : ℕ) :
    ∫⁻ ω, (drawCounts (fun i => Y i ω) n).useProd w ∂P ≤ 1 := by
  have hwm : Measurable fun τ : G.Derivation s => τ.useVector.useProd w :=
    fun _ _ => Derivation.measurableSet _
  simp only [drawCounts, IntegerCounts.useProd_sum]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range n)
    (fun i ω => (Y i ω).useVector.useProd w) (hind.comp (fun _ τ => τ.useVector.useProd w)
      fun _ => hwm) fun i => hwm.comp (hm i)]
  refine prod_le_one' fun i _ => ?_
  have h := (hlaw i).lintegral_comp (f := fun τ => τ.useVector.useProd w) hwm.aemeasurable
  rw [h, PMF.lintegral_toMeasure, PMF.expect_def]
  simp_rw [derivPMF_apply, ← derivMass_mul_useProd]
  exact tsum_derivMass_le_one_of_tsum_le_one hw s

include hlaw in
/-- **The visits grow at least linearly**: at a rule the law visits from the start there is a
constant `c > 0` such that almost surely, from some `n` on, the first `n` draws visit the rule at
least `c n` times. The draws need only be pairwise independent. Here the draws are of a law that
finishes from the start. -/
theorem exists_ae_eventually_mul_le_visits (hind : Pairwise fun i j => Y i ⟂ᵢ[P] Y j) {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      c * n ≤ (drawCounts (fun i => Y i ω) n).visits R := by
  set f : G.Derivation s → ℝ≥0∞ := fun σ => min (σ.visitCount R) 1 with hf
  set E : ℝ≥0∞ := ∑' σ, G.derivMass Q.rows σ * f σ with hE
  have hE1 : E ≤ 1 := by
    rw [← hs, ← tsum_derivMass]
    exact ENNReal.tsum_le_tsum fun σ => mul_le_of_le_one_right' (min_le_right _ _)
  have hEt : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hE1
  have hE0 : E ≠ 0 := fun h => hR <| by
    rw [← tsum_derivMass_mul_visitCount_eq Q hs R, ENNReal.tsum_eq_zero]
    intro σ
    rcases mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h σ) with h1 | h1
    · rw [h1, zero_mul]
    · rcases min_choice (σ.visitCount R) 1 with h2 | h2
      · have h3 : min (σ.visitCount R) 1 = 0 := h1
        rw [← h2, h3, mul_zero]
      · rw [hf] at h1
        exact absurd (h2.symm.trans h1) one_ne_zero
  refine ⟨(E / 2).toReal, ENNReal.toReal_pos (ENNReal.half_pos hE0).ne'
    (ENNReal.div_ne_top hEt two_ne_zero), ?_⟩
  filter_upwards [ae_tendsto_sum_div_tsum_derivMass Q hs hlaw hind f
    (fun σ => ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) hEt] with ω hω
  filter_upwards [hω.eventually_const_lt (ENNReal.half_lt_self hE0 hEt), eventually_gt_atTop 0]
    with n hn hn0
  have h1 : E / 2 * n ≤ ((drawCounts (fun i => Y i ω) n).visits R : ℝ≥0∞) := by
    rw [← IntegerCounts.ruleMass_toCounts, toCounts_drawCounts]
    calc E / 2 * n ≤ ∑ i ∈ range n, f (Y i ω) :=
          (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.2 hn0.ne'))
            (Or.inl (ENNReal.natCast_ne_top n))).1 hn.le
      _ ≤ ∑ i ∈ range n, (Y i ω).visitCount R := sum_le_sum fun i _ => min_le_left _ _
      _ = _ := (Corpus.ofSeq_ruleCount (fun i => Y i ω) n R).symm
  have h2 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h2

include hm hlaw hind

/-- For independent draws from the start and each `t` in `(0, 1/2]`, at a rule the law visits from
the start: almost surely, from some `n` on, the rule is visited, and the uses of a production of
probability `q` are at least `q - 4 t` times the visits. Here the draws are of a law that finishes
from the start. -/
theorem ae_eventually_visits_mul_le_uses {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0)
    (p : G.Production R) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, 0 < (drawCounts (fun i => Y i ω) n).visits R ∧
      ((drawCounts (fun i => Y i ω) n).visits R : ℝ) * ((Q.rows R p).toReal - 4 * t) ≤
        drawCounts (fun i => Y i ω) n ⟨R, p⟩ := by
  obtain ⟨c, hc, hvis⟩ := exists_ae_eventually_mul_le_visits Q hs hlaw
    (fun i j hij => hind.indepFun hij) hR
  set q := (Q.rows R p).toReal with hq
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    rw [hq, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p)
  have ha : 0 < 1 - t * (1 - q) := by nlinarith
  have hb : 0 < 1 + t * q := by nlinarith
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (t ^ 2 * c)) with hr
  have hr1 : 1 < r := by
    rw [hr, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (Real.one_lt_exp_iff.2 (by positivity))
  set w := oneProductionFactor p (ENNReal.ofReal (1 - t * (1 - q))) (ENNReal.ofReal (1 + t * q))
  have hw : ∀ T, ∑' q, Q.rows T q * w T q ≤ 1 := fun T =>
    (tsum_rows_mul_oneProductionFactor Q p ht0.le (by linarith) T).le
  have hXm : ∀ n, AEMeasurable (fun ω => (drawCounts (fun i => Y i ω) n).useProd w) P := fun n => by
    have h1 : Measurable fun u : Fin n → G.Derivation s =>
        (∑ i, (u i).useVector).useProd w := fun _ _ => (Set.to_countable _).measurableSet
    have h2 : (fun ω => (drawCounts (fun i => Y i ω) n).useProd w) =
        (fun u : Fin n → G.Derivation s => (∑ i, (u i).useVector).useProd w) ∘
          fun ω (i : Fin n) => Y i ω := by
      funext ω
      simp only [Function.comp_apply, drawCounts]
      rw [Finset.sum_range fun i => (Y i ω).useVector]
    rw [h2]
    exact (h1.comp (measurable_pi_iff.2 fun i : Fin n => hm i)).aemeasurable
  have hBC : ∑' n : ℕ, P {ω | r ^ n ≤ (drawCounts (fun i => Y i ω) n).useProd w} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun n => r⁻¹ ^ n) fun n => ?_)
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2 hr1)).ne'
    · have h := (mul_meas_ge_le_lintegral₀ (hXm n) (r ^ n)).trans
        (lintegral_useProd_drawCounts_le_one Q hs hm hlaw hind hw n)
      rw [← ENNReal.inv_pow]
      exact ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
  filter_upwards [hvis, ae_eventually_notMem hBC] with ω h1 h2
  filter_upwards [h1, h2, eventually_gt_atTop 0] with n hn1 hn2 hn0
  set N := drawCounts (fun i => Y i ω) n
  refine ⟨by exact_mod_cast (mul_pos hc (Nat.cast_pos.2 hn0)).trans_le hn1, ?_⟩
  refine uses_ge_of_factor_lt hq0 hq1 ht0 ht1 hn1 ?_
  have hB0 : ENNReal.ofReal (1 + t * q) ^ N ⟨R, p⟩ ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 hb).ne'
  have hlt := ENNReal.mul_lt_mul_left hB0 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (not_le.1 hn2)
  rw [useProd_oneProductionFactor_mul, hr, ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_pow hb.le,
    ← ENNReal.ofReal_pow hb.le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt

/-- **The count frequencies are not below the law in the limit**: almost surely over independent
draws from the start, at a production of a rule the law visits from the start, the probability of
the production is at most the lower limit of its count frequency over the first `n` draws, and the
rule is visited from some `n` on. Here the draws are of a law that finishes from the start. -/
theorem ae_rows_le_liminf_countFreq {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0)
    (p : G.Production R) :
    ∀ᵐ ω ∂P, (∀ᶠ n : ℕ in atTop, 0 < (drawCounts (fun i => Y i ω) n).visits R) ∧
      Q.rows R p ≤ liminf (fun n =>
        G.countFreq (drawCounts (fun i => Y i ω) n).toCounts R p) atTop := by
  have ht : ∀ j : ℕ, (0 : ℝ) < 1 / (j + 2) ∧ (1 : ℝ) / (j + 2) ≤ 1 / 2 := fun j =>
    ⟨by positivity, one_div_le_one_div_of_le two_pos
      (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])⟩
  filter_upwards [ae_all_iff.2 fun j : ℕ => ae_eventually_visits_mul_le_uses Q hs hm hlaw hind hR p
    (ht j).1 (ht j).2] with ω hω
  refine ⟨(hω 0).mono fun n h => h.1, ?_⟩
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal ((Q.rows R p).toReal - 4 * (1 / ((j : ℝ) + 2))))
      atTop (𝓝 (Q.rows R p)) := by
    have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      refine ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (tendsto_add_atTop_nat 2)).congr fun j => ?_
      rw [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    have h2 := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (Q.rows R p).toReal)).sub
      (h1.const_mul 4))
    rwa [mul_zero, sub_zero, ENNReal.ofReal_toReal (Q.rows_ne_top R p)] at h2
  refine le_of_tendsto' hlim fun j => le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hω j] with n hn
  rw [countFreq_apply, IntegerCounts.ruleMass_toCounts, ENNReal.le_div_iff_mul_le
    (Or.inl (Nat.cast_ne_zero.2 hn.1.ne')) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg _), mul_comm]
  refine (ENNReal.ofReal_le_ofReal hn.2).trans ?_
  rw [ENNReal.ofReal_natCast]
  exact le_rfl

end Draws

end CountableSkeleton

end PricedGrammars

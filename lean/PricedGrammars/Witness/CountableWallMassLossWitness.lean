/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.WallLimitSet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.ZetaValues
import PricedGrammars.Classical.Analysis.ENNRealPowerSeriesAbelian
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.PotentialGrowthRate
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.BoundedRefsExhaustion
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastShareScale
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.OneClassShareScaleReadOff
import PricedGrammars.Countable.PhaseCertificates

/-!
# Witness: the wall read-off at a rule with infinitely many productions can lose all of its row mass

The grammar `R → ⟨C_k⟩` (`k ≥ 1`) at `q_k = 6/(π²k²)`, `C_k → ⟨C_k⟩ | a` at `(1 − 1/k, 1/k)`, at
the unit charge. The start `R` has infinitely many productions. The expected charge of the loop
`C_k` at share scale `𝔰` is `1/(𝔰 − 1 + 1/k)`, at most `k` for `𝔰 > 1`; at `𝔰 = 1` it is `k`, so
the expected charge at `R` is `1 + Σ_k q_k·k = ∞`. Hence the global rate at `R` is one and is not
attained, the read-off at `R` is a row at every share scale `𝔰 > 1`, and every one of its shares
tends to zero as `𝔰 ↓ 1`: the dial limit set is the zero vector alone, of share scale zero, not the
global rate one. All of the row's mass is lost at the infinity of the rule's productions.

On a skeleton with finitely many productions at every rule, at charges in `[γ_min, γ_max]` and a
finite global rate, every limit point of the read-off at the wall is a row
(`CountableSkeleton.tsum_eq_one_of_mem_dialLimitSet`); this grammar shows that having finitely
many productions at every rule cannot be dropped from that statement, even at a constant charge.

## Main definitions

* `CountableSkeleton.WallMassLossWitness.lossSkeleton` — the skeleton on `Option ℕ` (`none` for
  `R`, `some n` for `C_{n+1}`).
* `CountableSkeleton.WallMassLossWitness.startRow`,
  `CountableSkeleton.WallMassLossWitness.stopProb` — `q_{n+1} = 6/(π²(n+1)²)` and `1/(n+1)`.
* `CountableSkeleton.WallMassLossWitness.lossLaw` — the law.

## Main results

* `CountableSkeleton.WallMassLossWitness.not_hasFiniteProductions` — the start rule has infinitely
  many productions.
* `CountableSkeleton.WallMassLossWitness.discountedExpectedCharge_some_le` — at every share scale
  `1 < 𝔰 < ∞` the expected charge of `C_{n+1}` is at most `n + 1`.
* `CountableSkeleton.WallMassLossWitness.discountedExpectedCharge_one_none` — at share scale one
  the expected charge of `R` is infinite.
* `CountableSkeleton.WallMassLossWitness.globalRate_lossLaw` — the global rate at `R` is one and
  is not attained.
* `CountableSkeleton.WallMassLossWitness.tsum_shareScaleReadOff_lossLaw` — the read-off at `R` is
  a row at every share scale `1 < 𝔰 < ∞`.
* `CountableSkeleton.WallMassLossWitness.tendsto_shareScaleReadOff_lossLaw`,
  `CountableSkeleton.WallMassLossWitness.dialLimitSet_lossLaw` — the read-off at `R` tends to
  the zero vector as `𝔰 ↓ 1`; the dial limit set is `{0}`.
* `CountableSkeleton.WallMassLossWitness.wallReadOff_loses_rowMass` — the clause whole: on this
  skeleton with infinitely many productions at its start rule, at the unit charge (a floor and a
  bound), the global rate at `R` is one, the read-off is a row above it, and its only limit point is
  the zero vector, whose share scale is zero, so no limit point is a row and none has share scale
  `ρ_glob(R)`.

## Modeling decisions

* The rule `C_k` is `some (k − 1)`; its loop production is `true`, its terminal production
  `false`. At `C_1` the loop has probability zero; the law is read, not formed.
* The start row is `6/(π²(n+1)²)` read in `[0, ∞]` through `ENNReal.ofReal`; it sums to one by
  `hasSum_zeta_two`.
* The dial limit set is `CountableSkeleton.dialLimitSet`, read in the product topology
  of `[0, ∞]^ℕ`; convergence of every share to zero is convergence in that topology.

## Scope

* A witness: one law on one skeleton, at the unit charge. It shows that finitely many productions at
  every rule in `CountableSkeleton.tsum_eq_one_of_mem_dialLimitSet` are needed; it says nothing
  about which laws with infinitely many productions at a rule keep their row mass at the wall.
* The exact value `1/(𝔰 − 1 + 1/k)` of the expected charge of `C_k` is not stated; the upper bound
  `k` above the wall and the lower bound `k` at share scale one are what the witness uses.

## Tags

witness, countable skeleton, infinitely many productions, wall, read-off, share scale, lost row mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace WallMassLossWitness

/-! ### The skeleton and the law -/

/-- The productions: `ℕ` at the start (`n` for `⟨C_{n+1}⟩`), `Bool` at each loop (`true` for the
loop `⟨C_{n+1}⟩`, `false` for the terminal `a`). -/
abbrev LossProduction : Option ℕ → Type
  | none => ℕ
  | some _ => Bool

/-- Every rule has countably many productions. -/
instance instCountableLossProduction (R : Option ℕ) : Countable (LossProduction R) := by
  cases R <;> exact inferInstanceAs (Countable (_ : Type))

/-- Every rule has a production. -/
instance instNonemptyLossProduction (R : Option ℕ) : Nonempty (LossProduction R) := by
  cases R <;> exact inferInstanceAs (Nonempty (_ : Type))

/-- The reference multisets: `R → ⟨C_{n+1}⟩` and `C_{n+1} → ⟨C_{n+1}⟩ | a`. -/
def lossMult : ∀ R, LossProduction R → Option ℕ →₀ ℕ
  | none, n => Finsupp.single (some n) 1
  | some n, b => if b then Finsupp.single (some n) 1 else 0

/-- **The skeleton** `R → ⟨C_k⟩` (`k ≥ 1`), `C_k → ⟨C_k⟩ | a`, on the rules `Option ℕ` (`none`
for `R`, `some n` for `C_{n+1}`). -/
abbrev lossSkeleton : CountableSkeleton (Option ℕ) where
  Production := LossProduction
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult := lossMult

/-- The start row `q_{n+1} = 6/(π²(n+1)²)`. -/
def startRow (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (6 / Real.pi ^ 2 * (1 / ((n : ℝ) + 1) ^ 2))

/-- The start row `startRow` sums to one. -/
theorem tsum_startRow : ∑' n, startRow n = 1 := by
  have hs : HasSum (fun n : ℕ => 6 / Real.pi ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) 1 := by
    have h0 : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
      have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
      simpa using h
    have h := h0.mul_left (6 / Real.pi ^ 2)
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show 6 / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = 1 by field_simp] at h
    simpa using h
  unfold startRow
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq,
    ENNReal.ofReal_one]

/-- The stop probability `1/(n+1)` of the loop `C_{n+1}`. -/
def stopProb (n : ℕ) : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹

theorem stopProb_le_one (n : ℕ) : stopProb n ≤ 1 :=
  ENNReal.inv_le_one.2 le_add_self

theorem stopProb_ne_zero (n : ℕ) : stopProb n ≠ 0 :=
  ENNReal.inv_ne_zero.2 (by simp)

/-- **The law**: `q_k = 6/(π²k²)` at `R`, `(1 − 1/k, 1/k)` at `C_k`, on `lossSkeleton`. -/
def lossLaw : lossSkeleton.ProperLaw where
  productionLaw
    | none => ⟨startRow, ENNReal.summable.hasSum_iff.mpr tsum_startRow⟩
    | some n => PMF.ofFintype (fun b : Bool => if b then 1 - stopProb n else stopProb n) (by
        simp [tsub_add_cancel_of_le (stopProb_le_one n)])

theorem lossLaw_rows_none (n : ℕ) : lossLaw.rows none n = startRow n := rfl

theorem lossLaw_rows_some (n : ℕ) (b : Bool) :
    lossLaw.rows (some n) b = if b then 1 - stopProb n else stopProb n := rfl

/-- **The start rule has infinitely many productions**: the skeleton does not have finitely many
productions at every rule. Here the skeleton is `lossSkeleton`. -/
theorem not_hasFiniteProductions : ¬ lossSkeleton.HasFiniteProductions := fun h => by
  have : Finite ℕ := h none
  exact not_finite ℕ

/-- Every production of `lossSkeleton` has at most one reference. -/
theorem refsBoundedBy_one : lossSkeleton.RefsBoundedBy 1 := by
  rintro (_ | n) p
  · change (Finsupp.single (some p) 1 : Option ℕ →₀ ℕ).degree ≤ 1
    simp
  · change (lossMult (some n) p).degree ≤ 1
    cases p <;> simp [lossMult]

/-! ### The mean matrix -/

/-- The mean matrix at the start: `(M y)(R) = Σ_n q_{n+1}·y(C_{n+1})`. Here the grammar is
`lossSkeleton`, the law `lossLaw`, `q` its start row and `y` any vector. -/
theorem meanMatrix_smul_none (y : Option ℕ → ℝ≥0∞) :
    (lossSkeleton.meanMatrix lossLaw.rows • y) none = ∑' n, startRow n * y (some n) := by
  rw [meanMatrix_smul_apply]
  refine tsum_congr fun n => ?_
  change startRow n * ∑ S ∈ (Finsupp.single (some n) 1 : Option ℕ →₀ ℕ).support,
    ((Finsupp.single (some n) 1 : Option ℕ →₀ ℕ) S : ℝ≥0∞) * y S = _
  simp

/-- The mean matrix at a loop: `(M y)(C_{n+1}) = (1 − 1/(n+1))·y(C_{n+1})`. Here the grammar is
`lossSkeleton`, the law `lossLaw` and `y` any vector. -/
theorem meanMatrix_smul_some (y : Option ℕ → ℝ≥0∞) (n : ℕ) :
    (lossSkeleton.meanMatrix lossLaw.rows • y) (some n) = (1 - stopProb n) * y (some n) := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ b : Bool, lossLaw.rows (some n) b * ∑ S ∈ (lossMult (some n) b).support,
    ((lossMult (some n) b S : ℕ) : ℝ≥0∞) * y S = _
  simp [lossMult]
  rfl

/-! ### The expected charges -/

/-- The fixed-point equation of the expected charge at share scale `𝔰` at the loop `C_{n+1}`:
`𝔰·y(C_{n+1}) = 1 + (1 − 1/(n+1))·y(C_{n+1})`. Here `0 < 𝔰 < ∞`, the grammar is `lossSkeleton`, the
law `lossLaw` and the charge the unit charge. -/
theorem smul_discountedExpectedCharge_some {s : ℝ≥0∞} (hs0 : s ≠ 0) (hst : s ≠ ⊤) (n : ℕ) :
    s * lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s (some n) =
      1 + (1 - stopProb n) *
        lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s (some n) := by
  have h := congrFun (smul_discountedExpectedCharge_eq lossSkeleton.unitCharge lossLaw.rows hs0
    hst) (some n)
  rwa [Pi.smul_apply, smul_eq_mul, Pi.add_apply, chargePerNode_unitCharge, Pi.one_apply,
    meanMatrix_smul_some] at h

/-- The fixed-point equation at the start: `𝔰·y(R) = 1 + Σ_n q_{n+1}·y(C_{n+1})`. Here `y` is the
expected charge at the share scale `𝔰`, `0 < 𝔰 < ∞`, the grammar is `lossSkeleton`, the law
`lossLaw`, `q` its start row, and the charge the unit charge. -/
theorem smul_discountedExpectedCharge_none {s : ℝ≥0∞} (hs0 : s ≠ 0) (hst : s ≠ ⊤) :
    s * lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s none =
      1 + ∑' n, startRow n *
        lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s (some n) := by
  have h := congrFun (smul_discountedExpectedCharge_eq lossSkeleton.unitCharge lossLaw.rows hs0
    hst) none
  rwa [Pi.smul_apply, smul_eq_mul, Pi.add_apply, chargePerNode_unitCharge, Pi.one_apply,
    meanMatrix_smul_none] at h

/-- Splitting `y` along the loop row: `y = (1 − 1/(n+1))·y + y/(n+1)`. -/
theorem split_stopProb (n : ℕ) (y : ℝ≥0∞) : y = (1 - stopProb n) * y + stopProb n * y := by
  rw [← add_mul, tsub_add_cancel_of_le (stopProb_le_one n), one_mul]

/-- **Above the wall the expected charge of `C_{n+1}` is at most `n + 1`.** Here the share scale `𝔰`
has `1 < 𝔰 < ∞`, the grammar is `lossSkeleton`, the law `lossLaw` and the charge the unit charge. -/
theorem discountedExpectedCharge_some_le {s : ℝ≥0∞} (hs : 1 < s) (hst : s ≠ ⊤) (n : ℕ) :
    lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s (some n) ≤
      n + 1 := by
  set y := lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s (some n)
  have hyt : y ≠ ⊤ := by
    have h := discountedExpectedCharge_le_of_refsBoundedBy refsBoundedBy_one lossLaw
      (γ := lossSkeleton.unitCharge) (C := 1) (fun _ _ => le_rfl) (s := s) (by simpa using hs)
    exact ne_top_of_le_ne_top h.2 (h.1 _)
  have heq := smul_discountedExpectedCharge_some (zero_lt_one.trans hs).ne' hst n
  have hle : (1 - stopProb n) * y + stopProb n * y ≤ (1 - stopProb n) * y + 1 := by
    rw [← split_stopProb, add_comm, ← heq]
    exact le_mul_of_one_le_left (by simp) hs.le
  have h1 := ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (by simp) hyt) hle
  have h2 : y ≤ (stopProb n)⁻¹ := ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
  rwa [stopProb, inv_inv] at h2

/-- **At share scale one the expected charge of `C_{n+1}` is at least `n + 1`.** Here the grammar is
`lossSkeleton`, the law `lossLaw` and the charge the unit charge. -/
theorem le_discountedExpectedCharge_one_some (n : ℕ) :
    (n : ℝ≥0∞) + 1 ≤
      lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows 1 (some n) := by
  set y := lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows 1 (some n)
  by_cases hyt : y = ⊤
  · rw [hyt]; exact le_top
  have heq := smul_discountedExpectedCharge_some one_ne_zero ENNReal.one_ne_top n
  rw [one_mul] at heq
  have h : (1 - stopProb n) * y + stopProb n * y = (1 - stopProb n) * y + 1 := by
    rw [← split_stopProb, add_comm]; exact heq
  have h1 : stopProb n * y = 1 :=
    (ENNReal.add_right_inj (ENNReal.mul_ne_top (by simp) hyt)).1 h
  have h2 : y = (stopProb n)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  rw [h2, stopProb, inv_inv]

/-- `Σ_n q_{n+1}·(n+1) = ∞`: under the start row `q` the index `k` of the loop `C_k` referenced has
infinite mean. -/
theorem tsum_startRow_mul_succ : ∑' n : ℕ, startRow n * ((n : ℝ≥0∞) + 1) = ⊤ := by
  have h : ∀ n : ℕ, startRow n * ((n : ℝ≥0∞) + 1) =
      ENNReal.ofReal (6 / Real.pi ^ 2 * (1 / ((n : ℝ) + 1))) := by
    intro n
    rw [startRow, show ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [tsum_congr h]
  by_contra hne
  have hsum := ENNReal.summable_toReal hne
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ 6 / Real.pi ^ 2 * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  simp only [ENNReal.toReal_ofReal (hnn _)] at hsum
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) :=
    (hsum.mul_left (Real.pi ^ 2 / 6)).congr fun n => by push_cast; field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h2)

/-- **At share scale one the expected charge of the start is infinite.** Here the grammar is
`lossSkeleton`, the law `lossLaw` and the charge the unit charge. -/
theorem discountedExpectedCharge_one_none :
    lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows 1 none = ⊤ := by
  have heq := smul_discountedExpectedCharge_none one_ne_zero ENNReal.one_ne_top
  rw [one_mul] at heq
  rw [heq, eq_top_iff, ← tsum_startRow_mul_succ]
  exact le_add_left (ENNReal.tsum_le_tsum fun n => by
    gcongr; exact le_discountedExpectedCharge_one_some n)

/-- The potential `Σ_n (M^n 𝟙)(R)` is infinite. Here `M` is the mean matrix of the law `lossLaw` on
`lossSkeleton` and `R` the start. -/
theorem potential_one_none : (lossSkeleton.meanMatrix lossLaw.rows).potential 1 none = ⊤ := by
  have h := discountedExpectedCharge_unitCharge_apply lossLaw 1 none
  rw [discountedExpectedCharge_one_none, inv_one, one_mul,
    ← potential_one_eq_evalENNReal_rowSumSeries] at h
  exact h.symm

/-! ### The global rate -/

/-- The generation means are at most one. Here the grammar is `lossSkeleton` and the law `lossLaw`.
-/
theorem meanMatrix_pow_smul_one_le (n : ℕ) (R : Option ℕ) :
    (lossSkeleton.meanMatrix lossLaw.rows ^ n • fun _ => (1 : ℝ≥0∞)) R ≤ 1 := by
  calc _ ≤ ⨆ i, (lossSkeleton.meanMatrix lossLaw.rows ^ n • fun _ => (1 : ℝ≥0∞)) i :=
        le_iSup (fun i => (lossSkeleton.meanMatrix lossLaw.rows ^ n • fun _ => (1 : ℝ≥0∞)) i) R
    _ = (lossSkeleton.meanMatrix lossLaw.rows ^ n).linftyNorm := (linftyNorm_pow_eq_iSup _ n).symm
    _ ≤ (lossSkeleton.meanMatrix lossLaw.rows).linftyNorm ^ n := linftyNorm_pow_le _ n
    _ ≤ 1 := pow_le_one₀ (by simp) (by
        simpa using linftyNorm_meanMatrix_le_of_refsBoundedBy refsBoundedBy_one lossLaw)

/-- **The global rate at the start is one, and it is not attained.** Here the grammar is
`lossSkeleton` and the law `lossLaw`. -/
theorem globalRate_lossLaw :
    lossSkeleton.globalRate lossLaw.rows none = 1 ∧
      ¬ lossSkeleton.IsGlobalRateAttained lossLaw.rows none := by
  have hiff := potential_one_ne_top_iff_rowGrowthRate (lossSkeleton.meanMatrix lossLaw.rows) none
    fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (meanMatrix_pow_smul_one_le n none)
  have hnot := (not_iff_not.2 hiff).1 (not_not.2 potential_one_none)
  rw [not_or, not_lt, not_and] at hnot
  have hle : lossSkeleton.globalRate lossLaw.rows none ≤ 1 := by
    simpa using globalRate_le_of_refsBoundedBy refsBoundedBy_one lossLaw none
  have h1 : lossSkeleton.globalRate lossLaw.rows none = 1 :=
    le_antisymm hle (by rw [globalRate_eq]; exact hnot.1)
  refine ⟨h1, fun hat => hnot.2 (by rw [← globalRate_eq]; exact h1) hat⟩

/-! ### The read-off at the wall -/

/-- **The expected charge of the start tends to `∞` as `𝔰 ↓ 1`.** Here `𝔰` is the share scale, the
grammar is `lossSkeleton`, the law `lossLaw` and the charge the unit charge. -/
theorem tendsto_discountedExpectedCharge_none :
    Tendsto (fun s => lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows
      s none) (𝓝[>] 1) (𝓝 ⊤) := by
  set F := (lossSkeleton.meanMatrix lossLaw.rows).rowSumSeries none
  have hF1 : F.evalENNReal 1 = ⊤ := by
    rw [← potential_one_eq_evalENNReal_rowSumSeries]; exact potential_one_none
  have hinv : Tendsto (fun s : ℝ≥0∞ => s⁻¹) (𝓝[>] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := tendsto_inv_iff.2 (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ≥0∞)) (a := 1)))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ENNReal.inv_lt_one.2 hs
  have hFs : Tendsto (fun s : ℝ≥0∞ => F.evalENNReal s⁻¹) (𝓝[>] 1) (𝓝 ⊤) := by
    have h := (PowerSeries.tendsto_evalENNReal_nhdsLT F 1).comp hinv
    rwa [hF1] at h
  have h' := ENNReal.Tendsto.const_mul (a := 2⁻¹) hFs (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top (by norm_num)] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => le_top)
  have h2 : ∀ᶠ s in 𝓝[>] (1 : ℝ≥0∞), s < 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [h2] with s hs
  rw [discountedExpectedCharge_unitCharge_apply]
  gcongr

/-- **Above the wall the read-off at the start is a row.** Here the share scale `𝔰` has `1 < 𝔰 < ∞`,
the grammar is `lossSkeleton`, the law `lossLaw` and the charge the unit charge. -/
theorem tsum_shareScaleReadOff_lossLaw {s : ℝ≥0∞} (hs : 1 < s) (hst : s ≠ ⊤) :
    ∑' n, lossSkeleton.shareScaleReadOff lossSkeleton.unitCharge s lossLaw none n = 1 := by
  have hb := discountedExpectedCharge_le_of_refsBoundedBy refsBoundedBy_one lossLaw
    (γ := lossSkeleton.unitCharge) (C := 1) (fun _ _ => le_rfl) (s := s) (by simpa using hs)
  exact tsum_shareScaleReadOff lossSkeleton.unitCharge lossLaw (zero_lt_one.trans hs).ne' hst
    (discountedExpectedCharge_pos (fun _ _ => one_pos) lossLaw hst none).ne'
    (ne_top_of_le_ne_top hb.2 (hb.1 none))

/-- The read-off of `⟨C_{n+1}⟩` at the start, bounded above the wall:
`sp^𝔰(n) ≤ q_{n+1}·(n + 2)/y_𝔰(R)`. Here `y_𝔰` is the expected charge at share scale `𝔰`,
`1 < 𝔰 < ∞`, the grammar is `lossSkeleton`, the law `lossLaw`, `q` its start row, and the charge the
unit charge. -/
theorem shareScaleReadOff_none_le {s : ℝ≥0∞} (hs : 1 < s) (hst : s ≠ ⊤) (n : ℕ) :
    lossSkeleton.shareScaleReadOff lossSkeleton.unitCharge s lossLaw none n ≤
      startRow n * ((n : ℝ≥0∞) + 2) *
        (lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s none)⁻¹ := by
  rw [shareScaleReadOff, lawFamily_apply, ← ProperLaw.rows_apply, lossLaw_rows_none]
  have hpc : lossSkeleton.prodCharge lossSkeleton.unitCharge
      (lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s)
      (R := none) n = 1 + lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge
        lossLaw.rows s (some n) := by
    rw [prodCharge]
    change ((1 : ℝ≥0) : ℝ≥0∞) + ∑ S ∈ (Finsupp.single (some n) 1 : Option ℕ →₀ ℕ).support,
      ((Finsupp.single (some n) 1 : Option ℕ →₀ ℕ) S : ℝ≥0∞) * _ = _
    simp
  rw [hpc]
  calc startRow n * (1 + lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge
          lossLaw.rows s (some n)) /
        lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s none / s
      ≤ startRow n * (1 + lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge
          lossLaw.rows s (some n)) /
        lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s none :=
        ENNReal.div_le_of_le_mul (le_mul_of_one_le_right (by simp) hs.le)
    _ ≤ _ := by
        have hb : 1 + lossSkeleton.discountedExpectedCharge lossSkeleton.unitCharge lossLaw.rows s
            (some n) ≤ (n : ℝ≥0∞) + 2 :=
          calc _ ≤ 1 + ((n : ℝ≥0∞) + 1) := by
                gcongr; exact discountedExpectedCharge_some_le hs hst n
            _ = (n : ℝ≥0∞) + 2 := by rw [add_comm, add_assoc]; norm_num
        rw [div_eq_mul_inv]
        gcongr startRow n * ?_ * _

/-- **Every share of the read-off at the start tends to zero as `𝔰 ↓ 1`.** Here `𝔰` is the share
scale, the grammar is `lossSkeleton`, the law `lossLaw` and the charge the unit charge. -/
theorem tendsto_shareScaleReadOff_lossLaw :
    Tendsto (fun s => lossSkeleton.shareScaleReadOff lossSkeleton.unitCharge s lossLaw none)
      (𝓝[>] 1) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun n => ?_
  have hc : startRow n * ((n : ℝ≥0∞) + 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have h := ENNReal.Tendsto.const_mul
    (tendsto_inv_iff.2 tendsto_discountedExpectedCharge_none) (Or.inr hc)
  rw [ENNReal.inv_top, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by simp) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (1 : ℝ≥0∞) < 2))] with s hs hs2
  exact shareScaleReadOff_none_le hs (hs2.trans (by norm_num)).ne n

/-- **The dial limit set at the start is the zero vector alone.** Here the grammar is
`lossSkeleton`, the law `lossLaw` and the charge the unit charge. -/
theorem dialLimitSet_lossLaw :
    lossSkeleton.dialLimitSet lossSkeleton.unitCharge lossLaw none = {0} := by
  have h1 := globalRate_lossLaw.1
  refine (tendsto_shareScaleReadOff_iff_dialLimitSet_eq_singleton lossSkeleton.unitCharge
    (by rw [h1]; exact ENNReal.one_ne_top) 0).1 ?_
  rw [h1]
  exact tendsto_shareScaleReadOff_lossLaw

/-- **The wall read-off at a rule with infinitely many productions can lose all of its row mass.**
On `lossSkeleton`, `R → ⟨C_k⟩` (`k ≥ 1`), `C_k → ⟨C_k⟩ | a`, whose start row is infinite, at the
unit charge (which has a floor and a bound) and the law `lossLaw`, `(6/(π²k²))_k` at `R`,
`(1 − 1/k, 1/k)` at `C_k`: the global rate at `R` is one (finite, not attained); the read-off at `R`
is a row at every share scale `1 < 𝔰 < ∞`; and the dial limit set is `{0}`, whose share scale is
zero, not the global rate. So the conclusion of `CountableSkeleton.tsum_eq_one_of_mem_dialLimitSet`
fails without finitely many productions at every rule. -/
theorem wallReadOff_loses_rowMass :
    ¬ lossSkeleton.HasFiniteProductions ∧ lossSkeleton.HasChargeFloor lossSkeleton.unitCharge ∧
      lossSkeleton.IsBoundedCharge lossSkeleton.unitCharge ∧
      lossSkeleton.globalRate lossLaw.rows none = 1 ∧
      ¬ lossSkeleton.IsGlobalRateAttained lossLaw.rows none ∧
      (∀ {s : ℝ≥0∞}, 1 < s → s ≠ ⊤ →
        ∑' n, lossSkeleton.shareScaleReadOff lossSkeleton.unitCharge s lossLaw none n = 1) ∧
      lossSkeleton.dialLimitSet lossSkeleton.unitCharge lossLaw none = {0} ∧
      ∀ L ∈ lossSkeleton.dialLimitSet lossSkeleton.unitCharge lossLaw none,
        ∑' n, L n = 0 ∧
          ∑' n, lossSkeleton.globalRate lossLaw.rows none * L n ≠
            lossSkeleton.globalRate lossLaw.rows none := by
  refine ⟨not_hasFiniteProductions, hasChargeFloor_unitCharge, isBoundedCharge_unitCharge,
    globalRate_lossLaw.1, globalRate_lossLaw.2, fun hs hst => tsum_shareScaleReadOff_lossLaw hs hst,
    dialLimitSet_lossLaw, fun L hL => ?_⟩
  rw [dialLimitSet_lossLaw, Set.mem_singleton_iff] at hL
  subst hL
  rw [globalRate_lossLaw.1]
  simp

end WallMassLossWitness

end CountableSkeleton

end PricedGrammars

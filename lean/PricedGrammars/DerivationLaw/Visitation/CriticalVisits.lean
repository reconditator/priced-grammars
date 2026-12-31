/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.DerivationLaw.BranchingProcess.ScoreRaySubcritical
public import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.DivergentVisits
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.DerivationLaw.BranchingProcess.NeumannVisits
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL

/-!
# A diverging score total forces divergent visits, and divergent visits are critical

The visit vector `x_R(Q)` of a spectrally subcritical assignment `Q` — the
expected number of times a derivation drawn from `Q` visits the rule `R` — is
finite, and solves the renewal system

```text
x_S = 1[S = s] + Σ_T M(Q)(T,S)·x_T.
```

This file proves two things about a *sequence* of such assignments.

**The visits diverge.** The score total `Σ_p score_p · E_Q[count of p]` is
dominated by `(Σ_p |score_p|)·Σ_R x_R`, because the expected counts of a rule's
own productions total that rule's expected visits. So if the score total
tends to `+∞` along the sequence, so does the coordinate total of the visit vector,
and along a subsequence on which every coordinate converges in `[0, ∞]` the set
`J` of coordinates that reach `∞` is nonempty.

**The divergent block is critical.** With the visit vectors' off-`J` coordinates
uniformly bounded and the mean-matrix entries uniformly bounded by the maximal
production multiplicity, `Matrix.tendsto_spectralRadius_submatrix`
applies: `ρ(M(Q_k)|_J) → 1` along the subsequence. Since a principal submatrix of a
nonnegative matrix has spectral radius at most the whole's, and each `ρ(M(Q_k))`
is below one, `ρ(M(Q_k)) → 1` along the same subsequence.

The second statement is the reason the first matters: a sequence of
assignments whose score totals tend to `+∞` has a subsequence marching to
criticality, with an identified block of rules carrying the march.

## Main definitions

* `visits` — the real visit vector of an assignment.
* `multBound` — the largest production multiplicity of a grammar.

## Main results

* `expVisits_ne_top` — **finiteness of the visit vector** at any nonnegative, normalised,
  spectrally subcritical assignment, from the entrywise Neumann series of its mean matrix.
* `visits_renewal`, `visits_eq_single_add_transpose` — **the renewal system** the visit vector
  solves, coordinatewise and in the vector form `v_s = e_s + M_Qᵀ·v_s`.
* `meanMatrix_le_multBound` — the uniform entry bound: every mean
  matrix of a probability assignment has entries at most the largest production
  multiplicity.
* `sum_score_expCount_le` — **the domination** by `(Σ_p |score_p|)·Σ_R x_R`.
* `exists_divergent_block` — **both statements together**, for a sequence of nonnegative,
  normalised, spectrally subcritical assignments whose score totals tend to `+∞`: a
  subsequence, a nonempty block `J` of rules whose visits tend to `+∞` along it, and
  `ρ(M(Q_k)|_J) → 1` along it.
* `tendsto_spectralRadius_one` — **the criticality reading**, under the same hypotheses:
  `ρ(M(Q_k)) → 1` along a subsequence.

## Modeling decisions

* **Assignments are supplied real rows.** Each `Q k` is nonnegative, sums to one at every rule
  and is spectrally subcritical; the visit vector `visits` is derived from it.
* **The score is any real production function**, and the divergence hypothesis is that the
  score total `Σ_p score_p·E_{Q_k}[count of p]` tends to `+∞`.
* **The rows are hypotheses, not pricing output.** The statements quantify over every real row
  family with the three listed properties; none of them reads a row off a charge and a share
  vector, and none of them constructs a row.
* **Which visitation.** `CriticalVisits.visits G Q s R` is the real visit vector: by its
  definition the real part of `ExpectedCounts.expVisits` at the weight of `ResidualLedger.lawOf G
  Q`. At proper rows that is `(LawVisitation.visits Q s R).toReal`, the visitation of
  `LawVisitation` (through `LawVisitation.visits_eq_expVisits_lawOf`), and under spectral radius
  below one it is `Skeleton.expectedVisits` (`DivergenceRigidity.visits_eq_expectedVisits`).

## Scope

The statements hold for any sequence of nonnegative, normalised, spectrally subcritical
assignments; they are existential in a subsequence, and the divergent block depends on it. The
module exhibits no sequence meeting the divergence hypothesis. No rate of approach to criticality
is given.

## Implementation notes

* The divergence hypothesis is the **weighted count total**
  `Σ_p score_p·E_{Q_k}[count of p]`. Identifying it with a derivative of the joint
  transform is a separate matter, not used here and not assumed here.
* Finiteness of the visit vector is *derived*, not assumed: it follows from
  spectral subcriticality of the assignment through the identification of
  expected visitation with the entrywise Neumann series.
* The block `J` is produced by extraction, so the statements are existential in
  the subsequence: the block is defined by the subsequence, and different
  subsequences may produce different blocks.

## Tags

visit vector, renewal system, criticality, spectral radius, score total,
skeleton
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace PricedGrammars

namespace CriticalVisits

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw
open PricedGrammars.ExpectedCounts PricedGrammars.ScoreRay
open PricedGrammars.ScoreTransform

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Finiteness of the visit vector -/

/-- **The visit vector of a subcritical assignment is finite.** Expected visitation is the entrywise
Neumann series of the mean matrix, and the series converges because the spectral radius is below
one. Here the assignment is nonnegative and sums to one at every rule. -/
theorem expVisits_ne_top {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s R : V) :
    expVisits G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) R ≠ ⊤ := by
  classical
  have hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    isSubcritical_lawOf hQ0 hQnorm hrho
  have hM : G.meanMatrix (prodProb (ResidualLedger.lawOf G Q)) = G.meanMatrix Q :=
    meanMatrix_prodProb_lawOf hQ0 hQnorm
  have hsum : Summable fun k =>
      ((G.meanMatrix (prodProb (ResidualLedger.lawOf G Q))) ^ k) s R := by
    rw [hM]; exact Matrix.summable_pow_apply_of_spectralRadius_lt_one hrho s R
  rw [VisitKL.expVisits_eq_expect (ResidualLedger.lawOf G Q) hsub R s,
    expect_derivVisits_ofReal _ hsub s R hsum.hasSum]
  exact ENNReal.ofReal_ne_top

/-- The expected count of a production is finite whenever its rule's expected
visits are. -/
theorem expCount_ne_top (G : Skeleton V) {s : V} (ν : G.Derivation s → ℝ≥0∞)
    {T : V} (q : G.Production T) (hT : expVisits G ν T ≠ ⊤) : expCount G ν q ≠ ⊤ :=
  ne_top_of_le_ne_top hT (expCount_le_expVisits G ν q)

/-! ### The visit vector and its renewal system -/

/-- **The visit vector of an assignment**, from a fixed start rule, as a real vector. JUNK VALUES:
`0` at a rule of infinite expected visits; a row whose nonnegative part does not sum to one is read
as the uniform row (`ResidualLedger.lawOf`). -/
noncomputable def visits (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) (s R : V) : ℝ :=
  (expVisits G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) R).toReal

/-- The real visit vector is nonnegative. -/
theorem visits_nonneg (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) (s R : V) :
    0 ≤ visits G Q s R := ENNReal.toReal_nonneg

/-- **The renewal system, in `ℝ≥0∞`.** Every visit to a rule other than the start is the child of
exactly one production instance, and the expected number of children of type `S` produced from `T`
is the mean-matrix entry. Here `Q` is proper and subcritical. -/
theorem expVisits_eq_add_meanMatrix {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) (s S : V) :
    expVisits G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) S
      = (if S = s then
            totalMass G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w)
          else 0)
        + ∑ T : V,
            expVisits G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) T
              * ENNReal.ofReal (G.meanMatrix Q T S) := by
  classical
  rw [expVisits_eq_single_add_expCount G _ S]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  have hterm : ∀ q : G.Production T,
      expCount G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) q
          * (G.mult T q S : ℝ≥0∞)
        = expVisits G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) T
            * (ENNReal.ofReal (Q T q) * (G.mult T q S : ℝ≥0∞)) := by
    intro q
    rw [VisitKL.expCount_eq_expVisits_mul (ResidualLedger.lawOf G Q) hsub q s,
      TiltSupersolution.productionLaw_lawOf hQ0 hQnorm, mul_assoc]
  rw [Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => hterm q, ← Finset.mul_sum]
  congr 1
  rw [G.meanMatrix_apply,
    ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (hQ0 T q) (Nat.cast_nonneg _)]
  exact Finset.sum_congr rfl fun q _ => by
    rw [ENNReal.ofReal_mul (hQ0 T q), ENNReal.ofReal_natCast]

/-- **The renewal system, over the reals.** `x_S = 1[S = s] + Σ_T M(Q)(T,S)·x_T` — the affine
identity the divergent-block kernel consumes. Here `Q` is proper and subcritical. -/
theorem visits_renewal {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s S : V) :
    visits G Q s S
      = (if S = s then 1 else 0) + ∑ T : V, G.meanMatrix Q T S * visits G Q s T := by
  classical
  have hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    isSubcritical_lawOf hQ0 hQnorm hrho
  have hfin : ∀ T : V,
      expVisits G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) T ≠ ⊤ :=
    fun T => expVisits_ne_top hQ0 hQnorm hrho s T
  have hmass : totalMass G (fun w : G.Derivation s =>
      derivMass (ResidualLedger.lawOf G Q) w) = 1 := by
    change mass (ResidualLedger.lawOf G Q) s = 1
    exact mass_eq_one _ hsub s
  have hterm : ∀ T : V,
      expVisits G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) T
          * ENNReal.ofReal (G.meanMatrix Q T S) ≠ ⊤ :=
    fun T => ENNReal.mul_ne_top (hfin T) ENNReal.ofReal_ne_top
  rw [visits, expVisits_eq_add_meanMatrix hQ0 hQnorm hsub s S, hmass,
    ENNReal.toReal_add (by split_ifs <;> simp) (by
      exact (ENNReal.sum_ne_top).mpr fun T _ => hterm T),
    ENNReal.toReal_sum fun T _ => hterm T]
  congr 1
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun T _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (G.meanMatrix_nonneg hQ0 T S), mul_comm,
        visits]

/-- **The visit vector solves the transposed affine system.** The start rule contributes one visit
to itself, and every visit to a rule contributes the mean-matrix row of that rule to the visits of
its children: `v_s = e_s + M_Qᵀ·v_s`. Here `Q` is proper and subcritical. -/
theorem visits_eq_single_add_transpose {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s : V) :
    visits G Q s
      = (fun R => if s = R then (1 : ℝ) else 0) + (G.meanMatrix Q)ᵀ *ᵥ visits G Q s := by
  funext S
  rw [Pi.add_apply, Matrix.mulVec_apply_eq_sum, visits_renewal hQ0 hQnorm hrho s S]
  congr 1
  simp only [eq_comm (a := s) (b := S)]

/-! ### The uniform entry bound -/

/-- The largest number of children of a single type any production makes. -/
def multBound (G : Skeleton V) : ℕ :=
  Finset.univ.sup fun e : Σ T : V, G.Production T => Finset.univ.sup fun S : V => G.mult e.1 e.2 S

omit [DecidableEq V] in
/-- Every production multiplicity is at most `multBound G` — the uniform entry
bound the mean matrices of all probability assignments obey. -/
theorem mult_le_multBound (G : Skeleton V) {T : V} (p : G.Production T) (S : V) :
    G.mult T p S ≤ multBound G :=
  le_trans (Finset.le_sup (f := fun S' : V => G.mult T p S') (Finset.mem_univ S))
    (Finset.le_sup (f := fun e : Σ T' : V, G.Production T' =>
        Finset.univ.sup fun S' : V => G.mult e.1 e.2 S')
      (Finset.mem_univ (⟨T, p⟩ : Σ T' : V, G.Production T')))

omit [DecidableEq V] in
/-- **The uniform entry bound.** A probability assignment's mean matrix has every
entry at most the largest production multiplicity: the row is a convex
combination of multiplicities. -/
theorem meanMatrix_le_multBound {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) (T S : V) :
    G.meanMatrix Q T S ≤ (multBound G : ℝ) := by
  rw [G.meanMatrix_apply]
  calc ∑ p : G.Production T, Q T p * (G.mult T p S : ℝ)
      ≤ ∑ p : G.Production T, Q T p * (multBound G : ℝ) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast mult_le_multBound G p S) (hQ0 T p)
    _ = (∑ p : G.Production T, Q T p) * (multBound G : ℝ) := by rw [Finset.sum_mul]
    _ = (multBound G : ℝ) := by rw [hQnorm T, one_mul]

/-! ### The score total -/

/-- The expected counts of a rule's productions total at most its expected visits. Here the
assignment is nonnegative and sums to one at every rule, and its mean matrix has spectral radius
below one. -/
theorem sum_expCount_toReal_le {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s T : V) :
    ∑ p : G.Production T, (expCount G (fun w : G.Derivation s =>
        derivMass (ResidualLedger.lawOf G Q) w) p).toReal ≤ visits G Q s T := by
  classical
  have hfin := expVisits_ne_top hQ0 hQnorm hrho s T
  rw [visits, ← ENNReal.toReal_sum fun p _ => expCount_ne_top G _ p hfin,
    sum_expCount_eq_expVisits G _]

/-- **The domination.** The score total is at most the grammar's total absolute score times the
coordinate total of the visit vector: the counts of a rule's productions total that rule's visits,
so no multiplicity factor is needed. Here `Q` is proper and subcritical. -/
theorem sum_score_expCount_le {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1)
    (score : ∀ T : V, G.Production T → ℝ) (s : V) :
    ∑ e : Σ T : V, G.Production T, score e.1 e.2
        * (expCount G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) e.2).toReal
      ≤ scoreTotal G score * ∑ T : V, visits G Q s T := by
  classical
  have hstep : ∀ e : Σ T : V, G.Production T,
      score e.1 e.2 * (expCount G (fun w : G.Derivation s =>
          derivMass (ResidualLedger.lawOf G Q) w) e.2).toReal
        ≤ scoreTotal G score * (expCount G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) e.2).toReal := by
    intro e
    exact mul_le_mul_of_nonneg_right
      (le_trans (le_abs_self _) (abs_score_le_scoreTotal G score e)) ENNReal.toReal_nonneg
  calc ∑ e : Σ T : V, G.Production T, score e.1 e.2
          * (expCount G (fun w : G.Derivation s =>
              derivMass (ResidualLedger.lawOf G Q) w) e.2).toReal
      ≤ ∑ e : Σ T : V, G.Production T, scoreTotal G score
          * (expCount G (fun w : G.Derivation s =>
              derivMass (ResidualLedger.lawOf G Q) w) e.2).toReal :=
        Finset.sum_le_sum fun e _ => hstep e
    _ = scoreTotal G score * ∑ T : V, ∑ p : G.Production T,
          (expCount G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) p).toReal := by
        rw [← Finset.mul_sum, Fintype.sum_sigma]
    _ ≤ scoreTotal G score * ∑ T : V, visits G Q s T :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun T _ => sum_expCount_toReal_le hQ0 hQnorm hrho s T)
          (scoreTotal_nonneg G score)

/-! ### The divergent block, and its criticality -/

/-- **Both statements together, at a sequence of subcritical assignments.** Along a
subsequence on which every visit coordinate converges in `[0, ∞]`, the block `J`
of divergent coordinates is nonempty, and the `J × J` principal submatrices of
the mean matrices have spectral radius tending to one.

The hypothesis is the divergence of the score total `Σ_p score_p·E_{Q_k}[count of p]`. Here every
assignment `Q_k` is nonnegative and sums to one at every rule. -/
theorem exists_divergent_block {Q : ℕ → ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (k : ℕ) (R : V) (p : G.Production R), 0 ≤ Q k R p)
    (hQnorm : ∀ (k : ℕ) (R : V), ∑ p : G.Production R, Q k R p = 1)
    (hrho : ∀ k : ℕ, spectralRadius ℂ ((G.meanMatrix (Q k)).map Complex.ofReal) < 1)
    (score : ∀ T : V, G.Production T → ℝ) (s : V)
    (hU : Tendsto (fun k => ∑ e : Σ T : V, G.Production T, score e.1 e.2
        * (expCount G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G (Q k)) w) e.2).toReal) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ J : Finset V, J.Nonempty ∧
      (∀ R ∈ J, Tendsto (fun k => visits G (Q (φ k)) s R) atTop atTop) ∧
      Tendsto (fun k => spectralRadius ℂ
          (((G.meanMatrix (Q (φ k))).submatrix (Subtype.val : {v // v ∈ J} → V)
            (Subtype.val : {v // v ∈ J} → V)).map Complex.ofReal)) atTop (𝓝 1) := by
  classical
  -- the coordinate total of the visit vector diverges
  have hscore : 0 < scoreTotal G score := by
    rcases (scoreTotal_nonneg G score).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := (hU.eventually_gt_atTop 0).exists
      have hlt := lt_of_lt_of_le hk (sum_score_expCount_le (hQ0 k) (hQnorm k) (hrho k) score s)
      rw [← h, zero_mul] at hlt
      exact lt_irrefl 0 hlt
  have hsumdiv : Tendsto (fun k => ∑ T : V, visits G (Q k) s T) atTop atTop := by
    refine tendsto_atTop_mono (f := fun k => (scoreTotal G score)⁻¹ *
      ∑ e : Σ T : V, G.Production T, score e.1 e.2
        * (expCount G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G (Q k)) w) e.2).toReal) (fun k => ?_) ?_
    · rw [inv_mul_le_iff₀ hscore]
      exact sum_score_expCount_le (hQ0 k) (hQnorm k) (hrho k) score s
    · exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hscore) hU
  -- extract
  obtain ⟨φ, hφ, J, hJdiv, C, hC⟩ :=
    Matrix.exists_subseq_divergent_block (fun k R => visits G (Q k) s R)
      fun k R => visits_nonneg G (Q k) s R
  have hJ : J.Nonempty :=
    Matrix.nonempty_of_sum_tendsto_atTop hC
      (hsumdiv.comp hφ.tendsto_atTop)
  refine ⟨φ, hφ, J, hJ, hJdiv, ?_⟩
  have : Nonempty {v // v ∈ J} := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  refine Matrix.tendsto_spectralRadius_submatrix
    (M := fun k => G.meanMatrix (Q (φ k)))
    (x := fun k R => visits G (Q (φ k)) s R)
    (e := fun _ S => if S = s then 1 else 0)
    (c := (multBound G : ℝ)) (C := C) (E := 1)
    Subtype.val_injective
    (fun k i j => G.meanMatrix_nonneg (hQ0 (φ k)) i j)
    (fun k i j => meanMatrix_le_multBound (hQ0 (φ k)) (hQnorm (φ k)) i j)
    (fun k T => visits_nonneg G (Q (φ k)) s T)
    (fun _ S => by split_ifs <;> norm_num)
    (fun _ S => by split_ifs <;> norm_num)
    (fun k T hT => hC k T fun hTJ => hT ⟨⟨T, hTJ⟩, rfl⟩)
    (fun k S => visits_renewal (hQ0 (φ k)) (hQnorm (φ k)) (hrho (φ k)) s S)
    (fun R => hJdiv R.1 R.2) ?_
  intro k
  exact le_of_lt (lt_of_le_of_lt
    (Matrix.spectralRadius_submatrix_le
      (G.meanMatrix_nonneg (hQ0 (φ k))) Subtype.val_injective) (hrho (φ k)))

/-- **The criticality reading.** A sequence of subcritical assignments whose score totals diverge is
a sequence marching to criticality: along the subsequence of `exists_divergent_block`,
`ρ(M(Q_k)) → 1`. Here every assignment `Q_k` is nonnegative and sums to one at every rule. -/
theorem tendsto_spectralRadius_one {Q : ℕ → ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (k : ℕ) (R : V) (p : G.Production R), 0 ≤ Q k R p)
    (hQnorm : ∀ (k : ℕ) (R : V), ∑ p : G.Production R, Q k R p = 1)
    (hrho : ∀ k : ℕ, spectralRadius ℂ ((G.meanMatrix (Q k)).map Complex.ofReal) < 1)
    (score : ∀ T : V, G.Production T → ℝ) (s : V)
    (hU : Tendsto (fun k => ∑ e : Σ T : V, G.Production T, score e.1 e.2
        * (expCount G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G (Q k)) w) e.2).toReal) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => spectralRadius ℂ ((G.meanMatrix (Q (φ k))).map Complex.ofReal))
        atTop (𝓝 1) := by
  classical
  obtain ⟨φ, hφ, J, hJ, -, hlim⟩ := exists_divergent_block hQ0 hQnorm hrho score s hU
  have : Nonempty {v // v ∈ J} := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  refine ⟨φ, hφ, Matrix.tendsto_spectralRadius_of_submatrix_le
    (fun k => Matrix.spectralRadius_submatrix_le
      (G.meanMatrix_nonneg (hQ0 (φ k))) Subtype.val_injective)
    (fun k => le_of_lt (hrho (φ k))) hlim⟩

end CriticalVisits

end PricedGrammars

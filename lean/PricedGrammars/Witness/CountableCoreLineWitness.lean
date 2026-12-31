/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.LocalExtinctionPowLimit
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.LocalExtinctionFixedPoints
import PricedGrammars.Countable.OpenBlockMoments
import PricedGrammars.Countable.OpenBlockZeroOne

/-!
# A core rule and a line: a continuum of fixed points between `q(C)` and `q(C, {C})`

A core rule `C` and a line `R_n` (`n ≥ 1`) with the productions `C → ⟨C⟩⟨C⟩ | ⟨C⟩⟨R_1⟩ | c` at
`(3/5, 1/20, 7/20)` and `R_n → ⟨R_{n+1}⟩ | ⟨C⟩ | a` at `(1 − 2t_n, t_n, t_n)`, `t_n = 2^{−(n+3)}`.
The law is strictly positive on a productive skeleton, its mean matrix is irreducible, and the
local rate at `C` is at least `M(C, C) = 5/4`. Every production of a line rule references at most
one rule, so on the event that `C` is visited at finitely many depths the number `N_∞` of
lines that never stop exists, and `s_c := 𝔼[𝟙_{C finitely} · c^{N_∞}]` is a fixed point of the
tree system for every `c ∈ [0, 1]`, with `s_0 = q` and `s_1 = q(·, {C})`.

Cut at `{C}`, the block from `C` is finite with mass at most `77/80` (the line `R_1, R_2, …` never
stops with positive probability) while its core-rule leaves are finitely many almost surely: an open
block at `{C}`, so `q(C) < q(C, {C})`. Hence `c ↦ s_c(C)` is strictly increasing on `[0, 1]`, and
the fixed points `s_c(C)` fill the nondegenerate interval `[q(C), q(C, {C})]`.

## Main definitions

* `CountableSkeleton.CoreLineWitness.coreLine` — the skeleton, rules `ℕ` (`0` is `C`), three
  productions at every rule.
* `CountableSkeleton.CoreLineWitness.lineStop` — `t_n = 2^{−(n+3)}`.
* `CountableSkeleton.CoreLineWitness.coreLineRow`, `CountableSkeleton.CoreLineWitness.coreLineLaw`
  — the rows and the law.

## Main results

* `CountableSkeleton.CoreLineWitness.isPositiveLaw_coreLineLaw`,
  `CountableSkeleton.CoreLineWitness.productive_coreLine`,
  `CountableSkeleton.CoreLineWitness.isIrreducible_meanMatrix`,
  `CountableSkeleton.CoreLineWitness.le_localRate` — strictly positive, productive, irreducible,
  `ρ_loc(C) ≥ 5/4`.
* `CountableSkeleton.CoreLineWitness.rowMass_le`,
  `CountableSkeleton.CoreLineWitness.finiteLeafMass_eq_one`,
  `CountableSkeleton.CoreLineWitness.hasOpenBlock` — `rm_{{C}}(C) ≤ 77/80`, the finite-leaf mass
  at `C` is one, an open block at `{C}`.
* `CountableSkeleton.CoreLineWitness.extinctionVector_lt_localExtinctionProb` —
  `q(C) < q(C, {C})`.
* `CountableSkeleton.CoreLineWitness.fixedPoints_fill_interval` — `s_c` is a fixed point for every
  `c ∈ [0, 1]`, `s_0 = q`, `s_1 = q(·, {C})`, `c ↦ s_c(C)` is strictly increasing on `[0, 1]` and
  its values fill `[q(C), q(C, {C})]`.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is assembled by
  `PMF.ofFintype`. Nothing is priced here.
* The killed region's tree system at `{C}` is read through the tree system at the vector equal to
  the factor on `{C}` (`CountableSkeleton.killedRegion_generatingMap_apply`).

## Scope

A witness: one grammar with infinitely many rules. The endpoints `q(C)` and `q(C, {C})` are not
computed (their decimals are numerical); the interval is the range of a strictly increasing function
with these endpoints as its values at `0` and `1`. The zero set of a growth limit along a Perron
vector is not addressed here.

## Tags

witness, countable skeleton, core rule, line, fixed point, local extinction, open block
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CoreLineWitness

/-- **A core rule and a line**: rule `0` is the core rule `C` with the productions `⟨C⟩⟨C⟩`,
`⟨C⟩⟨R_1⟩`, `c`; rule `n ≥ 1` is `R_n` with the productions `⟨R_{n+1}⟩`, `⟨C⟩`, `a`. -/
abbrev coreLine : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := match n with
    | 0 => ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, 0]
    | k + 1 => ![Finsupp.single (k + 2) 1, Finsupp.single 0 1, 0]

/-- The stop (and return) probability `t_n = 2^{−(n+3)}` of the line rule `R_n`. -/
def lineStop (n : ℕ) : ℝ := (1 / 2) ^ (n + 3)

theorem lineStop_pos (n : ℕ) : 0 < lineStop n := by unfold lineStop; positivity

theorem lineStop_le (n : ℕ) : lineStop (n + 1) ≤ 1 / 16 := by
  unfold lineStop
  calc ((1 : ℝ) / 2) ^ (n + 1 + 3) ≤ (1 / 2) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 16 := by norm_num

/-- **The rows**: `(3/5, 1/20, 7/20)` at `C`, `(1 − 2t_n, t_n, t_n)` at `R_n`. -/
def coreLineRow : ℕ → Fin 3 → ℝ
  | 0 => ![3 / 5, 1 / 20, 7 / 20]
  | n + 1 => ![1 - 2 * lineStop (n + 1), lineStop (n + 1), lineStop (n + 1)]

theorem coreLineRow_pos (n : ℕ) (p : Fin 3) : 0 < coreLineRow n p := by
  cases n with
  | zero => fin_cases p <;> simp [coreLineRow]
  | succ k =>
    have h1 := lineStop_pos (k + 1)
    have h2 := lineStop_le k
    fin_cases p <;> simp [coreLineRow] <;> linarith

theorem sum_coreLineRow (n : ℕ) : ∑ p, coreLineRow n p = 1 := by
  rw [Fin.sum_univ_three]
  cases n with
  | zero => change (3 / 5 : ℝ) + 1 / 20 + 7 / 20 = 1; norm_num
  | succ k => simp [coreLineRow]; ring

/-- **The law** of the core-rule-and-line witness, with the rows `coreLineRow`. -/
def coreLineLaw : coreLine.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (coreLineRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (coreLineRow_pos n p).le, sum_coreLineRow,
      ENNReal.ofReal_one])

theorem rows_apply (n : ℕ) (p : Fin 3) :
    coreLineLaw.rows n p = ENNReal.ofReal (coreLineRow n p) := rfl

/-- **The core-rule-and-line law is strictly positive** on every production. -/
theorem isPositiveLaw_coreLineLaw : IsPositiveLaw coreLineLaw := fun n p =>
  ENNReal.ofReal_pos.2 (coreLineRow_pos n p)

/-- **The core-rule-and-line skeleton is productive.** -/
theorem productive_coreLine : coreLine.Productive := fun n =>
  .step (2 : Fin 3) fun S hS => absurd (by cases n <;> rfl) hS

/-- Every production of a line rule references at most one rule. -/
theorem refCount_le_one {n : ℕ} (hn : n ∉ ({0} : Set ℕ)) (p : coreLine.Production n) :
    coreLine.refCount p ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero hn
  change (((![Finsupp.single (k + 2) 1, Finsupp.single 0 1, 0] : Fin 3 → ℕ →₀ ℕ) p).degree) ≤ 1
  fin_cases p <;> simp

theorem extinctionVector_pos (n : ℕ) : 0 < coreLine.extinctionVector coreLineLaw.rows n :=
  isPositiveLaw_coreLineLaw.extinctionVector_pos (productive_coreLine n)

/-! ### Irreducibility and the local rate -/

theorem refs_zero (n : ℕ) : coreLine.Refs n 0 := by
  cases n with
  | zero => exact ⟨(0 : Fin 3), by simp⟩
  | succ k => exact ⟨(1 : Fin 3), by simp⟩

theorem reach_zero (S : ℕ) : coreLine.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail ?_
    cases k with
    | zero => exact ⟨(1 : Fin 3), by simp⟩
    | succ j => exact ⟨(0 : Fin 3), by simp⟩

/-- **The mean matrix of the core-rule-and-line law is irreducible**: every rule references `C`,
which reaches every rule. -/
theorem isIrreducible_meanMatrix : (coreLine.meanMatrix coreLineLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_coreLineLaw).2 fun R S =>
    Relation.TransGen.head' (refs_zero R) (reach_zero S)

theorem meanMatrix_zero_zero :
    coreLine.meanMatrix coreLineLaw.rows 0 0 = ENNReal.ofReal (5 / 4) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three, rows_apply, rows_apply, rows_apply]
  simp only [coreLineRow, Fin.isValue, Matrix.cons_val_zero, Finsupp.single_eq_same,
    Nat.cast_ofNat, Matrix.cons_val_one, Finsupp.coe_add, Pi.add_apply, ne_eq, zero_ne_one,
    not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, Nat.cast_one, mul_one, Matrix.cons_val,
    Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, mul_zero]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **The local rate of the core-rule-and-line law at `C` is at least `5/4`**: `M(C, C) = 5/4`. -/
theorem le_localRate : ENNReal.ofReal (5 / 4) ≤ coreLine.localRate coreLineLaw.rows 0 := by
  rw [localRate_eq]
  have h := NonnegKernel.pow_apply_self_le_convergenceNorm_pow
    (coreLine.meanMatrix coreLineLaw.rows) 0 1
  rwa [pow_one, pow_one, meanMatrix_zero_zero] at h

/-! ### The tree system -/

theorem generatingMap_zero (Q : ∀ R, coreLine.Production R → ℝ≥0∞) (x : ℕ → ℝ≥0∞) :
    coreLine.generatingMap Q x 0 = Q 0 0 * x 0 ^ 2 + Q 0 1 * (x 0 * x 1) + Q 0 2 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
  change Q 0 0 * (Finsupp.single 0 2).prod (fun S k => x S ^ k) +
    Q 0 1 * (Finsupp.single 0 1 + Finsupp.single 1 1).prod (fun S k => x S ^ k) +
      Q 0 2 * (0 : ℕ →₀ ℕ).prod (fun S k => x S ^ k) = _
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp

theorem generatingMap_succ (Q : ∀ R, coreLine.Production R → ℝ≥0∞) (x : ℕ → ℝ≥0∞) (k : ℕ) :
    coreLine.generatingMap Q x (k + 1) = Q (k + 1) 0 * x (k + 2) + Q (k + 1) 1 * x 0 +
      Q (k + 1) 2 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
  change Q (k + 1) 0 * (Finsupp.single (k + 2) 1).prod (fun S k => x S ^ k) +
    Q (k + 1) 1 * (Finsupp.single 0 1).prod (fun S k => x S ^ k) +
      Q (k + 1) 2 * (0 : ℕ →₀ ℕ).prod (fun S k => x S ^ k) = _
  simp

/-- The tree system of the core-rule-and-line law at a nonnegative real vector, at `C`. -/
theorem generatingMap_ofReal_zero (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) :
    coreLine.generatingMap coreLineLaw.rows (fun n => ENNReal.ofReal (σ n)) 0 =
      ENNReal.ofReal (3 / 5 * σ 0 ^ 2 + 1 / 20 * (σ 0 * σ 1) + 7 / 20) := by
  have h0 := (coreLineRow_pos 0 0).le
  have h1 := (coreLineRow_pos 0 1).le
  have h2 := (coreLineRow_pos 0 2).le
  have hs := mul_nonneg (hσ 0) (hσ 1)
  rw [generatingMap_zero, rows_apply, rows_apply, rows_apply, ← ENNReal.ofReal_pow (hσ 0),
    ← ENNReal.ofReal_mul (hσ 0), ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_add (mul_nonneg h0 (pow_nonneg (hσ 0) 2)) (mul_nonneg h1 hs),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h0 (pow_nonneg (hσ 0) 2)) (mul_nonneg h1 hs))
      h2]
  rfl

/-- The tree system of the core-rule-and-line law at a nonnegative real vector, at `R_{k+1}`. -/
theorem generatingMap_ofReal_succ (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (k : ℕ) :
    coreLine.generatingMap coreLineLaw.rows (fun n => ENNReal.ofReal (σ n)) (k + 1) =
      ENNReal.ofReal ((1 - 2 * lineStop (k + 1)) * σ (k + 2) + lineStop (k + 1) * σ 0 +
        lineStop (k + 1)) := by
  have h0 := (coreLineRow_pos (k + 1) 0).le
  have h1 := (coreLineRow_pos (k + 1) 1).le
  have h2 := (coreLineRow_pos (k + 1) 2).le
  rw [generatingMap_succ, rows_apply, rows_apply, rows_apply, ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add (mul_nonneg h0 (hσ _)) (mul_nonneg h1 (hσ _)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h0 (hσ _)) (mul_nonneg h1 (hσ _))) h2]
  rfl

/-- A piecewise vector of nonnegative reals at `{C}`, for any decidability of membership. -/
theorem piecewise_ofReal {d : DecidablePred (· ∈ ({0} : Set ℕ))} (r : ℝ) (σ : ℕ → ℝ) :
    @Set.piecewise ℕ (fun _ => ℝ≥0∞) {0} (fun _ => ENNReal.ofReal r)
        (fun n => ENNReal.ofReal (σ n)) d =
      fun n => ENNReal.ofReal (if n = 0 then r else σ n) := by
  funext n
  unfold Set.piecewise
  by_cases h : n = 0 <;> simp [h]

/-! ### The block at `{C}` -/

/-- **The row mass of the core-rule-and-line law at `C`, cut at `{C}`, is at most `77/80`**: the
vector `77/80` at `C` and `2^{−(n+1)}` at `R_n` is a supersolution of the killed region's tree
system. -/
theorem rowMass_le : coreLine.rowMass coreLineLaw.rows {0} 0 ≤ ENNReal.ofReal (77 / 80) := by
  classical
  set σ : ℕ → ℝ := fun n => if n = 0 then 77 / 80 else (1 / 2) ^ (n + 1) with hσ
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => by simp only [σ]; split_ifs <;> positivity
  have hsup : (coreLine.killedRegion {0}).generatingMap coreLineLaw.rows
      (fun n => ENNReal.ofReal (σ n)) ≤ fun n => ENNReal.ofReal (σ n) := by
    intro n
    rw [killedRegion_generatingMap_apply_one, show (1 : ℕ → ℝ≥0∞) = fun _ => ENNReal.ofReal 1 by
      funext; simp, piecewise_ofReal]
    set τ : ℕ → ℝ := fun n => if n = 0 then 1 else σ n with hτ
    have hτ0 : ∀ n, 0 ≤ τ n := fun n => by simp only [τ]; split_ifs; exacts [zero_le_one, hσ0 n]
    cases n with
    | zero =>
      rw [generatingMap_ofReal_zero τ hτ0]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [τ, σ, if_pos, one_ne_zero, if_false]
      norm_num
    | succ k =>
      rw [generatingMap_ofReal_succ τ hτ0 k]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [τ, σ, if_pos, Nat.succ_ne_zero, if_false, lineStop]
      have e1 : ((1 : ℝ) / 2) ^ (k + 1 + 3) = (1 / 2) ^ (k + 1 + 1) / 4 := by ring
      have e2 : ((1 : ℝ) / 2) ^ (k + 2 + 1) = (1 / 2) ^ (k + 1 + 1) / 2 := by ring
      rw [e1, e2]
      have hq : (0 : ℝ) ≤ (1 / 2) ^ (k + 1 + 1) := by positivity
      nlinarith
  rw [rowMass_eq_extinctionVector, extinctionVector]
  exact (OrderHom.lfp_le _ hsup 0).trans (by simp [σ])

/-- A vector `z ≤ 1` below its image under a monotone map `f` is below every iterate of `f` from
`1`. -/
theorem le_iterate_one {f : (ℕ → ℝ≥0∞) →o (ℕ → ℝ≥0∞)} {z : ℕ → ℝ≥0∞} (hz1 : z ≤ 1)
    (hz : z ≤ f z) (n : ℕ) : z ≤ f^[n] 1 := by
  induction n with
  | zero => exact hz1
  | succ n ih => rw [Function.iterate_succ_apply']; exact hz.trans (f.monotone ih)

/-- **The finite-leaf mass of the core-rule-and-line law at `C`, cut at `{C}`, is one**: at a factor
`r < 1` per reference to `C`, the vector `(1 + r)/2` on the line and its image at `C` is a fixed
point of the killed region's tree system, with value at least `r²` at `C`. -/
theorem finiteLeafMass_eq_one : coreLine.finiteLeafMass coreLineLaw.rows {0} 0 = 1 := by
  classical
  refine le_antisymm (finiteLeafMass_le_one _ _ _) (le_of_forall_lt fun b hb => ?_)
  have hbt : b ≠ ⊤ := hb.ne_top
  set b' := b.toReal with hb'
  have hb1 : b' < 1 := by
    rw [hb', ← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hb
  have hb0 : 0 ≤ b' := ENNReal.toReal_nonneg
  set r := (1 + b') / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hbr : b' < r ^ 2 := by rw [hr]; nlinarith
  set z : ℕ → ℝ := fun n => if n = 0 then 3 / 5 * r ^ 2 + 1 / 20 * (r * ((1 + r) / 2)) + 7 / 20
    else (1 + r) / 2 with hz
  have hz0 : ∀ n, 0 ≤ z n := fun n => by simp only [z]; split_ifs <;> positivity
  have hz1 : ∀ n, z n ≤ 1 := fun n => by simp only [z]; split_ifs <;> nlinarith
  calc b = ENNReal.ofReal b' := (ENNReal.ofReal_toReal hbt).symm
    _ < ENNReal.ofReal (z 0) := by
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
        simp only [z, if_pos]
        nlinarith
    _ ≤ coreLine.finiteLeafMass coreLineLaw.rows {0} 0 := by
        rw [finiteLeafMass]
        refine le_iSup_of_le ⟨ENNReal.ofReal r, ENNReal.ofReal_lt_one.2 hr1⟩
          (le_iInf fun n => le_iterate_one (z := fun n => ENNReal.ofReal (z n))
            (fun m => by simpa using ENNReal.ofReal_le_one.2 (hz1 m)) (fun m => ?_) n 0)
        change ENNReal.ofReal (z m) ≤ _
        rw [killedRegion_generatingMap_apply, piecewise_ofReal]
        set τ : ℕ → ℝ := fun n => if n = 0 then r else z n with hτ
        have hτ0 : ∀ n, 0 ≤ τ n := fun n => by simp only [τ]; split_ifs; exacts [hr0, hz0 n]
        cases m with
        | zero =>
          rw [generatingMap_ofReal_zero τ hτ0]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [τ, z, if_pos, one_ne_zero, if_false, le_refl]
        | succ k =>
          rw [generatingMap_ofReal_succ τ hτ0 k]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [τ, z, if_pos, Nat.succ_ne_zero, if_false]
          nlinarith

/-- **An open block at `{C}`** for the core-rule-and-line law: the finite-leaf unfinished mass at
`C` is not zero; it is at least `3/80` (`CountableSkeleton.CoreLineWitness.rowMass_le`,
`CountableSkeleton.CoreLineWitness.finiteLeafMass_eq_one`). -/
theorem hasOpenBlock : coreLine.HasOpenBlock coreLineLaw.rows {0} := by
  refine ⟨0, rfl, ?_⟩
  rw [finiteLeafUnfinishedMass, finiteLeafMass_eq_one]
  refine (tsub_pos_of_lt (rowMass_le.trans_lt ?_)).ne'
  exact ENNReal.ofReal_lt_one.2 (by norm_num)

/-- **`q(C) < q(C, {C})`**: under the core-rule-and-line law the derivation from `C` survives with
`C` visited at finitely many depths with positive probability. -/
theorem extinctionVector_lt_localExtinctionProb :
    coreLine.extinctionVector coreLineLaw.rows 0 <
      coreLine.localExtinctionProb coreLineLaw.rows {0} 0 :=
  (extinctionVector_lt_localExtinctionProb_iff_hasOpenBlock isIrreducible_meanMatrix
    extinctionVector_pos (Set.singleton_nonempty 0) 0).2 hasOpenBlock

/-! ### The continuum of fixed points -/

/-- **The fixed points `s_c(C)` fill the interval `[q(C), q(C, {C})]`** for the core-rule-and-line
law: for every `c ∈ [0, 1]`, `s_c = 𝔼[𝟙_{C finitely} · c^{N_∞}]` is a fixed point of the tree
system; `s_0 = q`, `s_1 = q(·, {C})`; `c ↦ s_c(C)` is strictly increasing on `[0, 1]`, its values on
`[0, 1]` are exactly the points of `[q(C), q(C, {C})]`, and this interval is nondegenerate. -/
theorem fixedPoints_fill_interval :
    (∀ c ≤ 1, coreLine.IsTreeSystemFixedPoint coreLineLaw.rows fun R =>
        ∫⁻ ω, MarkedGaltonWatson.localExtinctionPowLimit coreLine.mult {0} c R ω
          ∂coreLineLaw.productionArrayLaw) ∧
      (fun R => ∫⁻ ω, MarkedGaltonWatson.localExtinctionPowLimit coreLine.mult {0} 0 R ω
          ∂coreLineLaw.productionArrayLaw) = coreLine.extinctionVector coreLineLaw.rows ∧
      (fun R => ∫⁻ ω, MarkedGaltonWatson.localExtinctionPowLimit coreLine.mult {0} 1 R ω
          ∂coreLineLaw.productionArrayLaw) = coreLine.localExtinctionProb coreLineLaw.rows {0} ∧
      StrictMonoOn (fun c => ∫⁻ ω, MarkedGaltonWatson.localExtinctionPowLimit coreLine.mult {0} c
          0 ω ∂coreLineLaw.productionArrayLaw) (Set.Iic 1) ∧
      (fun c => ∫⁻ ω, MarkedGaltonWatson.localExtinctionPowLimit coreLine.mult {0} c 0 ω
          ∂coreLineLaw.productionArrayLaw) '' Set.Icc 0 1 =
        Set.Icc (coreLine.extinctionVector coreLineLaw.rows 0)
          (coreLine.localExtinctionProb coreLineLaw.rows {0} 0) ∧
      coreLine.extinctionVector coreLineLaw.rows 0 <
        coreLine.localExtinctionProb coreLineLaw.rows {0} 0 :=
  ⟨fun _ hc => isTreeSystemFixedPoint_lintegral_localExtinctionPowLimit coreLineLaw
      (fun _ hn p => refCount_le_one hn p) hc,
    funext fun R => lintegral_localExtinctionPowLimit_zero coreLineLaw
      (fun _ hn p => refCount_le_one hn p) R,
    funext fun R => lintegral_localExtinctionPowLimit_one coreLineLaw R,
    strictMonoOn_lintegral_localExtinctionPowLimit coreLineLaw
      (fun _ hn p => refCount_le_one hn p) extinctionVector_lt_localExtinctionProb,
    image_lintegral_localExtinctionPowLimit coreLineLaw (fun _ hn p => refCount_le_one hn p) 0,
    extinctionVector_lt_localExtinctionProb⟩

end CoreLineWitness

end CountableSkeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.PopulationCertificate
public import PricedGrammars.Witness.CountableEventReturnChainWitness
import Mathlib.Data.Finsupp.Interval
import PricedGrammars.Countable.FinishingCertificates

/-!
# A product certificate at rate one on infinitely many rules

On finitely many rules where every rule can finish, a product-form population certificate
`pop ↦ Π_R s(R)^{pop(R)}` forces the spectral radius of the mean matrix below one
(`CountableSkeleton.IsProductCertificate.realRadius_lt_one`). On countably many rules that fails
with either rate in place of the spectral radius: the local rate `ρ_loc` and the global rate
`ρ_glob` of the mean matrix (`CountableSkeleton.localRate`, `CountableSkeleton.globalRate`).

The witness is the return chain `R_n → ⟨R_{n+1}⟩ | a | ⟨R_0⟩`
(`CountableSkeleton.EventChainWitness.returnChain`) at the law passing with probability
`(n+1)/(n+2)` and stopping and returning each with probability `1/(2(n+2))`. The law is strictly
positive, its mean matrix is irreducible, every rule can finish, and `s(R_n) = n + 3` is a product
certificate: the one-individual step reproduces `s` exactly,
`(n+1)/(n+2)·(n+4) + 1/(2(n+2)) + 3/(2(n+2)) = n + 3`, and the sublevel sets of the product form
are finite because `s` grows. By the completeness of population certificates the law finishes.
Its local and global rates are both one at every rule: the row sums are below one, and a positive
vector `x` with `M_Q x ≤ r·x` at `r < 1` would give `x(R_n) ≤ r^n (n+1) x(R_0)` along the passes
and `x(R_0)/(2(n+2)) ≤ r·x(R_n)` from the returns, which fails for large `n`.

## Main definitions

* `harmonicRow`, `harmonicLaw` — the law on the return chain.
* `certVector` — the vector `s(R_n) = n + 3`.

## Main results

* `isPositiveLaw_harmonicLaw`, `isIrreducible_meanMatrix_harmonicLaw` — strictly positive,
  irreducible mean matrix.
* `extinctionVector_harmonicLaw_pos` — every rule can finish.
* `generatingMap_certVector` — the one-individual step at `s` is `s`.
* `isProductCertificate_certVector` — `s` is a product certificate.
* `isFinishing_harmonicLaw` — the law finishes.
* `localRate_harmonicLaw`, `globalRate_harmonicLaw` — both rates are one at every rule.
* `not_forall_rate_lt_one_of_isProductCertificate` — on this countable skeleton, neither "a
  product certificate at a law at which every rule can finish forces the local rate below one at
  some rule" nor the same with the global rate holds.

## Modeling decisions

* The skeleton is the library's return chain; its productions are `Fin 3`: `0` the pass
  `⟨R_{n+1}⟩`, `1` the terminal `a`, `2` the return `⟨R_0⟩`.
* The rows are written as `ofReal` of real numbers; the certificate vector takes values in `ℕ`.
* The rates are those of `PricedGrammars/Countable/LawRates.lean`, read at the rows of the law.

## Scope

This module is a witness: one law on one skeleton with infinitely many rules. It says nothing
about which rate, if any, a product certificate controls on infinitely many rules, and it does not
compute the first-return mass of the law.

## Tags

witness, countable skeleton, population certificate, product certificate, local rate, global rate,
return chain
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReturningPassChainWitness

open EventChainWitness (returnChain returnMult productive_returnChain)

/-- **The rows of the law** at `R_n`: pass `(n+1)/(n+2)`, stop and return `1/(2(n+2))` each. -/
def harmonicRow (n : ℕ) : Fin 3 → ℝ
  | 0 => (n + 1) / (n + 2)
  | 1 => 1 / (2 * (n + 2))
  | 2 => 1 / (2 * (n + 2))

theorem harmonicRow_pos (n : ℕ) (p : Fin 3) : 0 < harmonicRow n p := by
  fin_cases p <;> simp only [harmonicRow] <;> positivity

theorem sum_harmonicRow (n : ℕ) : ∑ p, harmonicRow n p = 1 := by
  rw [Fin.sum_univ_three]
  simp only [harmonicRow]
  field_simp
  ring

/-- **The law on the return chain** with the rows `harmonicRow`. -/
def harmonicLaw : returnChain.ProperLaw where
  productionLaw n := (⟨fun p : Fin 3 => ENNReal.ofReal (harmonicRow n p),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun p _ => (harmonicRow_pos n p).le,
        sum_harmonicRow, ENNReal.ofReal_one])⟩ : PMF (Fin 3))

theorem harmonicLaw_rows (n : ℕ) (p : Fin 3) :
    harmonicLaw.rows n p = ENNReal.ofReal (harmonicRow n p) := rfl

/-- The law is strictly positive. Here the law is `harmonicLaw` on the return chain. -/
theorem isPositiveLaw_harmonicLaw : IsPositiveLaw harmonicLaw := fun n p =>
  ENNReal.ofReal_pos.mpr (harmonicRow_pos n p)

/-- **The mean matrix is irreducible**: every rule returns to `R_0`, which reaches every rule. Here
the law is `harmonicLaw` on the return chain. -/
theorem isIrreducible_meanMatrix_harmonicLaw :
    (returnChain.meanMatrix harmonicLaw.rows).IsIrreducible := by
  set K := returnChain.meanMatrix harmonicLaw.rows
  have hne : ∀ t S (p : Fin 3), returnMult t p S ≠ 0 → K t S ≠ 0 := by
    intro t S p h
    refine (lt_of_lt_of_le ?_ (ENNReal.le_tsum (f := fun p : Fin 3 =>
      harmonicLaw.rows t p * (returnMult t p S : ℝ≥0∞)) p)).ne'
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (harmonicRow_pos t p)).ne'
      (by exact_mod_cast h)
  have hret : ∀ i, K i 0 ≠ 0 := fun i => hne i 0 2 (by simp [returnMult])
  have hpass : ∀ j, Relation.ReflTransGen (fun a b => K a b ≠ 0) 0 j := by
    intro j
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih => exact ih.tail (hne j (j + 1) 0 (by simp [returnMult]))
  exact fun i j =>
    (Relation.TransGen.single (r := fun a b => K a b ≠ 0) (hret i)).trans_left (hpass j)

/-- Every rule can finish. Here the law is `harmonicLaw` on the return chain. -/
theorem extinctionVector_harmonicLaw_pos (R : ℕ) :
    0 < returnChain.extinctionVector harmonicLaw.rows R :=
  extinctionVector_pos (fun R p => (isPositiveLaw_harmonicLaw R p).ne') (productive_returnChain R)

/-- The tree system of the law. Here the law is `harmonicLaw` on the return chain. -/
theorem generatingMap_harmonicLaw (f : ℕ → ℝ≥0∞) (n : ℕ) :
    returnChain.generatingMap harmonicLaw.rows f n =
      ENNReal.ofReal (harmonicRow n 0) * f (n + 1) + ENNReal.ofReal (harmonicRow n 1) +
        ENNReal.ofReal (harmonicRow n 2) * f 0 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
  simp [returnMult]
  rfl

/-! ### The product certificate -/

/-- **The certificate vector** `s(R_n) = n + 3`. -/
def certVector : ℕ → ℝ≥0∞ := fun n => ((n + 3 : ℕ) : ℝ≥0∞)

theorem certVector_eq_ofReal (n : ℕ) : certVector n = ENNReal.ofReal (n + 3) := by
  rw [certVector, ← ENNReal.ofReal_natCast]
  push_cast
  rfl

/-- **The one-individual step reproduces `s`**: `T_Q(s) = s`. Here `Q` is the law `harmonicLaw` on
the return chain. -/
theorem generatingMap_certVector :
    returnChain.generatingMap harmonicLaw.rows certVector = certVector := by
  funext n
  rw [generatingMap_harmonicLaw, certVector_eq_ofReal, certVector_eq_ofReal, certVector_eq_ofReal]
  have h0 := (harmonicRow_pos n 0).le
  have h1 := (harmonicRow_pos n 1).le
  have h2 := (harmonicRow_pos n 2).le
  rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add
    (by positivity) h1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [harmonicRow]
  push_cast
  field_simp
  ring

/-- **`s(R_n) = n + 3` is a product certificate.** Here the law is `harmonicLaw` on the return
chain. -/
theorem isProductCertificate_certVector :
    returnChain.IsProductCertificate harmonicLaw.rows certVector := by
  refine ⟨fun x => ?_, fun c hc => ?_, fun x _ => ?_⟩
  · exact ENNReal.prod_ne_top fun R _ => ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hc
    refine (Set.finite_Iic (∑ i ∈ Finset.range N, Finsupp.single i N)).subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    intro R
    by_cases hR : x R = 0
    · simp [hR]
    have hmem : R ∈ x.support := Finsupp.mem_support_iff.mpr hR
    have hle : certVector R ^ x R ≤ x.prod fun R k => certVector R ^ k := by
      rw [Finsupp.prod]
      exact Finset.single_le_prod' (f := fun i => certVector i ^ x i)
        (fun i _ => one_le_pow₀ (by unfold certVector; exact_mod_cast (by omega : 1 ≤ i + 3)))
        hmem
    have hlt : (R + 3) ^ x R < N := by
      have := (hle.trans hx).trans_lt hN
      simp only [certVector] at this
      exact_mod_cast this
    have hk : 1 ≤ x R := Nat.one_le_iff_ne_zero.mpr hR
    have hRN : R < N := by
      have : R + 3 ≤ (R + 3) ^ x R := Nat.le_self_pow hR _
      omega
    have hxN : x R < N := by
      have h2 : x R < 2 ^ x R := Nat.lt_two_pow_self
      have h3 : 2 ^ x R ≤ (R + 3) ^ x R := Nat.pow_le_pow_left (by omega) _
      omega
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single R (fun b _ hb => by
      simp [hb]) (fun h => absurd (Finset.mem_range.mpr hRN) h)]
    simp only [Finsupp.single_eq_same]
    exact hxN.le
  · rw [NonnegKernel.smul_apply, tsum_populationStep_mul_prod_pow, generatingMap_certVector]

/-- **The law finishes**, by the completeness of population certificates. Here the law is
`harmonicLaw` on the return chain. -/
theorem isFinishing_harmonicLaw : returnChain.IsFinishing harmonicLaw.rows :=
  (isFinishing_iff_exists_isPopulationLyapunov harmonicLaw extinctionVector_harmonicLaw_pos).2
    ⟨_, isProductCertificate_certVector⟩

/-! ### The rates -/

/-- The mean matrix acting on a vector: `(M_Q x)(R_n) = (n+1)/(n+2)·x(R_{n+1}) + x(R_0)/(2(n+2))`.
Here `Q` is the law `harmonicLaw` on the return chain. -/
theorem meanMatrix_smul_apply (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (returnChain.meanMatrix harmonicLaw.rows • x) n =
      ENNReal.ofReal (harmonicRow n 0) * x (n + 1) + ENNReal.ofReal (harmonicRow n 2) * x 0 := by
  rw [NonnegKernel.smul_apply]
  simp only [meanMatrix_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, tsum_fintype, Fin.sum_univ_three]
  simp [returnMult, Finsupp.single_apply]
  rfl

/-- The row sums of the mean matrix are at most one. Here the law is `harmonicLaw` on the return
chain. -/
theorem isExcessive_one : (returnChain.meanMatrix harmonicLaw.rows).IsExcessive 1 := by
  intro n
  rw [meanMatrix_smul_apply]
  simp only [Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (harmonicRow_pos n 0).le (harmonicRow_pos n 2).le, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have := sum_harmonicRow n
  rw [Fin.sum_univ_three] at this
  linarith [harmonicRow_pos n 1]

/-- **The local rate is at least one** at every rule. Here the law is `harmonicLaw` on the return
chain. -/
theorem one_le_localRate (o : ℕ) : 1 ≤ returnChain.localRate harmonicLaw.rows o := by
  rw [localRate_eq]
  set K := returnChain.meanMatrix harmonicLaw.rows
  by_contra hnot
  have hlt := lt_of_not_ge hnot
  obtain ⟨x, hx0, hxt, hle⟩ := (isIrreducible_meanMatrix_harmonicLaw.isLeast_convergenceNorm o).1
  set r := K.convergenceNorm o
  have hrt : r ≠ ⊤ := ne_top_of_lt hlt
  set ρ := r.toReal
  have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hρ1 : ρ < 1 := by
    have := (ENNReal.toReal_lt_toReal hrt ENNReal.one_ne_top).mpr hlt
    simpa using this
  set X : ℕ → ℝ := fun n => (x n).toReal
  have hX : ∀ n, 0 < X n := fun n => ENNReal.toReal_pos (hx0 n) (hxt n)
  have hineq : ∀ n, harmonicRow n 0 * X (n + 1) + harmonicRow n 2 * X 0 ≤ ρ * X n := by
    intro n
    have h := hle n
    rw [meanMatrix_smul_apply, Pi.smul_apply, smul_eq_mul] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hrt (hxt n)) h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hxt _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hxt _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (harmonicRow_pos n 0).le,
      ENNReal.toReal_ofReal (harmonicRow_pos n 2).le] at h'
  have hgrow : ∀ n, X n ≤ ρ ^ n * (n + 1) * X 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hineq n
      have hb : 0 ≤ harmonicRow n 2 * X 0 := mul_nonneg (harmonicRow_pos n 2).le (hX 0).le
      have ha : harmonicRow n 0 * X (n + 1) ≤ ρ * X n := by linarith
      simp only [harmonicRow] at ha
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hn2] at ha
      have : (n + 1 : ℝ) * X (n + 1) ≤ (n + 1) * (ρ ^ (n + 1) * ((n + 1 : ℕ) + 1) * X 0) := by
        calc (n + 1 : ℝ) * X (n + 1) ≤ ρ * X n * (n + 2) := ha
          _ ≤ ρ * (ρ ^ n * (n + 1) * X 0) * (n + 2) := by gcongr
          _ = (n + 1) * (ρ ^ (n + 1) * ((n + 1 : ℕ) + 1) * X 0) := by push_cast; ring
      exact le_of_mul_le_mul_left this hn1
  have hbound : ∀ n : ℕ, (1 : ℝ) ≤ 2 * ((n + 1) * (n + 2)) * ρ ^ (n + 1) := by
    intro n
    have h := hineq n
    have ha : 0 ≤ harmonicRow n 0 * X (n + 1) := mul_nonneg (harmonicRow_pos n 0).le (hX _).le
    have h2 : harmonicRow n 2 * X 0 ≤ ρ * (ρ ^ n * (n + 1) * X 0) :=
      (by linarith : harmonicRow n 2 * X 0 ≤ ρ * X n).trans (by gcongr; exact hgrow n)
    simp only [harmonicRow] at h2
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have hX0 := hX 0
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h2
    have : X 0 * 1 ≤ X 0 * (2 * ((n + 1) * (n + 2)) * ρ ^ (n + 1)) := by
      calc X 0 * 1 = X 0 := mul_one _
        _ ≤ ρ * (ρ ^ n * (n + 1) * X 0) * (2 * (n + 2)) := h2
        _ = X 0 * (2 * ((n + 1) * (n + 2)) * ρ ^ (n + 1)) := by ring
    exact le_of_mul_le_mul_left this hX0
  have hlim : Tendsto (fun n : ℕ => 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ρ ^ (n + 1)) atTop
      (𝓝 0) := by
    have hab : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
    have h := (((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hab).add
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hab)).const_mul 2).comp
        (tendsto_add_atTop_nat 1)
    simp only [add_zero, mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  linarith [hbound n]

/-- **The local rate is one** at every rule. Here the law is `harmonicLaw` on the return chain. -/
theorem localRate_harmonicLaw (o : ℕ) : returnChain.localRate harmonicLaw.rows o = 1 :=
  le_antisymm (NonnegKernel.convergenceNorm_le_one_of_isExcessive isExcessive_one one_ne_zero
    ENNReal.one_ne_top) (one_le_localRate o)

/-- **The global rate is one** at every rule. Here the law is `harmonicLaw` on the return chain. -/
theorem globalRate_harmonicLaw (o : ℕ) : returnChain.globalRate harmonicLaw.rows o = 1 := by
  refine le_antisymm ?_ ((one_le_localRate o).trans
    (NonnegKernel.convergenceNorm_le_rowGrowthRate _ o))
  rw [globalRate_eq, NonnegKernel.rowGrowthRate]
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  have h : (returnChain.meanMatrix harmonicLaw.rows ^ n • fun _ => (1 : ℝ≥0∞)) o ≤ 1 := by
    have := isExcessive_one.antitone_pow_smul (Nat.zero_le n)
    simp only [pow_zero, one_smul] at this
    exact this o
  exact ENNReal.rpow_le_one h (by positivity)

/-- **The countable readings of the finite-rule statement fail**: on the return chain, a law at
which every rule can finish and which has a product certificate need not have its local rate, nor
its global rate, below one at any rule. -/
theorem not_forall_rate_lt_one_of_isProductCertificate :
    (¬ ∀ Q : returnChain.ProperLaw, (∀ R, 0 < returnChain.extinctionVector Q.rows R) →
      ∀ s, returnChain.IsProductCertificate Q.rows s →
        ∃ R, returnChain.localRate Q.rows R < 1) ∧
    ¬ ∀ Q : returnChain.ProperLaw, (∀ R, 0 < returnChain.extinctionVector Q.rows R) →
      ∀ s, returnChain.IsProductCertificate Q.rows s →
        ∃ R, returnChain.globalRate Q.rows R < 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨R, hR⟩ :=
      h harmonicLaw extinctionVector_harmonicLaw_pos _ isProductCertificate_certVector
    exact (localRate_harmonicLaw R).not_lt hR
  · obtain ⟨R, hR⟩ :=
      h harmonicLaw extinctionVector_harmonicLaw_pos _ isProductCertificate_certVector
    exact (globalRate_harmonicLaw R).not_lt hR

end ReturningPassChainWitness

end CountableSkeleton

end PricedGrammars

end

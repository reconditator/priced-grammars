/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LocalSurvival

/-!
# Local extinction certificates: productivity and the start are needed

A certificate of local extinction at a rule `o` is a finite `y > 0` on the component `C(o)` of
`o` with `M_Q|_{C(o)} y ≤ y`. On a productive skeleton it gives local extinction at `o` from `o`
and from every rule `o` reaches. Two witness grammars show what the conclusion needs.

* **Productivity.** The one-rule skeleton `o → ⟨o⟩`, at its only law: the certificate `y = 1`
  holds, the skeleton is not productive, and the local extinction probability at `{o}` from `o`
  is zero.
* **The start.** Rules `c_n` (`n ≥ 0`) and `o`, with `c_n → ⟨c_{n+1}⟩⟨o⟩ | ε` at
  `(1 − 2^{−(n+1)}, 2^{−(n+1)})` and `o → ε`. The skeleton is productive and the law strictly
  positive; `o` references nothing, so its component is `{o}`, the restricted mean matrix is zero,
  `y = 1` is a certificate, the local rate at `o` is zero, and no finite truncation of the mean
  matrix has convergence norm above zero at `o`. Yet from `c_0` the local extinction probability
  at `{o}` is at most `3/4`: the chain climbs forever with positive probability, and every level
  it climbs has an `o`-child.

## Main definitions

* `CountableSkeleton.LocalExtinctionCertificateWitness.loop`,
  `CountableSkeleton.LocalExtinctionCertificateWitness.loopLaw` — the one-rule loop and its law.
* `CountableSkeleton.LocalExtinctionCertificateWitness.branchingChain`,
  `CountableSkeleton.LocalExtinctionCertificateWitness.branchingChainLaw` — the chain with
  `o`-children (rule `0` is `o`, rule `n + 1` is `c_n`) and its law.

## Main results

* `CountableSkeleton.LocalExtinctionCertificateWitness.loop_certificate_not_productive` — the loop:
  a strictly positive law, the certificate `y = 1`, not productive, `q(o, {o}) = 0`.
* `CountableSkeleton.LocalExtinctionCertificateWitness.branchingChain_certificate_survives` — the
  chain: productive, strictly positive, `C(o) = {o}` with the certificate `y = 1`, `ρ_loc(o) = 0`,
  every finite truncation of convergence norm zero at `o`, and `q(c_0, {o}) ≤ 3/4 < 1`.

## Modeling decisions

* The component is `CountableSkeleton.component`, the restricted kernel `NonnegKernel.restrict`,
  the local extinction probability `CountableSkeleton.localExtinctionProb`, the truncation
  `NonnegKernel.truncation`.
* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the laws are assembled by
  `PMF.ofFintype` (the loop's by `PMF.pure`).
* Local extinction from `c_0` is bounded by a supersolution of the tree system lying above the
  avoidance vector (`CountableSkeleton.localExtinctionProb_le_of_generatingMap_le`).

## Scope

Two witnesses at one law each. Their reading as necessity of the hypotheses of the certificate
theorem is a remark on the grammars, not a declaration.

## Tags

witness, countable skeleton, local extinction, certificate, productive, component
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LocalExtinctionCertificateWitness

/-! ### The loop `o → ⟨o⟩` -/

/-- **The loop**: one rule `o`, one production `⟨o⟩`. -/
abbrev loop : CountableSkeleton Unit where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := Finsupp.single () 1

/-- **The loop's only law**: the production `⟨o⟩` with probability one. -/
def loopLaw : loop.ProperLaw where
  productionLaw _ := PMF.pure ()

theorem loopLaw_rows (R p : Unit) : loopLaw.rows R p = 1 := by
  change (PMF.pure () : PMF Unit) p = 1
  rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]

theorem isPositiveLaw_loopLaw : IsPositiveLaw loopLaw := fun R p => by
  change 0 < loopLaw.rows R p
  rw [loopLaw_rows]; exact one_pos

/-- **The loop is not productive**: its only production references itself. -/
theorem not_productive_loop : ¬ loop.Productive := fun h => by
  have key : ∀ R, ¬ loop.IsProductive R := fun R hR => by
    induction hR with
    | step p _ ih => exact ih () (by simp)
  exact key () (h ())

theorem meanMatrix_loop : loop.meanMatrix loopLaw.rows () () = 1 := by
  rw [meanMatrix_apply, tsum_eq_single () fun p hp => absurd (Subsingleton.elim p ()) hp,
    loopLaw_rows]
  simp

/-- **The certificate `y = 1` holds on the loop's component.** Here the law is the loop's only law.
-/
theorem restrict_smul_one_le_loop :
    (loop.meanMatrix loopLaw.rows).restrict (loop.component ()) •
      (fun _ : loop.component () => (1 : ℝ≥0∞)) ≤ fun _ => 1 := by
  intro i
  have hi : ∀ j : loop.component (), j = i := fun j => Subtype.ext (Subsingleton.elim _ _)
  rw [NonnegKernel.smul_apply, tsum_eq_single i fun j hj => absurd (hi j) hj,
    NonnegKernel.restrict_apply, mul_one]
  exact meanMatrix_loop.le

/-- **The loop never avoids `o` and never stops visiting it**: `q(o, {o}) = 0`. Here the law is the
loop's only law. -/
theorem localExtinctionProb_loop : loop.localExtinctionProb loopLaw.rows {()} () = 0 := by
  have hT : ∀ s : Unit → ℝ≥0∞, loop.generatingMap loopLaw.rows s = s := fun s => by
    funext R
    rw [generatingMap_apply, tsum_eq_single () fun p hp => absurd (Subsingleton.elim p ()) hp,
      loopLaw_rows, one_mul, Finsupp.prod_single_index (by simp), pow_one]
  have hav : loop.avoidanceVector loopLaw.rows {()} = 0 := by
    funext R
    refine le_antisymm ?_ zero_le
    rw [avoidanceVector, iInf_apply]
    refine (iInf_le _ 1).trans ?_
    rw [Function.iterate_one, avoidanceMap_apply,
      if_pos (Set.mem_singleton_iff.2 (Subsingleton.elim _ _))]
    exact le_rfl
  rw [localExtinctionProb, hav]
  simp [Function.iterate_fixed (hT 0)]

/-- **Productivity is needed**: on the loop the law is strictly positive and `y = 1` is a
certificate on the component of `o`, the skeleton is not productive, and `q(o, {o}) = 0`. -/
theorem loop_certificate_not_productive :
    IsPositiveLaw loopLaw ∧
      (loop.meanMatrix loopLaw.rows).restrict (loop.component ()) •
        (fun _ : loop.component () => (1 : ℝ≥0∞)) ≤ (fun _ => 1) ∧
      ¬ loop.Productive ∧ loop.localExtinctionProb loopLaw.rows {()} () = 0 :=
  ⟨isPositiveLaw_loopLaw, restrict_smul_one_le_loop, not_productive_loop,
    localExtinctionProb_loop⟩

/-! ### The chain with `o`-children -/

/-- **The chain with `o`-children**: rule `0` is `o` with the one production `ε`; rule `n + 1` is
`c_n` with the productions `⟨c_{n+1}⟩⟨o⟩` and `ε`. -/
abbrev branchingChain : CountableSkeleton ℕ where
  Production n := match n with
    | 0 => Fin 1
    | _ + 1 => Fin 2
  countable n := match n with
    | 0 => inferInstanceAs (Countable (Fin 1))
    | _ + 1 => inferInstanceAs (Countable (Fin 2))
  nonempty n := match n with
    | 0 => inferInstanceAs (Nonempty (Fin 1))
    | _ + 1 => inferInstanceAs (Nonempty (Fin 2))
  mult n := match n with
    | 0 => ![0]
    | k + 1 => ![Finsupp.single (k + 2) 1 + Finsupp.single 0 1, 0]

/-- The rows at `c_n` (rule `n + 1`): `(1 − 2^{−(n+1)}, 2^{−(n+1)})`. -/
def chainRow (n : ℕ) : Fin 2 → ℝ := ![1 - (1 / 2) ^ (n + 1), (1 / 2) ^ (n + 1)]

theorem chainRow_pos (n : ℕ) (p : Fin 2) : 0 < chainRow n p := by
  have h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have h0 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  fin_cases p
  · change 0 < 1 - (1 / 2 : ℝ) ^ (n + 1); linarith
  · exact h0

theorem sum_chainRow (n : ℕ) : ∑ p, chainRow n p = 1 := by
  rw [Fin.sum_univ_two]
  change 1 - (1 / 2 : ℝ) ^ (n + 1) + (1 / 2) ^ (n + 1) = 1
  ring

/-- **The law** of the chain: `o → ε` with probability one, `c_n` at its rows. -/
def branchingChainLaw : branchingChain.ProperLaw where
  productionLaw n := match n with
    | 0 => PMF.ofFintype (fun _ : Fin 1 => 1) (by simp)
    | k + 1 => PMF.ofFintype (fun p : Fin 2 => ENNReal.ofReal (chainRow k p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (chainRow_pos k p).le, sum_chainRow k,
          ENNReal.ofReal_one])

theorem isPositiveLaw_branchingChainLaw : IsPositiveLaw branchingChainLaw := by
  intro n p
  cases n with
  | zero => exact one_pos
  | succ k => exact ENNReal.ofReal_pos.2 (chainRow_pos k p)

/-- **The chain with `o`-children is productive**: every rule has the production `ε`. -/
theorem productive_branchingChain : branchingChain.Productive := by
  intro n
  cases n with
  | zero => exact IsProductive.step (G := branchingChain) (0 : Fin 1) fun _ h => (h rfl).elim
  | succ k => exact IsProductive.step (G := branchingChain) (1 : Fin 2) fun _ h => (h rfl).elim

theorem meanMatrix_zero_apply (S : ℕ) :
    branchingChain.meanMatrix branchingChainLaw.rows 0 S = 0 := by
  rw [meanMatrix_apply, tsum_fintype]
  change ∑ p : Fin 1, (1 : ℝ≥0∞) * (((![0] : Fin 1 → ℕ →₀ ℕ) p S : ℕ) : ℝ≥0∞) = 0
  simp

theorem reach_zero {S : ℕ} (h : branchingChain.Reach 0 S) : S = 0 := by
  induction h with
  | refl => rfl
  | tail _ hr ih =>
    subst ih
    obtain ⟨p, hp⟩ := hr
    exact absurd (by fin_cases p; rfl) hp

/-- **The component of `o` is `{o}`** on the chain with `o`-children: `o` references nothing. -/
theorem component_zero : branchingChain.component 0 = {0} := by
  ext S
  rw [mem_component_iff, Set.mem_singleton_iff]
  refine ⟨fun h => reach_zero h.1, ?_⟩
  rintro rfl
  exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- **The certificate `y = 1` holds on the component of `o`**: the restricted mean matrix is zero.
Here the law is `branchingChainLaw` on the chain with `o`-children. -/
theorem restrict_smul_one_le_branchingChain :
    (branchingChain.meanMatrix branchingChainLaw.rows).restrict (branchingChain.component 0) •
      (fun _ : branchingChain.component 0 => (1 : ℝ≥0∞)) ≤ fun _ => 1 := by
  intro i
  have hi : (i : ℕ) = 0 := Set.mem_singleton_iff.1 (component_zero ▸ i.2)
  rw [NonnegKernel.smul_apply]
  refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun j => ?_)) zero_le
  rw [NonnegKernel.restrict_apply, hi, meanMatrix_zero_apply, zero_mul]

theorem pow_apply_zero (m : ℕ) (S : ℕ) :
    (branchingChain.meanMatrix branchingChainLaw.rows ^ (m + 1)) 0 S = 0 := by
  rw [pow_succ', NonnegKernel.mul_apply]
  exact ENNReal.tsum_eq_zero.2 fun j => by rw [meanMatrix_zero_apply, zero_mul]

/-- **The local rate at `o` is zero.** Here the law is `branchingChainLaw` on the chain with
`o`-children. -/
theorem localRate_zero : branchingChain.localRate branchingChainLaw.rows 0 = 0 := by
  rw [localRate_eq, NonnegKernel.convergenceNorm]
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_apply_zero, ENNReal.zero_rpow_of_pos (by positivity)]

/-- **No finite truncation of the mean matrix has a positive convergence norm at `o`.** Here the law
is `branchingChainLaw` on the chain with `o`-children. -/
theorem convergenceNorm_truncation (F : Finset ℕ) :
    ((branchingChain.meanMatrix branchingChainLaw.rows).truncation F).convergenceNorm 0 = 0 :=
  le_antisymm ((NonnegKernel.convergenceNorm_mono (NonnegKernel.truncation_le _ F) 0).trans
    (localRate_zero ▸ le_rfl)) zero_le

theorem generatingMap_branchingChain_zero (s : ℕ → ℝ≥0∞) :
    branchingChain.generatingMap branchingChainLaw.rows s 0 = 1 := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 1, (1 : ℝ≥0∞) * ((![0] : Fin 1 → ℕ →₀ ℕ) p).prod (fun S k => s S ^ k) = 1
  simp

theorem generatingMap_branchingChain_succ (s : ℕ → ℝ≥0∞) (k : ℕ) :
    branchingChain.generatingMap branchingChainLaw.rows s (k + 1) =
      ENNReal.ofReal (1 - (1 / 2) ^ (k + 1)) * (s (k + 2) * s 0) +
        ENNReal.ofReal ((1 / 2) ^ (k + 1)) := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 2, ENNReal.ofReal (chainRow k p) *
    ((![Finsupp.single (k + 2) 1 + Finsupp.single 0 1, 0] : Fin 2 → ℕ →₀ ℕ) p).prod
      (fun S k => s S ^ k) = _
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.prod_zero_index, mul_one]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one,
    pow_one]
  rfl

/-- **From `c_0` the chain keeps visiting `o` with probability at least `1/4`**:
`q(c_0, {o}) ≤ 3/4`, by the supersolution `1` at `o`, `3/4` at `c_0`, `2^{−n}` at `c_n`. Here the
law is `branchingChainLaw` on the chain with `o`-children. -/
theorem localExtinctionProb_one_le :
    branchingChain.localExtinctionProb branchingChainLaw.rows {0} 1 ≤ ENNReal.ofReal (3 / 4) := by
  set z : ℕ → ℝ≥0∞ := fun m => match m with
    | 0 => 1
    | 1 => ENNReal.ofReal (3 / 4)
    | n + 2 => ENNReal.ofReal ((1 / 2) ^ (n + 1)) with hz
  have hT : branchingChain.generatingMap branchingChainLaw.rows z ≤ z := by
    intro m
    match m with
    | 0 => rw [generatingMap_branchingChain_zero]
    | 1 =>
      rw [generatingMap_branchingChain_succ]
      change ENNReal.ofReal (1 - (1 / 2) ^ (0 + 1)) * (ENNReal.ofReal ((1 / 2) ^ (0 + 1)) * 1) +
        ENNReal.ofReal ((1 / 2) ^ (0 + 1)) ≤ ENNReal.ofReal (3 / 4)
      rw [mul_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num)
        (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    | n + 2 =>
      rw [generatingMap_branchingChain_succ]
      change ENNReal.ofReal (1 - (1 / 2) ^ (n + 1 + 1)) *
        (ENNReal.ofReal ((1 / 2) ^ (n + 1 + 1)) * 1) + ENNReal.ofReal ((1 / 2) ^ (n + 1 + 1)) ≤
          ENNReal.ofReal ((1 / 2) ^ (n + 1))
      have h1 : (1 / 2 : ℝ) ^ (n + 1 + 1) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have h0 : (0 : ℝ) ≤ (1 / 2) ^ (n + 1 + 1) := by positivity
      rw [mul_one, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by nlinarith) h0]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2) ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ring
      rw [e]
      nlinarith
  have hav : branchingChain.avoidanceVector branchingChainLaw.rows {0} ≤ z := by
    intro m
    rw [avoidanceVector, iInf_apply]
    refine (iInf_le _ 2).trans ?_
    have h1 : ∀ R, (branchingChain.avoidanceMap branchingChainLaw.rows {0}) 1 R =
        if R = 0 then 0 else 1 := fun R => by
      rw [avoidanceMap_apply, generatingMap_one branchingChainLaw]
      by_cases h : R = 0 <;> simp [h]
    rw [Function.iterate_succ_apply', Function.iterate_one, avoidanceMap_apply]
    match m with
    | 0 => simp
    | k + 1 =>
      rw [if_neg (by simp), generatingMap_branchingChain_succ, h1, h1, if_neg (by omega),
        if_pos rfl, mul_zero, mul_zero, zero_add]
      match k with
      | 0 => exact ENNReal.ofReal_le_ofReal (by norm_num)
      | j + 1 =>
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega))
  exact localExtinctionProb_le_of_generatingMap_le _ _ hT hav 1

/-- **The start matters**: on the productive chain with `o`-children, at the strictly positive law
`branchingChainLaw`, the component of `o` is `{o}` with the certificate `y = 1`, the local rate at
`o` is zero and no finite truncation of the mean matrix has a positive convergence norm at `o`; yet
from `c_0` the local extinction probability at `{o}` is at most `3/4`, below one. -/
theorem branchingChain_certificate_survives :
    branchingChain.Productive ∧ IsPositiveLaw branchingChainLaw ∧
      branchingChain.component 0 = {0} ∧
      (branchingChain.meanMatrix branchingChainLaw.rows).restrict (branchingChain.component 0) •
        (fun _ : branchingChain.component 0 => (1 : ℝ≥0∞)) ≤ (fun _ => 1) ∧
      branchingChain.localRate branchingChainLaw.rows 0 = 0 ∧
      (∀ F : Finset ℕ,
        ((branchingChain.meanMatrix branchingChainLaw.rows).truncation F).convergenceNorm 0 = 0) ∧
      branchingChain.localExtinctionProb branchingChainLaw.rows {0} 1 ≤ ENNReal.ofReal (3 / 4) ∧
      branchingChain.localExtinctionProb branchingChainLaw.rows {0} 1 < 1 :=
  ⟨productive_branchingChain, isPositiveLaw_branchingChainLaw, component_zero,
    restrict_smul_one_le_branchingChain, localRate_zero, convergenceNorm_truncation,
    localExtinctionProb_one_le, localExtinctionProb_one_le.trans_lt
      (by rw [ENNReal.ofReal_lt_one]; norm_num)⟩

end LocalExtinctionCertificateWitness

end CountableSkeleton

end PricedGrammars

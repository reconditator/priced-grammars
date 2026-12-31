/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.OneCounterLinearCode
public import PricedGrammars.Countable.OneCounterLinearSeveralRules
import PricedGrammars.Classical.Computability.PrimrecBoundedQuantifier
import PricedGrammars.Classical.Convex.IntegerDriftAlternative
import PricedGrammars.Countable.HubFloorRates
import PricedGrammars.Countable.OneCounterCodePositiveFinishing
import PricedGrammars.Countable.OneCounterComputableExpectedCharge

/-!
# Finishing and finite expected size of a linear one-counter law are decidable

On codes of linear one-counter patterns with rational laws and `m` rules per level, finishing at
every rule and finite expected size at every rule are computable predicates of the code. Each is the
conjunction of two decidable conditions
(`OneCounterPattern.isFinishing_iff_exists_correction_of_linear`,
`OneCounterPattern.hasFiniteExpectedSize_iff_exists_correction_of_linear`): every rule finishes with
positive probability, and a finite system of linear inequalities with rational coefficients has a
solution. When the expected size is finite, it is a computable function of the rule.

## Main results

* `LinearOneCounterCode.interiorIndexMatrix_law`, `LinearOneCounterCode.interiorDrift_law` — the
  interior index matrix and the interior drift of a coded law as quotients of natural numbers read
  off the code.
* `LinearOneCounterCode.computablePred_isFinishing`,
  `LinearOneCounterCode.computablePred_hasFiniteExpectedSize` — the two decisions.
* `LinearOneCounterCode.isComputable_expectedSize` — for one code of finite expected size, the
  expected size is a computable family of points of `[0, ∞]` in the rule.

## Modeling decisions

* "Computable predicate" is `ComputablePred` on the coded type `LinearOneCounterCode m`; every code
  is valid, so no condition on the code is assumed.
* The two decisions run a search for a certificate of the answer yes beside a search for a
  certificate of the answer no.

## Scope

* No bound on the running time is stated.
* The number `m` of rules per level is fixed, and every production has at most one reference.
* `LinearOneCounterCode.isComputable_expectedSize` fixes the code; it is not a statement uniform in
  the code.

## Tags

one-counter pattern, probabilistic one-counter automaton, decidable, finishing, expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

open CountableSkeleton

namespace LinearOneCounterCode

variable {m : ℕ} (c : LinearOneCounterCode m)

/-- The weight sum of the interior row at `φ`, each production counted with the value of `g` at its
reference and with `0` when it has none. -/
def refSum (g : ℕ × Fin m → ℕ) (φ : Fin m) : ℕ :=
  ((c.interiorCode φ).toList.map fun e => e.1 * e.2.elim 0 g).sum

/-- The mean over the interior row of a function of the references. -/
theorem sum_interiorRow_law (φ : Fin m) (F : ℤ × Fin m → ℝ) (g : ℕ × Fin m → ℝ)
    (hg : ∀ S, F ((S.1 : ℤ) - c.nBd, S.2) = g S) :
    ∑ p, (c.pattern.interiorRow c.law.rows φ p).toReal *
        ∑ y ∈ (c.pattern.interiorMult φ p).support, (c.pattern.interiorMult φ p y : ℝ) * F y =
      ((c.interiorCode φ).toList.map fun e => (e.1 : ℝ) * e.2.elim 0 g).sum /
        (c.interiorCode φ).total := by
  rw [← Fin.sum_univ_fun_getElem, Finset.sum_div]
  refine Finset.sum_congr rfl fun (i : Fin (c.interiorCode φ).toList.length) _ => ?_
  have h1 : (c.pattern.interiorRow c.law.rows φ i).toReal =
      ((c.interiorCode φ).toList.get i).1 / (c.interiorCode φ).total := by
    rw [c.interiorRow_law φ i, LinearRowCode.law_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
  have h2 : ∑ y ∈ (c.pattern.interiorMult φ i).support, (c.pattern.interiorMult φ i y : ℝ) * F y =
      ((c.interiorCode φ).toList.get i).2.elim 0 g := by
    have h : c.pattern.interiorMult φ i = ((c.interiorCode φ).toList.get i).2.elim 0 fun S =>
        Finsupp.single ((S.1 : ℤ) - c.nBd, S.2) 1 := rfl
    rw [h]
    rcases ((c.interiorCode φ).toList.get i).2 with _ | S
    · simp
    · simp only [Option.elim_some]
      rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
        Nat.cast_one, one_mul, hg]
  rw [h1, h2, div_mul_eq_mul_div]
  rfl

/-- A weight sum read in the reals. -/
theorem cast_refSum (g : ℕ × Fin m → ℕ) (φ : Fin m) :
    (c.refSum g φ : ℝ) =
      ((c.interiorCode φ).toList.map fun e => (e.1 : ℝ) * e.2.elim 0 fun S => (g S : ℝ)).sum := by
  rw [refSum, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rcases e with ⟨w, _ | S⟩ <;> simp

/-- **The interior index matrix of a coded law** as a quotient of natural numbers. -/
theorem interiorIndexMatrix_law (φ ψ : Fin m) :
    c.pattern.interiorIndexMatrix c.law.rows φ ψ =
      (c.refSum (fun S => if S.2 = ψ then 1 else 0) φ : ℝ) / (c.interiorCode φ).total := by
  classical
  rw [cast_refSum, ← c.sum_interiorRow_law φ (fun y => if y.2 = ψ then 1 else 0) _
    fun S => by simp]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ => by by_cases h : y.2 = ψ <;> simp [h]

/-- **The interior drift of a coded law** as a quotient of a difference of natural numbers. -/
theorem interiorDrift_law (φ : Fin m) :
    c.pattern.interiorDrift c.law.rows φ =
      ((c.refSum Prod.fst φ : ℝ) - c.refSum (fun _ => c.nBd) φ) / (c.interiorCode φ).total := by
  have h := c.sum_interiorRow_law φ (fun y => (y.1 : ℝ)) (fun S => (S.1 : ℝ) - c.nBd)
    fun S => by push_cast; rfl
  rw [OneCounterPattern.interiorDrift, h, cast_refSum, cast_refSum]
  congr 1
  generalize (c.interiorCode φ).toList = l
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rcases e with ⟨w, _ | S⟩
    · simp
    · simp only [Option.elim_some]
      ring

/-- The index counts of an interior row sum to at most its total weight. -/
theorem sum_refSum_le_total (φ : Fin m) :
    ∑ ψ, c.refSum (fun S => if S.2 = ψ then 1 else 0) φ ≤ (c.interiorCode φ).total := by
  simp only [refSum, LinearRowCode.total]
  generalize (c.interiorCode φ).toList = l
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    refine add_le_add ?_ ih
    rcases e with ⟨w, _ | S⟩ <;> simp

section Primrec

open Primrec

/-- A weight sum is a primitive recursive function of the data its function depends on. -/
theorem primrec_refSum {α : Type*} [Primcodable α] {f : α → LinearOneCounterCode m}
    {φ : α → Fin m} {g : α → ℕ × Fin m → ℕ} (hf : Primrec f) (hφ : Primrec φ)
    (hg : Primrec₂ g) : Primrec fun a => (f a).refSum (g a) (φ a) := by
  refine Primrec.list_map_sum (LinearRowCode.primrec_toList.comp
    (primrec₂_interiorCode.comp hf hφ)) (nat_mul.comp (fst.comp snd) ?_)
  exact (option_casesOn (snd.comp snd) (const 0)
    (hg.comp (fst.comp fst) snd).to₂).of_eq fun z => by rcases z.2.2 with _ | S <;> rfl

theorem primrec_total {α : Type*} [Primcodable α] {f : α → LinearOneCounterCode m}
    {φ : α → Fin m} (hf : Primrec f) (hφ : Primrec φ) :
    Primrec fun a => ((f a).interiorCode (φ a)).total :=
  Primrec.list_map_sum (LinearRowCode.primrec_toList.comp (primrec₂_interiorCode.comp hf hφ))
    (fst.comp snd).to₂

/-- The number of references to `ψ` in the interior row at `φ`, by weight, is primitive recursive.
-/
theorem primrec_refSum_index {α : Type*} [Primcodable α] {f : α → LinearOneCounterCode m}
    {φ ψ : α → Fin m} (hf : Primrec f) (hφ : Primrec φ) (hψ : Primrec ψ) :
    Primrec fun a => (f a).refSum (fun S => if S.2 = ψ a then 1 else 0) (φ a) :=
  primrec_refSum hf hφ (ite (Primrec.eq.comp (snd.comp snd) (hψ.comp fst)) (const 1) (const 0))

theorem primrec_refSum_fst {α : Type*} [Primcodable α] {f : α → LinearOneCounterCode m}
    {φ : α → Fin m} (hf : Primrec f) (hφ : Primrec φ) :
    Primrec fun a => (f a).refSum Prod.fst (φ a) :=
  primrec_refSum hf hφ (fst.comp snd).to₂

theorem primrec_refSum_nBd {α : Type*} [Primcodable α] {f : α → LinearOneCounterCode m}
    {φ : α → Fin m} (hf : Primrec f) (hφ : Primrec φ) :
    Primrec fun a => (f a).refSum (fun _ => (f a).nBd) (φ a) :=
  primrec_refSum hf hφ (primrec_nBd.comp (hf.comp fst)).to₂

/-- The left side of a certificate for a solution is primitive recursive. -/
theorem primrec_certificateLeft : Primrec fun z : (LinearOneCounterCode m × (Fin m → ℕ) × ℕ) ×
    Fin m => z.1.2.2 * z.1.1.refSum Prod.fst z.2 +
      ∑ ψ, z.1.1.refSum (fun S => if S.2 = ψ then 1 else 0) z.2 * z.1.2.1 ψ :=
  nat_add.comp (nat_mul.comp (snd.comp (snd.comp fst)) (primrec_refSum_fst (fst.comp fst) snd))
    (Primrec.sum_fin (nat_mul.comp (primrec_refSum_index (fst.comp (fst.comp fst))
      (snd.comp fst) snd) (fin_app.comp (fst.comp (snd.comp (fst.comp fst))) snd)))

/-- The right side of a certificate for a solution is primitive recursive. -/
theorem primrec_certificateRight : Primrec fun z : (LinearOneCounterCode m × (Fin m → ℕ) × ℕ) ×
    Fin m => (z.1.1.interiorCode z.2).total * z.1.2.1 z.2 +
      z.1.2.2 * z.1.1.refSum (fun _ => z.1.1.nBd) z.2 :=
  nat_add.comp (nat_mul.comp (primrec_total (fst.comp fst) snd)
    (fin_app.comp (fst.comp (snd.comp fst)) snd))
    (nat_mul.comp (snd.comp (snd.comp fst)) (primrec_refSum_nBd (fst.comp fst) snd))

/-- The invariance test of a certificate against a solution is a primitive recursive predicate. -/
theorem primrecPred_invariant : PrimrecPred fun z : LinearOneCounterCode m × (Fin m → ℕ) =>
    ∀ ψ, ∑ φ, z.2 φ * z.1.refSum (fun S => if S.2 = ψ then 1 else 0) φ =
      (z.1.interiorCode ψ).total * z.2 ψ :=
  PrimrecPred.forall_fin (Primrec.eq.comp
    (Primrec.sum_fin (nat_mul.comp (fin_app.comp (snd.comp (fst.comp fst)) snd)
      (primrec_refSum_index (fst.comp (fst.comp fst)) snd (snd.comp fst))))
    (nat_mul.comp (primrec_total (fst.comp fst) snd) (fin_app.comp (snd.comp fst) snd)))

theorem primrec_sum_mul_refSum_fst : Primrec fun z : LinearOneCounterCode m × (Fin m → ℕ) =>
    ∑ φ, z.2 φ * z.1.refSum Prod.fst φ :=
  Primrec.sum_fin (nat_mul.comp (fin_app.comp (snd.comp fst) snd)
    (primrec_refSum_fst (fst.comp fst) snd))

theorem primrec_sum_mul_refSum_nBd : Primrec fun z : LinearOneCounterCode m × (Fin m → ℕ) =>
    ∑ φ, z.2 φ * z.1.refSum (fun _ => z.1.nBd) φ :=
  Primrec.sum_fin (nat_mul.comp (fin_app.comp (snd.comp fst) snd)
    (primrec_refSum_nBd (fst.comp fst) snd))

/-- **Whether a coded law has a correction with nonpositive corrected drift is a computable
predicate of the code.** -/
theorem computablePred_exists_correction_le : ComputablePred fun c : LinearOneCounterCode m =>
    ∃ f : Fin m → ℝ, ∀ φ, c.pattern.interiorDrift c.law.rows φ +
      ∑ ψ, c.pattern.interiorIndexMatrix c.law.rows φ ψ * f ψ ≤ f φ := by
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩
  · refine (REPred.of_primrecPred_exists (R := fun (c : LinearOneCounterCode m)
      (x : (Fin m → ℕ) × ℕ) => 0 < x.2 ∧ ∀ φ, x.2 * c.refSum Prod.fst φ +
        ∑ ψ, c.refSum (fun S => if S.2 = ψ then 1 else 0) φ * x.1 ψ ≤
        (c.interiorCode φ).total * x.1 φ + x.2 * c.refSum (fun _ => c.nBd) φ)
      (PrimrecPred.and (nat_lt.comp (const 0) (snd.comp snd)) (PrimrecPred.forall_fin
        (nat_le.comp primrec_certificateLeft primrec_certificateRight)))).of_eq fun c => ?_
    simp only [interiorIndexMatrix_law, interiorDrift_law]
    rw [DriftAlternative.exists_le_iff_exists_nat (fun φ => (c.interiorCode φ).total_pos)
      c.sum_refSum_le_total]
    exact ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨a, d, h⟩ => ⟨(a, d), h⟩⟩
  · refine (REPred.of_primrecPred_exists (R := fun (c : LinearOneCounterCode m) (u : Fin m → ℕ) =>
      (∀ ψ, ∑ φ, u φ * c.refSum (fun S => if S.2 = ψ then 1 else 0) φ =
        (c.interiorCode ψ).total * u ψ) ∧
      ∑ φ, u φ * c.refSum (fun _ => c.nBd) φ < ∑ φ, u φ * c.refSum Prod.fst φ)
      (PrimrecPred.and primrecPred_invariant
      (nat_lt.comp primrec_sum_mul_refSum_nBd primrec_sum_mul_refSum_fst))).of_eq fun c => ?_
    simp only [interiorIndexMatrix_law, interiorDrift_law]
    rw [DriftAlternative.not_exists_le_iff_exists_nat fun φ => (c.interiorCode φ).total_pos]

/-- **Whether a coded law has a correction with negative corrected drift is a computable predicate
of the code.** -/
theorem computablePred_exists_correction_lt : ComputablePred fun c : LinearOneCounterCode m =>
    ∃ f : Fin m → ℝ, ∀ φ, c.pattern.interiorDrift c.law.rows φ +
      ∑ ψ, c.pattern.interiorIndexMatrix c.law.rows φ ψ * f ψ < f φ := by
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩
  · refine (REPred.of_primrecPred_exists (R := fun (c : LinearOneCounterCode m)
      (x : (Fin m → ℕ) × ℕ) => 0 < x.2 ∧ ∀ φ, x.2 * c.refSum Prod.fst φ +
        ∑ ψ, c.refSum (fun S => if S.2 = ψ then 1 else 0) φ * x.1 ψ <
        (c.interiorCode φ).total * x.1 φ + x.2 * c.refSum (fun _ => c.nBd) φ)
      (PrimrecPred.and (nat_lt.comp (const 0) (snd.comp snd)) (PrimrecPred.forall_fin
        (nat_lt.comp primrec_certificateLeft primrec_certificateRight)))).of_eq fun c => ?_
    simp only [interiorIndexMatrix_law, interiorDrift_law]
    rw [DriftAlternative.exists_lt_iff_exists_nat (fun φ => (c.interiorCode φ).total_pos)
      c.sum_refSum_le_total]
    exact ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨a, d, h⟩ => ⟨(a, d), h⟩⟩
  · refine (REPred.of_primrecPred_exists (R := fun (c : LinearOneCounterCode m) (u : Fin m → ℕ) =>
      (∃ φ, u φ ≠ 0) ∧ (∀ ψ, ∑ φ, u φ * c.refSum (fun S => if S.2 = ψ then 1 else 0) φ =
        (c.interiorCode ψ).total * u ψ) ∧
      ∑ φ, u φ * c.refSum (fun _ => c.nBd) φ ≤ ∑ φ, u φ * c.refSum Prod.fst φ)
      (PrimrecPred.and (PrimrecPred.exists_fin
      (R := fun (z : LinearOneCounterCode m × (Fin m → ℕ)) φ => z.2 φ ≠ 0)
      (Primrec.eq.comp (fin_app.comp (snd.comp fst) snd) (const 0)).not)
      (PrimrecPred.and primrecPred_invariant
      (nat_le.comp primrec_sum_mul_refSum_nBd primrec_sum_mul_refSum_fst)))).of_eq fun c => ?_
    simp only [interiorIndexMatrix_law, interiorDrift_law]
    rw [DriftAlternative.not_exists_lt_iff_exists_nat fun φ => (c.interiorCode φ).total_pos]

end Primrec

/-- **Finishing of a linear one-counter law is decidable**: on codes of linear one-counter patterns
with rational laws and `m` rules per level, finishing at every rule is a computable predicate of
the code. -/
theorem computablePred_isFinishing : ComputablePred fun c : LinearOneCounterCode m =>
    (oneCounter c.pattern).IsFinishing c.law.rows :=
  (ComputablePred.and computablePred_forall_extinctionVector_ne_zero
    computablePred_exists_correction_le).of_eq
    fun c => (OneCounterPattern.isFinishing_iff_exists_correction_of_linear c.refsBoundedBy_one
      c.isLawHomogeneous_law).symm

/-- **Finite expected size of a linear one-counter law is decidable**: on codes of linear
one-counter patterns with rational laws and `m` rules per level, finite expected size at every rule
is a computable predicate of the code. -/
theorem computablePred_hasFiniteExpectedSize : ComputablePred fun c : LinearOneCounterCode m =>
    (oneCounter c.pattern).HasFiniteExpectedSize c.law.rows :=
  (ComputablePred.and computablePred_forall_extinctionVector_ne_zero
    computablePred_exists_correction_lt).of_eq
    fun c => (OneCounterPattern.hasFiniteExpectedSize_iff_exists_correction_of_linear
      c.refsBoundedBy_one c.isLawHomogeneous_law).symm

/-- The probabilities of a coded law are named by fraction codes. -/
theorem exists_fracCode_law (R : ℕ × Fin m) (p : (oneCounter c.pattern).Production R) :
    ∃ q : FracCode, c.law.rows R p = ENNReal.ofFracCode q := by
  obtain ⟨g, t, -, -, h⟩ := c.exists_productionEquiv R
  exact ⟨FracCode.div (FracCode.ofNat ((c.entries R).get (g p)).1) (FracCode.ofNat t), by
    rw [(h p).2, ENNReal.ofFracCode_div, ENNReal.ofFracCode_ofNat, ENNReal.ofFracCode_ofNat]⟩

/-- **The expected size of a coded linear one-counter law is computable**: at a code of finite
expected size, the expected size from `(n, φ)` is a computable family of points of `[0, ∞]` in the
rule. -/
theorem isComputable_expectedSize
    (hfin : (oneCounter c.pattern).HasFiniteExpectedSize c.law.rows) :
    ENNReal.IsComputable fun R : ℕ × Fin m =>
      (oneCounter c.pattern).expectedSize c.law.rows R :=
  OneCounterPattern.isComputable_expectedSize_oneCounter c.isLawHomogeneous_law
    c.exists_fracCode_law (meanMatrix_smul_one_le_of_refsBoundedBy_one c.refsBoundedBy_one c.law)
    hfin

end LinearOneCounterCode

end PricedGrammars

end

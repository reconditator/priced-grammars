/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.OneCounterPattern
import PricedGrammars.Classical.Analysis.AntitoneTsumDecay
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Countable.ChargeTiltClasses
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.OneCounterComputable
import PricedGrammars.Countable.OneCounterStripKernel

/-!
# The expected size of a one-counter law is a computable function of the rule

At a law-homogeneous one-counter law with values named by fraction codes, finitely many rules per
level, a mean number of references at most one at every rule (a linear pattern has it) and finite
expected size at every rule, the expected size is a computable family of points of `[0, ∞]` in the
rule `(n, φ)`; so is the expected charge at a level-homogeneous charge named by fraction codes.

The partial sums of the series approach the value from below. From above, the expected size from
level `n` is at most `C (n + 1)`, one step raises the level by at most `U`, and the powers
`M^k 𝟙` decrease with a finite sum, so that `k M^k 𝟙` tends to zero: the partial sum plus
`C (n + 1 + kU) M^k 𝟙` is computed and approaches the value from above.

## Main results

* `CountableSkeleton.ComputablePresentation.isComputable_expectedCharge_of_tail_le` — any computable
  presentation: the expected charge at a computable charge and a computable row function is
  computable once its tails `M^n Γ̄` lie below computable fractions with infimum zero.
* `CountableSkeleton.ComputablePresentation.isComputable_expectedCharge_of_le_mul_level` — a
  computable presentation of skeletons on the rules `(n, φ)`, at a computable charge and computable
  laws with row sums of the mean matrix at most one, finite expected size, and computable `C`, `U`
  with `Γ̄(n, φ) ≤ C (n + 1)` and steps rising by at most `U`.
* `OneCounterPattern.isBoundedCharge_oneCounter` — a level-homogeneous charge is bounded, with
  finitely many indices.
* `OneCounterPattern.isComputable_expectedCharge_oneCounter`,
  `OneCounterPattern.isComputable_expectedSize_oneCounter` — the expected charge, at a
  level-homogeneous charge named by fraction codes, and the expected size of one law-homogeneous
  one-counter law of finite expected size, with values named by fraction codes and a mean number of
  references at most one at every rule.

## Modeling decisions

* **Values named by fraction codes** as in
  `OneCounterPattern.isComputableRow_of_isLevelHomogeneous`: the law's values are nonnegative
  rationals.
* **One law at a time.** In the statements on one pattern the bound `C` and the rise `U` are natural
  numbers whose existence is proved; they are not computed from the pattern. The statement on
  families takes them as computable functions of the parameter.
* The mean number of references is the row sum of the mean matrix; "at most one" is assumed at every
  rule, boundary included.

## Scope

* A law with a mean number of references above one at some rule is not treated, whatever its
  expected size.
* Finite expected size is a hypothesis; when it holds is not decided here.
* No closed form of the expected size and no rate of the approximations is stated.

## Tags

one-counter pattern, probabilistic one-counter automaton, expected size, computable real
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

universe u v

namespace CountableSkeleton

namespace ComputablePresentation

section Tail

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0}

/-- **The expected charge is computable where its tails are bounded by computable fractions with
infimum zero**: on a computable presentation, at a charge and a row function that are computable
rows, if `(M^n Γ̄)(R)` lies below the `n`-th point of a computable family of fraction codes whose
infimum over `n` is zero, uniformly in the parameter and the rule, then the expected charge `Γ̄`
is a computable family. -/
theorem isComputable_expectedCharge_of_tail_le (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : P.IsComputableRow Q)
    {e : α × V → ℕ → FracCode} (he : Computable₂ e)
    (hle : ∀ q n, ((G q.1).meanMatrix (Q q.1) ^ n • (G q.1).expectedCharge (γ q.1) (Q q.1)) q.2 ≤
      ENNReal.ofFracCode (e q n))
    (hinf : ∀ q, ⨅ n, ENNReal.ofFracCode (e q n) = 0) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 := by
  refine ⟨P.isLowerSemicomputable_expectedCharge hγ hQ, ?_⟩
  obtain ⟨c, hc, hval⟩ := P.exists_computable_expectedCharge_partialSum hγ hQ
  refine ⟨fun q n ↦ FracCode.add (c q.1 (n, q.2)) (e q n),
    FracCode.primrec₂_add.to_comp.comp (hc.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.pair (Computable.snd.comp Computable.fst))) he, fun q ↦ ?_⟩
  have hsum : ∀ n, (∑ k ∈ Finset.range n, (G q.1).meanMatrix (Q q.1) ^ k •
      (G q.1).chargePerNode (γ q.1) (Q q.1)) q.2 +
      ((G q.1).meanMatrix (Q q.1) ^ n • (G q.1).expectedCharge (γ q.1) (Q q.1)) q.2 =
      (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 := fun n ↦
    congrFun (NonnegKernel.sum_range_add_pow_smul_eq _ (expectedCharge_eq (γ q.1) (Q q.1)) n) q.2
  simp only [ENNReal.ofFracCode_add, hval]
  refine le_antisymm (le_iInf fun n ↦ ?_) ?_
  · rw [← hsum n]
    gcongr
    exact hle q n
  · refine (iInf_mono fun n ↦ add_le_add_left ((le_self_add).trans (hsum n).le) _).trans ?_
    rw [← ENNReal.add_iInf, hinf q, add_zero]

end Tail

section Level

variable {α Φ : Type*} [Primcodable α] [Primcodable Φ] {G : α → CountableSkeleton (ℕ × Φ)}
  {γ : ∀ a R, (G a).Production R → ℝ≥0}

/-- **The expected charge under a linear bound in the level**: on a computable presentation of
skeletons on the rules `(n, φ)`, at a charge that is a computable row and laws that are computable
rows, with row sums of the mean matrix at most one, finite expected size, `Γ̄(n, φ) ≤ C (n + 1)` and
steps rising by at most `U` levels, `C` and `U` computable functions of the parameter, the expected
charge is a computable family in the parameter and the rule. -/
theorem isComputable_expectedCharge_of_le_mul_level (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a, (G a).ProperLaw} (hQ : P.IsComputableRow fun a ↦ (Q a).rows)
    (hM : ∀ a, (G a).meanMatrix (Q a).rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hfin : ∀ a, (G a).HasFiniteExpectedSize (Q a).rows)
    {C U : α → ℕ} (hC : Computable C) (hU : Computable U)
    (hle : ∀ a R, (G a).expectedCharge (γ a) (Q a).rows R ≤
      (C a : ℝ≥0∞) * ((R.1 + 1 : ℕ) : ℝ≥0∞))
    (hlev : ∀ a S T, (G a).meanMatrix (Q a).rows S T ≠ 0 → T.1 ≤ S.1 + U a) :
    ENNReal.IsComputable fun q : α × ℕ × Φ ↦
      (G q.1).expectedCharge (γ q.1) (Q q.1).rows q.2 := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_expectedCharge_partialSum
    P.isComputableRow_unitCharge hQ
  -- the powers of the mean matrix at the constant one, as differences of partial sums
  let x : α × ℕ × Φ → ℕ → ℝ≥0∞ := fun q n ↦
    ((G q.1).meanMatrix (Q q.1).rows ^ n • (1 : ℕ × Φ → ℝ≥0∞)) q.2
  have hxanti : ∀ q, Antitone (x q) := fun q i j hij ↦
    NonnegKernel.IsExcessive.antitone_pow_smul (hM q.1) hij q.2
  have hxle : ∀ q n, x q n ≤ 1 := fun q n ↦ (hxanti q (Nat.zero_le n)).trans (by simp [x])
  have hxval : ∀ q n, ENNReal.ofFracCode
      (FracCode.sub (c q.1 (n + 1, q.2)) (c q.1 (n, q.2))) = x q n := fun q n ↦ by
    have hs : ∀ m, ENNReal.ofFracCode (c q.1 (m, q.2)) = ∑ k ∈ Finset.range m, x q k := fun m ↦ by
      rw [hval, chargePerNode_unitCharge, Finset.sum_apply]
    rw [ENNReal.ofFracCode_sub, hs, hs, Finset.sum_range_succ, ENNReal.add_sub_cancel_left]
    exact ENNReal.sum_ne_top.2 fun k _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hxle q k)
  have hxs : ∀ q, ∑' k, x q k ≠ ⊤ := fun q ↦ hfin q.1 q.2
  -- the bound `C (n + 1 + kU) (M^k 𝟙)(n, φ)` on the tail
  let e : α × ℕ × Φ → ℕ → FracCode := fun q n ↦
    FracCode.natMul (C q.1 * (q.2.1 + 1 + n * U q.1))
      (FracCode.sub (c q.1 (n + 1, q.2)) (c q.1 (n, q.2)))
  have he : Computable₂ e := by
    have h1 : Computable fun z : (α × ℕ × Φ) × ℕ ↦
        C z.1.1 * (z.1.2.1 + 1 + z.2 * U z.1.1) := by
      have hc1 : Computable fun z : (α × ℕ × Φ) × ℕ ↦ C z.1.1 :=
        hC.comp (Computable.fst.comp Computable.fst)
      have hu1 : Computable fun z : (α × ℕ × Φ) × ℕ ↦ U z.1.1 :=
        hU.comp (Computable.fst.comp Computable.fst)
      have hn : Computable fun z : (α × ℕ × Φ) × ℕ ↦ z.1.2.1 + 1 :=
        Computable.succ.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      exact Primrec.nat_mul.to_comp.comp hc1 (Primrec.nat_add.to_comp.comp hn
        (Primrec.nat_mul.to_comp.comp Computable.snd hu1))
    have h2 : Computable fun z : (α × ℕ × Φ) × ℕ ↦ c z.1.1 (z.2 + 1, z.1.2) :=
      hc.comp (Computable.fst.comp Computable.fst)
        ((Computable.succ.comp Computable.snd).pair (Computable.snd.comp Computable.fst))
    have h3 : Computable fun z : (α × ℕ × Φ) × ℕ ↦ c z.1.1 (z.2, z.1.2) :=
      hc.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.pair (Computable.snd.comp Computable.fst))
    have h4 : Computable fun z : (α × ℕ × Φ) × ℕ ↦
        FracCode.ofNat (C z.1.1 * (z.1.2.1 + 1 + z.2 * U z.1.1)) :=
      Computable.option_some.comp (h1.pair (Computable.const 0))
    exact FracCode.primrec₂_mul.to_comp.comp h4 (FracCode.primrec₂_sub.to_comp.comp h2 h3)
  have hev : ∀ q n, ENNReal.ofFracCode (e q n) =
      ((C q.1 * (q.2.1 + 1 + n * U q.1) : ℕ) : ℝ≥0∞) * x q n := fun q n ↦ by
    rw [ENNReal.ofFracCode_natMul, hxval]
  refine P.isComputable_expectedCharge_of_tail_le hγ hQ he (fun q n ↦ ?_) fun q ↦ ?_
  · rw [hev]
    calc _ ≤ ((G q.1).meanMatrix (Q q.1).rows ^ n •
          fun T : ℕ × Φ ↦ (C q.1 : ℝ≥0∞) * ((T.1 + 1 : ℕ) : ℝ≥0∞)) q.2 :=
          NonnegKernel.smul_mono_right _ (hle q.1) q.2
      _ = (C q.1 : ℝ≥0∞) * ((G q.1).meanMatrix (Q q.1).rows ^ n •
          fun T : ℕ × Φ ↦ ((T.1 + 1 : ℕ) : ℝ≥0∞)) q.2 :=
          NonnegKernel.pow_smul_const_mul_apply _ n _ _ q.2
      _ ≤ (C q.1 : ℝ≥0∞) * (((q.2.1 + 1 + n * U q.1 : ℕ) : ℝ≥0∞) * x q n) := by
          gcongr
          exact OneCounterPattern.pow_smul_level_le (hlev q.1) n q.2
      _ = _ := by rw [← mul_assoc, ← Nat.cast_mul]
  · refine le_antisymm ?_ zero_le
    have h := ENNReal.iInf_mul_eq_zero_of_antitone (hxanti q) (hxs q) (C q.1 * (q.2.1 + 1))
      (C q.1 * U q.1)
    rw [← h]
    refine le_iInf fun k ↦ (iInf_le _ (2 * k)).trans (le_of_eq ?_)
    rw [hev]
    congr 2
    ring

end Level

end ComputablePresentation

end CountableSkeleton

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **A level-homogeneous charge is bounded**, with finitely many rules per level: it takes finitely
many values. -/
theorem isBoundedCharge_oneCounter [Finite Φ] {γ : ∀ R, (oneCounter O).Production R → ℝ≥0}
    (hh : O.IsLevelHomogeneous γ) : (oneCounter O).IsBoundedCharge γ := by
  let T := (Σ k : Fin O.nBd × Φ, (oneCounter O).Production (k.1.val, k.2)) ⊕
    (Σ φ, O.InteriorProduction φ)
  let g : T → ℝ≥0 := Sum.elim (fun t ↦ γ _ t.2) (fun t ↦ O.interiorRow γ t.1 t.2)
  obtain ⟨C, hC⟩ := (Set.finite_range g).bddAbove
  refine ⟨C, fun ⟨n, φ⟩ p ↦ ?_⟩
  by_cases h : n < O.nBd
  · exact hC ⟨Sum.inl ⟨(⟨n, h⟩, φ), p⟩, rfl⟩
  · have hn := not_lt.mp h
    obtain ⟨q, rfl⟩ := (O.interiorEquiv hn φ).surjective p
    rw [interiorEquiv_apply, hh n hn φ q]
    exact hC ⟨Sum.inr ⟨φ, q⟩, rfl⟩

variable [Finite Φ] [Primcodable Φ]

/-- **The expected charge of a one-counter law is a computable function of the rule**: for a pattern
with finitely many indices of a coded type, a law-homogeneous law with values named by fraction
codes, a mean number of references at most one at every rule and finite expected size at every
rule, and a level-homogeneous charge named by fraction codes, the expected charge is a computable
family of points of `[0, ∞]` in the rule `(n, φ)`. -/
theorem isComputable_expectedCharge_oneCounter {Q : (oneCounter O).ProperLaw}
    (hQ : O.IsLawHomogeneous Q) (hcQ : ∀ R p, ∃ c : FracCode, Q.rows R p = ENNReal.ofFracCode c)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hfin : (oneCounter O).HasFiniteExpectedSize Q.rows)
    {γ : ∀ R, (oneCounter O).Production R → ℝ≥0} (hγ : O.IsLevelHomogeneous γ)
    (hcγ : ∀ R p, ∃ c : FracCode, (γ R p : ℝ≥0∞) = ENNReal.ofFracCode c) :
    ENNReal.IsComputable fun R : ℕ × Φ ↦ (oneCounter O).expectedCharge γ Q.rows R := by
  obtain ⟨C, hC⟩ := exists_expectedSize_le_mul_level hQ hM hfin
  obtain ⟨D, hD⟩ := isBoundedCharge_oneCounter hγ
  obtain ⟨U, hU⟩ := exists_level_le_add_of_meanMatrix_ne_zero O
  obtain ⟨E, hE⟩ := exists_nat_ge D
  have h := O.computablePresentation.isComputable_expectedCharge_of_le_mul_level
    (γ := fun _ ↦ γ) (Q := fun _ ↦ Q)
    (O.isComputableRow_of_isLevelHomogeneous (f := fun R p ↦ (γ R p : ℝ≥0∞))
      (fun n hn φ p ↦ congrArg _ (hγ n hn φ p)) hcγ)
    (O.isComputableRow_of_isLevelHomogeneous hQ hcQ) (fun _ ↦ hM) (fun _ ↦ hfin)
    (C := fun _ ↦ E * C) (U := fun _ ↦ U) (Computable.const _) (Computable.const _)
    (fun _ R ↦ ?_) fun _ ↦ hU Q.rows
  · exact h.comp (Computable.pair (Computable.const ()) Computable.id)
  · refine (expectedCharge_le_mul_expectedSize Q hD R).trans ?_
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul' ?_ (hC R)
    exact_mod_cast hE

/-- **The expected size of a one-counter law is a computable function of the rule**: for a pattern
with finitely many indices of a coded type, at a law-homogeneous law with values named by fraction
codes, a mean number of references at most one at every rule and finite expected size at every
rule, the expected size from `(n, φ)` is a computable family of points of `[0, ∞]` in the rule. -/
theorem isComputable_expectedSize_oneCounter {Q : (oneCounter O).ProperLaw}
    (hQ : O.IsLawHomogeneous Q) (hcQ : ∀ R p, ∃ c : FracCode, Q.rows R p = ENNReal.ofFracCode c)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hfin : (oneCounter O).HasFiniteExpectedSize Q.rows) :
    ENNReal.IsComputable fun R : ℕ × Φ ↦ (oneCounter O).expectedSize Q.rows R := by
  have h := isComputable_expectedCharge_oneCounter hQ hcQ hM hfin
    (γ := (oneCounter O).unitCharge) (fun _ _ _ _ ↦ rfl)
    fun _ _ ↦ ⟨FracCode.ofNat 1, by simp [unitCharge]⟩
  rwa [expectedCharge_unitCharge] at h

end OneCounterPattern

end PricedGrammars

end

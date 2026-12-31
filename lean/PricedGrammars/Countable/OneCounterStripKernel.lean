/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Finite.Sum
import Mathlib.Logic.Equiv.PartialEquiv
import PricedGrammars.Countable.ExactnessTest
import PricedGrammars.Countable.Finishing

/-!
# The mean matrix of a one-counter law with several rules per level

On a one-counter pattern with rules `(n, φ)`, `φ` in any index type, the mean matrix of a
law-homogeneous law acts at an interior level through the interior row of the law and the references
of the interior productions read at relative levels. With finitely many indices one step raises the
level by a bounded amount. On a linear pattern (at most one reference per production) the
probability of a derivation of height at least `n` is the `n`-th power of the mean matrix applied to
the constant one.

## Main results

* `OneCounterPattern.meanMatrix_smul_interior` — law-homogeneous, any index type:
  `(M f)(n, φ) = Σ_p Q(p) Σ_{(j,ψ)} c_p(j, ψ) f(n + j, ψ)` at every level `n ≥ n_∂`.
* `OneCounterPattern.sum_interiorRow_eq_one` — the interior row of a law sums to one at every index.
* `OneCounterPattern.exists_level_le_add_of_meanMatrix_ne_zero` — finitely many indices, any law:
  some `U` bounds the rise of the level along every nonzero entry of the mean matrix.
* `OneCounterPattern.pow_smul_level_le` — a kernel whose steps rise by at most `U` levels:
  `(K^k (T ↦ level T + 1))(R) ≤ (level R + 1 + kU) (K^k 𝟙)(R)`.
* `OneCounterPattern.expectedSize_le_mul_level_of_le` — law-homogeneous, mean number of references
  at most one: a bound `C` of the expected size at the levels `n ≤ n_∂` gives `C (n + 1)` at every
  level.
* `CountableSkeleton.iterate_generatingMap_zero_add_pow_smul_one` — any countable skeleton with at
  most one reference per production, any law: the probability of a derivation of height less than
  `n` plus `M^n 𝟙` is one.
* `CountableSkeleton.extinctionVector_add_harmonicPart_one`,
  `CountableSkeleton.isFinishing_iff_harmonicPart_one_eq_zero` — there `q + lim_n M^n 𝟙 = 1`, so
  the law finishes iff the harmonic part of the constant one is zero.

## Modeling decisions

* The mean matrix is `CountableSkeleton.meanMatrix`, a kernel with entries in `[0, ∞]`; the sum over
  the references of an interior production is over the support of its reference multiset at
  relative levels, and the level `n + j` is `(n + j).toNat`, no reference falling below zero.
* The limit of `M^n 𝟙` is `NonnegKernel.harmonicPart` at the constant one, an infimum over `n`.

## Scope

* Nothing is said here of when a law finishes in terms of the interior row.
* The linear bound on the expected size needs row sums at most one; a branching law need not have
  them.

## Tags

one-counter pattern, mean matrix, linear, several rules per level
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

universe u v

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The tree system of a linear law is affine**: with at most one reference per production, at
a vector `x ≤ 1`, `T_Q(x) + M_Q(1 − x) = 1`. -/
theorem generatingMap_add_meanMatrix_smul_of_refsBoundedBy_one (hlin : G.RefsBoundedBy 1)
    (Q : G.ProperLaw) {x : V → ℝ≥0∞} (hx : x ≤ 1) (R : V) :
    G.generatingMap Q.rows x R + (G.meanMatrix Q.rows • fun S => 1 - x S) R = 1 := by
  rw [generatingMap_apply, meanMatrix_smul_apply, ← ENNReal.tsum_add]
  refine Eq.trans (tsum_congr fun p => ?_) (Q.tsum_rows R)
  rw [← mul_add]
  by_cases hp : G.IsTerminal p
  · have : G.mult R p = 0 := hp
    simp [this]
  · obtain ⟨S, hS⟩ := mult_eq_single_of_refsBoundedBy_one hlin p hp
    rw [hS, Finsupp.prod_single_index (by simp), Finsupp.support_single _ one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, pow_one, Nat.cast_one, one_mul,
      add_tsub_cancel_of_le (show x S ≤ 1 from hx S), mul_one]

/-- **Height and mean matrix of a linear law**: with at most one reference per production, the
probability of a derivation of height less than `n` plus `(M^n 𝟙)(R)` is one. -/
theorem iterate_generatingMap_zero_add_pow_smul_one (hlin : G.RefsBoundedBy 1)
    (Q : G.ProperLaw) (n : ℕ) (R : V) :
    (G.generatingMap Q.rows)^[n] 0 R +
      (G.meanMatrix Q.rows ^ n • (1 : V → ℝ≥0∞)) R = 1 := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    have hx : (G.generatingMap Q.rows)^[n] 0 ≤ 1 := fun S => by
      rw [Pi.one_apply, ← ih S]
      exact le_self_add
    have h := generatingMap_add_meanMatrix_smul_of_refsBoundedBy_one hlin Q hx R
    have hs : (fun S => 1 - (G.generatingMap Q.rows)^[n] 0 S) =
        G.meanMatrix Q.rows ^ n • (1 : V → ℝ≥0∞) := funext fun S =>
      (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (hx S))
        (by rw [add_comm]; exact ih S)).symm
    rw [Function.iterate_succ_apply', (NonnegKernel.pow_succ_smul _ n _).2, ← hs]
    exact h

/-- **The mass that does not finish under a linear law** is the harmonic part of the constant one:
with at most one reference per production, `q(R) + lim_n (M^n 𝟙)(R) = 1`. -/
theorem extinctionVector_add_harmonicPart_one (hlin : G.RefsBoundedBy 1) (Q : G.ProperLaw)
    (R : V) :
    G.extinctionVector Q.rows R + (G.meanMatrix Q.rows).harmonicPart 1 R = 1 := by
  have h := iterate_generatingMap_zero_add_pow_smul_one hlin Q
  have hq : G.extinctionVector Q.rows R ≤ 1 := by
    rw [extinctionVector_apply_eq_iSup]
    exact iSup_le fun n => (h n R) ▸ le_self_add
  have hH : (G.meanMatrix Q.rows).harmonicPart 1 R = 1 - G.extinctionVector Q.rows R := by
    rw [NonnegKernel.harmonicPart_apply, extinctionVector_apply_eq_iSup,
      ENNReal.sub_iSup ENNReal.one_ne_top]
    refine iInf_congr fun n => ENNReal.eq_sub_of_add_eq ?_ (by rw [add_comm]; exact h n R)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((h n R) ▸ le_self_add)
  rw [hH, add_tsub_cancel_of_le hq]

/-- **A linear law finishes iff the powers of the mean matrix applied to the constant one tend to
zero**: with at most one reference per production, `Q` finishes at every rule iff the harmonic part
of the constant one is zero. -/
theorem isFinishing_iff_harmonicPart_one_eq_zero (hlin : G.RefsBoundedBy 1) (Q : G.ProperLaw) :
    G.IsFinishing Q.rows ↔ (G.meanMatrix Q.rows).harmonicPart 1 = 0 := by
  have h := extinctionVector_add_harmonicPart_one hlin Q
  constructor
  · intro hf
    funext R
    have := h R
    rw [congrFun hf R] at this
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (this.trans (add_zero 1).symm)
  · intro hH
    funext R
    have := h R
    rwa [hH, Pi.zero_apply, add_zero] at this

/-- **A rule finishes with positive probability under a linear law iff some power of the mean
matrix leaves it less than one**. -/
theorem extinctionVector_ne_zero_iff_exists_pow_smul_one_lt_one (hlin : G.RefsBoundedBy 1)
    (Q : G.ProperLaw) (R : V) :
    G.extinctionVector Q.rows R ≠ 0 ↔
      ∃ n, (G.meanMatrix Q.rows ^ n • (1 : V → ℝ≥0∞)) R < 1 := by
  have h := extinctionVector_add_harmonicPart_one hlin Q R
  rw [← iInf_lt_iff, ← NonnegKernel.harmonicPart_apply]
  constructor
  · intro hq
    refine lt_of_le_of_ne (h ▸ le_add_self) fun h1 => hq ?_
    rw [h1] at h
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (h.trans (zero_add 1).symm)
  · intro hH hq
    rw [hq, zero_add] at h
    exact hH.ne h

end CountableSkeleton

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- Finitely many rules lie below a level, at a finite index type. -/
theorem finite_setOf_fst_lt [Finite Φ] (N : ℕ) : {R : ℕ × Φ | R.1 < N}.Finite :=
  ((Set.finite_lt_nat N).prod Set.finite_univ).subset fun _ h => ⟨h, Set.mem_univ _⟩

/-- **The interior row of a law sums to one** at every index. -/
theorem sum_interiorRow_eq_one (Q : (oneCounter O).ProperLaw) (φ : Φ) :
    ∑ p, O.interiorRow Q.rows φ p = 1 := by
  have h := Q.tsum_rows (O.nBd, φ)
  rw [← (O.interiorEquiv le_rfl φ).tsum_eq, tsum_fintype] at h
  exact h

/-- **The mean matrix at an interior rule**, any index type: at a law-homogeneous law and a level
`n ≥ n_∂`, `(M f)(n, φ) = Σ_p Q(p) Σ_{(j,ψ)} c_p(j, ψ) f(n + j, ψ)`. -/
theorem meanMatrix_smul_interior {Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hQ : O.IsLevelHomogeneous Q) {n : ℕ} (hn : O.nBd ≤ n) (φ : Φ) (f : ℕ × Φ → ℝ≥0∞) :
    ((oneCounter O).meanMatrix Q • f) (n, φ) =
      ∑ p, O.interiorRow Q φ p * ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ≥0∞) * f (((n : ℤ) + y.1).toNat, y.2) := by
  rw [meanMatrix_smul_apply, ← (O.interiorEquiv hn φ).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [interiorEquiv_apply, hQ n hn φ p, mult_interiorProd, O.sum_interiorMultAt hn]

/-- **One step raises the level by a bounded amount**: with finitely many indices there is `U` such
that every reference of every production of `(n, φ)` lies at a level at most `n + U`. -/
theorem exists_level_le_add [Finite Φ] (O : OneCounterPattern.{u} Φ) :
    ∃ U : ℕ, ∀ (R : ℕ × Φ) (p : (oneCounter O).Production R) (T : ℕ × Φ),
      (oneCounter O).mult R p T ≠ 0 → T.1 ≤ R.1 + U := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  have hR : ∀ R : ℕ × Φ, ∃ b : ℕ, ∀ (p : (oneCounter O).Production R) (T : ℕ × Φ),
      (oneCounter O).mult R p T ≠ 0 → T.1 ≤ b := fun R => by
    have hfin : (⋃ p : (oneCounter O).Production R,
        ((((oneCounter O).mult R p).support.image Prod.fst : Finset ℕ) : Set ℕ)).Finite :=
      Set.finite_iUnion fun _ => Finset.finite_toSet _
    obtain ⟨b, hb⟩ := hfin.bddAbove
    refine ⟨b, fun p T hT => hb (Set.mem_iUnion.2 ⟨p, ?_⟩)⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨T, Finsupp.mem_support_iff.2 hT, rfl⟩)
  choose b hb using hR
  refine ⟨O.upShift + (Finset.range O.nBd ×ˢ (Finset.univ : Finset Φ)).sup b,
    fun R p T hT => ?_⟩
  by_cases hn : R.1 < O.nBd
  · have h1 := hb R p T hT
    have h2 : b R ≤ (Finset.range O.nBd ×ˢ (Finset.univ : Finset Φ)).sup b :=
      Finset.le_sup (by simp [hn])
    omega
  · obtain ⟨n, φ⟩ := R
    obtain ⟨q, rfl⟩ := (O.interiorEquiv (not_lt.1 hn) φ).surjective p
    rw [interiorEquiv_apply, mult_interiorProd_apply] at hT
    have := O.le_upShift hT
    simp only at this ⊢
    omega

/-- A nonzero entry of the mean matrix raises the level by at most the bound of
`OneCounterPattern.exists_level_le_add`. -/
theorem exists_level_le_add_of_meanMatrix_ne_zero [Finite Φ] (O : OneCounterPattern.{u} Φ) :
    ∃ U : ℕ, ∀ (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (S T : ℕ × Φ),
      (oneCounter O).meanMatrix Q S T ≠ 0 → T.1 ≤ S.1 + U := by
  obtain ⟨U, hU⟩ := exists_level_le_add O
  refine ⟨U, fun Q S T h => ?_⟩
  obtain ⟨p, -, hp⟩ := ((oneCounter O).meanMatrix_ne_zero_iff Q S T).1 h
  exact hU S p T hp

/-- **The level along the powers of a kernel whose steps rise by at most `U`**:
`(K^k (T ↦ level T + 1))(R) ≤ (level R + 1 + kU)·(K^k 𝟙)(R)`, for every nonnegative kernel on the
rules `(n, φ)`. -/
theorem pow_smul_level_le {K : NonnegKernel (ℕ × Φ)} {U : ℕ}
    (hU : ∀ S T, K S T ≠ 0 → T.1 ≤ S.1 + U) (k : ℕ) (R : ℕ × Φ) :
    (K ^ k • fun T : ℕ × Φ => ((T.1 + 1 : ℕ) : ℝ≥0∞)) R ≤
      ((R.1 + 1 + k * U : ℕ) : ℝ≥0∞) * (K ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    rw [(NonnegKernel.pow_succ_smul K k _).2, (NonnegKernel.pow_succ_smul K k _).2,
      NonnegKernel.smul_apply, NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun T => ?_
    by_cases hT : K R T = 0
    · simp [hT]
    · rw [mul_left_comm]
      gcongr
      refine (ih T).trans (mul_le_mul' (Nat.cast_le.2 ?_) le_rfl)
      have := hU R T hT
      rw [add_mul, one_mul]
      omega

/-- **A bound at the levels up to `n_∂` spreads linearly**: at a law-homogeneous law whose mean
number of references is at most one at every rule, if the expected size is at most `c` at every rule
`(n, φ)` with `n ≤ n_∂`, it is at most `c (n + 1)` at every rule. -/
theorem expectedSize_le_mul_level_of_le {Q : (oneCounter O).ProperLaw}
    (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1) {c : ℝ≥0∞}
    (hcle : ∀ R : ℕ × Φ, R.1 ≤ O.nBd → (oneCounter O).expectedSize Q.rows R ≤ c) (R : ℕ × Φ) :
    (oneCounter O).expectedSize Q.rows R ≤ c * ((R.1 + 1 : ℕ) : ℝ≥0∞) := by
  set M := (oneCounter O).meanMatrix Q.rows with hMdef
  set y := (oneCounter O).expectedSize Q.rows with hy
  have hye : ∀ R, 1 + (M • y) R = y R := fun R =>
    (congrFun (NonnegKernel.potential_eq M 1) R).symm
  let w : ℕ × Φ → ℝ≥0∞ := fun R => if R.1 = 0 then ⊤ else y (R.1 - 1, R.2) + c
  have hw : y ≤ w := by
    refine le_trans (NonnegKernel.potential_le_of_le M (y := y ⊓ w) fun R => ?_) inf_le_right
    rw [Pi.add_apply, Pi.one_apply, Pi.inf_apply]
    have h1 : 1 + (M • (y ⊓ w)) R ≤ y R := by
      rw [← hye R]
      gcongr
      exact NonnegKernel.smul_mono_right M inf_le_left R
    refine le_inf h1 ?_
    obtain ⟨m, φ⟩ := R
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [w]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [w, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
      Nat.add_sub_cancel]
    by_cases hn : n + 1 ≤ O.nBd
    · exact (h1.trans (hcle _ hn)).trans le_add_self
    · have hn' : O.nBd ≤ n := by omega
      have h2 : (M • (y ⊓ w)) (n + 1, φ) ≤ (M • (y + (fun _ => c) : ℕ × Φ → ℝ≥0∞)) (n, φ) := by
        rw [hMdef, meanMatrix_smul_interior hQ (by omega), meanMatrix_smul_interior hQ hn']
        gcongr with p _ z hz
        have hz' := O.toNat_add_shift hn' (Finsupp.mem_support_iff.1 hz)
        have e : (((n + 1 : ℕ) : ℤ) + z.1).toNat = ((n : ℤ) + z.1).toNat + 1 := by
          push_cast; omega
        rw [e]
        refine inf_le_right.trans ?_
        simp [w]
      have h3 : (M • fun _ : ℕ × Φ => c) (n, φ) ≤ c := by
        have := hM (n, φ)
        rw [NonnegKernel.smul_apply] at this ⊢
        simp only [Pi.one_apply, mul_one] at this
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' this
      calc 1 + (M • (y ⊓ w)) (n + 1, φ) ≤ 1 + ((M • y) (n, φ) + c) := by
            gcongr
            refine h2.trans ?_
            rw [smul_add, Pi.add_apply]
            gcongr
        _ = y (n, φ) + c := by rw [← add_assoc, hye]
  have hlin : ∀ n φ, y (n, φ) ≤ c * ((n + 1 : ℕ) : ℝ≥0∞) := by
    intro n φ
    induction n with
    | zero => simpa using hcle (0, φ) (Nat.zero_le _)
    | succ n ih =>
      have h := hw (n + 1, φ)
      simp only [w, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        Nat.add_sub_cancel] at h
      refine h.trans ((add_le_add ih le_rfl).trans (le_of_eq ?_))
      push_cast
      ring
  exact hlin R.1 R.2

/-- **The expected size grows at most linearly in the level**: with finitely many indices, at a
law-homogeneous law whose mean number of references is at most one at every rule and whose expected
size is finite at every rule, the expected size from `(n, φ)` is at most `C (n + 1)` for some
`C`. -/
theorem exists_expectedSize_le_mul_level [Finite Φ] {Q : (oneCounter O).ProperLaw}
    (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hfin : (oneCounter O).HasFiniteExpectedSize Q.rows) :
    ∃ C : ℕ, ∀ R : ℕ × Φ,
      (oneCounter O).expectedSize Q.rows R ≤ (C : ℝ≥0∞) * ((R.1 + 1 : ℕ) : ℝ≥0∞) := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  set y := (oneCounter O).expectedSize Q.rows with hy
  set c : ℝ≥0∞ := (Finset.range (O.nBd + 1) ×ˢ (Finset.univ : Finset Φ)).sup y with hc
  have hcle : ∀ R : ℕ × Φ, R.1 ≤ O.nBd → y R ≤ c := fun R hR =>
    Finset.le_sup (by simp; omega)
  have hcT : c ≠ ⊤ := by
    simp only [hc, ne_eq, Finset.sup_eq_top_iff, not_exists, not_and]
    exact fun R _ => hfin R
  obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt hcT
  exact ⟨C, fun R => (expectedSize_le_mul_level_of_le hQ hM hcle R).trans (by gcongr)⟩

end OneCounterPattern

end PricedGrammars

end

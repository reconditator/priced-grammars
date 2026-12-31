/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.KilledStripWalkCriterion
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.OneCounterPattern
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.CoreRuleSetLocalRates
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.InliningShareScale
import PricedGrammars.Countable.OneCounterStripKernel

/-!
# Finishing of one-counter patterns with several rules per level

A one-counter pattern with a finite index set `Φ` has the rules `(n, φ)` and, at the levels
`n ≥ n_∂`, one list of productions per index. For a strictly positive law-homogeneous law on a
productive pattern this module decides finishing by the local rates and by finitely many real
systems, one for each class of indices that has an up-cycle, a closed path of references with
positive total shift. On such a class `C`, with `Q(p)` the interior row and `c_p(j, ψ)` the
reference counts:

* if every production over `C` has exactly one reference in `C`, the system asks for `f` with
  `Σ_p Q(p) Σ_{ψ ∈ C} c_p(j, ψ) (j + f(ψ)) ≤ f(φ)`;
* otherwise it asks for `𝔷 ≥ 1` and `v > 0` with
  `Σ_p Q(p) Σ_{ψ ∈ C} c_p(j, ψ) 𝔷^j v(ψ) ≤ v(φ)`.

No irreducibility is assumed, of the mean matrix or of the indices. The rules above the boundary
form a branching walk on a strip killed below the boundary; a class with no up-cycle reaches
finitely many rules of its class from each rule, and there the local rates decide.

## Main definitions

* `OneCounterPattern.interiorProb` — the interior row of a law as real probabilities.

## Main results

* `OneCounterPattern.rowMass_interior_eq` — the row mass at the boundary rules at an interior rule
  is one minus the survival limit of the walk.
* `OneCounterPattern.isFinishing_iff_localRate_and_classes` — the criterion, any finite index set.
* `OneCounterPattern.isFinishing_iff_localRate_and_drift_or_mean` — one rule per level: the law
  finishes iff `ρ_loc ≤ 1` at every rule and, when some interior reference goes up, `mp′(1) ≤ 0` at
  a degenerate interior and `mp(𝔷) ≤ 1` for some `𝔷 ≥ 1` at a nondegenerate one.

## Modeling decisions

* The classes, up-cycles and means are those of `KilledStripWalk` at the interior reference
  multisets, which the skeleton alone fixes; the law enters through the interior row.
* The local rate is asked at every rule. At an irreducible mean matrix it is the same number at
  every rule.

## Scope

* The skeleton is productive and the law strictly positive; dropping either is not treated.
* The local rates are not computed, and no decision procedure is stated.
* The rows are the same at every interior level; rows that depend on the level are not treated.

## Tags

one-counter pattern, finishing, several rules per level, local rate, branching random walk, strip
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open KilledStripWalk

namespace PricedGrammars

universe u v

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **The interior probabilities** of a row function: its interior row as real numbers. An infinite
entry reads `0`; a law has none. -/
def interiorProb (O : OneCounterPattern.{u} Φ) (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞)
    (φ : Φ) (p : O.InteriorProduction φ) : ℝ :=
  (O.interiorRow Q φ p).toReal

variable {Q : (oneCounter O).ProperLaw}

theorem ofReal_interiorProb (Q : (oneCounter O).ProperLaw) (φ : Φ) (p : O.InteriorProduction φ) :
    ENNReal.ofReal (O.interiorProb Q.rows φ p) = O.interiorRow Q.rows φ p :=
  ENNReal.ofReal_toReal ((Q.productionLaw _).apply_ne_top _)

theorem interiorProb_pos (hpos : IsPositiveLaw Q) (φ : Φ) (p : O.InteriorProduction φ) :
    0 < O.interiorProb Q.rows φ p :=
  ENNReal.toReal_pos (hpos _ _).ne' ((Q.productionLaw _).apply_ne_top _)

theorem sum_interiorProb (Q : (oneCounter O).ProperLaw) (φ : Φ) :
    ∑ p, O.interiorProb Q.rows φ p = 1 := by
  have h := congrArg ENNReal.toReal (sum_interiorRow_eq_one Q φ)
  rwa [ENNReal.toReal_sum fun p _ => show O.interiorRow Q.rows φ p ≠ ⊤ from
    (Q.productionLaw _).apply_ne_top _, ENNReal.toReal_one] at h

/-- The product over the references of an interior production at level `n ≥ n_∂`, read at relative
levels, any index type. -/
theorem prod_interiorMultAt_eq {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (p : O.InteriorProduction φ)
    (s : ℕ × Φ → ℝ≥0∞) :
    (O.interiorMultAt n p).prod (fun S k => s S ^ k) =
      ∏ y ∈ (O.interiorMult φ p).support,
        s (((n : ℤ) + y.1).toNat, y.2) ^ O.interiorMult φ p y := by
  rw [Finsupp.prod, interiorMultAt, Finsupp.comapDomain_support]
  refine (Finset.prod_congr rfl fun S _ => ?_).trans (Finset.prod_preimage (relPos n) _ _
    (fun y => s (((n : ℤ) + y.1).toNat, y.2) ^ O.interiorMult φ p y) ?_)
  · simp [relPos]
  · intro y hy hr
    exfalso
    apply hr
    refine ⟨(((n : ℤ) + y.1).toNat, y.2), ?_⟩
    have := O.toNat_add_shift hn (Finsupp.mem_support_iff.mp hy)
    simp only [relPos, this, add_sub_cancel_left]

/-- **The iterates of the tree system above the boundary** are one minus the survival probabilities
of the walk on the strip. Here the law is strictly positive and law-homogeneous. -/
theorem iterate_generatingMap_killedRegion_interior (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (k n : ℕ) (φ : Φ) :
    (((oneCounter O).killedRegion {R | R.1 < O.nBd}).generatingMap Q.rows)^[k] 0
        (n + O.nBd, φ) =
      ENNReal.ofReal (1 - survival (O.interiorProb Q.rows) O.interiorMult k (n, φ)) := by
  classical
  have hw0 := interiorProb_pos (O := O) hpos
  have hw1 := sum_interiorProb (O := O) Q
  induction k generalizing n φ with
  | zero => simp [survival]
  | succ k ih =>
    have hs := survival_mem (c := O.interiorMult) hw0 hw1 k
    have hn : O.nBd ≤ n + O.nBd := Nat.le_add_left _ _
    rw [Function.iterate_succ_apply', generatingMap_killedRegion_eq, generatingMap_apply,
      ← (O.interiorEquiv hn φ).tsum_eq, tsum_fintype]
    have h1 : 1 - survival (O.interiorProb Q.rows) O.interiorMult (k + 1) (n, φ) =
        ∑ p, O.interiorProb Q.rows φ p * (1 - someChild O.interiorMult
          (survival (O.interiorProb Q.rows) O.interiorMult k) (n, φ) p) := by
      simp only [survival, survivalStep, Nat.cast_nonneg, if_true, mul_sub, mul_one,
        Finset.sum_sub_distrib]
      rw [hw1]
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hw0 φ p).le
      (sub_nonneg.2 (someChild_mem hs _ _).2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.ofReal_mul (hw0 φ p).le, ofReal_interiorProb, interiorEquiv_apply]
    congr 1
    · exact hQ _ hn φ p
    rw [mult_interiorProd, prod_interiorMultAt_eq hn, someChild, sub_sub_cancel,
      ENNReal.ofReal_prod_of_nonneg fun y _ => pow_nonneg (sub_nonneg.2 (hs _).2) _]
    refine Finset.prod_congr rfl fun y hy => ?_
    rw [ENNReal.ofReal_pow (sub_nonneg.2 (hs _).2)]
    congr 1
    have h2 := O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)
    push_cast at h2
    by_cases hl : 0 ≤ (n : ℤ) + y.1
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hl
      have h3 : (((n + O.nBd : ℕ) : ℤ) + y.1).toNat = m + O.nBd := by
        zify; rw [h2]; omega
      rw [h3, if_neg (by simp), ih, hm]
    · rw [if_pos (by simp only [Set.mem_ofPred_eq]; zify; rw [h2]; omega)]
      have h3 : survival (O.interiorProb Q.rows) O.interiorMult k ((n : ℤ) + y.1, y.2) = 0 :=
        le_antisymm ((antitone_survival hw0 hw1 (Nat.zero_le k) _).trans
          (by simp [survival, hl])) (hs _).1
      rw [h3, sub_zero, ENNReal.ofReal_one]

/-- **The row mass at the boundary rules** at the interior rule `(n + n_∂, φ)` is one minus the
survival limit of the walk on the strip at `(n, φ)`. Here the law is strictly positive and
law-homogeneous. -/
theorem rowMass_interior_eq (hpos : IsPositiveLaw Q) (hQ : O.IsLawHomogeneous Q) (n : ℕ) (φ : Φ) :
    (oneCounter O).rowMass Q.rows {R | R.1 < O.nBd} (n + O.nBd, φ) =
      ENNReal.ofReal (1 - survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, φ)) := by
  have hw0 := interiorProb_pos (O := O) hpos
  have hw1 := sum_interiorProb (O := O) Q
  rw [rowMass_eq_extinctionVector, extinctionVector_apply_eq_iSup]
  simp only [iterate_generatingMap_killedRegion_interior hpos hQ]
  refine tendsto_nhds_unique (tendsto_atTop_iSup fun k k' hk => ENNReal.ofReal_le_ofReal
    (sub_le_sub_left (antitone_survival hw0 hw1 hk _) _)) ?_
  exact ENNReal.tendsto_ofReal ((tendsto_survival hw0 hw1 _).const_sub 1)

/-- The survival limit of the walk is below one at every position, on a productive pattern at a
strictly positive law-homogeneous law. -/
theorem survivalLimit_lt_one (hG : (oneCounter O).Productive) (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (n : ℤ) (φ : Φ) :
    survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, φ) < 1 := by
  have hw0 := interiorProb_pos (O := O) hpos
  have hw1 := sum_interiorProb (O := O) Q
  refine (survivalLimit_mono_level hw0 hw1 (Int.self_le_toNat n) φ).trans_lt ?_
  have h1 : 0 < (oneCounter O).rowMass Q.rows {R | R.1 < O.nBd} (n.toNat + O.nBd, φ) :=
    (extinctionVector_pos (fun R p => (hpos R p).ne') (hG _)).trans_le
      (extinctionVector_apply_le_rowMass _ Q _)
  rw [rowMass_interior_eq hpos hQ, ENNReal.ofReal_pos] at h1
  linarith

/-- The survival limit vanishes at every position iff the row mass at the boundary rules is one at
every rule. Here the law is strictly positive and law-homogeneous. -/
theorem forall_survivalLimit_eq_zero_iff_rowMass (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) :
    (∀ (n : ℤ) φ, survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, φ) = 0) ↔
      ∀ R, (oneCounter O).rowMass Q.rows {R | R.1 < O.nBd} R = 1 := by
  have hw0 := interiorProb_pos (O := O) hpos
  have hw1 := sum_interiorProb (O := O) Q
  constructor
  · intro h R
    refine rowMass_eq_one_of_forall Q _ fun p T _ hT => ?_
    obtain ⟨m, ψ⟩ := T
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hT)
    rw [rowMass_interior_eq hpos hQ, h, sub_zero, ENNReal.ofReal_one]
  · intro h n φ
    have h1 := h (n.toNat + O.nBd, φ)
    rw [rowMass_interior_eq hpos hQ, ENNReal.ofReal_eq_one] at h1
    exact le_antisymm ((survivalLimit_mono_level hw0 hw1 (Int.self_le_toNat n) φ).trans
      (by linarith)) (survivalLimit_mem hw0 hw1 _).1

section Finite

variable [Finite Φ]

/-- **A class with no up-cycle**: if `ρ_loc ≤ 1` at every rule and the walk dies at the references
that leave the class of `φ`, a class with no up-cycle, it dies at `φ`: from each rule the class
reaches finitely many of its rules above the boundary. Here the pattern is productive and the law
strictly positive and law-homogeneous. -/
theorem survivalLimit_eq_zero_of_not_hasUpCycle (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) (hQ : O.IsLawHomogeneous Q)
    (hloc : ∀ R, (oneCounter O).localRate Q.rows R ≤ 1) {φ₀ : Φ}
    (hup : ∀ φ ∈ indexClass O.interiorMult φ₀, ¬ HasUpCycle O.interiorMult φ)
    (hout : ∀ φ ∈ indexClass O.interiorMult φ₀, ∀ (p : O.InteriorProduction φ) y,
      O.interiorMult φ p y ≠ 0 → y.2 ∉ indexClass O.interiorMult φ₀ →
      ∀ n, survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, y.2) = 0)
    (n : ℤ) {φ : Φ} (hφ : φ ∈ indexClass O.interiorMult φ₀) :
    survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, φ) = 0 := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  have hw0 := interiorProb_pos (O := O) hpos
  have hw1 := sum_interiorProb (O := O) Q
  set C := indexClass O.interiorMult φ₀ with hC
  set B : Set (ℕ × Φ) := {R | R.1 < O.nBd} with hB
  suffices h : ∀ n : ℕ, survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, φ) = 0 from
    le_antisymm ((survivalLimit_mono_level hw0 hw1 (Int.self_le_toNat n) φ).trans (h _).le)
      (survivalLimit_mem hw0 hw1 _).1
  intro n
  -- the rules of the class reached from the interior rule
  set V₀ : Set (ℕ × Φ) := {T | O.nBd ≤ T.1 ∧ T.2 ∈ C ∧
    Relation.ReflTransGen (Step O.interiorMult) (n, φ) ((T.1 : ℤ) - O.nBd, T.2)} with hV₀
  have hfin : V₀.Finite := by
    have hback : ∀ ψ : Φ, ∃ J : ℤ, ψ ∈ C → Relation.ReflTransGen (Step O.interiorMult)
        (0, ψ) (J, φ) := fun ψ => by
      by_cases h : ψ ∈ C
      · obtain ⟨J, hJ⟩ := h.2.trans hφ.1
        exact ⟨J, fun _ => hJ⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose J hJ using hback
    refine (finite_setOf_fst_lt (Φ := Φ) (n + O.nBd + ∑ ψ, (J ψ).natAbs + 1)).subset ?_
    rintro ⟨m, ψ⟩ ⟨hm, hψ, hpath⟩
    have h1 := hpath.trans (by simpa using reflTransGen_step_add (hJ ψ hψ) ((m : ℤ) - O.nBd))
    have h2 := reflTransGen_step_add h1 (-(n : ℤ))
    simp only [add_neg_cancel] at h2
    have h3 : ¬ 0 < J ψ + ((m : ℤ) - O.nBd) + -(n : ℤ) := fun h => hup φ hφ ⟨_, h, h2⟩
    have h4 := Finset.single_le_sum (f := fun ψ => (J ψ).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ψ)
    simp only [Set.mem_ofPred_eq] at h4 ⊢
    omega
  have : Finite V₀ := hfin
  -- finishing on this set in the killed region at the boundary
  have hrm : ∀ R ∈ V₀, ((oneCounter O).killedRegion B).rowMass Q.rows V₀ R = 1 := by
    rintro ⟨m, ψ⟩ ⟨hm, hψ, hpath⟩
    refine rowMass_eq_one_of_forall (Q.toKilledRegion B) V₀ fun p T hT hTV => ?_
    rw [killedRegion_mult_apply] at hT
    have hTB : T ∉ B := fun h => hT (if_pos h)
    rw [if_neg hTB] at hT
    obtain ⟨m', χ⟩ := T
    obtain ⟨p, rfl⟩ := (O.interiorEquiv hm ψ).surjective p
    rw [interiorEquiv_apply, mult_interiorProd_apply] at hT
    have hm' : O.nBd ≤ m' := not_lt.1 hTB
    have hχ : χ ∉ C := fun hχ => hTV ⟨hm', hχ, hpath.tail ⟨p, by
      simpa using hT⟩⟩
    have h1 := hout ψ hψ p _ hT hχ
    refine le_antisymm (rowMass_le_one (Q.toKilledRegion B) V₀ _)
      (le_trans ?_ (extinctionVector_apply_le_rowMass V₀ (Q.toKilledRegion B) _))
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm'
    rw [ProperLaw.toKilledRegion_rows, ← rowMass_eq_extinctionVector,
      rowMass_interior_eq hpos hQ, h1 i, sub_zero, ENNReal.ofReal_one]
  have hq := (extinctionVector_eq_one_on_iff_localRate (G := (oneCounter O).killedRegion B)
    (fun R => (hG R).killedRegion B) (Q := Q.toKilledRegion B) hpos V₀).2 ⟨hrm, fun R _ => by
      refine le_trans ?_ (hloc R)
      rw [localRate_eq, localRate_eq, ProperLaw.toKilledRegion_rows, meanMatrix_killedRegion]
      exact NonnegKernel.convergenceNorm_mono (NonnegKernel.taboo_le _ _) R⟩
  have h1 := hq (n + O.nBd, φ) ⟨Nat.le_add_left _ _, hφ, by
    simp only [Nat.cast_add, add_sub_cancel_right]; exact .refl⟩
  rw [ProperLaw.toKilledRegion_rows, ← rowMass_eq_extinctionVector, rowMass_interior_eq hpos hQ,
    ENNReal.ofReal_eq_one] at h1
  linarith

/-- **The finishing criterion of one-counter patterns with several rules per level**: finite index
set, productive pattern, strictly positive law-homogeneous law, no irreducibility. The law finishes
iff `ρ_loc ≤ 1` at every rule and, for the class `C` of every index with an up-cycle: some `f` has
`Σ_p Q(p) Σ_{ψ ∈ C} c_p(j, ψ) (j + f(ψ)) ≤ f(φ)` on `C` when every production over `C` has exactly
one reference in `C`; some `𝔷 ≥ 1` and `v > 0` have
`Σ_p Q(p) Σ_{ψ ∈ C} c_p(j, ψ) 𝔷^j v(ψ) ≤ v(φ)` on `C` otherwise. -/
theorem isFinishing_iff_localRate_and_classes (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) (hQ : O.IsLawHomogeneous Q) :
    (oneCounter O).IsFinishing Q.rows ↔
      (∀ R, (oneCounter O).localRate Q.rows R ≤ 1) ∧
        ∀ φ₀, HasUpCycle O.interiorMult φ₀ →
          (IsUnaryOn O.interiorMult (indexClass O.interiorMult φ₀) →
            ∃ f : Φ → ℝ, ∀ φ ∈ indexClass O.interiorMult φ₀, levelMean (O.interiorProb Q.rows)
              O.interiorMult (indexClass O.interiorMult φ₀) f φ ≤ f φ) ∧
          (¬ IsUnaryOn O.interiorMult (indexClass O.interiorMult φ₀) →
            ∃ z : ℝ, 1 ≤ z ∧ ∃ v : Φ → ℝ, (∀ φ, 0 < v φ) ∧
              ∀ φ ∈ indexClass O.interiorMult φ₀, expMean (O.interiorProb Q.rows)
                O.interiorMult (indexClass O.interiorMult φ₀) z v φ ≤ v φ) := by
  have hw0 := interiorProb_pos (O := O) hpos
  have hw1 := sum_interiorProb (O := O) Q
  have : Finite {R : ℕ × Φ | R.1 < O.nBd} := finite_setOf_fst_lt _
  rw [isFinishing_iff_rowMass_and_localRate hG hpos {R : ℕ × Φ | R.1 < O.nBd},
    ← forall_survivalLimit_eq_zero_iff_rowMass hpos hQ]
  constructor
  · rintro ⟨h0, hloc⟩
    have hfin := (isFinishing_iff_rowMass_and_localRate hG hpos {R : ℕ × Φ | R.1 < O.nBd}).2
      ⟨(forall_survivalLimit_eq_zero_iff_rowMass hpos hQ).1 h0, hloc⟩
    exact ⟨fun R => localRate_le_one_of_extinctionVector_eq_one hG hpos (congrFun hfin R),
      fun φ₀ hup => ⟨fun hC => exists_levelMean_le_of_survivalLimit_eq_zero hw0 hw1 hC
        fun n φ _ => h0 n φ, fun _ => exists_expMean_le_of_survivalLimit_eq_zero hw0 hw1 hup
        fun n φ _ => h0 n φ⟩⟩
  · rintro ⟨hloc, hcl⟩
    refine ⟨?_, fun R _ => hloc R⟩
    -- along the strict order of reach between indices
    let r : Φ → Φ → Prop := fun ψ φ =>
      IndexReach O.interiorMult φ ψ ∧ ¬ IndexReach O.interiorMult ψ φ
    have : IsTrans Φ r := ⟨fun a b c hab hbc => ⟨hbc.1.trans hab.1, fun h =>
      hab.2 (h.trans hbc.1)⟩⟩
    have : Std.Irrefl r := ⟨fun a h => h.2 h.1⟩
    suffices h : ∀ φ₀, ∀ φ ∈ indexClass O.interiorMult φ₀, ∀ n : ℤ,
        survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, φ) = 0 from
      fun n φ => h φ φ (mem_indexClass_self φ) n
    intro φ₀
    induction φ₀ using (Finite.wellFounded_of_trans_of_irrefl r).induction with
    | _ φ₀ ih =>
      have hout : ∀ φ ∈ indexClass O.interiorMult φ₀, ∀ (p : O.InteriorProduction φ) y,
          O.interiorMult φ p y ≠ 0 → y.2 ∉ indexClass O.interiorMult φ₀ →
          ∀ n, survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, y.2) = 0 :=
        fun φ hφ p y hy hyC => by
          have h1 := hφ.1.trans (indexReach_of_apply_ne_zero hy)
          exact ih y.2 ⟨h1, fun h2 => hyC ⟨h1, h2⟩⟩ y.2 (mem_indexClass_self _)
      have hlt : ∀ n, ∀ φ ∈ indexClass O.interiorMult φ₀,
          survivalLimit (O.interiorProb Q.rows) O.interiorMult (n, φ) < 1 := fun n φ _ =>
        survivalLimit_lt_one hG hpos hQ n φ
      intro φ hφ n
      by_cases hup : ∃ φ₁ ∈ indexClass O.interiorMult φ₀, HasUpCycle O.interiorMult φ₁
      swap
      · push Not at hup
        exact survivalLimit_eq_zero_of_not_hasUpCycle hG hpos hQ hloc hup hout n hφ
      obtain ⟨φ₁, hφ₁, hup⟩ := hup
      have hup₀ : HasUpCycle O.interiorMult φ₀ := by
        obtain ⟨J, hJ, h1⟩ := hup.exists_path (φ := φ₀) (ψ := φ₀) ⟨hφ₁.2, hφ₁.1⟩ ⟨hφ₁.2, hφ₁.1⟩ 1
        exact ⟨J, by omega, h1⟩
      by_cases hC : IsUnaryOn O.interiorMult (indexClass O.interiorMult φ₀)
      · exact (forall_survivalLimit_eq_zero_iff_exists_levelMean_le hw0 hw1 hC hlt hout).2
          ((hcl φ₀ hup₀).1 hC) n φ hφ
      · exact (forall_survivalLimit_eq_zero_iff_exists_expMean_le hw0 hw1 hup₀ hC hlt hout).2
          ((hcl φ₀ hup₀).2 hC) n φ hφ

end Finite

/-! ### One rule per level -/

section Unit

variable {O : OneCounterPattern.{u} Unit} {Q : (oneCounter O).ProperLaw}

theorem indexClass_unit : indexClass O.interiorMult () = Set.univ :=
  Set.eq_univ_of_forall fun _ => mem_indexClass_self _

theorem isUnaryOn_unit_iff :
    IsUnaryOn O.interiorMult (indexClass O.interiorMult ()) ↔ O.IsDegenerateInterior := by
  classical
  rw [indexClass_unit]
  simp only [IsUnaryOn, IsDegenerateInterior, Set.mem_univ, forall_const, Finset.filter_true,
    Finsupp.degree_apply]

/-- With one rule per level, there is an up-cycle iff some interior reference goes up. -/
theorem hasUpCycle_unit_iff :
    HasUpCycle O.interiorMult () ↔ ∃ p y, O.interiorMult () p y ≠ 0 ∧ 0 < y.1 := by
  constructor
  · rintro ⟨J, hJ, hpath⟩
    by_contra hno
    push Not at hno
    have h : ∀ b : ℤ × Unit, Relation.ReflTransGen (Step O.interiorMult) (0, ()) b → b.1 ≤ 0 :=
      fun b hb => by
        induction hb with
        | refl => exact le_rfl
        | @tail a b _ hab ih =>
          obtain ⟨p, hp⟩ := hab
          have := hno p _ hp
          simp only at this
          omega
    exact absurd (h _ hpath) (not_le.2 hJ)
  · rintro ⟨p, ⟨j, ⟨⟩⟩, hp, hj⟩
    exact ⟨j, hj, .single ⟨p, by simpa using hp⟩⟩

theorem expMean_unit (Q : (oneCounter O).ProperLaw) (z : ℝ) (v : Unit → ℝ) :
    expMean (O.interiorProb Q.rows) O.interiorMult (indexClass O.interiorMult ()) z v () =
      O.interiorMean Q.rows () z * v () := by
  classical
  simp only [expMean, indexClass_unit, Set.mem_univ, Finset.filter_true, interiorMean,
    shiftPolynomial, interiorProb, Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- **The finishing criterion at one rule per level, with no irreducibility**: productive pattern,
strictly positive law-homogeneous law. The law finishes iff `ρ_loc ≤ 1` at every rule and, when some
interior reference goes up, `mp′(1) ≤ 0` at a degenerate interior and `mp(𝔷) ≤ 1` for some `𝔷 ≥ 1`
at a nondegenerate one. -/
theorem isFinishing_iff_localRate_and_drift_or_mean (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) (hQ : O.IsLawHomogeneous Q) :
    (oneCounter O).IsFinishing Q.rows ↔
      (∀ R, (oneCounter O).localRate Q.rows R ≤ 1) ∧
        ((∃ p y, O.interiorMult () p y ≠ 0 ∧ 0 < y.1) →
          (O.IsDegenerateInterior → O.interiorDrift Q.rows () ≤ 0) ∧
          (¬ O.IsDegenerateInterior → ∃ z : ℝ, 1 ≤ z ∧ O.interiorMean Q.rows () z ≤ 1)) := by
  classical
  rw [isFinishing_iff_localRate_and_classes hG hpos hQ]
  refine and_congr_right fun _ => ?_
  refine (Unique.forall_iff (α := Unit)).trans ?_
  simp only [PUnit.default_eq_unit]
  rw [hasUpCycle_unit_iff, isUnaryOn_unit_iff]
  refine imp_congr_right fun _ => and_congr (forall_congr' fun hdeg => ?_)
    (forall_congr' fun _ => ?_)
  · have h : ∀ f : Unit → ℝ, levelMean (O.interiorProb Q.rows) O.interiorMult
        (indexClass O.interiorMult ()) f () = O.interiorDrift Q.rows () + f () := fun f => by
      have h1 : ∀ p, ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) = 1 :=
        fun p => by exact_mod_cast hdeg () p
      have h2 : ∀ p, ∑ y ∈ (O.interiorMult () p).support,
          (O.interiorMult () p y : ℝ) * f y.2 = f () := fun p =>
        (Finset.sum_mul _ _ (f ())).symm.trans (by rw [h1 p, one_mul])
      simp only [levelMean, indexClass_unit, Set.mem_univ, Finset.filter_true, interiorDrift,
        mul_add, Finset.sum_add_distrib, h2]
      rw [← Finset.sum_mul, sum_interiorProb, one_mul]
      rfl
    constructor
    · rintro ⟨f, hf⟩
      have := hf () (mem_indexClass_self _)
      rw [h] at this
      linarith
    · exact fun hd => ⟨0, fun _ _ => by rw [h]; linarith⟩
  · refine exists_congr fun z => and_congr_right fun _ => ⟨?_, fun hz => ⟨fun _ => 1,
      fun _ => one_pos, fun _ _ => by rw [expMean_unit, mul_one]; exact hz⟩⟩
    rintro ⟨v, hv, h1⟩
    have h2 := h1 () (mem_indexClass_self _)
    rw [expMean_unit] at h2
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (hv ())

end Unit

end OneCounterPattern

end PricedGrammars

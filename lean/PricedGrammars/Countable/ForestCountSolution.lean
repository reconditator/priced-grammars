/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountDeterminant
public import PricedGrammars.Countable.ForestCounts
import PricedGrammars.Classical.Data.FinsuppList

/-!
# The count system of a forest and one of its trees

Over the forests of derivations with given roots and given production counts, each forest taken with
its mass, this module computes means that the least solution of the count system of the counts
gives. The mass of all the forests is a product of factorials and row values times the determinant
of the count system. The charge of the tree from a root has the least solution there for its mean,
and when a tree is taken off, the least solution of the rest is on average at most that of the
whole.

## Main definitions

* `CountableSkeleton.orderMass` — the mass of the orders of the uses.

## Main results

* `CountableSkeleton.coeff_forestSeries_eq` — the mass of the forests with given counts, for a count
  vector that conserves the roots.
* `CountableSkeleton.coeff_forestSeries_mul_weighted_le` — taking trees off does not raise the
  least solution on average.
* `CountableSkeleton.coeff_weighted_charge_countSeries_mul` — the mean charge of one tree is the
  least solution at its root, for a row function with finite values.
* `CountableSkeleton.coeff_forestSeries_mul_weighted_eq` — when trees are taken off, the least
  solution keeps its mean at a rule that stays a root, for a row function with finite values.

## Modeling decisions

* The means are not normalized: each identity carries the mass of the forests as a factor.
* The masses are those of any row function; it need not be a law. The mean charge of one tree and
  the equality at a root ask that its values are finite.

## Scope

* The counts are integers and finitely many; nothing is stated about weighted corpora.

## Tags

count system, forest, determinant, solved charge, power series
-/

@[expose] public section

noncomputable section

open MvPowerSeries Finset
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open IntegerCounts

open ENNReal (weightedSeries coeff_weightedSeries)

section Mass

variable (Q : ∀ R, G.Production R → ℝ≥0∞)

/-! ### The mass of the forests with given counts -/

/-- **The mass of the orders of the uses** on a set `F` of rules: the product of the row values of
the uses, times the number of orders in which the visits of each rule can use its productions. A
rule outside `F` that is visited has no factorial of its visits in the product. -/
def orderMass (F : Finset V) (N : G.IntegerCounts) : ℝ≥0∞ :=
  (∏ T ∈ F, ((N.visits T).factorial : ℝ≥0∞)) *
    N.prod fun q k => Q q.1 q.2 ^ k * ((k.factorial : ℕ) : ℝ≥0∞)⁻¹

/-- Taking off one use of a used production `p` of a rule `R` in `F`: the uses of `p` times the mass
of the orders are the visits of `R` times the row value of `p` times the mass of the orders that are
left. -/
theorem natCast_mul_orderMass {F : Finset V} {N : G.IntegerCounts} {R : V} (hR : R ∈ F)
    {p : G.Production R} (hp : N ⟨R, p⟩ ≠ 0) :
    (N ⟨R, p⟩ : ℝ≥0∞) * orderMass Q F N =
      N.visits R * (Q R p * orderMass Q F (N - oneUse p)) := by
  classical
  set M := N - oneUse p with hM
  have hN : N = M + oneUse p := (sub_single_add_single hp).symm
  have hv : ∀ T, N.visits T = M.visits T + visits (oneUse p) T := fun T => by
    rw [← visits_add, ← hN]
  have hprod : ∏ T ∈ F, ((N.visits T).factorial : ℝ≥0∞) =
      N.visits R * ∏ T ∈ F, ((M.visits T).factorial : ℝ≥0∞) := by
    rw [← Finset.mul_prod_erase F _ hR, ← Finset.mul_prod_erase F _ hR, ← mul_assoc]
    congr 1
    · rw [hv R, visits_single_self, Nat.factorial_succ, Nat.cast_mul]
    · refine Finset.prod_congr rfl fun T hT => ?_
      rw [hv T, visits_single_of_ne (Finset.ne_of_mem_erase hT), add_zero]
  have hg : ∀ q : Σ T, G.Production T,
      Q q.1 q.2 ^ 0 * ((Nat.factorial 0 : ℕ) : ℝ≥0∞)⁻¹ = 1 := fun q => by simp
  have hNq : N ⟨R, p⟩ = M ⟨R, p⟩ + 1 := by
    conv_lhs => rw [hN]
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
  have herase : N.erase ⟨R, p⟩ = M.erase ⟨R, p⟩ := by
    ext q
    by_cases hq : q = ⟨R, p⟩
    · subst hq
      simp
    · rw [Finsupp.erase_ne hq, Finsupp.erase_ne hq, hN, Finsupp.add_apply,
        Finsupp.single_eq_of_ne hq, add_zero]
  have hk : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ≥0∞) * (Q R p ^ (k + 1) * (((k + 1).factorial : ℕ) : ℝ≥0∞)⁻¹) =
      Q R p * (Q R p ^ k * ((k.factorial : ℕ) : ℝ≥0∞)⁻¹) := fun k => by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)), pow_succ]
    calc ((k + 1 : ℕ) : ℝ≥0∞) * (Q R p ^ k * Q R p *
          (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((k.factorial : ℕ) : ℝ≥0∞)⁻¹))
        = (((k + 1 : ℕ) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) *
            (Q R p * (Q R p ^ k * ((k.factorial : ℕ) : ℝ≥0∞)⁻¹)) := by ring
      _ = _ := by
        rw [ENNReal.mul_inv_cancel (by exact_mod_cast Nat.succ_ne_zero k)
          (ENNReal.natCast_ne_top _), one_mul]
  rw [orderMass, orderMass, hprod, ← Finsupp.mul_prod_erase' N ⟨R, p⟩ _ hg,
    ← Finsupp.mul_prod_erase' M ⟨R, p⟩ _ hg, herase, hNq]
  have h := hk (M ⟨R, p⟩)
  set P := ∏ T ∈ F, ((M.visits T).factorial : ℝ≥0∞)
  set E := (M.erase ⟨R, p⟩).prod fun q k => Q q.1 q.2 ^ k * ((k.factorial : ℕ) : ℝ≥0∞)⁻¹
  calc ((M ⟨R, p⟩ + 1 : ℕ) : ℝ≥0∞) * (N.visits R * P * (Q R p ^ (M ⟨R, p⟩ + 1) *
        (((M ⟨R, p⟩ + 1).factorial : ℕ) : ℝ≥0∞)⁻¹ * E))
      = N.visits R * P * E * (((M ⟨R, p⟩ + 1 : ℕ) : ℝ≥0∞) * (Q R p ^ (M ⟨R, p⟩ + 1) *
        (((M ⟨R, p⟩ + 1).factorial : ℕ) : ℝ≥0∞)⁻¹)) := by ring
    _ = _ := by rw [h]; ring

/-- For a rule `R` in `F` and a function `f` of the counts that is nonnegative at the counts below:
the visits of `R` times the sum, over the productions `p` of `R` used in `N`, of the row value of
`p` times the mass of the orders with one use of `p` taken off times `f` there, is the mass of the
orders of `N` times the sum over these `p` of the uses of `p` times `f` with one use of `p` taken
off. -/
theorem visits_mul_sum_orderMass {F : Finset V} {N : G.IntegerCounts} {R : V} (hR : R ∈ F)
    {f : G.IntegerCounts → ℝ} (hf : ∀ p, N ⟨R, p⟩ ≠ 0 → 0 ≤ f (N - oneUse p)) :
    (N.visits R : ℝ≥0∞) * ∑ p ∈ (N.split R).support,
        Q R p * (orderMass Q F (N - oneUse p) * ENNReal.ofReal (f (N - oneUse p))) =
      orderMass Q F N * ENNReal.ofReal
        (∑ p ∈ (N.split R).support, (N ⟨R, p⟩ : ℝ) * f (N - oneUse p)) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun p hp =>
    mul_nonneg (Nat.cast_nonneg _) (hf p (mem_support_split.1 hp)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h := natCast_mul_orderMass Q hR (mem_support_split.1 hp)
  calc (N.visits R : ℝ≥0∞) * (Q R p * (orderMass Q F (N - oneUse p) *
        ENNReal.ofReal (f (N - oneUse p))))
      = N.visits R * (Q R p * orderMass Q F (N - oneUse p)) *
          ENNReal.ofReal (f (N - oneUse p)) := by ring
    _ = _ := by rw [← h]; ring

/-- **The mass of the forests with given counts**: for a count vector that conserves the roots `ρ`,
and a finite set `F` of rules that holds the visited ones, the mass of the forests with roots `ρ`
and these counts is the mass of the orders of the uses times the determinant of the count system on
`F`. -/
theorem coeff_forestSeries_eq {F : Finset V} (N : G.IntegerCounts) (ρ : V →₀ ℕ)
    (h : N.ConservesRoots ρ) (hF : ∀ T, N.visits T ≠ 0 → T ∈ F) :
    coeff N (forestSeries Q ρ) = orderMass Q F N * ENNReal.ofReal (N.countDet F) := by
  classical
  induction hn : N.degree using Nat.strong_induction_on generalizing N ρ with
  | _ n ih =>
    by_cases hρ : ρ = 0
    · subst hρ
      rw [forestSeries_zero, coeff_one]
      split_ifs with hN
      · subst hN
        simp [orderMass, countDet_zero, visits, split_zero]
      · rw [countDet_eq_zero_of_no_roots h hF hN, ENNReal.ofReal_zero, mul_zero]
    · obtain ⟨R, ρ', rfl⟩ := Finsupp.exists_eq_single_add hρ
      have hR : R ∈ F := hF R h.visits_ne_zero
      have hv0 : (N.visits R : ℝ≥0∞) ≠ 0 := by exact_mod_cast h.visits_ne_zero
      have hstep : ∀ p ∈ (N.split R).support,
          Q R p * coeff (N - oneUse p) (forestSeries Q (G.mult R p + ρ')) =
            Q R p * (orderMass Q F (N - oneUse p) *
              ENNReal.ofReal ((N - oneUse p).countDet F)) := fun p hp => by
        rw [mem_support_split] at hp
        rw [ih _ (hn ▸ degree_sub_single_lt hp) _ _ (h.sub_single hp)
          (fun T hT => hF T (visits_sub_single_ne_zero hp hT)) rfl]
      rw [coeff_forestSeries_single_add, Finset.sum_congr rfl hstep,
        ← ENNReal.mul_right_inj hv0 (ENNReal.natCast_ne_top _),
        visits_mul_sum_orderMass Q hR (f := fun M => M.countDet F) fun p hp =>
          countDet_nonneg (h.sub_single hp) fun T hT => hF T (visits_sub_single_ne_zero hp hT),
        sum_mul_countDet_sub_single h hR, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
      ring

/-- A count vector carried by some forest with roots `ρ` conserves the roots and is anchored at
them. -/
theorem conservesRoots_and_isAnchored_of_coeff_ne_zero (N : G.IntegerCounts) (ρ : V →₀ ℕ)
    (h : coeff N (forestSeries Q ρ) ≠ 0) :
    N.ConservesRoots ρ ∧ G.IsAnchored N.toCounts fun S => (ρ S : ℝ≥0∞) := by
  classical
  induction hn : N.degree using Nat.strong_induction_on generalizing N ρ with
  | _ n ih =>
    by_cases hρ : ρ = 0
    · subst hρ
      rw [forestSeries_zero, coeff_one] at h
      have hN : N = 0 := by
        by_contra hN
        exact h (if_neg hN)
      subst hN
      refine ⟨fun S => by simp [visits, inflow, split_zero], fun R hR => absurd ?_ hR⟩
      rw [ruleMass_toCounts]
      simp [visits, split_zero]
    · obtain ⟨R, ρ', rfl⟩ := Finsupp.exists_eq_single_add hρ
      rw [coeff_forestSeries_single_add] at h
      obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [mem_support_split] at hp
      obtain ⟨hc, ha⟩ := ih _ (hn ▸ degree_sub_single_lt hp) _ _ (right_ne_zero_of_mul hne) rfl
      have hN := sub_single_add_single hp
      refine ⟨fun S => ?_, fun T hT => ?_⟩
      · have hS := hc S
        have h1 := visits_add (N - oneUse p) (oneUse p) S
        have h2 := inflow_add (N - oneUse p) (oneUse p) S
        rw [hN] at h1 h2
        rw [inflow_single] at h2
        rw [Finsupp.add_apply] at hS ⊢
        by_cases hSR : S = R
        · subst hSR
          rw [visits_single_self] at h1
          rw [Finsupp.single_eq_same]
          omega
        · rw [visits_single_of_ne hSR] at h1
          rw [Finsupp.single_eq_of_ne hSR]
          omega
      · have hmono : ∀ A B, G.UsedRefs (N - oneUse p).toCounts A B → G.UsedRefs N.toCounts A B := by
          rintro A B ⟨q, hq, hb⟩
          refine ⟨q, fun h0 => hq ?_, hb⟩
          simp only [toCounts, Nat.cast_eq_zero] at h0 ⊢
          rw [Finsupp.tsub_apply, h0, Nat.zero_sub]
        have hroot : ((Finsupp.single R 1 + ρ' : V →₀ ℕ) R : ℝ≥0∞) ≠ 0 := by
          rw [Finsupp.add_apply, Finsupp.single_eq_same]
          exact_mod_cast (by omega : 1 + ρ' R ≠ 0)
        by_cases hTR : T = R
        · subst hTR
          exact ⟨T, hroot, Relation.ReflTransGen.refl⟩
        · have hT' : G.ruleMass (N - oneUse p).toCounts T ≠ 0 := by
            rw [ruleMass_toCounts] at hT ⊢
            have h1 := visits_add (N - oneUse p) (oneUse p) T
            rw [hN, visits_single_of_ne hTR, add_zero] at h1
            rwa [← h1]
          obtain ⟨U, hU, hUT⟩ := ha T hT'
          have hUT' := Relation.ReflTransGen.mono hmono U T hUT
          by_cases hUρ : ρ' U = 0
          · refine ⟨R, hroot, Relation.ReflTransGen.head ⟨p, ?_, fun h0 => hU ?_⟩ hUT'⟩
            · simpa [toCounts] using hp
            · change ((G.mult R p + ρ') U : ℝ≥0∞) = 0
              rw [Finsupp.add_apply, h0, hUρ, Nat.cast_zero]
          · refine ⟨U, ?_, hUT'⟩
            change ((Finsupp.single R 1 + ρ' : V →₀ ℕ) U : ℝ≥0∞) ≠ 0
            rw [Finsupp.add_apply]
            exact_mod_cast (by omega : (Finsupp.single R 1 : V →₀ ℕ) U + ρ' U ≠ 0)

end Mass

/-! ### The least solution when a tree is taken off -/

section Solution

variable (Q : ∀ R, G.Production R → ℝ≥0∞) (γ : ∀ R, G.Production R → ℝ≥0)

/-- The least solution times the mass of the forests is the mass of the orders times Cramer's
numerator, at counts carried by a forest, at a rule of a set `F` of rules that holds the visited
ones. -/
theorem countSystemSolution_mul_coeff_forestSeries {F : Finset V} {N : G.IntegerCounts}
    {ρ : V →₀ ℕ} (h : coeff N (forestSeries Q ρ) ≠ 0) (hF : ∀ T, N.visits T ≠ 0 → T ∈ F)
    (R₀ : F) :
    G.countSystemSolution γ N.toCounts R₀ * coeff N (forestSeries Q ρ) =
      orderMass Q F N * ENNReal.ofReal (N.countNumerator F γ R₀) := by
  obtain ⟨hc, ha⟩ := conservesRoots_and_isAnchored_of_coeff_ne_zero Q N ρ h
  rw [coeff_forestSeries_eq Q N ρ hc hF, ← countDet_mul_countSystemSolution γ hc ha hF R₀,
    ENNReal.ofReal_mul (countDet_nonneg hc hF),
    ENNReal.ofReal_toReal (countSystemSolution_toCounts_ne_top γ hc ha R₀)]
  ring

/-- **Exposing one root does not raise the least solution on average**: over the forests with
roots `R` and `ρ` and counts `N`, the least solution of the counts without the root node of the
tree from `R` is on average at most that of `N`, at every rule. -/
theorem sum_mul_countSystemSolution_mul_coeff_le (N : G.IntegerCounts) (R : V) (ρ : V →₀ ℕ)
    (R₀ : V) :
    ∑ p ∈ (N.split R).support, Q R p * (G.countSystemSolution γ (N - oneUse p).toCounts R₀ *
        coeff (N - oneUse p) (forestSeries Q (G.mult R p + ρ))) ≤
      G.countSystemSolution γ N.toCounts R₀ *
        coeff N (forestSeries Q (Finsupp.single R 1 + ρ)) := by
  classical
  by_cases h0 : coeff N (forestSeries Q (Finsupp.single R 1 + ρ)) = 0
  · have hz := h0
    rw [coeff_forestSeries_single_add, Finset.sum_eq_zero_iff] at hz
    rw [h0, mul_zero, Finset.sum_eq_zero fun p hp => ?_]
    rw [mul_left_comm, hz p hp, mul_zero]
  obtain ⟨hc, -⟩ := conservesRoots_and_isAnchored_of_coeff_ne_zero Q N _ h0
  set F : Finset V := insert R₀ N.splitSupport with hFdef
  have hF : ∀ T, N.visits T ≠ 0 → T ∈ F := fun T hT => Finset.mem_insert_of_mem
    ((Finsupp.mem_splitSupport_iff_nonzero N T).2 fun h => hT (by rw [visits, h]; rfl))
  have hR : R ∈ F := hF R hc.visits_ne_zero
  have hR₀ : R₀ ∈ F := Finset.mem_insert_self _ _
  have hv0 : (N.visits R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.visits_ne_zero
  have hF' : ∀ p, N ⟨R, p⟩ ≠ 0 → ∀ T, (N - oneUse p).visits T ≠ 0 → T ∈ F := fun p hp T hT =>
    hF T (visits_sub_single_ne_zero hp hT)
  calc ∑ p ∈ (N.split R).support, Q R p * (G.countSystemSolution γ (N - oneUse p).toCounts R₀ *
        coeff (N - oneUse p) (forestSeries Q (G.mult R p + ρ)))
      ≤ ∑ p ∈ (N.split R).support, Q R p * (orderMass Q F (N - oneUse p) *
          ENNReal.ofReal ((N - oneUse p).countNumerator F γ ⟨R₀, hR₀⟩)) := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_right ?_ _
        rw [mem_support_split] at hp
        by_cases h1 : coeff (N - oneUse p) (forestSeries Q (G.mult R p + ρ)) = 0
        · rw [h1, mul_zero]
          exact zero_le
        · exact (countSystemSolution_mul_coeff_forestSeries Q γ h1 (hF' p hp) ⟨R₀, hR₀⟩).le
    _ ≤ orderMass Q F N * ENNReal.ofReal (N.countNumerator F γ ⟨R₀, hR₀⟩) := by
        rw [← ENNReal.mul_le_mul_iff_right hv0 (ENNReal.natCast_ne_top _),
          visits_mul_sum_orderMass Q hR (f := fun M => M.countNumerator F γ ⟨R₀, hR₀⟩) fun p hp =>
            countNumerator_nonneg γ (hc.sub_single hp) (hF' p hp) _, mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (sum_mul_countNumerator_sub_single_le γ hc hF _)
    _ = _ := (countSystemSolution_mul_coeff_forestSeries Q γ h0 hF ⟨R₀, hR₀⟩).symm

/-- **Taking trees off a forest does not raise the least solution on average**: over the forests
with roots `ρ₁` and `ρ₂` and counts `N` in all, the least solution of the count system of the trees
from `ρ₂` alone is on average at most the least solution at `N`, at every rule. -/
theorem coeff_forestSeries_mul_weighted_le (N : G.IntegerCounts) (ρ₁ ρ₂ : V →₀ ℕ) (R₀ : V) :
    coeff N (forestSeries Q ρ₁ * weightedSeries
        (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) R₀) (forestSeries Q ρ₂)) ≤
      G.countSystemSolution γ N.toCounts R₀ * coeff N (forestSeries Q (ρ₁ + ρ₂)) := by
  classical
  induction hn : N.degree using Nat.strong_induction_on generalizing N ρ₁ with
  | _ n ih =>
    by_cases hρ : ρ₁ = 0
    · subst hρ
      rw [forestSeries_zero, one_mul, zero_add, coeff_weightedSeries]
    · obtain ⟨R, ρ', rfl⟩ := Finsupp.exists_eq_single_add hρ
      rw [forestSeries_single_add, mul_assoc, coeff_countSeries_mul, add_assoc]
      refine le_trans (Finset.sum_le_sum fun p hp => mul_le_mul_right ?_ _)
        (sum_mul_countSystemSolution_mul_coeff_le Q γ N R (ρ' + ρ₂) R₀)
      rw [mem_support_split] at hp
      rw [← mul_assoc, ← forestSeries_add, ← add_assoc]
      exact ih _ (hn ▸ degree_sub_single_lt hp) _ _ rfl

/-! ### The charge of one tree -/

/-- **The roots times the least solution give the charge**, at counts carried by a forest: the
least solution of the count system, summed over the roots, is the charge of the count vector. -/
theorem sum_roots_mul_countSystemSolution {N : G.IntegerCounts} {ρ : V →₀ ℕ}
    (h : coeff N (forestSeries Q ρ) ≠ 0) :
    ρ.sum (fun S k => (k : ℝ≥0∞) * G.countSystemSolution γ N.toCounts S) = N.charge γ := by
  classical
  obtain ⟨hc, ha⟩ := conservesRoots_and_isAnchored_of_coeff_ne_zero Q N ρ h
  set x := G.countSystemSolution γ N.toCounts with hx
  have hxfin : ∀ S, x S ≠ ⊤ := countSystemSolution_toCounts_ne_top γ hc ha
  have hfin : ∀ S, G.ruleMass N.toCounts S ≠ ⊤ := fun S => by
    rw [ruleMass_toCounts]
    exact ENNReal.natCast_ne_top _
  have hflow := hc.conservesFlow
  have hpair := tsum_ruleMass_mul_countKernel_smul hfin x
  have hleft : ∑' S, G.ruleMass N.toCounts S * x S =
      ρ.sum (fun S k => (k : ℝ≥0∞) * x S) + ∑' S, G.countInflow N.toCounts S * x S := by
    rw [tsum_congr fun S => by rw [hflow S, add_mul], ENNReal.tsum_add]
    congr 1
    exact tsum_eq_sum fun S hS => by
      change (ρ S : ℝ≥0∞) * x S = 0
      rw [Finsupp.notMem_support_iff.1 hS, Nat.cast_zero, zero_mul]
  have hright : ∑' S, G.ruleMass N.toCounts S * x S =
      N.charge γ + ∑' S, G.countInflow N.toCounts S * x S := by
    rw [← hpair, IntegerCounts.charge, ← tsum_tsum_toCounts_mul N fun R p => (γ R p : ℝ≥0∞),
      ← ENNReal.tsum_add]
    refine tsum_congr fun S => ?_
    conv_lhs => rw [hx, countSystemSolution, expectedCharge_eq, Pi.add_apply, mul_add]
    congr 1
    rw [chargePerNode_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by rw [← mul_assoc, ruleMass_mul_countFreq (hfin S)]
  have hin : ∑' S, G.countInflow N.toCounts S * x S ≠ ⊤ := by
    rw [tsum_eq_sum (s := N.splitSupport) fun S hS => ?_]
    · refine ENNReal.sum_ne_top.2 fun S _ => ENNReal.mul_ne_top ?_ (hxfin S)
      rw [countInflow_toCounts]
      exact ENNReal.natCast_ne_top _
    · have h0 : N.split S = 0 := by
        by_contra hne
        exact hS ((Finsupp.mem_splitSupport_iff_nonzero N S).2 hne)
      rw [hx, countSystemSolution_eq_zero, mul_zero]
      rw [ruleMass_toCounts, visits, h0, Finsupp.sum_zero_index, Nat.cast_zero]
  exact (ENNReal.add_left_inj hin).1 (hleft.symm.trans hright)

/-- **The charge of a product of series**: the charge of the counts is shared between the two
factors. -/
theorem coeff_weighted_charge_mul_add (φ ψ : MvPowerSeries (Σ R, G.Production R) ℝ≥0∞)
    (N : G.IntegerCounts) :
    coeff N (weightedSeries (IntegerCounts.charge γ) φ * ψ) +
        coeff N (φ * weightedSeries (IntegerCounts.charge γ) ψ) = N.charge γ * coeff N (φ * ψ) := by
  classical
  rw [coeff_mul, coeff_mul, coeff_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [coeff_weightedSeries, coeff_weightedSeries, ← Finset.mem_antidiagonal.1 hx,
    IntegerCounts.charge_add]
  ring

/-- The charge of a forest is the sum over its roots of the least solution, as series. -/
theorem weighted_charge_forestSeries (ρ : V →₀ ℕ) :
    weightedSeries (IntegerCounts.charge γ) (forestSeries Q ρ) =
      ∑ S ∈ ρ.support, (ρ S : ℝ≥0∞) • weightedSeries
        (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) S) (forestSeries Q ρ) := by
  ext M
  rw [map_sum, coeff_weightedSeries]
  by_cases h : coeff M (forestSeries Q ρ) = 0
  · simp [coeff_weightedSeries, h]
  · rw [← sum_roots_mul_countSystemSolution Q γ h, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by
      rw [map_smul, coeff_weightedSeries, smul_eq_mul, mul_assoc]

variable {Q} (hQ : ∀ R p, Q R p ≠ ⊤)
include hQ

/-- The mass of the forests with given counts is finite, for a row function with finite values. -/
theorem coeff_forestSeries_ne_top (N : G.IntegerCounts) (ρ : V →₀ ℕ) :
    coeff N (forestSeries Q ρ) ≠ ⊤ := by
  classical
  by_cases h : coeff N (forestSeries Q ρ) = 0
  · rw [h]
    exact ENNReal.zero_ne_top
  obtain ⟨hc, -⟩ := conservesRoots_and_isAnchored_of_coeff_ne_zero Q N ρ h
  rw [coeff_forestSeries_eq Q (F := N.splitSupport) N ρ hc fun T hT =>
    (Finsupp.mem_splitSupport_iff_nonzero N T).2 fun h0 => hT (by rw [visits, h0]; rfl)]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.prod_ne_top fun T _ => ENNReal.natCast_ne_top _)
    (ENNReal.prod_ne_top fun q _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top (hQ _ _)) ?_))
    ENNReal.ofReal_ne_top
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.factorial_ne_zero _)

/-- The least solution at `R`, times the mass of the forests, is at most the charge of the tree from
`R` summed over the forests against their masses. The row function has finite values. -/
theorem countSystemSolution_mul_coeff_le (N : G.IntegerCounts) (R : V) (ρ : V →₀ ℕ) :
    G.countSystemSolution γ N.toCounts R * coeff N (forestSeries Q (Finsupp.single R 1 + ρ)) ≤
      coeff N (weightedSeries (IntegerCounts.charge γ) (countSeries Q R) * forestSeries Q ρ) := by
  classical
  set c := coeff N (forestSeries Q (Finsupp.single R 1 + ρ)) with hcdef
  by_cases h : c = 0
  · rw [h, mul_zero]
    exact zero_le
  obtain ⟨hc, ha⟩ := conservesRoots_and_isAnchored_of_coeff_ne_zero Q N _ h
  have hxfin := countSystemSolution_toCounts_ne_top γ hc ha
  set A := ∑ S ∈ ρ.support, (ρ S : ℝ≥0∞) * (G.countSystemSolution γ N.toCounts S * c) with hA
  have htop : A ≠ ⊤ := ENNReal.sum_ne_top.2 fun S _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (hxfin S) (coeff_forestSeries_ne_top hQ N _))
  have h1 := coeff_weighted_charge_mul_add γ (countSeries Q R) (forestSeries Q ρ) N
  rw [← forestSeries_single_add, ← hcdef] at h1
  have h2 : coeff N (countSeries Q R * weightedSeries (IntegerCounts.charge γ)
      (forestSeries Q ρ)) ≤ A := by
    rw [weighted_charge_forestSeries, Finset.mul_sum, map_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    refine mul_le_mul_right ?_ _
    have := coeff_forestSeries_mul_weighted_le Q γ N (Finsupp.single R 1) ρ S
    rwa [forestSeries_single, pow_one] at this
  have h3 : N.charge γ * c = G.countSystemSolution γ N.toCounts R * c + A := by
    rw [← sum_roots_mul_countSystemSolution Q γ h, Finsupp.sum_add_index'
      (fun _ => by simp) fun _ _ _ => by push_cast; ring,
      Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, add_mul, hA, Finsupp.sum,
      Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun S _ => mul_assoc _ _ _
  refine (ENNReal.add_le_add_iff_right htop).1 ?_
  rw [← h3, ← h1]
  exact add_le_add le_rfl h2

/-- The least solution summed over the roots `ρ`, times the mass of the forests with roots `σ` and
`ρ`, is at most the charge of the trees from `ρ` summed over these forests against their masses. The
row function has finite values. -/
theorem sum_roots_mul_le_coeff_mul_weighted_charge (N : G.IntegerCounts) (σ ρ : V →₀ ℕ) :
    ρ.sum (fun S k => (k : ℝ≥0∞) * G.countSystemSolution γ N.toCounts S) *
        coeff N (forestSeries Q (σ + ρ)) ≤
      coeff N (forestSeries Q σ * weightedSeries (IntegerCounts.charge γ) (forestSeries Q ρ)) := by
  classical
  induction hn : ρ.degree generalizing σ ρ with
  | zero =>
    have h0 : ρ = 0 := (Finsupp.degree_eq_zero_iff ρ).1 hn
    subst h0
    simp
  | succ n ih =>
    obtain ⟨R, ρ', rfl⟩ := Finsupp.exists_eq_single_add (ρ := ρ) (by rintro rfl; simp at hn)
    have hn' : ρ'.degree = n := by
      rw [map_add, Finsupp.degree_single] at hn
      omega
    have hsplit : forestSeries Q σ * weightedSeries (IntegerCounts.charge γ)
        (forestSeries Q (Finsupp.single R 1 + ρ')) =
        weightedSeries (IntegerCounts.charge γ) (countSeries Q R) * forestSeries Q (σ + ρ') +
          forestSeries Q (σ + Finsupp.single R 1) *
            weightedSeries (IntegerCounts.charge γ) (forestSeries Q ρ') := by
      have hd : weightedSeries (IntegerCounts.charge γ)
          (forestSeries Q (Finsupp.single R 1 + ρ')) =
          weightedSeries (IntegerCounts.charge γ) (countSeries Q R) * forestSeries Q ρ' +
            countSeries Q R * weightedSeries (IntegerCounts.charge γ) (forestSeries Q ρ') := by
        ext M
        rw [map_add, coeff_weighted_charge_mul_add, ← forestSeries_single_add]
        rfl
      rw [hd, forestSeries_add, forestSeries_add, forestSeries_single, pow_one]
      ring
    rw [hsplit, map_add, Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by
      push_cast; ring, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, add_mul]
    refine add_le_add ?_ ?_
    · have h := countSystemSolution_mul_coeff_le γ hQ N R (σ + ρ')
      rwa [add_left_comm] at h
    · have h := ih (σ + Finsupp.single R 1) ρ' hn'
      rwa [add_assoc] at h

/-- **The mean charge of one tree of a forest is the least solution at its root**: over the forests
with roots `R` and `ρ` and counts `N`, the accumulated charge of the tree from `R` has the mean
`x(R)`, with `x` the least solution of the count system of `N`. The row function has finite
values. -/
theorem coeff_weighted_charge_countSeries_mul (N : G.IntegerCounts) (R : V) (ρ : V →₀ ℕ) :
    coeff N (weightedSeries (IntegerCounts.charge γ) (countSeries Q R) * forestSeries Q ρ) =
      G.countSystemSolution γ N.toCounts R *
        coeff N (forestSeries Q (Finsupp.single R 1 + ρ)) := by
  classical
  refine le_antisymm ?_ (countSystemSolution_mul_coeff_le γ hQ N R ρ)
  set c := coeff N (forestSeries Q (Finsupp.single R 1 + ρ)) with hcdef
  have h1 := coeff_weighted_charge_mul_add γ (countSeries Q R) (forestSeries Q ρ) N
  rw [← forestSeries_single_add, ← hcdef] at h1
  by_cases h : c = 0
  · rw [h, mul_zero, add_eq_zero] at h1
    rw [h1.1]
    exact zero_le
  obtain ⟨hc, ha⟩ := conservesRoots_and_isAnchored_of_coeff_ne_zero Q N _ h
  have hxfin := countSystemSolution_toCounts_ne_top γ hc ha
  set A := ρ.sum (fun S k => (k : ℝ≥0∞) * G.countSystemSolution γ N.toCounts S) * c with hA
  have htop : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun S _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hxfin S)) (coeff_forestSeries_ne_top hQ N _)
  have h2 := sum_roots_mul_le_coeff_mul_weighted_charge γ hQ N (Finsupp.single R 1) ρ
  rw [forestSeries_single, pow_one, ← hcdef, ← hA] at h2
  have h3 : N.charge γ * c = G.countSystemSolution γ N.toCounts R * c + A := by
    rw [← sum_roots_mul_countSystemSolution Q γ h, Finsupp.sum_add_index'
      (fun _ => by simp) fun _ _ _ => by push_cast; ring,
      Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, add_mul]
  refine (ENNReal.add_le_add_iff_right htop).1 ?_
  rw [← h3, ← h1]
  exact add_le_add le_rfl h2

/-- **Taking trees off keeps the least solution on average at a rule that stays a root**: over the
forests with roots `ρ₁`, `R` and `ρ₂` and counts `N` in all, the least solution at `R` of the count
system of the trees from `R` and `ρ₂` has the mean `x(R)`, with `x` the least solution at `N`. The
row function has finite values. -/
theorem coeff_forestSeries_mul_weighted_eq (N : G.IntegerCounts) (ρ₁ ρ₂ : V →₀ ℕ) (R : V) :
    coeff N (forestSeries Q ρ₁ * weightedSeries
        (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) R)
          (forestSeries Q (Finsupp.single R 1 + ρ₂))) =
      G.countSystemSolution γ N.toCounts R *
        coeff N (forestSeries Q (ρ₁ + (Finsupp.single R 1 + ρ₂))) := by
  have hs : weightedSeries (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) R)
      (forestSeries Q (Finsupp.single R 1 + ρ₂)) =
      weightedSeries (IntegerCounts.charge γ) (countSeries Q R) * forestSeries Q ρ₂ := by
    ext M
    rw [coeff_weighted_charge_countSeries_mul γ hQ, coeff_weightedSeries]
  rw [hs, mul_left_comm, ← forestSeries_add, coeff_weighted_charge_countSeries_mul γ hQ,
    add_left_comm]

end Solution

end CountableSkeleton

end PricedGrammars

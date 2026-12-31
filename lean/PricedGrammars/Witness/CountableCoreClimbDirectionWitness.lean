/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableTwoFatesCoreClimbWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.FirstReturnCrossing
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Witness.CountableTwoFatesClimbRatesWitness
import PricedGrammars.Witness.CountableTwoFatesCoreClimbCellsWitness

/-!
# R-positivity does not give a direction of the generations on survival

On the core climb `C → ⟨C⟩⟨C⟩ | ⟨C⟩⟨R_1⟩ | c`,
`R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩ | ⟨C⟩⟨C⟩ | ⟨C⟩ | a` (`n ≥ 1`) with the rows
`CountableSkeleton.TwoFatesClimbWitness.survivingRow` on the climb, the law is strictly positive,
the skeleton is productive with at most two references in a production, and the mean matrix is
irreducible and R-positive, with local rate at least `5/4`. Yet from `R_1`, with positive
probability, the generation at depth `n` is the single node `R_{n+1}` at every `n`: the tree
survives, every rule is absent from all deep generations, and no normalisation of the generations
has a nonzero limit. At finitely many rules with finite second moments and a primitive mean matrix
of Perron value `ρ` above one, the generations divided by `ρ^n` converge almost surely to a random
multiple of the left Perron vector
(`MultitypeGaltonWatson.ae_tendsto_inv_pow_smul_generationVector`).

## Main results

* `CountableSkeleton.CoreClimbDirectionWitness.isRPositive` — the mean matrix is R-positive.
* `CountableSkeleton.CoreClimbDirectionWitness.straightClimb_pos` — the event of the straight climb.
* `CountableSkeleton.CoreClimbDirectionWitness.isRPositive_and_no_direction` — the witness.

## Modeling decisions

* The event of the straight climb is read as the survival of a second skeleton on the same
  productions, in which only the production `⟨R_{n+1}⟩` of `R_n` keeps its reference.

## Scope

* One law on one skeleton, and a direction in the sense of a limit rule by rule that is not zero,
  under any normalisation.

## Tags

witness, countable skeleton, R-positive, irreducible, generation, direction, survival
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory PowerSeries

open MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

open scoped CountableSkeleton.ProductionSpace

namespace CountableSkeleton

namespace CoreClimbDirectionWitness

open TwoFatesClimbWitness TwoFatesCoreClimbWitness

/-- **The mean matrix of the core climb is R-positive** at every rule under the surviving rows: the
first-return series at `C` is finite at `1` and at least `5/4` there. -/
theorem isRPositive (R : ℕ) :
    (coreClimb.meanMatrix survivingRowLaw.rows).IsRPositive R := by
  rw [meanMatrix_survivingRowLaw_eq]
  refine (TwoFatesCoreClimbWitness.isIrreducible_meanMatrix.isRPositive_iff R 0).2 ?_
  set M := coreClimb.meanMatrix finishingRowLaw.rows with hM
  have hcoeff : ∀ n, coeff (n + 1) (M.firstReturnSeries 0) ≤ M n 0 := by
    intro n
    rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
      NonnegKernel.mul_apply]
    calc _ ≤ ∑' j, (if j = n then (1 : ℝ≥0∞) else 0) * M j 0 :=
          ENNReal.tsum_le_tsum fun j => by gcongr; exact taboo_pow_le n j
      _ = M n 0 := by
          rw [tsum_eq_single n fun i hi => by rw [if_neg hi, zero_mul], if_pos rfl, one_mul]
  have h00 : M 0 0 = ENNReal.ofReal (5 / 4) := meanMatrix_zero_zero
  have h1 : evalENNReal (M.firstReturnSeries 0) 1 ≠ ⊤ := by
    rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable,
      show coeff 0 (M.firstReturnSeries 0) = 0 from
        NonnegKernel.coeff_zero_firstPassageSeries _ _ _,
      zero_mul, zero_add]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => (by
      rw [one_pow, mul_one]; exact hcoeff n : _ ≤ M n 0))
    rw [tsum_eq_zero_add' ENNReal.summable, h00]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩
    have hs : Summable fun k : ℕ => returnMass (k + 1) := by
      simp only [returnMass_eq]
      exact (((summable_geometric_of_lt_one (by norm_num) (by norm_num :
        (1 / 2 : ℝ) < 1)).mul_left (1 / 8))).comp_injective (add_left_injective 1)
    rw [tsum_congr fun k => meanMatrix_succ_zero_eq k,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k => (returnMass_pos _).le) hs]
    exact ENNReal.ofReal_ne_top
  refine NonnegKernel.isRPositive_of_one_lt_evalENNReal_firstReturnSeries (r := 1)
    (fun z hz => ne_top_of_le_ne_top h1 ?_) ?_
  · rw [evalENNReal_apply, evalENNReal_apply]
    exact ENNReal.tsum_le_tsum fun n => by gcongr
  · have hc1 : coeff 1 (M.firstReturnSeries 0) = ENNReal.ofReal (5 / 4) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, NonnegKernel.firstReturnSeries,
        NonnegKernel.coeff_succ_firstPassageSeries, pow_zero, one_mul, h00]
    rw [evalENNReal_apply]
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 1)
    rw [hc1, one_pow, mul_one, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num

/-- The skeleton on the productions of the core climb in which only the production `⟨R_{n+1}⟩` of
`R_n` keeps its reference. -/
abbrev straightClimb : CountableSkeleton ℕ where
  Production := coreClimb.Production
  countable := coreClimb.countable
  nonempty := coreClimb.nonempty
  mult n := match n with
    | 0 => fun _ => 0
    | k + 1 => (![0, Finsupp.single (k + 2) 1, 0, 0, 0] : Fin 5 → ℕ →₀ ℕ)

/-- The law of the core climb read on the straight climb. -/
def straightLaw : straightClimb.ProperLaw := ⟨survivingRowLaw.productionLaw⟩

/-- **The straight climb survives from `R_1` with positive probability** under the surviving rows of
the core climb. -/
theorem extinctionVector_straightLaw_lt_one :
    straightClimb.extinctionVector straightLaw.rows 1 < 1 := by
  set x : ℕ → ℝ := fun n => if n = 0 then 1 else 5 / 8 * (1 / 2) ^ n with hx
  have hsup : straightClimb.generatingMap straightLaw.rows (fun n => ENNReal.ofReal (x n)) ≤
      fun n => ENNReal.ofReal (x n) := by
    intro n
    cases n with
    | zero =>
      rw [generatingMap_apply]
      change ∑' p, straightLaw.rows 0 p * (0 : ℕ →₀ ℕ).prod _ ≤ _
      simp only [Finsupp.prod_zero_index, mul_one, hx, if_true, ENNReal.ofReal_one]
      exact ((straightLaw.productionLaw 0).tsum_coe).le
    | succ k =>
      have hp := fun p => (survivingRow_pos (k + 1) p).le
      have hx2 : x (k + 2) = 5 / 16 * (1 / 2) ^ (k + 1) := by
        simp only [hx, Nat.succ_ne_zero, if_false]
        ring
      have hx1 : x (k + 1) = 5 / 8 * (1 / 2) ^ (k + 1) := by
        simp only [hx, Nat.succ_ne_zero, if_false]
      have hw : 0 ≤ x (k + 2) := by rw [hx2]; positivity
      rw [generatingMap_apply, tsum_fintype]
      change ∑ p : Fin 5, ENNReal.ofReal (survivingRow (k + 1) p) *
        ((![0, Finsupp.single (k + 2) 1, 0, 0, 0] : Fin 5 → ℕ →₀ ℕ) p).prod
          (fun S j => ENNReal.ofReal (x S) ^ j) ≤ ENNReal.ofReal (x (k + 1))
      have hval : ∑ p : Fin 5, ENNReal.ofReal (survivingRow (k + 1) p) *
          ((![0, Finsupp.single (k + 2) 1, 0, 0, 0] : Fin 5 → ℕ →₀ ℕ) p).prod
            (fun S j => ENNReal.ofReal (x S) ^ j) =
          ENNReal.ofReal (survivingRow (k + 1) 0 + survivingRow (k + 1) 1 * x (k + 2) +
            survivingRow (k + 1) 2 + survivingRow (k + 1) 3 + survivingRow (k + 1) 4) := by
        have t1 := mul_nonneg (hp 1) hw
        rw [Fin.sum_univ_five, ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (hp 0) t1)
            (hp 2)) (hp 3)) (hp 4),
          ENNReal.ofReal_add (add_nonneg (add_nonneg (hp 0) t1) (hp 2)) (hp 3),
          ENNReal.ofReal_add (add_nonneg (hp 0) t1) (hp 2), ENNReal.ofReal_add (hp 0) t1,
          ENNReal.ofReal_mul (hp 1)]
        simp [Finsupp.prod_single_index]
      rw [hval]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [survivingRow_zero, survivingRow_one, survivingRow_two, survivingRow_three,
        survivingRow_four, returnMass_eq, hx1, hx2]
      have hh : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
      nlinarith [mul_nonneg hh hh]
  refine (extinctionVector_le_of_generatingMap_le hsup 1).trans_lt ?_
  rw [ENNReal.ofReal_lt_one]
  simp only [hx, one_ne_zero, if_false]
  norm_num

/-- **Where the straight climb survives from `R_{k+1}`, every generation of the core climb is one
node**: the generation at depth `n` is a single node, of the rule `R_{k+1+n}`. -/
theorem exists_generation_eq_singleton (n k : ℕ) (ω : Sample coreClimb.Production)
    (h : ω ∉ Extinct straightClimb.mult (k + 1)) :
    ∃ u, generation coreClimb.mult n (k + 1) ω = {u} ∧ typeAt (k + 1) u = k + 1 + n := by
  induction n generalizing k ω with
  | zero =>
    refine ⟨[], ?_, rfl⟩
    ext u
    rw [mem_generation, Finset.mem_singleton]
    exact ⟨fun hu => List.length_eq_zero_iff.mp hu.1, fun hu => by rw [hu]; exact ⟨rfl, trivial⟩⟩
  | succ n ih =>
    have hroot : (ω [] (k + 1) : Fin 5) = 1 ∧
        shift [(k + 2, 0)] ω ∉ Extinct straightClimb.mult (k + 2) := by
      rw [mem_extinct_iff_slots] at h
      push Not at h
      obtain ⟨⟨S, i⟩, hs, hsh⟩ := h
      rw [mem_slots] at hs
      change i < (![0, Finsupp.single (k + 2) 1, 0, 0, 0] : Fin 5 → ℕ →₀ ℕ)
        (ω [] (k + 1)) S at hs
      generalize hp : (ω [] (k + 1) : Fin 5) = p at hs
      have hp1 : p = 1 := by
        fin_cases p
        · exact absurd hs (Nat.not_lt_zero i)
        · rfl
        · exact absurd hs (Nat.not_lt_zero i)
        · exact absurd hs (Nat.not_lt_zero i)
        · exact absurd hs (Nat.not_lt_zero i)
      subst hp1
      change i < (Finsupp.single (k + 2) 1 : ℕ →₀ ℕ) S at hs
      rw [Finsupp.single_apply] at hs
      split_ifs at hs with hS
      · subst hS
        obtain rfl : i = 0 := by omega
        exact ⟨rfl, hsh⟩
      · exact absurd hs (Nat.not_lt_zero i)
    obtain ⟨u, hu, hty⟩ := ih (k + 1) (shift [(k + 2, 0)] ω) hroot.2
    refine ⟨(k + 2, 0) :: u, ?_, ?_⟩
    · ext w
      rw [mem_generation, Finset.mem_singleton]
      have hmult : coreClimb.mult (k + 1) (ω [] (k + 1)) = Finsupp.single (k + 2) 1 := by
        change (![Finsupp.single (k + 2) 2, Finsupp.single (k + 2) 1, Finsupp.single 0 2,
          Finsupp.single 0 1, 0] : Fin 5 → ℕ →₀ ℕ) (ω [] (k + 1)) = _
        rw [hroot.1]
        rfl
      constructor
      · rintro ⟨hl, hw⟩
        cases w with
        | nil => simp at hl
        | cons s w =>
          obtain ⟨S, i⟩ := s
          rw [isNode_cons, hmult, Finsupp.single_apply] at hw
          split_ifs at hw with hS
          · subst hS
            obtain rfl : i = 0 := by omega
            have hmem : w ∈ generation coreClimb.mult n (k + 1 + 1) (shift [(k + 2, 0)] ω) :=
              mem_generation.mpr ⟨by simpa using hl, hw.2⟩
            rw [hu, Finset.mem_singleton] at hmem
            rw [hmem]
          · exact absurd hw.1 (Nat.not_lt_zero i)
      · rintro rfl
        have hmem : u ∈ generation coreClimb.mult n (k + 1 + 1) (shift [(k + 2, 0)] ω) := by
          rw [hu]; exact Finset.mem_singleton_self u
        rw [mem_generation] at hmem
        refine ⟨by simp [hmem.1], ?_⟩
        rw [isNode_cons, hmult, Finsupp.single_eq_same]
        exact ⟨Nat.zero_lt_one, hmem.2⟩
    · rw [typeAt_cons]
      refine Eq.trans hty ?_
      omega

/-- Where the finishing probability is less than one the tree is infinite with positive
probability. -/
theorem productionArrayLaw_compl_extinct_pos {V : Type*} [Countable V] {G : CountableSkeleton V}
    (Q : G.ProperLaw) {R : V} (h : G.extinctionVector Q.rows R < 1) :
    0 < Q.productionArrayLaw (Extinct G.mult R)ᶜ := by
  rw [prob_compl_eq_one_sub (measurableSet_extinct measurableChildren_mult R),
    productionArrayLaw_extinct]
  exact tsub_pos_of_lt h

/-- **The straight climb has positive probability**: under the surviving rows of the core climb,
from `R_1`, with positive probability, the generation at depth `n` is the single node `R_{n+1}` at
every `n`. -/
theorem straightClimb_pos :
    0 < survivingRowLaw.productionArrayLaw
      {ω | ∀ n, generationVector coreClimb.mult n 1 ω = Finsupp.single (n + 1) 1} := by
  have h : 0 < survivingRowLaw.productionArrayLaw (Extinct straightClimb.mult 1)ᶜ := by
    exact productionArrayLaw_compl_extinct_pos straightLaw extinctionVector_straightLaw_lt_one
  refine h.trans_le (measure_mono fun ω hω n => ?_)
  obtain ⟨u, hu, hty⟩ := exists_generation_eq_singleton n 0 ω hω
  rw [zero_add] at hu hty
  rw [generationVector, hu, Finset.sum_singleton, hty, add_comm]

/-- **R-positivity does not give the generations a direction on survival**: on the core climb with
the surviving rows, a productive skeleton with at most two references in a production and a
strictly positive law, the mean matrix is irreducible and R-positive and the local rate is at least
`5/4`, at every rule; and from `R_1`, with positive probability, every generation is nonempty,
every rule is absent from every generation deeper than its number, and whatever the normalising
numbers `a_n`, the only vector to which the generations divided by `a_n` can converge rule by rule
is zero. -/
theorem isRPositive_and_no_direction :
    coreClimb.Productive ∧ IsPositiveLaw survivingRowLaw ∧ coreClimb.RefsBoundedBy 2 ∧
      (coreClimb.meanMatrix survivingRowLaw.rows).IsIrreducible ∧
      (∀ R, (coreClimb.meanMatrix survivingRowLaw.rows).IsRPositive R) ∧
      (∀ R, ENNReal.ofReal (5 / 4) ≤ coreClimb.localRate survivingRowLaw.rows R) ∧
      0 < survivingRowLaw.productionArrayLaw {ω |
        (∀ n, generationVector coreClimb.mult n 1 ω ≠ 0) ∧
        (∀ n S, S ≤ n → generationVector coreClimb.mult n 1 ω S = 0) ∧
        ∀ (a : ℕ → ℝ) (w : ℕ → ℝ), (∀ S, Tendsto (fun n =>
          (generationVector coreClimb.mult n 1 ω S : ℝ) / a n) atTop (𝓝 (w S))) → w = 0} := by
  refine ⟨productive_coreClimb, isPositiveLaw_coreClimbLaw,
    TwoFatesCoreClimbWitness.refsBoundedBy_two,
    meanMatrix_survivingRowLaw_eq ▸ TwoFatesCoreClimbWitness.isIrreducible_meanMatrix, isRPositive,
    le_localRate _ meanMatrix_survivingRowLaw_eq,
    straightClimb_pos.trans_le (measure_mono fun ω hω => ?_)⟩
  have h0 : ∀ n S, S ≤ n → generationVector coreClimb.mult n 1 ω S = 0 := fun n S hS => by
    rw [hω n, Finsupp.single_apply, if_neg (by omega)]
  refine ⟨fun n h => ?_, h0, fun a w hw => funext fun S => ?_⟩
  · have h1 := hω n
    rw [h] at h1
    exact one_ne_zero (Finsupp.single_eq_zero.mp h1.symm)
  · refine tendsto_nhds_unique (hw S) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop S] with n hn
    rw [h0 n S hn, Nat.cast_zero, zero_div]
    rfl

end CoreClimbDirectionWitness

end CountableSkeleton

end PricedGrammars

end

end

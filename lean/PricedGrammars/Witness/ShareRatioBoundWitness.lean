/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareRatioBound
public import PricedGrammars.Witness.CriticalPairWitness
public import PricedGrammars.Witness.HubWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Witness: the hypotheses and the constant of the bound by the spreads

On a productive skeleton at a positive charge, between two positive unnormalised shares with equal
totals at every rule, at most the production counts, the solved charge of a rule changes by a factor
of at most the product, over the rules it reaches, of the spreads of the two rows of shares
(`Skeleton.chargedLfp_le_prod_shareSpread_mul`). Three grammars with one rule, and a family with any
number of rules, show that both conditions on the totals are needed and that the product cannot be
replaced by a smaller multiple of it.

* `S → a` with shares `1/2` and `1`, both at most the production count `1`: the totals differ, the
  spread is `1` and the solved charge halves. It halves from the share `1` to the share `2` as well.
* `S → ⟨S⟩ | a` with charges `1` and `100`: the totals agree and exceed the production count, the
  spread is below `1.39` and the solved charge halves.
* `S → ⟨S⟩⟨S⟩ | a` at the unit charge: for every `ε > 0` there are two share vectors whose spread is
  below `2 + ε` and whose solved charges are in the ratio `2`.
* `A_i → ⟨A_i⟩⟨A_i⟩ | ⟨A_{i−1}⟩` for `i = 1, …, n`, `A_0 → ⟨A_0⟩⟨A_0⟩ | a`, at the unit charge: for
  `y ≥ 4` there are share vectors at which the solved charge of `A_i` is `y^{i+1}`. From `y` to `2y`
  the solved charge of `A_n` grows by the factor `2^{n+1}`, and the product of the `n + 1` spreads
  tends to `2^{n+1}` as `y` grows.

## Main definitions

* `ShareRatioBoundWitness.rowOfTwo` — the shares of a grammar with one rule and two productions.
* `ShareRatioBoundWitness.nestedLoops`, `ShareRatioBoundWitness.nestedShares` — the family with
  `n + 1` rules and its share vectors.

## Main results

* `ShareRatioBoundWitness.totals_must_agree`, `ShareRatioBoundWitness.totals_at_most_count` — the
  bound fails without either hypothesis on the totals.
* `ShareRatioBoundWitness.bound_is_sharp` — on `S → ⟨S⟩⟨S⟩ | a` there are two share vectors with
  solved charges in the ratio `2` and a spread as close to `2` as one wants.
* `ShareRatioBoundWitness.prod_bound_is_sharp` — for every number of rules, no constant below `1`
  can stand before the product of the spreads.

## Modeling decisions

* The first three examples have one rule, so the product of the bound is the spread at that rule.
* In the family the product is taken over the rules reachable from `A_n`, as in the bound; these are
  all the rules.

## Scope

* Sharpness is shown on one family, with two productions at every rule. For which grammars the
  product can be approached is not treated.

## Tags

witness, solved charge, share vector, spread, sharp constant
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ShareRatioBoundWitness

open Skeleton CriticalPair

/-- The spread of two rows over two productions, numbered so that the second ratio is the smaller,
is the first ratio over the second. -/
theorem shareSpread_eq_of_two {G : Skeleton Unit} {m m' : G.ProdFun} (e : Fin 2 ≃ G.Production ())
    (h : m' () (e 1) / m () (e 1) ≤ m' () (e 0) / m () (e 0)) :
    shareSpread m m' () = (m' () (e 0) / m () (e 0)) / (m' () (e 1) / m () (e 1)) := by
  have key : ∀ p : G.Production (), p = e 0 ∨ p = e 1 := fun p => by
    obtain ⟨i, rfl⟩ := e.surjective p
    fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]
  rw [shareSpread]
  congr 1
  · refine le_antisymm (Finset.sup'_le _ _ fun p _ => ?_)
      (Finset.le_sup' (f := fun p => m' () p / m () p) (Finset.mem_univ (e 0)))
    rcases key p with rfl | rfl
    exacts [le_rfl, h]
  · refine le_antisymm (Finset.inf'_le (f := fun p => m' () p / m () p) (Finset.mem_univ (e 1)))
      (Finset.le_inf' _ _ fun p _ => ?_)
    rcases key p with rfl | rfl
    exacts [h, le_rfl]

/-- The shares `a` of the production `0` and `b` of the others, for a grammar with one rule whose
productions are numbered. -/
def rowOfTwo (a b : ℝ) {k : ℕ} : Unit → Fin k → ℝ := fun _ p => if (p : ℕ) = 0 then a else b

/-- **The totals must agree.** `S → a` has the production count `1`. At the unit charge the rows of
shares `1/2` and `1` have the totals `1/2` and `1`, both at most the production count, and spread
`1`, and the solved charges are `2` and `1`. The rows `1` and `2` have spread `1` too, and the
solved charges `1` and `1/2`. -/
theorem totals_must_agree :
    ((HubWitness.hub 0).n () = 1 ∧ ∑ p : Fin 1, rowOfTwo (1 / 2) (1 / 2) () p = 1 / 2 ∧
        ∑ p : Fin 1, rowOfTwo 1 1 () p = 1 ∧
        shareSpread (G := HubWitness.hub 0) (rowOfTwo (1 / 2) (1 / 2)) (rowOfTwo 1 1) () = 1 ∧
        (HubWitness.hub 0).chargedLfp (fun _ _ => 1) (rowOfTwo (1 / 2) (1 / 2)) () = 2 ∧
        (HubWitness.hub 0).chargedLfp (fun _ _ => 1) (rowOfTwo 1 1) () = 1) ∧
      shareSpread (G := HubWitness.hub 0) (rowOfTwo 1 1) (rowOfTwo 2 2) () = 1 ∧
      (HubWitness.hub 0).chargedLfp (fun _ _ => 1) (rowOfTwo 1 1) () = 1 ∧
      (HubWitness.hub 0).chargedLfp (fun _ _ => 1) (rowOfTwo 2 2) () = 1 / 2 := by
  have hγ : (HubWitness.hub 0).IsPositiveCharge fun _ _ => 1 := fun _ _ => one_pos
  have hval : ∀ a : ℝ, 0 < a →
      (HubWitness.hub 0).chargedLfp (fun _ _ => 1) (rowOfTwo a a) = fun _ => 1 / a := by
    intro a ha
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ
      (fun _ _ => by simpa [rowOfTwo] using ha) ⟨fun _ => by positivity, fun R => ?_⟩
    rw [chargedPhiAtShares_apply, HubWitness.hub_n]
    change ((0 + 1 : ℕ) : ℝ) / ∑ p : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    norm_num [rowOfTwo, prodCharge]
  have hone : (HubWitness.hub 0).chargedLfp (fun _ _ => 1) (rowOfTwo 1 1) () = 1 := by
    rw [hval 1 one_pos]; norm_num
  refine ⟨⟨HubWitness.hub_n 0 (), ?_, ?_, ?_, ?_, hone⟩, ?_, hone, ?_⟩
  · simp [rowOfTwo]
  · simp [rowOfTwo]
  · simp only [shareSpread, rowOfTwo, ite_self, Finset.sup'_const, Finset.inf'_const]
    norm_num
  · rw [hval (1 / 2) one_half_pos]; norm_num
  · simp only [shareSpread, rowOfTwo, ite_self, Finset.sup'_const, Finset.inf'_const]
    norm_num
  · rw [hval 2 two_pos]

/-- **The totals must be at most the production count.** For `S → ⟨S⟩ | a` with charges `1` and
`100`, the shares `(176/89, 180/89)` and `(108/47, 80/47)` both have total `4`, twice the production
count. Their solved charges are `10` and `5`, and their spread is below `1.39`. -/
theorem totals_at_most_count :
    (∑ p : Fin 2, rowOfTwo (108 / 47) (80 / 47) () p = 4 ∧
      ∑ p : Fin 2, rowOfTwo (176 / 89) (180 / 89) () p = 4) ∧
      (HubWitness.hub 1).chargedLfp (rowOfTwo 1 100) (rowOfTwo (176 / 89) (180 / 89)) () = 10 ∧
      (HubWitness.hub 1).chargedLfp (rowOfTwo 1 100) (rowOfTwo (108 / 47) (80 / 47)) () = 5 ∧
      shareSpread (G := HubWitness.hub 1) (rowOfTwo (176 / 89) (180 / 89))
        (rowOfTwo (108 / 47) (80 / 47)) () < 1.39 := by
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ (R : Unit) (p : Fin 2), 0 < rowOfTwo a b R p :=
    fun ha hb R p => by simp only [rowOfTwo]; split_ifs; exacts [ha, hb]
  have hval : ∀ a b y : ℝ, 0 < a → 0 < b → 0 < y → 2 / (a / (1 + y) + b / 100) = y →
      (HubWitness.hub 1).chargedLfp (rowOfTwo 1 100) (rowOfTwo a b) = fun _ => y := by
    intro a b y ha hb hy h
    have hγ : (HubWitness.hub 1).IsPositiveCharge (rowOfTwo 1 100) :=
      hpos one_pos (by norm_num)
    have hm : (HubWitness.hub 1).IsUnnormalizedShares (rowOfTwo a b) := hpos ha hb
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hm
      ⟨fun _ => hy.le, fun R => ?_⟩
    rw [chargedPhiAtShares_apply, HubWitness.hub_n]
    change ((1 + 1 : ℕ) : ℝ) / ∑ p : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    refine Eq.trans ?_ h
    norm_num [rowOfTwo, prodCharge, div_eq_mul_inv]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two]; norm_num [rowOfTwo]
  · rw [Fin.sum_univ_two]; norm_num [rowOfTwo]
  · rw [hval _ _ 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · rw [hval _ _ 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · rw [shareSpread_eq_of_two (G := HubWitness.hub 1) (Equiv.refl (Fin 2))
      (by norm_num [rowOfTwo])]
    norm_num [rowOfTwo]

/-- For `S → ⟨S⟩⟨S⟩ | a` at the unit charge, the share vector with normalised exit share
`(1 + y)/(2y²)` has solved charge `y`, for `y > 1`. -/
theorem chargedLfp_branch_exit {y : ℝ} (hy : 1 < y) :
    branchOrHalt.IsShareVector
        (rowOfTwo (2 * (1 - (1 + y) / (2 * y ^ 2))) (2 * ((1 + y) / (2 * y ^ 2)))) ∧
      branchOrHalt.chargedLfp (fun _ _ => 1)
        (rowOfTwo (2 * (1 - (1 + y) / (2 * y ^ 2))) (2 * ((1 + y) / (2 * y ^ 2)))) () = y := by
  have h0 : 0 < y := by linarith
  have he : 0 < (1 + y) / (2 * y ^ 2) := by positivity
  have he1 : (1 + y) / (2 * y ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hn : (branchOrHalt.n () : ℝ) = 2 := by
    have h : branchOrHalt.n () = 2 := Fintype.card_fin 2
    rw [h]; norm_num
  have hsv : branchOrHalt.IsShareVector
      (rowOfTwo (2 * (1 - (1 + y) / (2 * y ^ 2))) (2 * ((1 + y) / (2 * y ^ 2)))) := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · simp only [rowOfTwo]; split_ifs <;> linarith
    · rw [hn]
      change ∑ p : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      norm_num [rowOfTwo]
      ring
  refine ⟨hsv, congrFun (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (Γ := fun _ => y)
    (fun _ _ => one_pos) hsv.1 ⟨fun _ => h0.le, fun R => ?_⟩) ()⟩
  rw [chargedPhiAtShares_apply, hn]
  change 2 / ∑ p : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  norm_num [rowOfTwo, prodCharge]
  have h1 : 2 * (1 - (1 + y) / (2 * y ^ 2)) * (1 + 2 * y)⁻¹ + 2 * ((1 + y) / (2 * y ^ 2)) =
      2 / y := by
    field_simp
    ring
  rw [h1]
  field_simp

/-- **No smaller multiple of the spread is a bound.** For `S → ⟨S⟩⟨S⟩ | a` at the unit charge and
every `ε > 0` there are two share vectors with solved charges in the ratio `2` and spread below
`2 + ε`. -/
theorem bound_is_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ m m' : branchOrHalt.ProdFun, branchOrHalt.IsShareVector m ∧ branchOrHalt.IsShareVector m' ∧
      branchOrHalt.chargedLfp (fun _ _ => 1) m' () =
        2 * branchOrHalt.chargedLfp (fun _ _ => 1) m () ∧
      shareSpread m m' () < 2 + ε := by
  set y : ℝ := 2 + 2 / ε with hy
  have hy2 : 2 < y := by have := div_pos two_pos hε; linarith
  obtain ⟨h1, h2⟩ := chargedLfp_branch_exit (y := y) (by linarith)
  obtain ⟨h3, h4⟩ := chargedLfp_branch_exit (y := 2 * y) (by linarith)
  refine ⟨_, _, h1, h3, by rw [h2, h4], ?_⟩
  have hd : 0 < y - 1 := by linarith
  have hr0 : (2 * (1 - (1 + 2 * y) / (2 * (2 * y) ^ 2))) / (2 * (1 - (1 + y) / (2 * y ^ 2))) =
      (4 * y + 1) * (2 * y - 1) / (4 * ((2 * y + 1) * (y - 1))) := by
    have h5 : 1 - (1 + y) / (2 * y ^ 2) = (2 * y + 1) * (y - 1) / (2 * y ^ 2) := by
      field_simp; ring
    have h6 : 1 - (1 + 2 * y) / (2 * (2 * y) ^ 2) = (4 * y + 1) * (2 * y - 1) / (8 * y ^ 2) := by
      field_simp; ring
    rw [h5, h6]
    field_simp
    ring
  have hr1 : (2 * ((1 + 2 * y) / (2 * (2 * y) ^ 2))) / (2 * ((1 + y) / (2 * y ^ 2))) =
      (1 + 2 * y) / (4 * (1 + y)) := by
    field_simp
    ring
  have hle : (1 + 2 * y) / (4 * (1 + y)) ≤
      (4 * y + 1) * (2 * y - 1) / (4 * ((2 * y + 1) * (y - 1))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hd hd, mul_pos (mul_pos hd hd) hd]
  rw [shareSpread_eq_of_two (G := branchOrHalt) (Equiv.refl (Fin 2))
    (by simpa [rowOfTwo, hr0, hr1] using hle)]
  have h7 : (4 * y + 1) * (2 * y - 1) / (4 * ((2 * y + 1) * (y - 1))) /
      ((1 + 2 * y) / (4 * (1 + y))) < 2 + ε := by
    have h8 : ε * (y - 1) = ε + 2 := by rw [hy]; field_simp; ring
    rw [div_div_div_eq, div_lt_iff₀ (by positivity)]
    have h9 : (2 + ε) * (4 * ((2 * y + 1) * (y - 1)) * (1 + 2 * y)) =
        8 * (2 * y + 1) ^ 2 * (y - 1) + 4 * (2 * y + 1) ^ 2 * (ε * (y - 1)) := by ring
    rw [h9, h8]
    nlinarith [mul_pos hε (sq_pos_of_pos (show 0 < 2 * y + 1 by linarith))]
  simpa [rowOfTwo, hr0, hr1] using h7

/-! ### Any number of rules -/

/-- The grammar `A_i → ⟨A_i⟩⟨A_i⟩ | ⟨A_{i−1}⟩` for `1 ≤ i ≤ n`, `A_0 → ⟨A_0⟩⟨A_0⟩ | a`. -/
@[reducible] def nestedLoops (n : ℕ) : Skeleton (Fin (n + 1)) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult i p j := if (p : ℕ) = 0 then (if j = i then 2 else 0) else
    if (j : ℕ) + 1 = i then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The solved charge that the second production of `A_i` reads: `y^i`, and `0` at `A_0`, whose
second production has no reference. -/
def lowerValue (y : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else y ^ i

/-- The normalised share of the second production of `A_i`:
`(1 + x)(1 + z)/(x(2x − z))` with `x = y^{i+1}` and `z` the value it reads. -/
noncomputable def exitShare (y : ℝ) (i : ℕ) : ℝ :=
  (1 + y ^ (i + 1)) * (1 + lowerValue y i) / (y ^ (i + 1) * (2 * y ^ (i + 1) - lowerValue y i))

/-- The share vectors of the family, for `y ≥ 4` (`isShareVector_nestedShares`). -/
noncomputable def nestedShares (n : ℕ) (y : ℝ) : (nestedLoops n).ProdFun := fun i p =>
  if (p : ℕ) = 0 then 2 * (1 - exitShare y i) else 2 * exitShare y i

/-- Every rule of the family derives. -/
theorem nestedLoops_productive (n : ℕ) : (nestedLoops n).Productive := by
  have h : ∀ (k : ℕ) (hk : k < n + 1), (nestedLoops n).IsProductive ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => exact fun hk => IsProductive.step (1 : Fin 2) fun j hj => absurd (by simp) hj
    | succ k ih =>
      intro hk
      refine IsProductive.step (1 : Fin 2) fun j hj => ?_
      have h1 : (j : ℕ) = k := by
        by_contra hne
        exact hj (by simp [hne])
      have h2 : j = ⟨k, by omega⟩ := Fin.ext h1
      rw [h2]
      exact ih _
  exact fun i => h i i.2

/-- The last rule reaches every rule. -/
theorem nestedLoops_reach (n : ℕ) (i : Fin (n + 1)) : (nestedLoops n).Reach (Fin.last n) i := by
  have h : ∀ (d k : ℕ) (hk : k < n + 1), k + d = n →
      (nestedLoops n).Reach (Fin.last n) ⟨k, hk⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have h1 : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simpa using hd)
      rw [h1]
      exact CountFlow.UsedReaches.refl
    | succ d ih =>
      intro k hk hd
      refine reach_of_reach_of_mult_ne_zero _ (ih (k + 1) (by omega) (by omega)) (1 : Fin 2) ?_
      simp
  exact h (n - i) i i.2 (by omega)

/-- For `y ≥ 4` the value read is nonnegative and at most `x/4`, and `x = y^{i+1}` is at least `4`.
-/
theorem lowerValue_bounds {y : ℝ} (hy : 4 ≤ y) (i : ℕ) :
    0 ≤ lowerValue y i ∧ 4 * lowerValue y i ≤ y ^ (i + 1) ∧ 4 ≤ y ^ (i + 1) := by
  have h1 : 1 ≤ y ^ i := one_le_pow₀ (by linarith)
  have h2 : y ^ (i + 1) = y ^ i * y := pow_succ y i
  refine ⟨?_, ?_, ?_⟩
  · unfold lowerValue; split_ifs
    exacts [le_rfl, by positivity]
  · unfold lowerValue; split_ifs
    · rw [mul_zero]; positivity
    · nlinarith
  · nlinarith

/-- For `y ≥ 4` the normalised share of the second production lies strictly between `0` and
`1`. -/
theorem exitShare_mem {y : ℝ} (hy : 4 ≤ y) (i : ℕ) : 0 < exitShare y i ∧ exitShare y i < 1 := by
  obtain ⟨h0, h1, h2⟩ := lowerValue_bounds hy i
  set x := y ^ (i + 1) with hx
  set z := lowerValue y i with hz
  have h3 : 0 < 2 * x - z := by linarith
  have h4 : 0 < x := by linarith
  unfold exitShare
  rw [← hx, ← hz]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The shares of the family form a share vector for `y ≥ 4`. -/
theorem isShareVector_nestedShares (n : ℕ) {y : ℝ} (hy : 4 ≤ y) :
    (nestedLoops n).IsShareVector (nestedShares n y) := by
  refine ⟨fun i p => ?_, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := exitShare_mem hy i
    simp only [nestedShares]; split_ifs <;> linarith
  · have hn : (nestedLoops n).n i = 2 := Fintype.card_fin 2
    rw [hn]
    change ∑ p : Fin 2, nestedShares n y i p = _
    rw [Fin.sum_univ_two]
    norm_num [nestedShares]
    ring

/-- **The solved charge of `A_i` is `y^{i+1}`** at the unit charge and the share vectors
`nestedShares`, for `y ≥ 4`. -/
theorem chargedLfp_nestedShares (n : ℕ) {y : ℝ} (hy : 4 ≤ y) :
    (nestedLoops n).chargedLfp (fun _ _ => 1) (nestedShares n y) =
      fun i : Fin (n + 1) => y ^ ((i : ℕ) + 1) := by
  have hy0 : 0 < y := by linarith
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    (isShareVector_nestedShares n hy).1 ⟨fun i => by positivity, fun i => ?_⟩
  have hn : (nestedLoops n).n i = 2 := Fintype.card_fin 2
  have hc0 : (nestedLoops n).prodCharge (fun _ _ => 1) (fun j => y ^ ((j : ℕ) + 1)) (R := i)
      (0 : Fin 2) = 1 + 2 * y ^ ((i : ℕ) + 1) := by
    simp [prodCharge]
  have hc1 : (nestedLoops n).prodCharge (fun _ _ => 1) (fun j => y ^ ((j : ℕ) + 1)) (R := i)
      (1 : Fin 2) = 1 + lowerValue y i := by
    have h1 : ∑ j : Fin (n + 1), (((nestedLoops n).mult i (1 : Fin 2) j : ℕ) : ℝ) *
        y ^ ((j : ℕ) + 1) = lowerValue y i := by
      unfold lowerValue
      split_ifs with h0
      · refine Finset.sum_eq_zero fun j _ => ?_
        simp [h0]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hkn : k < n + 1 := by have := i.2; omega
        rw [Finset.sum_eq_single (⟨k, hkn⟩ : Fin (n + 1))]
        · simp [hk]
        · intro j _ hj
          have h2 : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          simp [hk, h2]
        · exact fun h => absurd (Finset.mem_univ _) h
    rw [prodCharge, h1]
  rw [chargedPhiAtShares_apply, hn]
  change ((2 : ℕ) : ℝ) / ∑ p : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  erw [hc0, hc1]
  obtain ⟨h0, h1, h2⟩ := lowerValue_bounds hy i
  simp only [nestedShares, exitShare]
  set x := y ^ ((i : ℕ) + 1) with hx
  set z := lowerValue y i with hz
  have h3 : 2 * x - z ≠ 0 := by linarith
  have h4 : x ≠ 0 := by linarith
  have h5 : 1 + z ≠ 0 := by linarith
  have h6 : 1 + 2 * x ≠ 0 := by linarith
  have h7 : 2 * (1 - (1 + x) * (1 + z) / (x * (2 * x - z))) * (1 + 2 * x)⁻¹ +
      2 * ((1 + x) * (1 + z) / (x * (2 * x - z))) * (1 + z)⁻¹ = 2 / x := by
    field_simp
    ring
  norm_num
  rw [h7]
  field_simp

/-- As `y` grows, the normalised share of the second production of `A_i` is `1/(2y)` to first
order. -/
theorem tendsto_mul_exitShare (i : ℕ) :
    Filter.Tendsto (fun y : ℝ => y * exitShare y i) Filter.atTop (nhds (1 / 2)) := by
  have hinv : Filter.Tendsto (fun y : ℝ => y⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hpow : ∀ k : ℕ, k ≠ 0 → Filter.Tendsto (fun y : ℝ => y⁻¹ ^ k) Filter.atTop (nhds 0) :=
    fun k hk => by simpa [hk] using hinv.pow k
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h1 : Filter.Tendsto (fun y : ℝ => (1 + y⁻¹) / 2) Filter.atTop (nhds (1 / 2)) := by
      simpa using (hinv.const_add 1).div_const 2
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    simp only [exitShare, lowerValue, if_true, zero_add, pow_one]
    field_simp
    ring
  · have h1 : Filter.Tendsto (fun y : ℝ => (1 + y⁻¹ ^ (i + 1)) * (1 + y⁻¹ ^ i) / (2 - y⁻¹))
        Filter.atTop (nhds (1 / 2)) := by
      simpa [Pi.div_def] using (((hpow (i + 1) (by omega)).const_add 1).mul
        ((hpow i (by omega)).const_add 1)).div (hinv.const_sub 2) (by norm_num)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with y hy
    have hy0 : 0 < y := by linarith
    have h2 : 2 * y - 1 ≠ 0 := by linarith
    have h3 : (2 : ℝ) - y⁻¹ = (2 * y - 1) / y := by field_simp
    have h4 : y ^ (i + 1) = y ^ i * y := pow_succ y i
    have h5 : (0 : ℝ) < y ^ i := by positivity
    have h6 : 2 * (y ^ i * y) - y ^ i = y ^ i * (2 * y - 1) := by ring
    simp only [exitShare, lowerValue, if_neg hi.ne']
    rw [h3, inv_pow, inv_pow, h4, h6]
    field_simp
    ring

/-- **Each spread tends to `2`** between the shares at `y` and at `2y`, as `y` grows. -/
theorem tendsto_shareSpread_nestedShares (n : ℕ) (i : Fin (n + 1)) :
    Filter.Tendsto (fun y : ℝ => shareSpread (nestedShares n y) (nestedShares n (2 * y)) i)
      Filter.atTop (nhds 2) := by
  have h2 : Filter.Tendsto (fun y : ℝ => 2 * y) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop two_pos
  have hE := tendsto_mul_exitShare i
  have hE2 := hE.comp h2
  have h0 : Filter.Tendsto (fun y : ℝ => exitShare y i) Filter.atTop (nhds 0) := by
    have h := hE.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    field_simp
  -- the two ratios
  have r0 : Filter.Tendsto (fun y : ℝ => nestedShares n (2 * y) i (0 : Fin 2) /
      nestedShares n y i (0 : Fin 2)) Filter.atTop (nhds 1) := by
    have h := (((h0.comp h2).const_sub 1).const_mul 2).div ((h0.const_sub 1).const_mul 2)
      (by norm_num)
    simpa [nestedShares, Function.comp_def, Pi.div_def] using h
  have r1 : Filter.Tendsto (fun y : ℝ => nestedShares n (2 * y) i (1 : Fin 2) /
      nestedShares n y i (1 : Fin 2)) Filter.atTop (nhds (1 / 2)) := by
    have h := (hE2.div hE (by norm_num)).div_const 2
    rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with y hy
    have h3 := (exitShare_mem hy i).1.ne'
    have h4 : y ≠ 0 := by linarith
    simp only [Function.comp_apply, nestedShares, Fin.val_one, one_ne_zero, if_false, Pi.div_apply]
    field_simp
  have key := (r0.sup_nhds r1).div (r0.inf_nhds r1) (by norm_num)
  have hval : ((1 : ℝ) ⊔ 1 / 2) / (1 ⊓ 1 / 2) = 2 := by norm_num
  rw [hval] at key
  refine key.congr fun y => ?_
  have hsup : ∀ (f : Fin 2 → ℝ) (h : (Finset.univ : Finset (Fin 2)).Nonempty),
      Finset.univ.sup' h f = f 0 ⊔ f 1 := fun f h => by
    refine le_antisymm (Finset.sup'_le _ _ fun p _ => ?_) (sup_le
      (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
    fin_cases p
    exacts [le_sup_left, le_sup_right]
  have hinf : ∀ (f : Fin 2 → ℝ) (h : (Finset.univ : Finset (Fin 2)).Nonempty),
      Finset.univ.inf' h f = f 0 ⊓ f 1 := fun f h => by
    refine le_antisymm (le_inf (Finset.inf'_le f (Finset.mem_univ 0))
      (Finset.inf'_le f (Finset.mem_univ 1))) (Finset.le_inf' _ _ fun p _ => ?_)
    fin_cases p
    exacts [inf_le_left, inf_le_right]
  exact (congrArg₂ (· / ·) (hsup (fun p => nestedShares n (2 * y) i p / nestedShares n y i p) _)
    (hinf (fun p => nestedShares n (2 * y) i p / nestedShares n y i p) _)).symm

/-- **The product of the spreads is the best bound, for every number of rules.** On the family with
`n + 1` rules, at the unit charge, for every constant `c < 1` there are two share vectors `m` and
`m'` with `c·(∏ Λ_R)·Γ̄_m(A_n) < Γ̄_{m'}(A_n)`, the product over the rules reachable from `A_n`: the
bound `Γ̄_{m'} ≤ (∏ Λ_R)·Γ̄_m` of `Skeleton.chargedLfp_le_prod_shareSpread_mul_symm` holds with no
constant below `1` before the product. -/
theorem prod_bound_is_sharp (n : ℕ) [DecidablePred ((nestedLoops n).Reach (Fin.last n))] {c : ℝ}
    (hc : c < 1) :
    ∃ m m' : (nestedLoops n).ProdFun,
      (nestedLoops n).IsShareVector m ∧ (nestedLoops n).IsShareVector m' ∧
        c * (∏ R with (nestedLoops n).Reach (Fin.last n) R, shareSpread m m' R) *
            (nestedLoops n).chargedLfp (fun _ _ => 1) m (Fin.last n) <
          (nestedLoops n).chargedLfp (fun _ _ => 1) m' (Fin.last n) := by
  have hfil : (Finset.univ.filter ((nestedLoops n).Reach (Fin.last n))) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => nestedLoops_reach n i
  have hprod : Filter.Tendsto (fun y : ℝ => c * ∏ i : Fin (n + 1),
      shareSpread (nestedShares n y) (nestedShares n (2 * y)) i) Filter.atTop
        (nhds (c * 2 ^ (n + 1))) := by
    have h := (tendsto_finsetProd Finset.univ
      fun i _ => tendsto_shareSpread_nestedShares n i).const_mul c
    simpa using h
  have hlt : c * 2 ^ (n + 1) < (2 : ℝ) ^ (n + 1) := by
    have h : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    nlinarith
  obtain ⟨y, h1, hy⟩ := ((hprod.eventually_lt_const hlt).and
    (Filter.eventually_ge_atTop 4)).exists
  refine ⟨nestedShares n y, nestedShares n (2 * y), isShareVector_nestedShares n hy,
    isShareVector_nestedShares n (by linarith), ?_⟩
  rw [hfil, chargedLfp_nestedShares n hy, chargedLfp_nestedShares n (by linarith : 4 ≤ 2 * y)]
  simp only [Fin.val_last]
  rw [mul_pow]
  exact mul_lt_mul_of_pos_right h1 (by positivity)

end ShareRatioBoundWitness

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.ChargedOperator.ChargedSolve
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.FieldTheory.InterlacedPartialFractions
import PricedGrammars.Pricing.OneRuleSolvedChargeConjugates
import PricedGrammars.Pricing.SolvedChargeParityEmbedding

/-!
# The one-rule solved charges at rational data, and the skeleton of a two-rule family

Two families of grammars carry prescribed algebraic numbers as their solved charges at rational
data.

```text
R → a | ⟨R⟩ | … | ⟨R⟩                      charges 1, β₁, …, β_k
R → a | ⟨S⟩ | … | ⟨S⟩,  S → a | a | ⟨S⟩ | … | ⟨S⟩
```

On the one-rule family the pricing equation reads `(k + 1) / x = c + ∑ i, w i / (x + β i)` at
shares `c, w i`; a positive algebraic number whose other conjugates are negative reals solves it
at positive rational data (`Polynomial.exists_rat_inv_eq_add_sum_div_add_of_minpoly`). With the
characterisation of one-rule solved charges in
`PricedGrammars.Pricing.OneRuleSolvedChargeConjugates` this gives the one-rule column exactly.
Of the two-rule family this module has the skeleton. The rule `R` applies to the solved charge `z`
of `S` a Möbius map with rational coefficients; that every positive number all of whose conjugates
are real is reached so, at a share vector, is proved in
`PricedGrammars.Pricing.TotallyRealSolvedChargeFractions`. A two-rule grammar with two productions
at each rule for the case of degree at most two is
`QuadraticSolvedChargeWitness.exists_isAdmissibleGrammar_chargedLfp_eq_of_natDegree_le_two`.

## Main definitions

* `oneRuleGrammar k` — one rule with a terminal production and `k` productions `⟨R⟩`.
* `oneRuleCharge β`, `oneRuleShares c w` — its rational charge and shares.
* `mobiusGrammar k` — the two-rule skeleton above, `k + 2` productions at each rule.

## Main results

* `chargedLfp_oneRuleGrammar` — at positive data, a `z > 0` with
  `1 / z = c + ∑ i, w i / (z + β i)` is the solved charge of the one-rule family at the shares
  `(k + 1) c` and `(k + 1) w i`.
* `exists_oneRule_chargedLfp_eq` — **every positive algebraic number whose conjugates other than
  itself are negative reals is the solved charge of an admissible one-rule grammar at a positive
  rational charge and positive rational unnormalised shares.**
* `exists_oneRule_chargedLfp_eq_iff` — **the one-rule column exactly**: a real `y` is such a
  one-rule solved charge if and only if `y > 0`, `y` is algebraic over `ℚ`, and every conjugate
  of `y` other than `y` is a negative real.
* `mobiusGrammar_productive`, `mobiusGrammar_isPreconditioned` — the two-rule skeleton is
  productive and its second rule is reached from its start.

## Modeling decisions

* "Admissible" is `Skeleton.IsAdmissibleGrammar` at the start (rule `0`): every rule
  reached from the start, productive, a positive charge on every active production.
* The shares are unnormalised (`IsUnnormalizedShares`: positive, with no sum constraint).
  Rationality of the data is written `∀ R p, ∃ q : ℚ, γ R p = q`.
* The solved charge is the value of `Skeleton.chargedLfp`, the least fixed point, which on
  these finite grammars at a positive charge is the unique nonnegative fixed point.
* The conjugates of a real algebraic `y` are the complex roots of `minpoly ℚ y`.
* The rules of the two-rule family carry the same number `k + 2` of productions: at `R` one
  terminal production and `k + 1` productions `⟨S⟩`, at `S` two terminal productions and `k`
  productions `⟨S⟩`. Productions with the same references and charge add their shares in the
  pricing equation.

## Scope

* No charge, no shares and no solved charge of the two-rule family are treated here; which numbers
  are solved charges of two-rule grammars is not treated here.
* On the one-rule family only unnormalised shares are treated here; share vectors (shares summing
  to the production count at each rule) are not treated here.
* The data built here depend on the number; no bound on their size is given here.

## Tags

witness, solved charge, algebraic number, conjugates, pricing equation
-/

@[expose] public section

namespace PricedGrammars

namespace TotallyRealSolvedChargeWitness

open Skeleton Polynomial

/-! ### One rule -/

/-- The one-rule skeleton `R → a | ⟨R⟩ | … | ⟨R⟩` with one terminal production (index `0`) and
`k` productions referring to `R` once (indices `1, …, k`), `cost` field zero. -/
def oneRuleGrammar (k : ℕ) : Skeleton (Fin 1) where
  Production _ := Fin (k + 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := Fin.cases 0 (fun _ ↦ 1) p
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The charge of the one-rule witness: `1` on the terminal production and `β i` on the `i`-th
production referring to `R`. -/
def oneRuleCharge {k : ℕ} (β : Fin k → ℚ) : (oneRuleGrammar k).ProdFun :=
  fun _ p ↦ ((Fin.cases 1 β p : ℚ) : ℝ)

/-- The shares of the one-rule witness: `c` on the terminal production and `w i` on the `i`-th
production referring to `R`. -/
def oneRuleShares {k : ℕ} (c : ℚ) (w : Fin k → ℚ) : (oneRuleGrammar k).ProdFun :=
  fun _ p ↦ ((Fin.cases c w p : ℚ) : ℝ)

/-- Every rule of the one-rule witness has `k + 1` productions. -/
lemma oneRuleGrammar_n (k : ℕ) (R : Fin 1) : (oneRuleGrammar k).n R = k + 1 :=
  Fintype.card_fin _

/-- A total over the productions of the one-rule witness: the terminal one and the `k` others. -/
lemma sum_oneRuleGrammar_production {k : ℕ} (R : Fin 1)
    (f : (oneRuleGrammar k).Production R → ℝ) :
    ∑ p, f p = f (0 : Fin (k + 1)) + ∑ i : Fin k, f i.succ :=
  Fin.sum_univ_succ f

/-- The pricing operator of the one-rule witness at the charge `oneRuleCharge β` and the shares
`oneRuleShares c w`. -/
lemma chargedPhiAtShares_oneRuleGrammar {k : ℕ} (β : Fin k → ℚ) (c : ℚ) (w : Fin k → ℚ)
    (x : Fin 1 → ℝ) (R : Fin 1) :
    (oneRuleGrammar k).chargedPhiAtShares (oneRuleCharge β) (oneRuleShares c w) x R =
      (k + 1) / (c + ∑ i, (w i : ℝ) * ((β i : ℝ) + x R)⁻¹) := by
  simp only [chargedPhiAtShares, prodCharge, oneRuleGrammar_n,
    sum_oneRuleGrammar_production, Fintype.sum_subsingleton _ R]
  simp [oneRuleGrammar, oneRuleCharge, oneRuleShares]

/-- The rule of the one-rule witness is productive: its production `0` refers to nothing. -/
lemma oneRuleGrammar_productive (k : ℕ) : (oneRuleGrammar k).Productive := fun _ ↦
  IsProductive.step (show Fin (k + 1) from 0) fun _ h ↦ (h rfl).elim

/-- The rule of the one-rule witness is reached from itself. -/
lemma oneRuleGrammar_isPreconditioned (k : ℕ) : (oneRuleGrammar k).IsPreconditioned 0 := by
  intro R
  rw [Subsingleton.elim R 0]
  exact CountFlow.UsedReaches.refl

/-- At positive `β` the charge of the one-rule witness is positive. -/
lemma oneRuleCharge_pos {k : ℕ} {β : Fin k → ℚ} (hβ : ∀ i, 0 < β i) :
    (oneRuleGrammar k).IsPositiveCharge (oneRuleCharge β) := by
  intro R p
  change Fin (k + 1) at p
  induction p using Fin.cases with
  | zero => exact Rat.cast_pos.2 zero_lt_one
  | succ i => exact Rat.cast_pos.2 (hβ i)

/-- At positive `c` and `w` the shares of the one-rule witness are unnormalised shares. -/
lemma oneRuleShares_pos {k : ℕ} {c : ℚ} {w : Fin k → ℚ} (hc : 0 < c) (hw : ∀ i, 0 < w i) :
    (oneRuleGrammar k).IsUnnormalizedShares (oneRuleShares c w) := by
  intro R p
  change Fin (k + 1) at p
  induction p using Fin.cases with
  | zero => exact Rat.cast_pos.2 hc
  | succ i => exact Rat.cast_pos.2 (hw i)

/-- **The one-rule witness is admissible** at its rule and every positive `β`. -/
theorem oneRuleGrammar_isAdmissibleGrammar {k : ℕ} {β : Fin k → ℚ} (hβ : ∀ i, 0 < β i) :
    (oneRuleGrammar k).IsAdmissibleGrammar 0 (oneRuleCharge β) :=
  ⟨oneRuleGrammar_isPreconditioned k, oneRuleGrammar_productive k,
    fun R _ p ↦ oneRuleCharge_pos hβ R p⟩

/-- **The solved charge of the one-rule witness.** At positive `β`, `c`, `w`, a number `z > 0`
with `1 / z = c + ∑ i, w i / (z + β i)` is the solved charge of the one-rule witness at the
shares `(k + 1) c` and `(k + 1) w i`. -/
theorem chargedLfp_oneRuleGrammar {k : ℕ} {β : Fin k → ℚ} {c : ℚ} {w : Fin k → ℚ}
    (hβ : ∀ i, 0 < β i) (hc : 0 < c) (hw : ∀ i, 0 < w i) {z : ℝ} (hz : 0 < z)
    (he : z⁻¹ = c + ∑ i, (w i : ℝ) / (z + β i)) :
    (oneRuleGrammar k).chargedLfp (oneRuleCharge β)
      (oneRuleShares ((k + 1) * c) fun i ↦ (k + 1) * w i) = fun _ ↦ z := by
  have hk : (0 : ℚ) < k + 1 := by positivity
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (oneRuleCharge_pos hβ)
    (oneRuleShares_pos (mul_pos hk hc) fun i ↦ mul_pos hk (hw i)) ⟨fun _ ↦ hz.le, fun R ↦ ?_⟩
  rw [chargedPhiAtShares_oneRuleGrammar]
  have hden : ((((k : ℚ) + 1) * c : ℚ) : ℝ) +
      ∑ i, ((((k : ℚ) + 1) * w i : ℚ) : ℝ) * ((β i : ℝ) + z)⁻¹ = (k + 1) * z⁻¹ := by
    rw [he, mul_add, Finset.mul_sum]
    push_cast
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [add_comm (β i : ℝ)]; ring)
  rw [hden]
  field_simp

/-- **Every positive algebraic number whose other conjugates are negative reals is a one-rule
solved charge.** If `y > 0` is algebraic over `ℚ` and every complex root of its minimal
polynomial other than `y` is a negative real, there is a one-rule grammar, admissible, at a
positive rational charge and positive rational unnormalised shares, whose solved charge is
`y`. -/
theorem exists_oneRule_chargedLfp_eq {y : ℝ} (hy : 0 < y) (hint : IsIntegral ℚ y)
    (hconj : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y)) :
    ∃ (G : Skeleton (Fin 1)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsUnnormalizedShares m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y := by
  obtain ⟨k, c, β, w, hc, hβ, hw, he⟩ :=
    Polynomial.exists_rat_inv_eq_add_sum_div_add_of_minpoly hy hint hconj
  have hk : (0 : ℚ) < k + 1 := by positivity
  exact ⟨oneRuleGrammar k, oneRuleCharge β, oneRuleShares ((k + 1) * c) fun i ↦ (k + 1) * w i,
    oneRuleGrammar_isAdmissibleGrammar hβ, oneRuleCharge_pos hβ,
    oneRuleShares_pos (mul_pos hk hc) fun i ↦ mul_pos hk (hw i), fun _ p ↦ ⟨_, rfl⟩,
    fun _ p ↦ ⟨_, rfl⟩, by rw [chargedLfp_oneRuleGrammar hβ hc hw hy he]⟩

/-- **The one-rule column, exactly.** A real `y` is the solved charge of an admissible one-rule
grammar at a positive rational charge and positive rational unnormalised shares exactly when
`y > 0`, `y` is algebraic over `ℚ`, and every complex root of its minimal polynomial other than
`y` is a negative real. -/
theorem exists_oneRule_chargedLfp_eq_iff {y : ℝ} :
    (∃ (G : Skeleton (Fin 1)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsUnnormalizedShares m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y) ↔
    0 < y ∧ IsIntegral ℚ y ∧
      ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y) := by
  refine ⟨fun ⟨G, γ, m, hadm, hγ, hm, hγq, hmq, he⟩ ↦ ?_, fun ⟨hy, hint, hconj⟩ ↦
    exists_oneRule_chargedLfp_eq hy hint hconj⟩
  subst he
  exact ⟨chargedLfp_pos hadm.productive hγ hm 0,
    isIntegral_chargedLfp_of_subsingleton hγ hm hadm.productive 0 (hγq 0)
      (hmq 0),
    fun z hz ↦ conj_neg_of_aeval_minpoly_chargedLfp_of_subsingleton hγ hm
      hadm.productive 0 (hγq 0) (hmq 0) hz⟩

/-! ### Two rules: a Möbius rule over a one-rule grammar -/

/-- The two-rule skeleton, with `k + 2` productions at each rule. Rule `0` is `R`: production
`0` is terminal and the `k + 1` others refer to `S` once. Rule `1` is `S`: productions `0` and
`1` are terminal and the `k` others refer to `S` once. The `cost` field is zero. -/
def mobiusGrammar (k : ℕ) : Skeleton (Fin 2) where
  Production _ := Fin (k + 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult r p s := if s = 1 then
    Fin.cases 0 (fun j ↦ if r = 0 then 1 else Fin.cases 0 (fun _ ↦ 1) j) p else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Every rule of the two-rule witness has `k + 2` productions. -/
lemma mobiusGrammar_n (k : ℕ) (R : Fin 2) : (mobiusGrammar k).n R = k + 2 :=
  Fintype.card_fin _

/-- A total over the productions of a rule of the two-rule witness. -/
lemma sum_mobiusGrammar_production {k : ℕ} (R : Fin 2)
    (f : (mobiusGrammar k).Production R → ℝ) :
    ∑ p, f p = f (0 : Fin (k + 2)) + ∑ j : Fin (k + 1), f j.succ :=
  Fin.sum_univ_succ f

/-- Every rule of the two-rule witness is productive: its production `0` refers to nothing. -/
lemma mobiusGrammar_productive (k : ℕ) : (mobiusGrammar k).Productive := fun _ ↦
  IsProductive.step (show Fin (k + 2) from 0) fun _ h ↦ (h (by simp [mobiusGrammar])).elim

/-- Every rule of the two-rule witness is reached from `R`. -/
lemma mobiusGrammar_isPreconditioned (k : ℕ) : (mobiusGrammar k).IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl
      (show Fin (k + 2) from Fin.succ 0) trivial
      (by simp only [mobiusGrammar, Fin.cases_succ]; simp)

end TotallyRealSolvedChargeWitness

end PricedGrammars

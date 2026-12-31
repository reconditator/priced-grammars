/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Classical.Convex.RowPolytope
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive

/-!
# The cheapest and the dearest shares when every rule chooses its row from a compact set

On a productive skeleton, at a positive charge, let every rule choose its row of shares from its own
nonempty compact set of positive rows. The *allowed shares* are the results of such choices. Some
allowed shares are cheapest, which means that they have the smallest solved charge at every rule at
once; some are dearest, with the largest at every rule at once; and in both cases every row may be
taken to be an extreme point of its set. The cheapest solved charge is the only nonnegative fixed
point of the operator that takes at each rule the smallest value of the pricing equation over the
allowed rows, and the dearest is the only one of the operator that takes the largest.

Three families are written out. In a box of shares every share stays between two positive bounds and
every row keeps its total: some cheapest and some dearest shares have at every rule at most one
production strictly between its bounds, and every member of the box has a solved charge between
theirs. Above a floor on the shares, at most one production of every rule is above its floor. When
the rows are the averages of finitely many rows, the optimal rows may be taken among those rows.

## Main definitions

* `Skeleton.rowValue` — the value `n_R / Σ_p k_p/Γ(p)` of the pricing equation at one rule for a row
  `k`; `Skeleton.chargedPhiMinOver`, `Skeleton.chargedPhiMaxOver` — its smallest and its largest
  value over the allowed rows.

## Main results

On a productive skeleton, at a positive charge, for a nonempty compact set `K_R` of positive rows at
every rule:

* `Skeleton.exists_cheapest_extreme_shares`, `Skeleton.exists_dearest_extreme_shares` — some
  allowed shares, every row an extreme point of its set, have the smallest (largest) solved charge
  at EVERY rule among all allowed shares.
* `Skeleton.eq_chargedLfp_iff_chargedPhiMinOver_eq`,
  `Skeleton.eq_chargedLfp_iff_chargedPhiMaxOver_eq` — the optimal solved charges are the only
  nonnegative fixed point of the minimum (maximum) operator.
* `Skeleton.exists_vertex_shares_of_box` — over a box of shares some cheapest and some dearest
  member have at most one production strictly between its bounds at every rule, and every member of
  the box has a solved charge, between the two.
* `Skeleton.exists_vertex_shares_of_floor` — over the rows above a positive floor, some cheapest and
  some dearest member keep every production but at most one at the floor at every rule.
* `Skeleton.exists_vertex_shares_of_convexHull` — over the convex hulls of finite sets of rows, both
  optima are attained at rows of the finite sets.

## Modeling decisions

* A row is a function on the productions of a rule, positive and not necessarily normalised; the
  family is a product, one set of rows at each rule. The sets need not be convex.
* The minimum and maximum operators are an infimum and a supremum over the image of the set of rows;
  over a nonempty compact set of positive rows, at a positive charge and a nonnegative vector, both
  are attained. At a rule with no allowed row they are `0`.

## Scope

* A family in which the rows of different rules are tied to each other is not a product and is not
  covered; it may have no member cheapest at every rule (`TiedRowsWitness.not_exists_cheapest`).
* The optimal rows need not be unique, and need not be extreme
  (`ShareBoxBoundaryWitness.inner_cheapest_of_tie`).
* The charge that prices is the charge that is compared. Over a box of shares, an expected charge
  measured by a second charge can be smallest only at a row with two shares strictly between their
  bounds (`ShareBoxBoundaryWitness.exists_inner_cheapest_measured`).
* Which extreme rows are optimal is not computed.

## Tags

solved charge, share box, extreme point, compact set, monotone operator, fixed point
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ : G.ProdFun}

/-! ### One rule over a set of rows -/

/-- The value of the pricing equation at the rule `R` for the row `k`, at the values `x` of the
rules: `n_R / Σ_p k_p/x(p)`, `x(p)` the charge through the production `p` at `x`. JUNK VALUE: `0`
where the sum is `0`; a production with `x(p) = 0` adds nothing to it. -/
noncomputable def rowValue (γ : G.ProdFun) (x : V → ℝ) (R : V) (k : G.Production R → ℝ) : ℝ :=
  (G.n R : ℝ) / ∑ p, k p * (G.prodCharge γ x p)⁻¹

/-- For the row of the shares `m` at `R` the value is that of the pricing map at the shares `m`. -/
theorem rowValue_eq_chargedPhiAtShares (m : G.ProdFun) (x : V → ℝ) (R : V) :
    rowValue γ x R (m R) = G.chargedPhiAtShares γ m x R := by
  rw [rowValue, chargedPhiAtShares_apply]

/-- **The minimum operator** of a family of rows: at each rule the smallest value of the pricing
equation over the allowed rows. JUNK VALUE: `0` at a rule where the values are not bounded below or
no row is allowed. -/
noncomputable def chargedPhiMinOver (K : ∀ R, Set (G.Production R → ℝ)) (γ : G.ProdFun)
    (x : V → ℝ) (R : V) : ℝ := sInf (rowValue γ x R '' K R)

/-- **The maximum operator** of a family of rows: at each rule the largest value of the pricing
equation over the allowed rows. JUNK VALUE: `0` at a rule where the values are not bounded above or
no row is allowed. -/
noncomputable def chargedPhiMaxOver (K : ∀ R, Set (G.Production R → ℝ)) (γ : G.ProdFun)
    (x : V → ℝ) (R : V) : ℝ := sSup (rowValue γ x R '' K R)

section Product

variable (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {K : ∀ R, Set (G.Production R → ℝ)}
  (hc : ∀ R, IsCompact (K R)) (hne : ∀ R, (K R).Nonempty) (hK : ∀ R, ∀ k ∈ K R, ∀ p, 0 < k p)

include hγ hc hne hK in
/-- At a nonnegative vector `x` on the rules, some allowed rows, each an extreme point of its set,
have at every rule the smallest value of the pricing equation at `x` among the allowed rows. Here
`γ` is a positive charge and every rule `R` has a nonempty compact set `K R` of positive rows, the
allowed ones. -/
theorem exists_extreme_rowValue_le {x : V → ℝ} (hx : ∀ R, 0 ≤ x R) :
    ∃ m : G.ProdFun, (∀ R, m R ∈ Set.extremePoints ℝ (K R)) ∧
      ∀ R, ∀ k ∈ K R, rowValue γ x R (m R) ≤ rowValue γ x R k := by
  choose m hm hmax using fun R => (hc R).exists_mem_extremePoints_forall_sum_mul_le (hne R)
    fun p => (G.prodCharge γ x p)⁻¹
  refine ⟨m, hm, fun R k hk => div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ (hmax R k hk)⟩
  exact Finset.sum_pos (fun p _ => mul_pos (hK R k hk p)
    (inv_pos.2 (prodCharge_pos_of_pos_charge hγ hx p))) (Finset.univ_nonempty_iff.2 (G.nonempty R))

include hγ hc hne hK in
/-- At a nonnegative vector `x` on the rules, some allowed rows, each an extreme point of its set,
have at every rule the largest value of the pricing equation at `x` among the allowed rows. Here `γ`
is a positive charge and every rule `R` has a nonempty compact set `K R` of positive rows, the
allowed ones. -/
theorem exists_extreme_le_rowValue {x : V → ℝ} (hx : ∀ R, 0 ≤ x R) :
    ∃ m : G.ProdFun, (∀ R, m R ∈ Set.extremePoints ℝ (K R)) ∧
      ∀ R, ∀ k ∈ K R, rowValue γ x R k ≤ rowValue γ x R (m R) := by
  choose m hm hmax using fun R => (hc R).exists_mem_extremePoints_forall_sum_mul_le (hne R)
    fun p => -(G.prodCharge γ x p)⁻¹
  refine ⟨m, hm, fun R k hk => div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ ?_⟩
  · exact Finset.sum_pos (fun p _ => mul_pos (hK R _ (hm R).1 p)
      (inv_pos.2 (prodCharge_pos_of_pos_charge hγ hx p)))
      (Finset.univ_nonempty_iff.2 (G.nonempty R))
  · have h := hmax R k hk
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h
    exact h

include hG hγ hc hne hK

/-- At every rule the solved charges of the allowed shares have a common upper bound. Here the
skeleton is productive, the charge is positive and every rule has a nonempty compact set of positive
rows. -/
theorem exists_forall_chargedLfp_le :
    ∃ B : V → ℝ, ∀ m ∈ Set.univ.pi K, ∀ R, G.chargedLfp γ m R ≤ B R := by
  have h1 : ∀ R (p : G.Production R), ∃ k ∈ K R, ∀ k' ∈ K R, k p ≤ k' p := fun R p =>
    (hc R).exists_isMinOn (hne R) (continuous_apply p).continuousOn
  choose k hk hmin using h1
  exact ⟨G.chargedLfp γ fun R p => k R p p, fun m hm R =>
    SolveSensitivity.chargedLfp_anti_mult hG hγ (fun R p => hK R _ (hk R p) p)
      (fun R p => hK R _ (hm R trivial) p) (fun R p => hmin R p _ (hm R trivial)) R⟩

/-- **One cheapest choice, at every rule and at extreme rows.** On a productive skeleton, at a
positive charge, let every rule have a nonempty compact set of positive rows. Some allowed shares,
every row an extreme point of its set, have the smallest solved charge at EVERY rule among all
allowed shares; at their solved charges each of their rows has the smallest value of the pricing
equation over its set. -/
theorem exists_cheapest_extreme_shares :
    ∃ m : G.ProdFun, (∀ R, m R ∈ Set.extremePoints ℝ (K R)) ∧
      (∀ m' ∈ Set.univ.pi K, ∀ R, G.chargedLfp γ m R ≤ G.chargedLfp γ m' R) ∧
      ∀ R, ∀ k ∈ K R, rowValue γ (G.chargedLfp γ m) R (m R) ≤
        rowValue γ (G.chargedLfp γ m) R k := by
  have hfix : ∀ m ∈ Set.univ.pi K, G.IsUnnormalizedShares m ∧
      G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) := fun m hm =>
    ⟨fun R => hK R _ (hm R trivial), ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
      (fun R => hK R _ (hm R trivial)) hG⟩
  choose k₀ hk₀ using hne
  set x : V → ℝ := fun R => sInf ((fun m => G.chargedLfp γ m R) '' Set.univ.pi K) with hx
  have hle : ∀ m ∈ Set.univ.pi K, ∀ R, x R ≤ G.chargedLfp γ m R := fun m hm R =>
    csInf_le ⟨0, by rintro _ ⟨m', hm', rfl⟩; exact (hfix m' hm').2.1 R⟩ ⟨m, hm, rfl⟩
  have hx0 : ∀ R, 0 ≤ x R := fun R => le_csInf ⟨_, k₀, fun R _ => hk₀ R, rfl⟩ (by
    rintro _ ⟨m', hm', rfl⟩; exact (hfix m' hm').2.1 R)
  obtain ⟨m, hm, hmin⟩ := exists_extreme_rowValue_le hγ hc (fun R => ⟨k₀ R, hk₀ R⟩) hK hx0
  have hmK : m ∈ Set.univ.pi K := fun R _ => (hm R).1
  have hsup : G.IsSupersolution γ m x := ⟨hx0, fun R => le_csInf ⟨_, k₀, fun R _ => hk₀ R, rfl⟩ (by
    rintro _ ⟨m', hm', rfl⟩
    calc G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m' x R := by
          rw [← rowValue_eq_chargedPhiAtShares, ← rowValue_eq_chargedPhiAtShares]
          exact hmin R _ (hm' R trivial)
      _ ≤ G.chargedPhiAtShares γ m' (G.chargedLfp γ m') R :=
          chargedPhiAtShares_mono (hfix m' hm').1 (hle m' hm')
            (fun _ p => prodCharge_pos_of_pos_charge hγ hx0 p) R
      _ = _ := (hfix m' hm').2.2 R)⟩
  have heq : G.chargedLfp γ m = x := funext fun R =>
    le_antisymm (ChargedLfp.chargedLfp_le_of_isSupersolution hγ (hfix m hmK).1 hsup R) (hle m hmK R)
  exact ⟨m, hm, fun m' hm' R => heq ▸ hle m' hm' R, heq ▸ hmin⟩

/-- **One dearest choice, at every rule and at extreme rows.** On a productive skeleton, at a
positive charge, let every rule have a nonempty compact set of positive rows. Some allowed shares,
every row an extreme point of its set, have the largest solved charge at EVERY rule among all
allowed shares; at their solved charges each of their rows has the largest value of the pricing
equation over its set. -/
theorem exists_dearest_extreme_shares :
    ∃ m : G.ProdFun, (∀ R, m R ∈ Set.extremePoints ℝ (K R)) ∧
      (∀ m' ∈ Set.univ.pi K, ∀ R, G.chargedLfp γ m' R ≤ G.chargedLfp γ m R) ∧
      ∀ R, ∀ k ∈ K R, rowValue γ (G.chargedLfp γ m) R k ≤
        rowValue γ (G.chargedLfp γ m) R (m R) := by
  have hfix : ∀ m ∈ Set.univ.pi K, G.IsUnnormalizedShares m ∧
      G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) := fun m hm =>
    ⟨fun R => hK R _ (hm R trivial), ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
      (fun R => hK R _ (hm R trivial)) hG⟩
  obtain ⟨B, hB⟩ := exists_forall_chargedLfp_le hG hγ hc hne hK
  choose k₀ hk₀ using hne
  set x : V → ℝ := fun R => sSup ((fun m => G.chargedLfp γ m R) '' Set.univ.pi K) with hx
  have hle : ∀ m ∈ Set.univ.pi K, ∀ R, G.chargedLfp γ m R ≤ x R := fun m hm R =>
    le_csSup ⟨B R, by rintro _ ⟨m', hm', rfl⟩; exact hB m' hm' R⟩ ⟨m, hm, rfl⟩
  have hk₀K : k₀ ∈ Set.univ.pi K := fun R _ => hk₀ R
  have hx0 : ∀ R, 0 ≤ x R := fun R => ((hfix k₀ hk₀K).2.1 R).trans (hle k₀ hk₀K R)
  obtain ⟨m, hm, hmax⟩ := exists_extreme_le_rowValue hγ hc (fun R => ⟨k₀ R, hk₀ R⟩) hK hx0
  have hmK : m ∈ Set.univ.pi K := fun R _ => (hm R).1
  have hsub : G.IsSubsolution γ m x := ⟨hx0, fun R => csSup_le ⟨_, k₀, hk₀K, rfl⟩ (by
    rintro _ ⟨m', hm', rfl⟩
    calc G.chargedLfp γ m' R = G.chargedPhiAtShares γ m' (G.chargedLfp γ m') R :=
          ((hfix m' hm').2.2 R).symm
      _ ≤ G.chargedPhiAtShares γ m' x R := chargedPhiAtShares_mono (hfix m' hm').1 (hle m' hm')
            (fun _ p => prodCharge_pos_of_pos_charge hγ (hfix m' hm').2.1 p) R
      _ ≤ G.chargedPhiAtShares γ m x R := by
          rw [← rowValue_eq_chargedPhiAtShares, ← rowValue_eq_chargedPhiAtShares]
          exact hmax R _ (hm' R trivial))⟩
  have heq : G.chargedLfp γ m = x := funext fun R => le_antisymm (hle m hmK R)
    (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ (hfix m hmK).1 hsub
      (hfix m hmK).2.isSupersolution R)
  exact ⟨m, hm, fun m' hm' R => heq ▸ hle m' hm' R, heq ▸ hmax⟩

/-! ### The two fixed points -/

/-- **The cheapest solved charge is the only nonnegative fixed point of the minimum operator.** Let
`m` be allowed shares with the smallest solved charge at every rule. For `x ≥ 0`: `x = Γ̄_m` iff `x`
is a fixed point of `Skeleton.chargedPhiMinOver`. Here the skeleton is productive, the charge is
positive and every rule has a nonempty compact set of positive rows. -/
theorem eq_chargedLfp_iff_chargedPhiMinOver_eq {m : G.ProdFun} (hm : m ∈ Set.univ.pi K)
    (hmin : ∀ m' ∈ Set.univ.pi K, ∀ R, G.chargedLfp γ m R ≤ G.chargedLfp γ m' R) {x : V → ℝ}
    (hx : ∀ R, 0 ≤ x R) : x = G.chargedLfp γ m ↔ chargedPhiMinOver K γ x = x := by
  have hval : ∀ {y : V → ℝ} {k : G.ProdFun}, (∀ R, k R ∈ K R) →
      (∀ R, ∀ k' ∈ K R, rowValue γ y R (k R) ≤ rowValue γ y R k') →
      chargedPhiMinOver K γ y = G.chargedPhiAtShares γ k y := fun {y k} hk h => funext fun R => by
    rw [← rowValue_eq_chargedPhiAtShares]
    exact IsLeast.csInf_eq ⟨⟨_, hk R, rfl⟩, by rintro _ ⟨k', hk', rfl⟩; exact h R k' hk'⟩
  have hpos : ∀ {k : G.ProdFun}, (∀ R, k R ∈ K R) → G.IsUnnormalizedShares k := fun hk R =>
    hK R _ (hk R)
  constructor
  · obtain ⟨m₁, h1, h2, h3⟩ := exists_cheapest_extreme_shares hG hγ hc hne hK
    have h1' : ∀ R, m₁ R ∈ K R := fun R => (h1 R).1
    have heq : G.chargedLfp γ m = G.chargedLfp γ m₁ := funext fun R =>
      le_antisymm (hmin m₁ (fun R _ => h1' R) R) (h2 m hm R)
    rintro rfl
    rw [heq, hval h1' h3]
    exact funext (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ (hpos h1') hG).2
  · intro h
    obtain ⟨m₁, h1, h2⟩ := exists_extreme_rowValue_le hγ hc hne hK hx
    have h1' : ∀ R, m₁ R ∈ K R := fun R => (h1 R).1
    have hx1 : G.IsNonnegFixedPoint γ m₁ x := ⟨hx, fun R => by
      rw [← hval h1' h2]; exact congrFun h R⟩
    have hx2 := ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ (hpos h1') hx1
    have hmp := hpos fun R => hm R trivial
    refine funext fun R => le_antisymm ?_ (hx2 ▸ hmin m₁ (fun R _ => h1' R) R)
    refine ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hmp ⟨hx, fun R => ?_⟩
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hmp hG).isSupersolution R
    rw [← rowValue_eq_chargedPhiAtShares]
    calc x R = rowValue γ x R (m₁ R) := by rw [rowValue_eq_chargedPhiAtShares]; exact (hx1.2 R).symm
      _ ≤ _ := h2 R _ (hm R trivial)

/-- **The dearest solved charge is the only nonnegative fixed point of the maximum operator.** Let
`m` be allowed shares with the largest solved charge at every rule. For `x ≥ 0`: `x = Γ̄_m` iff `x`
is a fixed point of `Skeleton.chargedPhiMaxOver`. Here the skeleton is productive, the charge is
positive and every rule has a nonempty compact set of positive rows. -/
theorem eq_chargedLfp_iff_chargedPhiMaxOver_eq {m : G.ProdFun} (hm : m ∈ Set.univ.pi K)
    (hmax : ∀ m' ∈ Set.univ.pi K, ∀ R, G.chargedLfp γ m' R ≤ G.chargedLfp γ m R) {x : V → ℝ}
    (hx : ∀ R, 0 ≤ x R) : x = G.chargedLfp γ m ↔ chargedPhiMaxOver K γ x = x := by
  have hval : ∀ {y : V → ℝ} {k : G.ProdFun}, (∀ R, k R ∈ K R) →
      (∀ R, ∀ k' ∈ K R, rowValue γ y R k' ≤ rowValue γ y R (k R)) →
      chargedPhiMaxOver K γ y = G.chargedPhiAtShares γ k y := fun {y k} hk h => funext fun R => by
    rw [← rowValue_eq_chargedPhiAtShares]
    exact IsGreatest.csSup_eq ⟨⟨_, hk R, rfl⟩, by rintro _ ⟨k', hk', rfl⟩; exact h R k' hk'⟩
  have hpos : ∀ {k : G.ProdFun}, (∀ R, k R ∈ K R) → G.IsUnnormalizedShares k := fun hk R =>
    hK R _ (hk R)
  constructor
  · obtain ⟨m₁, h1, h2, h3⟩ := exists_dearest_extreme_shares hG hγ hc hne hK
    have h1' : ∀ R, m₁ R ∈ K R := fun R => (h1 R).1
    have heq : G.chargedLfp γ m = G.chargedLfp γ m₁ := funext fun R =>
      le_antisymm (h2 m hm R) (hmax m₁ (fun R _ => h1' R) R)
    rintro rfl
    rw [heq, hval h1' h3]
    exact funext (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ (hpos h1') hG).2
  · intro h
    obtain ⟨m₁, h1, h2⟩ := exists_extreme_le_rowValue hγ hc hne hK hx
    have h1' : ∀ R, m₁ R ∈ K R := fun R => (h1 R).1
    have hx1 : G.IsNonnegFixedPoint γ m₁ x := ⟨hx, fun R => by
      rw [← hval h1' h2]; exact congrFun h R⟩
    have hx2 := ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ (hpos h1') hx1
    have hmp := hpos fun R => hm R trivial
    refine funext fun R => le_antisymm (hx2 ▸ hmax m₁ (fun R _ => h1' R) R) ?_
    refine ChargedLfp.chargedLfp_le_of_isSupersolution hγ hmp ⟨hx, fun R => ?_⟩ R
    rw [← rowValue_eq_chargedPhiAtShares]
    calc _ ≤ rowValue γ x R (m₁ R) := h2 R _ (hm R trivial)
      _ = x R := by rw [rowValue_eq_chargedPhiAtShares]; exact hx1.2 R

end Product

/-! ### Boxes of shares -/

section Families

variable (hG : G.Productive) (hγ : G.IsPositiveCharge γ)

include hG hγ

/-- **Every member of a box of shares prices, and some vertices are optimal.** On a productive
skeleton, at a positive charge, let every share stay between a positive lower bound and an upper
bound and every row keep a given total, some row being allowed at every rule. There are shares
`m₋` and `m₊` of the box with at most one production strictly between its bounds at every rule, such
that every member `m'` of the box has a solved charge, the only nonnegative fixed point of its
pricing equation, and `Γ̄_{m₋} ≤ Γ̄_{m'} ≤ Γ̄_{m₊}` at every rule. With the production
counts as totals the members are the share vectors of the box. -/
theorem exists_vertex_shares_of_box {lo hi : G.ProdFun} {c : V → ℝ} (hlo : ∀ R p, 0 < lo R p)
    (hne : ∀ R, (RowPolytope.boxRows (lo R) (hi R) (c R)).Nonempty) :
    ∃ m₁ m₂ : G.ProdFun, (∀ R, m₁ R ∈ RowPolytope.boxRows (lo R) (hi R) (c R)) ∧
      (∀ R, m₂ R ∈ RowPolytope.boxRows (lo R) (hi R) (c R)) ∧
      (∀ R (p q : G.Production R), lo R p < m₁ R p → m₁ R p < hi R p → lo R q < m₁ R q →
        m₁ R q < hi R q → p = q) ∧
      (∀ R (p q : G.Production R), lo R p < m₂ R p → m₂ R p < hi R p → lo R q < m₂ R q →
        m₂ R q < hi R q → p = q) ∧
      ∀ m' : G.ProdFun, (∀ R, m' R ∈ RowPolytope.boxRows (lo R) (hi R) (c R)) →
        (∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ m' Γ ↔ G.chargedLfp γ m' = Γ) ∧
          ∀ R, G.chargedLfp γ m₁ R ≤ G.chargedLfp γ m' R ∧
            G.chargedLfp γ m' R ≤ G.chargedLfp γ m₂ R := by
  have hc := fun R => RowPolytope.isCompact_boxRows (lo R) (hi R) (c R)
  have hK : ∀ R, ∀ k ∈ RowPolytope.boxRows (lo R) (hi R) (c R), ∀ p, 0 < k p := fun R k hk p =>
    (hlo R p).trans_le (hk.1 p).1
  obtain ⟨m₁, h1, h2, -⟩ := exists_cheapest_extreme_shares hG hγ hc hne hK
  obtain ⟨m₂, h3, h4, -⟩ := exists_dearest_extreme_shares hG hγ hc hne hK
  refine ⟨m₁, m₂, fun R => (h1 R).1, fun R => (h3 R).1,
    fun R p q => RowPolytope.eq_of_mem_extremePoints_boxRows (h1 R),
    fun R p q => RowPolytope.eq_of_mem_extremePoints_boxRows (h3 R), fun m' hm' =>
        ⟨fun Γ => ?_, fun R =>
      ⟨h2 m' (fun R _ => hm' R) R, h4 m' (fun R _ => hm' R) R⟩⟩⟩
  have hp : G.IsUnnormalizedShares m' := fun R => hK R _ (hm' R)
  exact ⟨ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hp,
    fun h => h ▸ ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hp hG⟩

/-- **Above a floor on the shares, some optimal shares keep all productions but at most one at the
floor.** On a productive skeleton, at a positive charge, let every share be at least a positive
floor of its own and every row keep a given total, some row being allowed at every rule. Some such
shares are cheapest and some are dearest at every rule at once, and each has at every rule at most
one production above its floor. -/
theorem exists_vertex_shares_of_floor {lo : G.ProdFun} {c : V → ℝ} (hlo : ∀ R p, 0 < lo R p)
    (hne : ∀ R, (RowPolytope.floorRows (lo R) (c R)).Nonempty) :
    ∃ m₁ m₂ : G.ProdFun, (∀ R, m₁ R ∈ RowPolytope.floorRows (lo R) (c R)) ∧
      (∀ R, m₂ R ∈ RowPolytope.floorRows (lo R) (c R)) ∧
      (∀ R (p q : G.Production R), lo R p < m₁ R p → lo R q < m₁ R q → p = q) ∧
      (∀ R (p q : G.Production R), lo R p < m₂ R p → lo R q < m₂ R q → p = q) ∧
      ∀ m' : G.ProdFun, (∀ R, m' R ∈ RowPolytope.floorRows (lo R) (c R)) → ∀ R,
        G.chargedLfp γ m₁ R ≤ G.chargedLfp γ m' R ∧ G.chargedLfp γ m' R ≤ G.chargedLfp γ m₂ R := by
  have hc := fun R => RowPolytope.isCompact_floorRows (lo R) (c R)
  have hK : ∀ R, ∀ k ∈ RowPolytope.floorRows (lo R) (c R), ∀ p, 0 < k p := fun R k hk p =>
    (hlo R p).trans_le (hk.1 p)
  obtain ⟨m₁, h1, h2, -⟩ := exists_cheapest_extreme_shares hG hγ hc hne hK
  obtain ⟨m₂, h3, h4, -⟩ := exists_dearest_extreme_shares hG hγ hc hne hK
  exact ⟨m₁, m₂, fun R => (h1 R).1, fun R => (h3 R).1,
    fun R p q => RowPolytope.eq_of_mem_extremePoints_floorRows (h1 R),
    fun R p q => RowPolytope.eq_of_mem_extremePoints_floorRows (h3 R), fun m' hm' R =>
      ⟨h2 m' (fun R _ => hm' R) R, h4 m' (fun R _ => hm' R) R⟩⟩

/-- **Averages of finitely many rows.** On a productive skeleton, at a positive charge, let every
rule choose its row from the convex hull of a finite nonempty set `F_R` of positive rows. Some
shares with every row in the finite sets are cheapest, and some are dearest, at every rule among all
the choices from the hulls. -/
theorem exists_vertex_shares_of_convexHull {F : ∀ R, Set (G.Production R → ℝ)}
    (hF : ∀ R, (F R).Finite) (hne : ∀ R, (F R).Nonempty) (hpos : ∀ R, ∀ k ∈ F R, ∀ p, 0 < k p) :
    ∃ m₁ m₂ : G.ProdFun, (∀ R, m₁ R ∈ F R) ∧ (∀ R, m₂ R ∈ F R) ∧
      ∀ m' : G.ProdFun, (∀ R, m' R ∈ convexHull ℝ (F R)) → ∀ R,
        G.chargedLfp γ m₁ R ≤ G.chargedLfp γ m' R ∧ G.chargedLfp γ m' R ≤ G.chargedLfp γ m₂ R := by
  have hc := fun R => (hF R).isCompact_convexHull (𝕜 := ℝ)
  have hne' : ∀ R, (convexHull ℝ (F R)).Nonempty := fun R => (hne R).convexHull
  have hK : ∀ R, ∀ k ∈ convexHull ℝ (F R), ∀ p, 0 < k p := fun R k hk p => by
    have h1 : Convex ℝ {k : G.Production R → ℝ | 0 < k p} :=
      convex_halfSpace_gt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) 0
    exact convexHull_min (fun k hk => hpos R k hk p) h1 hk
  obtain ⟨m₁, h1, h2, -⟩ := exists_cheapest_extreme_shares hG hγ hc hne' hK
  obtain ⟨m₂, h3, h4, -⟩ := exists_dearest_extreme_shares hG hγ hc hne' hK
  exact ⟨m₁, m₂, fun R => extremePoints_convexHull_subset (h1 R),
    fun R => extremePoints_convexHull_subset (h3 R), fun m' hm' R =>
      ⟨h2 m' (fun R _ => hm' R) R, h4 m' (fun R _ => hm' R) R⟩⟩

end Families

end Skeleton

end PricedGrammars

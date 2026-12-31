/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Estimation.BranchingDivergenceWitness
import PricedGrammars.Pricing.MaskLimitOperator

/-!
# Witnesses: the limit rows of a mask at a rule that cannot finish without the masked productions

Two one-rule grammars at equal shares, each with one kept production that references the rule, at
any fixed positive charge, and every other production priced at `g → ∞`. The rule does not derive
through the kept production, so the rows converge to the pricing output of the largest fixed point
of the limit operator (`MaskLimitOperator.tendsto_pricingOutput`), where the priced-out productions
keep mass.

* `R → ⟨R⟩ | ⟨R⟩ | ε` (`SlopeGapWitness.skeleton`) with one of the two stays kept: the limit
  equation is `y = 3/(1/y + 1/(1 + y) + 1)`, with positive root `√2`, and the rows tend to
  `(1/3, √2/(3(1 + √2)), √2/3)`; the spectral radius of the mean matrix tends to
  `1/3 + √2/(3(1 + √2)) = 0.5286…`, below the share `2/3` of the two stays.
* `R → ⟨R⟩⟨R⟩ | ε` (`BranchingDivergence.treeSkeleton`) with the branching production kept: the
  limit equation is `y = 2/(1/(2y) + 1)`, with positive root `3/2`, and the rows tend to
  `(1/4, 3/4)`.

## Main definitions

* `PricedGrammars.MaskLimitRows.oneStay`, `PricedGrammars.MaskLimitRows.branching` — the kept sets.
* `PricedGrammars.MaskLimitRows.staySplit`, `PricedGrammars.MaskLimitRows.branchSplit` — the charge
  `a` on the kept production and `b` on the others.

## Main results

* `PricedGrammars.MaskLimitRows.tendsto_pricingOutput_unit` — on a one-rule skeleton whose rule does
  not derive through the kept productions, the rows of the family tend to the pricing output of a
  positive fixed point of the limit operator that is above every positive one. Here the charge is
  positive, `m` is a share vector and no production has charge zero at that point under the limit
  function.
* `PricedGrammars.MaskLimitRows.tendsto_oneStay_rows` — the limit rows and the limit radius of the
  first grammar.
* `PricedGrammars.MaskLimitRows.tendsto_branching_rows` — the limit rows of the second.

## Modeling decisions

* **The family** is `γ` on the kept production and `g` on every other, with any nonnegative fixed
  points `Γg g` at `g > 0`; nothing is read at `g ≤ 0`.
* **The largest fixed point** is given by its value; that it is the largest is checked on the
  one-variable equation.

## Scope

`tendsto_pricingOutput_unit` holds on every one-rule skeleton under its hypotheses; the other
statements are about two concrete skeletons at equal shares. The rate of convergence is not
computed.

## Tags

witness, mask, limit operator, pricing output
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace MaskLimitRows

open Skeleton BranchingDivergence

/-- **The limit rows on one rule.** On a one-rule skeleton whose rule does not derive through the
kept productions, with the charge `γ` on the kept productions and `g·γ` off them, the rows tend, as
`g → ∞`, to the pricing output at a positive fixed point `y₀` of the charged operator at the limit
function (`0` on the kept productions, `γ` off them) that is above every positive one. Here `γ` is a
positive charge, `m` is a share vector, the rule keeps at least one production, and at `y₀` under
the limit function the charge through every production is nonzero. For every `g > 0`, `Γg g` is a
nonnegative fixed point of the charged operator at `m` and the charge `γg g` so formed. -/
theorem tendsto_pricingOutput_unit {G : Skeleton Unit} {γ m γlim : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (A : G.KeptSet)
    (hdiv : ¬ (G.maskSub A).IsProductive ()) (γg : ℝ → G.ProdFun)
    (hkeep : ∀ (g : ℝ) (R : Unit) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hoff : ∀ (g : ℝ) (R : Unit) (p : G.Production R), p ∉ A R → γg g R p = g * γ R p)
    (Γg : ℝ → Unit → ℝ) (hΓg : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (γg g) m (Γg g))
    (hlimKeep : ∀ (R : Unit) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : Unit) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hne : ∀ p : G.Production (), G.prodCharge γlim (fun _ => y₀) p ≠ 0)
    (hfix : G.chargedPhiAtShares γlim m (fun _ => y₀) () = y₀)
    (hmax : ∀ y : ℝ, 0 < y → G.chargedPhiAtShares γlim m (fun _ => y) () = y → y ≤ y₀)
    (p : G.Production ()) :
    Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) () p) atTop
      (𝓝 (G.pricingOutput γlim m (fun _ => y₀) () p)) := by
  have hdiv' : ∀ R : Unit, ¬ G.IsMaskProductive A R := fun R h =>
    hdiv ((isProductive_maskSub_iff G A).2 h)
  refine MaskLimitOperator.tendsto_pricingOutput G γ m hγ hm A A.2 γg hkeep hoff Γg hΓg γlim
    hlimKeep hlimOff (fun _ => y₀)
    ⟨fun _ => hy₀.le, fun S hS => absurd hS (hdiv' S), fun _ _ => Or.inr ⟨hne, hfix⟩⟩
    (fun y hy _ hy' S => ?_) () hdiv p
  rcases (hy ()).eq_or_lt with h0 | h0
  · exact (h0.symm.trans_le hy₀.le : y () ≤ y₀)
  · rcases hy' () hdiv with ⟨_, h⟩ | ⟨_, h⟩
    · exact (h.trans_le hy₀.le : y () ≤ y₀)
    · exact hmax (y ()) h0 h

/-! ### Two stays, one kept -/

/-- **The kept set of one stay** of `R → ⟨R⟩ | ⟨R⟩ | ε`: production `0`. -/
def oneStay : SlopeGapWitness.skeleton.KeptSet :=
  ⟨fun _ => {(0 : Fin 3)}, fun _ => ⟨(0 : Fin 3), Finset.mem_singleton_self _⟩⟩

/-- **The charge `a` on the kept stay and `b` on the other stay and the exit** of
`R → ⟨R⟩ | ⟨R⟩ | ε`. -/
def staySplit (a b : ℝ) : SlopeGapWitness.skeleton.ProdFun :=
  fun _ (p : Fin 3) => if p = 0 then a else b

/-- The rule of `R → ⟨R⟩ | ⟨R⟩ | ε` does not derive through the kept stay alone. -/
theorem not_isProductive_oneStay :
    ¬ (SlopeGapWitness.skeleton.maskSub oneStay).IsProductive () := by
  intro h
  suffices H : ∀ R : Unit, (SlopeGapWitness.skeleton.maskSub oneStay).IsProductive R → False from
    H () h
  intro R h
  induction h with
  | @step R p _ ih =>
    refine ih () ?_
    have hp : p.1 = (0 : Fin 3) := Finset.mem_singleton.1 p.2
    change (if (show Fin 3 from p.1).val ≤ 1 then 1 else 0) ≠ 0
    rw [show (show Fin 3 from p.1) = 0 from hp]; decide

/-- The production charge on `R → ⟨R⟩ | ⟨R⟩ | ε`. -/
theorem prodCharge_stay (γ : SlopeGapWitness.skeleton.ProdFun) (x : Unit → ℝ) (p : Fin 3) :
    SlopeGapWitness.skeleton.prodCharge γ x (R := ()) p =
      γ () p + (if p.val ≤ 1 then x () else 0) := by
  simp [Skeleton.prodCharge]

/-- The charged operator on `R → ⟨R⟩ | ⟨R⟩ | ε` at equal shares, at the limit function (`0` on the
kept stay, `1` on the other two productions) and a constant state `y`. -/
theorem chargedPhiAtShares_staySplit (y : ℝ) :
    SlopeGapWitness.skeleton.chargedPhiAtShares (staySplit 0 1)
      SlopeGapWitness.skeleton.equalShares (fun _ => y) () = 3 / (y⁻¹ + (1 + y)⁻¹ + 1) := by
  rw [Skeleton.chargedPhiAtShares, SlopeGapWitness.skeleton_n, Fin.sum_univ_three]
  simp [prodCharge_stay, staySplit, Skeleton.equalShares, Skeleton.unitCharge]

/-- **One of two stays kept.** On `R → ⟨R⟩ | ⟨R⟩ | ε` at equal shares, with one stay at any fixed
charge `a > 0` and the other stay and the exit at the charge `g`, as `g → ∞` the rows tend to
`(1/3, √2/(3(1 + √2)), √2/3)` and the spectral radius of the mean matrix to `1/3 + √2/(3(1 + √2))`,
which is below `2/3`. Here `Γg g` is, at every `g > 0`, a nonnegative fixed point at these charges
and equal shares, and the rows are the pricing output read at it. -/
theorem tendsto_oneStay_rows {a : ℝ} (ha : 0 < a) (Γg : ℝ → Unit → ℝ)
    (hΓg : ∀ g : ℝ, 0 < g → SlopeGapWitness.skeleton.IsNonnegFixedPoint (staySplit a g)
      SlopeGapWitness.skeleton.equalShares (Γg g)) :
    Tendsto (fun g => SlopeGapWitness.skeleton.pricingOutput (staySplit a g)
      SlopeGapWitness.skeleton.equalShares (Γg g) () (0 : Fin 3)) atTop (𝓝 (1 / 3)) ∧
    Tendsto (fun g => SlopeGapWitness.skeleton.pricingOutput (staySplit a g)
      SlopeGapWitness.skeleton.equalShares (Γg g) () (1 : Fin 3)) atTop
        (𝓝 (√2 / (3 * (1 + √2)))) ∧
    Tendsto (fun g => SlopeGapWitness.skeleton.pricingOutput (staySplit a g)
      SlopeGapWitness.skeleton.equalShares (Γg g) () (2 : Fin 3)) atTop (𝓝 (√2 / 3)) ∧
    Tendsto (fun g => Matrix.realRadius (SlopeGapWitness.skeleton.meanMat (staySplit a g)
      SlopeGapWitness.skeleton.equalShares (Γg g))) atTop (𝓝 (1 / 3 + √2 / (3 * (1 + √2)))) ∧
    1 / 3 + √2 / (3 * (1 + √2)) < 2 / 3 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key := tendsto_pricingOutput_unit (G := SlopeGapWitness.skeleton) (γ := staySplit a 1)
    (m := SlopeGapWitness.skeleton.equalShares) (γlim := staySplit 0 1)
    (fun _ (p : Fin 3) => by
      change 0 < if p = 0 then a else 1
      split_ifs <;> positivity)
    isShareVector_equalShares oneStay not_isProductive_oneStay (fun g => staySplit a g)
    (fun g _ p hp => (if_pos (Finset.mem_singleton.1 hp)).trans
      (if_pos (Finset.mem_singleton.1 hp)).symm)
    (fun g _ p hp => (if_neg (fun h => hp (Finset.mem_singleton.2 h))).trans (by
      rw [show staySplit a 1 () p = 1 from if_neg fun h => hp (Finset.mem_singleton.2 h),
        mul_one]))
    Γg hΓg
    (fun _ p hp => if_pos (Finset.mem_singleton.1 hp))
    (fun _ p hp => (if_neg (fun h => hp (Finset.mem_singleton.2 h))).trans
      (if_neg (fun h => hp (Finset.mem_singleton.2 h))).symm)
    h2
    (fun (p : Fin 3) => by
      rw [prodCharge_stay]
      have h1 : (1 : ℝ) + √2 ≠ 0 := by positivity
      fin_cases p
      · simp [staySplit]
      · simp [staySplit, h1]
      · simp [staySplit])
    (by
      rw [chargedPhiAtShares_staySplit]
      have : (1 + √2) ≠ 0 := by positivity
      field_simp; nlinarith)
    (fun y hy heq => by
      rw [chargedPhiAtShares_staySplit] at heq
      have h1 : (1 + y) ≠ 0 := by positivity
      have h3 : y * y = 2 := by field_simp at heq; nlinarith
      exact (Real.le_sqrt hy.le (by norm_num)).2 (by nlinarith))
  have hval : ∀ p : Fin 3, SlopeGapWitness.skeleton.pricingOutput (staySplit 0 1)
      SlopeGapWitness.skeleton.equalShares (fun _ => √2) () p =
      √2 / (3 * ((if p = 0 then 0 else 1) + if p.val ≤ 1 then √2 else 0)) := by
    intro p
    rw [Skeleton.pricingOutput_apply, prodCharge_stay, SlopeGapWitness.skeleton_n]
    simp [Skeleton.equalShares, Skeleton.unitCharge, staySplit]
  have k0 := key (0 : Fin 3)
  have k1 := key (1 : Fin 3)
  have k2 := key (2 : Fin 3)
  rw [hval] at k0 k1 k2
  have e0 : √2 / (3 * ((if (0 : Fin 3) = 0 then 0 else 1) +
      if (0 : Fin 3).val ≤ 1 then √2 else 0)) = 1 / 3 := by simp; field_simp
  have e1 : √2 / (3 * ((if (1 : Fin 3) = 0 then 0 else 1) +
      if (1 : Fin 3).val ≤ 1 then √2 else 0)) = √2 / (3 * (1 + √2)) := by simp
  have e2 : √2 / (3 * ((if (2 : Fin 3) = 0 then 0 else 1) +
      if (2 : Fin 3).val ≤ 1 then √2 else 0)) = √2 / 3 := by simp
  rw [e0] at k0
  rw [e1] at k1
  rw [e2] at k2
  refine ⟨k0, k1, k2, ?_, ?_⟩
  · refine (k0.add k1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with g hg
    have hentry : SlopeGapWitness.skeleton.meanMat (staySplit a g)
        SlopeGapWitness.skeleton.equalShares (Γg g) () () =
        SlopeGapWitness.skeleton.pricingOutput (staySplit a g)
          SlopeGapWitness.skeleton.equalShares (Γg g) () (0 : Fin 3) +
        SlopeGapWitness.skeleton.pricingOutput (staySplit a g)
          SlopeGapWitness.skeleton.equalShares (Γg g) () (1 : Fin 3) := by
      rw [Skeleton.meanMat_apply, Fin.sum_univ_three]
      simp [SlopeGapWitness.skeleton]
    have hpos : SlopeGapWitness.skeleton.IsPositiveCharge (staySplit a g) := fun _ (p : Fin 3) => by
      change 0 < if p = 0 then a else g
      split_ifs <;> positivity
    have h0 : ∀ p : Fin 3, 0 ≤ SlopeGapWitness.skeleton.pricingOutput (staySplit a g)
        SlopeGapWitness.skeleton.equalShares (Γg g) () p := fun p =>
      (UnnormalizedSharePricing.isProperLaw_pricingOutput hpos isShareVector_equalShares.1
        (hΓg g hg)).1 () p
    rw [Matrix.realRadius_unit (by rw [hentry]; exact add_nonneg (h0 0) (h0 1)), hentry]
  · have h4 : √2 / (3 * (1 + √2)) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith

/-! ### The branching production kept -/

/-- **The kept set of the branching production** of `R → ⟨R⟩⟨R⟩ | ε`. -/
def branching : treeSkeleton.KeptSet :=
  ⟨fun _ => {true}, fun _ => ⟨true, Finset.mem_singleton_self _⟩⟩

/-- **The charge `a` on the branching production and `b` on the exit** of `R → ⟨R⟩⟨R⟩ | ε`. -/
def branchSplit (a b : ℝ) : treeSkeleton.ProdFun := fun _ (p : Bool) => if p then a else b

/-- The rule of `R → ⟨R⟩⟨R⟩ | ε` does not derive through the branching production alone. -/
theorem not_isProductive_branching : ¬ (treeSkeleton.maskSub branching).IsProductive () := by
  intro h
  suffices H : ∀ R : Unit, (treeSkeleton.maskSub branching).IsProductive R → False from H () h
  intro R h
  induction h with
  | @step R p _ ih =>
    refine ih () ?_
    have hp : p.1 = true := Finset.mem_singleton.1 p.2
    change (if (show Bool from p.1) then 2 else 0) ≠ 0
    rw [show (show Bool from p.1) = true from hp]; decide

/-- The production charge on `R → ⟨R⟩⟨R⟩ | ε`. -/
theorem prodCharge_branch (γ : treeSkeleton.ProdFun) (x : Unit → ℝ) (p : Bool) :
    treeSkeleton.prodCharge γ x (R := ()) p = γ () p + if p then 2 * x () else 0 := by
  change γ () p + ∑ S : Unit, (treeSkeleton.mult () p S : ℝ) * x S = _
  cases p <;> simp

/-- The charged operator on `R → ⟨R⟩⟨R⟩ | ε` at equal shares, at the limit function (`0` on the
branching production, `1` on the exit) and a constant state `y`. -/
theorem chargedPhiAtShares_branchSplit (y : ℝ) :
    treeSkeleton.chargedPhiAtShares (branchSplit 0 1) treeSkeleton.equalShares (fun _ => y) () =
      2 / ((2 * y)⁻¹ + 1) := by
  change ((treeSkeleton.n () : ℝ) / ∑ p : Bool, treeSkeleton.equalShares () p *
    (treeSkeleton.prodCharge (branchSplit 0 1) (fun _ => y) (R := ()) p)⁻¹) = _
  rw [treeSkeleton_n, Fintype.sum_bool, prodCharge_branch, prodCharge_branch]
  simp [branchSplit, Skeleton.equalShares, Skeleton.unitCharge]

/-- **The branching production kept.** On `R → ⟨R⟩⟨R⟩ | ε` at equal shares, with the branching
production at any fixed charge `a > 0` and the exit at the charge `g`, as `g → ∞` the rows tend to
`(1/4, 3/4)`. Here `Γg g` is, at every `g > 0`, a nonnegative fixed point at these charges and equal
shares, and the rows are the pricing output read at it. -/
theorem tendsto_branching_rows {a : ℝ} (ha : 0 < a) (Γg : ℝ → Unit → ℝ)
    (hΓg : ∀ g : ℝ, 0 < g → treeSkeleton.IsNonnegFixedPoint (branchSplit a g)
      treeSkeleton.equalShares (Γg g)) :
    Tendsto (fun g => treeSkeleton.pricingOutput (branchSplit a g)
      treeSkeleton.equalShares (Γg g) () true) atTop (𝓝 (1 / 4)) ∧
    Tendsto (fun g => treeSkeleton.pricingOutput (branchSplit a g)
      treeSkeleton.equalShares (Γg g) () false) atTop (𝓝 (3 / 4)) := by
  have key := tendsto_pricingOutput_unit (G := treeSkeleton) (γ := branchSplit a 1)
    (m := treeSkeleton.equalShares) (γlim := branchSplit 0 1) (y₀ := 3 / 2)
    (fun _ (p : Bool) => by cases p <;> simp [branchSplit, ha])
    isShareVector_equalShares branching not_isProductive_branching (fun g => branchSplit a g)
    (fun g _ p hp => by
      have hp' : p = true := Finset.mem_singleton.1 hp
      subst hp'; rfl)
    (fun g _ p hp => by
      have hp' : p = false := by
        rcases Bool.eq_false_or_eq_true p with h | h
        · exact absurd (Finset.mem_singleton.2 h) hp
        · exact h
      subst hp'; simp [branchSplit])
    Γg hΓg
    (fun _ p hp => by
      have hp' : p = true := Finset.mem_singleton.1 hp
      subst hp'; rfl)
    (fun _ p hp => by
      have hp' : p = false := by
        rcases Bool.eq_false_or_eq_true p with h | h
        · exact absurd (Finset.mem_singleton.2 h) hp
        · exact h
      subst hp'; rfl)
    (by norm_num)
    (fun (p : Bool) => by
      rw [prodCharge_branch]
      cases p <;> simp [branchSplit])
    (by rw [chargedPhiAtShares_branchSplit]; norm_num)
    (fun y hy heq => by
      rw [chargedPhiAtShares_branchSplit] at heq
      field_simp at heq
      nlinarith)
  have e1 : treeSkeleton.pricingOutput (branchSplit 0 1) treeSkeleton.equalShares
      (fun _ => 3 / 2) () true = 1 / 4 := by
    change treeSkeleton.equalShares () true * (3 / 2) / ((treeSkeleton.n () : ℝ) *
      treeSkeleton.prodCharge (branchSplit 0 1) (fun _ => 3 / 2) (R := ()) true) = _
    rw [prodCharge_branch, treeSkeleton_n]
    norm_num [branchSplit, Skeleton.equalShares, Skeleton.unitCharge]
  have e0 : treeSkeleton.pricingOutput (branchSplit 0 1) treeSkeleton.equalShares
      (fun _ => 3 / 2) () false = 3 / 4 := by
    change treeSkeleton.equalShares () false * (3 / 2) / ((treeSkeleton.n () : ℝ) *
      treeSkeleton.prodCharge (branchSplit 0 1) (fun _ => 3 / 2) (R := ()) false) = _
    rw [prodCharge_branch, treeSkeleton_n]
    norm_num [branchSplit, Skeleton.equalShares, Skeleton.unitCharge]
  have k1 := key true
  have k0 := key false
  rw [e1] at k1
  rw [e0] at k0
  exact ⟨k1, k0⟩

end MaskLimitRows

end PricedGrammars

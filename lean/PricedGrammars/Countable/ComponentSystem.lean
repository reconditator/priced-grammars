/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Moments
public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The system on a set of rules: outside references moved into the charge

Let `A` be a set of rules of a countable skeleton and `x ∈ [0, ∞]^V` a vector. The *system on
`A`* is the countable skeleton whose rules are those of `A`, with their productions, and whose
productions keep only the references into `A`: every reference leaving `A` is cut. What the cut
references carried is moved into the charge: the *effective charge* of a production `p` of a rule
of `A` is `γ(p) + Σ_{S ∉ A} c_p(S)·x(S)`. Where `x` is finite off `A`, the production charge of
`p` in the system on `A` at `x` restricted to `A` is the production charge of `p` in the whole
skeleton at `x`; hence the charged operator, the pricing output and the mean matrix of the system on
`A` are those of the whole skeleton read on `A`. In particular `x` is fixed by the charged operator
at every rule of `A` exactly when its restriction is a fixed point of the system on `A` at the
effective charges of `x`. At a component of the dependency relation the system on `A` is the
component with the references into strictly lower components moved into the charge.

## Main definitions

* `CountableSkeleton.componentSkeleton` — the system on a set `A` of rules: the rules of `A`, their
  productions, the references of each production restricted to `A`.
* `CountableSkeleton.effectiveCharge` — `γ(p) + Σ_{S ∉ A} c_p(S)·x(S)` on the productions of the
  system on `A` (JUNK VALUE: a reference to a rule outside `A` where `x = ⊤` contributes `0`).

## Main results

* `CountableSkeleton.coe_effectiveCharge` — where `x` is finite off `A`, the effective charge in
  `[0, ∞]` is `γ(p) + Σ_S c_p(S)·𝟙_{S ∉ A}·x(S)`.
* `CountableSkeleton.prodCharge_componentSkeleton`,
  `CountableSkeleton.chargedPhiAtShares_componentSkeleton`,
  `CountableSkeleton.pricingOutput_componentSkeleton`,
  `CountableSkeleton.meanMatrix_pricingOutput_componentSkeleton` — where `x` is finite off `A`:
  the production charge, the charged operator, the pricing output and the mean
  matrix of the system on `A` at the effective charges of `x` are the whole skeleton's at `x`.
* `CountableSkeleton.chargedPhiAtShares_componentSkeleton_eq_iff`,
  `CountableSkeleton.isSolvedCharge_componentSkeleton_iff` — where `x` is finite off `A`: the
  restriction of `x` is a fixed point (a solved charge) of the system on `A` at the effective
  charges of `x` iff `x` is fixed by the charged operator (and finite and positive) at every rule of
  `A`.
* `CountableSkeleton.IsSolvedCharge.componentSkeleton` — a solved charge restricts to a solved
  charge of the system on any set of rules, at its own effective charges.
* `CountableSkeleton.effectiveCharge_congr` — the effective charges depend only on the values at
  the rules outside `A` that `A` references.
* `CountableSkeleton.IsPositiveCharge.componentSkeleton`,
  `CountableSkeleton.HasPositiveRuleFloor.componentSkeleton` — a charge positive on every
  production, and the positive rule floor (RF), pass to the system on `A` at any effective charges.
* `CountableSkeleton.IsSolvedCharge.chargedLfp_componentSkeleton` — with finitely many
  rules in `A`, at a charge positive on every production, share scale at most one and (RF): the
  restriction of a solved charge is the least fixed point of the system on `A` at its effective
  charges.

## Modeling decisions

* **Any set of rules.** The system is built on any set `A`, as a countable skeleton on the subtype
  `↥A`; a component (`CountableSkeleton.Component.rules`) is one instance. Its productions are the
  ambient productions (definitionally), so the shares of the system on `A` are the ambient shares
  read at `R.1`, written `fun R => m R.1`, with the same share scale.
* **The effective charge is a charge.** It is valued in `ℝ≥0` like every charge, so it reads `x`
  through `ENNReal.toNNReal`; every statement that compares it with `[0, ∞]` quantities assumes
  `x` finite at the rules outside `A` (a solved charge is finite everywhere).
* **Cut references are counted with multiplicity**: the sum runs over the reference multiset's
  support with the indicator of the complement of `A`.

## Scope

Nothing here orders the components or proves uniqueness on infinitely many rules; that is
`PricedGrammars/Countable/WellFoundedClass.lean`. The least fixed point of the system on `A` is
identified with the restriction of a solved charge only for finitely many rules in `A` and under
(RF). No bottom-up construction of a fixed point from the systems on the components is given (under
(RF), where a solved charge exists, the least fixed point of the whole skeleton is one:
`CountableSkeleton.isSolvedCharge_chargedLfp_of_isSolvedCharge`).

## Tags

countable skeleton, component, effective charge, component system, charged operator, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The system on a set `A` of rules**: the countable skeleton whose rules are those of `A`,
with their productions, and whose productions keep the references into `A` only (every reference
leaving `A` is cut). -/
abbrev componentSkeleton (A : Set V) : CountableSkeleton A where
  Production R := G.Production R.1
  countable R := G.countable R.1
  nonempty R := G.nonempty R.1
  mult R p := (G.mult R.1 p).subtypeDomain (· ∈ A)

/-- **The effective charge** on the system on `A` at a vector `x`: a production `p` of a rule of
`A` is charged `γ(p) + Σ_{S ∉ A} c_p(S)·x(S)`, its own charge plus the expected charge of the
references it makes outside `A`. JUNK VALUE: a reference outside `A` to a rule where `x = ⊤`
contributes `0`. -/
def effectiveCharge (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) (A : Set V) :
    ∀ R, (G.componentSkeleton A).Production R → ℝ≥0 :=
  fun R p => γ R.1 p + ∑ S ∈ (G.mult R.1 p).support,
    (G.mult R.1 p S : ℝ≥0) * Aᶜ.indicator (fun S => (x S).toNNReal) S

variable {G}

variable {A : Set V} {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
  {x y : V → ℝ≥0∞}

theorem componentSkeleton_mult_apply (R : A) (p : (G.componentSkeleton A).Production R) (S : A) :
    (G.componentSkeleton A).mult R p S = G.mult R.1 p S.1 := rfl

/-- The share scale of the ambient shares on the system on `A` is the ambient share scale. -/
@[simp]
theorem shareScale_componentSkeleton (m : ∀ R, G.Production R → ℝ≥0∞) (R : A) :
    (G.componentSkeleton A).shareScale (fun R => m R.1) R = G.shareScale m R.1 := rfl

/-- **The effective charge in `[0, ∞]`**: where `x` is finite off `A`, it is
`γ(p) + Σ_S c_p(S)·𝟙_{S ∉ A}·x(S)`. -/
theorem coe_effectiveCharge (hx : ∀ S, S ∉ A → x S ≠ ⊤) (R : A)
    (p : (G.componentSkeleton A).Production R) :
    (G.effectiveCharge γ x A R p : ℝ≥0∞) =
      γ R.1 p + ∑' S, (G.mult R.1 p S : ℝ≥0∞) * Aᶜ.indicator x S := by
  rw [effectiveCharge, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum,
    tsum_eq_sum (s := (G.mult R.1 p).support)]
  · congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    by_cases hS : S ∈ A
    · simp [Set.indicator, hS]
    · simp [Set.indicator, hS, ENNReal.coe_toNNReal (hx S hS)]
  · intro S hS
    rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero, zero_mul]

/-- **The production charge of a production of the system on `A`** at the effective charges
of `x` and the restriction of `x` is the production charge of that production in the whole skeleton,
where `x` is finite off `A`. -/
theorem prodCharge_componentSkeleton (hx : ∀ S, S ∉ A → x S ≠ ⊤) {R : A}
    (p : (G.componentSkeleton A).Production R) :
    (G.componentSkeleton A).prodCharge (G.effectiveCharge γ x A) (fun S => x S.1) p =
      G.prodCharge γ x p := by
  rw [prodCharge_eq_tsum, prodCharge_eq_tsum, coe_effectiveCharge hx, add_assoc]
  congr 1
  simp only [Finsupp.subtypeDomain_apply]
  rw [tsum_subtype A (fun S => (G.mult R.1 p S : ℝ≥0∞) * x S), ← ENNReal.tsum_add]
  refine tsum_congr fun S => ?_
  by_cases hS : S ∈ A <;> simp [Set.indicator, hS]

/-- **The charged operator of the system on `A`** at the effective charges of `x`, read at the
restriction of `x`, is the whole skeleton's charged operator at `x` on `A`, where `x` is finite off
`A`. -/
theorem chargedPhiAtShares_componentSkeleton (hx : ∀ S, S ∉ A → x S ≠ ⊤) (R : A) :
    (G.componentSkeleton A).chargedPhiAtShares (G.effectiveCharge γ x A) (fun R => m R.1)
      (fun S => x S.1) R = G.chargedPhiAtShares γ m x R.1 := by
  simp only [chargedPhiAtShares_apply, prodCharge_componentSkeleton hx]

/-- **The pricing output of the system on `A`** at the effective charges of `x` is the whole
skeleton's pricing output on `A`, where `x` is finite off `A`. -/
theorem pricingOutput_componentSkeleton (hx : ∀ S, S ∉ A → x S ≠ ⊤) (R : A)
    (p : (G.componentSkeleton A).Production R) :
    (G.componentSkeleton A).pricingOutput (G.effectiveCharge γ x A) (fun R => m R.1)
      (fun S => x S.1) R p = G.pricingOutput γ m x R.1 p := by
  rw [pricingOutput_apply, pricingOutput_apply, prodCharge_componentSkeleton hx]

/-- **The mean matrix of the system on `A`** at the pricing output of the effective charges of
`x` is the whole skeleton's mean matrix at `x` read on `A`, where `x` is finite off `A`. -/
theorem meanMatrix_pricingOutput_componentSkeleton (hx : ∀ S, S ∉ A → x S ≠ ⊤) (R S : A) :
    (G.componentSkeleton A).meanMatrix
        ((G.componentSkeleton A).pricingOutput (G.effectiveCharge γ x A) (fun R => m R.1)
          (fun S => x S.1)) R S =
      G.meanMatrix (G.pricingOutput γ m x) R.1 S.1 := by
  simp only [meanMatrix_apply, pricingOutput_componentSkeleton hx, Finsupp.subtypeDomain_apply]

/-- **Fixed on `A` iff fixed by the system on `A`**: where `x` is finite off `A`, the restriction
of `x` is a fixed point of the charged operator of the system on `A` at the effective charges of `x`
iff the whole skeleton's charged operator fixes `x` at every rule of `A`. -/
theorem chargedPhiAtShares_componentSkeleton_eq_iff (hx : ∀ S, S ∉ A → x S ≠ ⊤) :
    (G.componentSkeleton A).chargedPhiAtShares (G.effectiveCharge γ x A) (fun R => m R.1)
        (fun S => x S.1) = (fun S => x S.1) ↔
      ∀ R ∈ A, G.chargedPhiAtShares γ m x R = x R := by
  constructor
  · intro h R hR
    rw [← chargedPhiAtShares_componentSkeleton hx ⟨R, hR⟩]
    exact congrFun h ⟨R, hR⟩
  · intro h
    funext R
    rw [chargedPhiAtShares_componentSkeleton hx]
    exact h R.1 R.2

/-- **A solved charge of the system on `A`**: where `x` is finite off `A`, the restriction of `x`
is a solved charge of the system on `A` at the effective charges of `x` iff at every rule of `A`
the vector `x` is positive, finite and fixed by the whole skeleton's charged operator. -/
theorem isSolvedCharge_componentSkeleton_iff (hx : ∀ S, S ∉ A → x S ≠ ⊤) :
    (G.componentSkeleton A).IsSolvedCharge (G.effectiveCharge γ x A) (fun R => m R.1)
        (fun S => x S.1) ↔
      ∀ R ∈ A, 0 < x R ∧ x R ≠ ⊤ ∧ G.chargedPhiAtShares γ m x R = x R := by
  constructor
  · intro h R hR
    exact ⟨h.pos ⟨R, hR⟩, h.ne_top ⟨R, hR⟩,
      (chargedPhiAtShares_componentSkeleton_eq_iff hx).mp h.fixed R hR⟩
  · intro h
    exact ⟨fun R => (h R.1 R.2).1, fun R => (h R.1 R.2).2.1,
      (chargedPhiAtShares_componentSkeleton_eq_iff hx).mpr fun R hR => (h R hR).2.2⟩

/-- **A solved charge restricts to a solved charge of the system on `A`**, at its own effective
charges, for every set `A` of rules. -/
theorem IsSolvedCharge.componentSkeleton (hx : G.IsSolvedCharge γ m x) (A : Set V) :
    (G.componentSkeleton A).IsSolvedCharge (G.effectiveCharge γ x A) (fun R => m R.1)
      (fun S => x S.1) :=
  (isSolvedCharge_componentSkeleton_iff fun S _ => hx.ne_top S).mpr fun R _ =>
    ⟨hx.pos R, hx.ne_top R, congrFun hx.fixed R⟩

/-- **The effective charges read only the cut references**: two vectors agreeing at every rule
outside `A` that a production of a rule of `A` references give the same effective charges. -/
theorem effectiveCharge_congr
    (h : ∀ R ∈ A, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∉ A → x S = y S) :
    G.effectiveCharge γ x A = G.effectiveCharge γ y A := by
  funext R p
  simp only [effectiveCharge]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  by_cases hA : S ∈ A
  · simp [Set.indicator, hA]
  · simp [Set.indicator, hA, h R.1 R.2 p S (Finsupp.mem_support_iff.mp hS) hA]

/-- A charge positive on every production gives effective charges positive on every production
of the system on any set of rules, at any vector. -/
theorem IsPositiveCharge.componentSkeleton (hγ : G.IsPositiveCharge γ) (A : Set V)
    (x : V → ℝ≥0∞) : (G.componentSkeleton A).IsPositiveCharge (G.effectiveCharge γ x A) :=
  fun R _ => add_pos_of_pos_of_nonneg (hγ R.1 _) zero_le

/-- **The positive rule floor (RF) passes to the system on `A`**: at any vector, the effective
charges with the ambient shares have (RF) when the charge has it. -/
theorem HasPositiveRuleFloor.componentSkeleton (hrf : G.HasPositiveRuleFloor γ m) (A : Set V)
    (x : V → ℝ≥0∞) :
    (G.componentSkeleton A).HasPositiveRuleFloor (G.effectiveCharge γ x A) (fun R => m R.1) :=
  fun R => ne_top_of_le_ne_top (hrf R.1) (ENNReal.tsum_le_tsum fun _ =>
    ENNReal.div_le_div_left (ENNReal.coe_le_coe.mpr le_self_add) _)

/-- **On a finite set of rules the restriction of a solved charge is the system's least fixed
point**: with finitely many rules in `A`, at a charge positive on every production, share scale at
most one and the positive rule floor (RF), the least fixed point of the system on `A` at the
effective charges of a solved charge `x` is the restriction of `x`. -/
theorem IsSolvedCharge.chargedLfp_componentSkeleton [Finite A]
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hrf : G.HasPositiveRuleFloor γ m) :
    (G.componentSkeleton A).chargedLfp (G.effectiveCharge γ x A) (fun R => m R.1) =
      fun S => x S.1 := by
  have hxA := hx.componentSkeleton A
  have hle : (G.componentSkeleton A).chargedLfp (G.effectiveCharge γ x A)
      (fun R => m R.1) ≤ fun S => x S.1 := OrderHom.lfp_le_fixed _ hxA.fixed
  have hsol : (G.componentSkeleton A).IsSolvedCharge (G.effectiveCharge γ x A) (fun R => m R.1)
      ((G.componentSkeleton A).chargedLfp (G.effectiveCharge γ x A)
        (fun R => m R.1)) :=
    ⟨chargedLfp_pos (hrf.componentSkeleton A x),
      fun R => ne_top_of_le_ne_top (hx.ne_top R.1) (hle R),
      chargedPhiAtShares_chargedLfp _ _⟩
  exact hsol.eq_of_finite hxA (hγ.componentSkeleton A x) fun R => hms R.1

end CountableSkeleton

end PricedGrammars

end

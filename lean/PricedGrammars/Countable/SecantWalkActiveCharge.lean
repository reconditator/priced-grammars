/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SecantWalk
import PricedGrammars.Classical.Order.FixedPointSemiconj
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastGreatestSecant
import PricedGrammars.Countable.SpinePath

/-!
# The secant map and the secant walk at a charge positive on the active productions

On a countable skeleton with a start rule `s`, let the charge `γ` be positive on the active
productions of `s` only (`CountableSkeleton.IsActiveCharge`): a production of a rule that `s`
does not reach may carry charge zero. The rules reachable from `s` form the preconditioned
skeleton `G.precondition s` (`CountableSkeleton.precondition`), whose productions are those of
`G` and whose references are those of `G`, since a reference of a reachable rule is reachable.
There the charge is positive on every production, the charged operator, the least fixed point and
the greatest fixed point are those of `G` read on the reachable rules, and a vector is a solved
charge exactly when its reading on `G` is finite, positive and fixed at every reachable rule
(`CountableSkeleton.IsSolvedChargeOnReach`). The theorems on the secant map and the secant walk
of a pair of solved charges, stated at a charge positive on every production, are carried over:
every value is `G`'s own, read at a rule reachable from `s`.

## Main definitions

* `PricedGrammars.CountableSkeleton.IsSolvedChargeOnReach` — a vector finite, positive and fixed
  by the charged operator at every rule reachable from `s`.

## Main results

* `PricedGrammars.CountableSkeleton.countable_reach` — the rules reachable from a start form a
  countable type (any rule type), so the path laws on the preconditioned skeleton need no
  countability of the rule type.
* `PricedGrammars.CountableSkeleton.isPositiveCharge_precondition_iff` — the charge read on the
  preconditioned skeleton is positive exactly when it is positive on the active productions.
* `PricedGrammars.CountableSkeleton.isSolvedCharge_precondition_iff` — a vector read on the
  reachable rules is a solved charge of the preconditioned skeleton exactly when it is a solved
  charge on the reach; `gfp_precondition` — the greatest fixed point of the preconditioned
  skeleton is that of `G` read on the reachable rules (any charge, any shares).
* `PricedGrammars.CountableSkeleton.secantConst_add_secantMap_smul_of_isActiveCharge`,
  `chargedLfp_add_harmonicPart_secantMap_of_isActiveCharge`,
  `eq_chargedLfp_iff_harmonicPart_secantMap_eq_zero_of_isActiveCharge` — the kernel form: at a
  charge positive on the active productions, shares unnormalised on the reach, the least fixed point
  a solved charge on the reach and `x'` any solved charge on the reach, both solve `y = τ + M y`
  under the secant map of the pair on the reachable rules, the least is `Σ_k M^k τ`, `x'` is the
  least plus its harmonic part, and `x'(R)` equals the least at a reachable `R` iff that part
  vanishes there.
* `PricedGrammars.CountableSkeleton.secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge`,
  `eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero_of_isActiveCharge` — the probability form:
  from a reachable rule `R` the secant walk of the pair never stops with probability
  `1 − Γ̄(R)/x'(R)`.
* `PricedGrammars.CountableSkeleton.secantWalkLaw_chargedLfp_gfp_neverStops_eq_of_isActiveCharge`,
  `forall_isSolvedChargeOnReach_apply_eq_iff_secantWalkLaw_gfp`,
  `forall_isSolvedChargeOnReach_eq_iff_secantWalkLaw_gfp` — at the greatest: at a charge positive on
  the active productions and shares unnormalised on the reach, with every reachable rule productive
  and the positive rule floor at every reachable rule; any two solved charges on the reach agree at
  a reachable `R` exactly when the secant walk of the least and the greatest fixed point stops
  almost surely from `R`.

## Modeling decisions

* The charge `γ` and the shares `m` are those of `G`; on the preconditioned skeleton they are read
  as `fun R p => γ R.1 p` and `fun R p => m R.1 p` (the productions are the same type).
* The least and the greatest fixed points are `G`'s (`CountableSkeleton.chargedLfp`,
  `OrderHom.gfp (G.chargedPhiAtShares γ m)`), read on the reachable rules; the secant map, the
  secant constant and the secant walk's path law are those of the preconditioned skeleton at the
  pair read on the reachable rules. A rule `R` reachable from `s` appears there as `⟨R, hR⟩`.
* Every hypothesis is asked at the rules reachable from `s` only: the charge positive at the
  active productions, the shares positive and finite there (unnormalised shares of the
  preconditioned skeleton, `isUnnormalizedShares_precondition_iff`), and, in the statements at
  the greatest, productivity and the positive rule floor at every reachable rule.

## Scope

* Every statement is about the rules reachable from `s`; nothing is said at a rule `s` does not
  reach, where the charge may vanish and no solved charge of `G` need exist.
* The secant walk is the walk of the preconditioned skeleton; that it is `G`'s own secant walk, as a
  law on paths of `G`'s rules, is in `PricedGrammars.Countable.SecantWalkOnReach`.
* The kernel and probability forms need the least fixed point to be a solved charge on the reach;
  the statements at the greatest need productivity and the positive rule floor at every reachable
  rule. Without the floor nothing is said about the walk against the greatest fixed point.

## Tags

secant map, secant walk, active production, reachable rules, preconditioned skeleton, uniqueness
of the solved charge, least fixed point, greatest fixed point, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {s : V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-! ### The reach and the preconditioned skeleton -/

/-- The rules of the preconditioned skeleton at a start form a countable type (the reach is
countable, `CountableSkeleton.countable_reachSet`). -/
instance countable_reach (s : V) : Countable {R : V // G.Reach s R} :=
  (G.countable_reachSet s).to_subtype

/-- **The charge read on the preconditioned skeleton is positive** exactly when it is positive on
the active productions of the start. -/
theorem isPositiveCharge_precondition_iff :
    (G.precondition s).IsPositiveCharge (fun R p => γ R.1 p) ↔ G.IsActiveCharge s γ :=
  ⟨fun h R hR p => h ⟨R, hR⟩ p, fun h R p => h R.1 R.2 p⟩

/-- **The shares read on the preconditioned skeleton are unnormalised** exactly when they are
positive and finite at every production of every rule reachable from the start. -/
theorem isUnnormalizedShares_precondition_iff :
    (G.precondition s).IsUnnormalizedShares (fun R p => m R.1 p) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤ :=
  ⟨fun h R hR p => h ⟨R, hR⟩ p, fun h R p => h R.1 R.2 p⟩

/-- A rule of `G` that is productive and reachable from `s` is productive in the preconditioned
skeleton. -/
theorem IsProductive.precondition {R : V} (h : G.IsProductive R) (hR : G.Reach s R) :
    (G.precondition s).IsProductive ⟨R, hR⟩ := by
  induction h with
  | step p _ ih =>
    exact .step (G := G.precondition s) p fun S hS => ih S.1 (by simpa using hS) S.2

/-- **The preconditioned skeleton is productive** when every rule reachable from the start is
productive. -/
theorem productive_precondition (hP : ∀ R, G.Reach s R → G.IsProductive R) :
    (G.precondition s).Productive :=
  fun R => (hP R.1 R.2).precondition R.2

/-- **The positive rule floor of the preconditioned skeleton** is the positive rule floor at every
rule reachable from the start. -/
theorem hasPositiveRuleFloor_precondition_iff :
    (G.precondition s).HasPositiveRuleFloor (fun R p => γ R.1 p) (fun R p => m R.1 p) ↔
      ∀ R, G.Reach s R → ∑' p, m R p / (γ R p : ℝ≥0∞) ≠ ⊤ :=
  ⟨fun h R hR => h ⟨R, hR⟩, fun h R => h R.1 R.2⟩

variable (s) in
/-- **The greatest fixed point of the preconditioned skeleton** is the greatest fixed point of the
skeleton read on the reachable rules; any charge, any shares. -/
theorem gfp_precondition (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    OrderHom.gfp ((G.precondition s).chargedPhiAtShares (fun R p => γ R.1 p)
        (fun R p => m R.1 p)) =
      OrderHom.gfp (G.chargedPhiAtShares γ m) ∘ Subtype.val :=
  OrderHom.gfp_eq_comp_of_semiconj Subtype.val (chargedPhiAtShares_precondition G s γ m)

variable (G) in
/-- A vector is a **solved charge on the reach** of `s`: finite, positive and fixed by the charged
operator at every rule reachable from `s`. -/
def IsSolvedChargeOnReach (s : V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) : Prop :=
  ∀ R, G.Reach s R → 0 < x R ∧ x R ≠ ⊤ ∧ G.chargedPhiAtShares γ m x R = x R

/-- **Solved charges of the preconditioned skeleton are the solved charges on the reach**, read on
the reachable rules. -/
theorem isSolvedCharge_precondition_iff {x : V → ℝ≥0∞} :
    (G.precondition s).IsSolvedCharge (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (x ∘ Subtype.val) ↔ G.IsSolvedChargeOnReach s γ m x := by
  constructor
  · intro h R hR
    refine ⟨h.pos ⟨R, hR⟩, h.ne_top ⟨R, hR⟩, ?_⟩
    have := congrFun h.fixed ⟨R, hR⟩
    rwa [chargedPhiAtShares_precondition] at this
  · intro h
    refine ⟨fun R => (h R.1 R.2).1, fun R => (h R.1 R.2).2.1, ?_⟩
    rw [chargedPhiAtShares_precondition]
    funext R
    exact (h R.1 R.2).2.2

/-- A solved charge of `G` is a solved charge on the reach of every start. -/
theorem IsSolvedCharge.isSolvedChargeOnReach {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x) :
    G.IsSolvedChargeOnReach s γ m x :=
  fun R _ => ⟨h.pos R, h.ne_top R, congrFun h.fixed R⟩

/-- Every solved charge of the preconditioned skeleton is the reading on the reachable rules of a
solved charge on the reach of `G`. -/
theorem exists_isSolvedChargeOnReach_of_precondition {y : {R : V // G.Reach s R} → ℝ≥0∞}
    (hy : (G.precondition s).IsSolvedCharge (fun R p => γ R.1 p) (fun R p => m R.1 p) y) :
    ∃ x, G.IsSolvedChargeOnReach s γ m x ∧ x ∘ Subtype.val = y := by
  classical
  let x : V → ℝ≥0∞ := fun R => if h : G.Reach s R then y ⟨R, h⟩ else 1
  have hx : x ∘ Subtype.val = y := funext fun R => dif_pos R.2
  refine ⟨x, ?_, hx⟩
  rw [← isSolvedCharge_precondition_iff, hx]
  exact hy

/-- **The least fixed point is a solved charge on the reach** when every reachable rule is
productive and the positive rule floor holds at every reachable rule, at shares unnormalised on the
reach. -/
theorem isSolvedChargeOnReach_chargedLfp (hP : ∀ R, G.Reach s R → G.IsProductive R)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hRF : ∀ R, G.Reach s R → ∑' p, m R p / (γ R p : ℝ≥0∞) ≠ ⊤) :
    G.IsSolvedChargeOnReach s γ m (G.chargedLfp γ m) := by
  rw [← isSolvedCharge_precondition_iff, ← chargedLfp_precondition]
  exact isSolvedCharge_chargedLfp (productive_precondition hP)
    (isUnnormalizedShares_precondition_iff.2 hm)
    (hasPositiveRuleFloor_precondition_iff.2 hRF)

/-- **The greatest fixed point is a solved charge on the reach** when every reachable rule is
productive and the positive rule floor holds at every reachable rule, at shares unnormalised on the
reach. -/
theorem isSolvedChargeOnReach_gfp (hP : ∀ R, G.Reach s R → G.IsProductive R)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hRF : ∀ R, G.Reach s R → ∑' p, m R p / (γ R p : ℝ≥0∞) ≠ ⊤) :
    G.IsSolvedChargeOnReach s γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)) := by
  rw [← isSolvedCharge_precondition_iff, ← gfp_precondition]
  exact isSolvedCharge_gfp (productive_precondition hP) (isUnnormalizedShares_precondition_iff.2 hm)
    (hasPositiveRuleFloor_precondition_iff.2 hRF)

/-! ### The kernel form -/

/-- **The secant identity at a charge positive on the active productions**: for two solved charges
`x`, `x'` on the reach of `s` (no order assumed), `τ + M x' = x'` on the reachable rules, with `M`,
`τ` the secant map and constant of the pair on the preconditioned skeleton. -/
theorem secantConst_add_secantMap_smul_of_isActiveCharge (hγ : G.IsActiveCharge s γ)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedChargeOnReach s γ m x)
    (hx' : G.IsSolvedChargeOnReach s γ m x') :
    (G.precondition s).secantConst (fun R p => γ R.1 p) (fun R p => m R.1 p) (x ∘ Subtype.val)
        (x' ∘ Subtype.val) +
      (G.precondition s).secantMap (fun R p => γ R.1 p) (fun R p => m R.1 p) (x ∘ Subtype.val)
        (x' ∘ Subtype.val) • (x' ∘ Subtype.val) = x' ∘ Subtype.val :=
  secantConst_add_secantMap_smul (isPositiveCharge_precondition_iff.2 hγ)
    (isSolvedCharge_precondition_iff.2 hx) (isSolvedCharge_precondition_iff.2 hx')

/-- **The gap is the harmonic part under the secant map, at a charge positive on the active
productions**: shares unnormalised on the reach, the least fixed point `Γ̄` a solved charge on the
reach of `s` and `x'` any solved charge on the reach; on the reachable rules `Γ̄` is the potential
`Σ_k M^k τ` of the secant constant of `(Γ̄, x')` and `Γ̄ + (harmonic part of x' under the secant map
of the pair) = x'`. -/
theorem chargedLfp_add_harmonicPart_secantMap_of_isActiveCharge (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hΓ : G.IsSolvedChargeOnReach s γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedChargeOnReach s γ m x') :
    G.chargedLfp γ m ∘ Subtype.val =
        ((G.precondition s).secantMap (fun R p => γ R.1 p) (fun R p => m R.1 p)
          (G.chargedLfp γ m ∘ Subtype.val) (x' ∘ Subtype.val)).potential
          ((G.precondition s).secantConst (fun R p => γ R.1 p) (fun R p => m R.1 p)
            (G.chargedLfp γ m ∘ Subtype.val) (x' ∘ Subtype.val)) ∧
      G.chargedLfp γ m ∘ Subtype.val +
          ((G.precondition s).secantMap (fun R p => γ R.1 p) (fun R p => m R.1 p)
            (G.chargedLfp γ m ∘ Subtype.val) (x' ∘ Subtype.val)).harmonicPart
            (x' ∘ Subtype.val) = x' ∘ Subtype.val := by
  have hΓ' := isSolvedCharge_precondition_iff.2 hΓ
  rw [← chargedLfp_precondition] at hΓ' ⊢
  exact chargedLfp_add_harmonicPart_secantMap (isPositiveCharge_precondition_iff.2 hγ)
    (isUnnormalizedShares_precondition_iff.2 hm) hΓ' (isSolvedCharge_precondition_iff.2 hx')

/-- **Equality at a reachable rule exactly when the harmonic part vanishes there, at a charge
positive on the active productions**: shares unnormalised on the reach, the least fixed point `Γ̄` a
solved charge on the reach of `s`, `x'` any solved charge on the reach; at a rule `R` reachable from
`s`, `x'(R) = Γ̄(R)` iff the harmonic part of `x'` under the secant map of `(Γ̄, x')` vanishes at
`R`. -/
theorem eq_chargedLfp_iff_harmonicPart_secantMap_eq_zero_of_isActiveCharge
    (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hΓ : G.IsSolvedChargeOnReach s γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedChargeOnReach s γ m x') {R : V} (hR : G.Reach s R) :
    x' R = G.chargedLfp γ m R ↔
      ((G.precondition s).secantMap (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (G.chargedLfp γ m ∘ Subtype.val) (x' ∘ Subtype.val)).harmonicPart
        (x' ∘ Subtype.val) ⟨R, hR⟩ = 0 := by
  have hΓ' := isSolvedCharge_precondition_iff.2 hΓ
  rw [← chargedLfp_precondition] at hΓ' ⊢
  have h := eq_chargedLfp_iff_harmonicPart_secantMap_eq_zero
    (isPositiveCharge_precondition_iff.2 hγ) (isUnnormalizedShares_precondition_iff.2 hm) hΓ'
    (isSolvedCharge_precondition_iff.2 hx') ⟨R, hR⟩
  rw [chargedLfp_precondition] at h ⊢
  exact h

/-! ### The probability form -/

/-- **The gap as the secant walk's survival, at a charge positive on the active productions**:
shares unnormalised on the reach, the least fixed point `Γ̄` a solved charge on the reach of `s`,
`x'` any solved charge on the reach; from a rule `R` reachable from `s` the secant walk of `(Γ̄,
x')` on the preconditioned skeleton never stops with probability `1 − Γ̄(R)/x'(R)`. -/
theorem secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hΓ : G.IsSolvedChargeOnReach s γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedChargeOnReach s γ m x') {R : V} (hR : G.Reach s R) :
    (G.precondition s).secantWalkLaw (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (G.chargedLfp γ m ∘ Subtype.val) (x' ∘ Subtype.val) ⟨R, hR⟩ {ω | ∀ n, ω n ≠ none} =
      1 - G.chargedLfp γ m R / x' R := by
  have hΓ' := isSolvedCharge_precondition_iff.2 hΓ
  rw [← chargedLfp_precondition] at hΓ' ⊢
  have h := secantWalkLaw_chargedLfp_neverStops_eq (isPositiveCharge_precondition_iff.2 hγ)
    (isUnnormalizedShares_precondition_iff.2 hm) hΓ' (isSolvedCharge_precondition_iff.2 hx') ⟨R, hR⟩
  rw [chargedLfp_precondition] at h ⊢
  exact h

/-- **Agreement at a reachable rule exactly when the secant walk stops almost surely, at a charge
positive on the active productions**: shares unnormalised on the reach, the least fixed point `Γ̄` a
solved charge on the reach of `s`, `x'` any solved charge on the reach; at a rule `R` reachable from
`s`, `x'(R) = Γ̄(R)` iff the secant walk of `(Γ̄, x')` from `R` never stops with probability zero.
-/
theorem eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero_of_isActiveCharge
    (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hΓ : G.IsSolvedChargeOnReach s γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedChargeOnReach s γ m x') {R : V} (hR : G.Reach s R) :
    x' R = G.chargedLfp γ m R ↔
      (G.precondition s).secantWalkLaw (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (G.chargedLfp γ m ∘ Subtype.val) (x' ∘ Subtype.val) ⟨R, hR⟩
        {ω | ∀ n, ω n ≠ none} = 0 := by
  have hΓ' := isSolvedCharge_precondition_iff.2 hΓ
  rw [← chargedLfp_precondition] at hΓ' ⊢
  have h := eq_chargedLfp_iff_secantWalkLaw_neverStops_eq_zero
    (isPositiveCharge_precondition_iff.2 hγ) (isUnnormalizedShares_precondition_iff.2 hm) hΓ'
    (isSolvedCharge_precondition_iff.2 hx') ⟨R, hR⟩
  rw [chargedLfp_precondition] at h ⊢
  exact h

/-! ### At the greatest -/

/-- **The gap to the greatest as the secant walk's survival, at a charge positive on the active
productions**: every rule reachable from `s` productive, shares unnormalised on the reach, the
positive rule floor at every reachable rule; from a rule `R` reachable from `s` the secant walk of
the least and the greatest fixed point `(Γ̄, Γ̂)` on the preconditioned skeleton never stops with
probability `1 − Γ̄(R)/Γ̂(R)`. -/
theorem secantWalkLaw_chargedLfp_gfp_neverStops_eq_of_isActiveCharge
    (hP : ∀ R, G.Reach s R → G.IsProductive R) (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hRF : ∀ R, G.Reach s R → ∑' p, m R p / (γ R p : ℝ≥0∞) ≠ ⊤) {R : V} (hR : G.Reach s R) :
    (G.precondition s).secantWalkLaw (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (G.chargedLfp γ m ∘ Subtype.val)
        (OrderHom.gfp (G.chargedPhiAtShares γ m) ∘ Subtype.val) ⟨R, hR⟩
        {ω | ∀ n, ω n ≠ none} =
      1 - G.chargedLfp γ m R / OrderHom.gfp (G.chargedPhiAtShares γ m) R :=
  secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge hγ hm
    (isSolvedChargeOnReach_chargedLfp hP hm hRF) (isSolvedChargeOnReach_gfp hP hm hRF) hR

/-- **Unique at a reachable rule exactly when the secant walk against the greatest stops, at a
charge positive on the active productions**: every rule reachable from `s` productive,
shares unnormalised on the reach, the positive rule floor at every reachable rule; any two solved
charges on the reach of `s` agree at a reachable rule `R` exactly when the secant walk of `(Γ̄, Γ̂)`
stops almost surely from `R`. -/
theorem forall_isSolvedChargeOnReach_apply_eq_iff_secantWalkLaw_gfp
    (hP : ∀ R, G.Reach s R → G.IsProductive R) (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hRF : ∀ R, G.Reach s R → ∑' p, m R p / (γ R p : ℝ≥0∞) ≠ ⊤) {R : V} (hR : G.Reach s R) :
    (∀ x y, G.IsSolvedChargeOnReach s γ m x → G.IsSolvedChargeOnReach s γ m y → x R = y R) ↔
      (G.precondition s).secantWalkLaw (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (G.chargedLfp γ m ∘ Subtype.val)
        (OrderHom.gfp (G.chargedPhiAtShares γ m) ∘ Subtype.val) ⟨R, hR⟩
        {ω | ∀ n, ω n ≠ none} = 0 := by
  have h := forall_isSolvedCharge_apply_eq_iff_secantWalkLaw_gfp (productive_precondition hP)
    (isPositiveCharge_precondition_iff.2 hγ) (isUnnormalizedShares_precondition_iff.2 hm)
    (hasPositiveRuleFloor_precondition_iff.2 hRF) ⟨R, hR⟩
  rw [chargedLfp_precondition, gfp_precondition] at h
  rw [← h]
  constructor
  · intro hu x y hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := exists_isSolvedChargeOnReach_of_precondition hx
    obtain ⟨y₀, hy₀, rfl⟩ := exists_isSolvedChargeOnReach_of_precondition hy
    exact hu x₀ y₀ hx₀ hy₀
  · intro hu x y hx hy
    exact hu _ _ (isSolvedCharge_precondition_iff.2 hx) (isSolvedCharge_precondition_iff.2 hy)

/-- **Unique on the reach exactly when the secant walk against the greatest stops from every
reachable rule, at a charge positive on the active productions**: every rule reachable from `s`
productive, shares unnormalised on the reach, the positive rule floor at every reachable rule. -/
theorem forall_isSolvedChargeOnReach_eq_iff_secantWalkLaw_gfp
    (hP : ∀ R, G.Reach s R → G.IsProductive R) (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hRF : ∀ R, G.Reach s R → ∑' p, m R p / (γ R p : ℝ≥0∞) ≠ ⊤) :
    (∀ x y, G.IsSolvedChargeOnReach s γ m x → G.IsSolvedChargeOnReach s γ m y →
        ∀ R, G.Reach s R → x R = y R) ↔
      ∀ R (hR : G.Reach s R),
        (G.precondition s).secantWalkLaw (fun R p => γ R.1 p) (fun R p => m R.1 p)
          (G.chargedLfp γ m ∘ Subtype.val)
          (OrderHom.gfp (G.chargedPhiAtShares γ m) ∘ Subtype.val) ⟨R, hR⟩
          {ω | ∀ n, ω n ≠ none} = 0 := by
  refine ⟨fun h R hR => ?_, fun h x y hx hy R hR => ?_⟩
  · exact (forall_isSolvedChargeOnReach_apply_eq_iff_secantWalkLaw_gfp hP hγ hm hRF hR).1
      fun x y hx hy => h x y hx hy R hR
  · exact (forall_isSolvedChargeOnReach_apply_eq_iff_secantWalkLaw_gfp hP hγ hm hRF hR).2
      (h R hR) x y hx hy

end CountableSkeleton

end PricedGrammars

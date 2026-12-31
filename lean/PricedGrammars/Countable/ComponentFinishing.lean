/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.WellFoundedClass

/-!
# Finishing component by component on the well-founded class

On a countable skeleton in class WF (every component finite, no infinite descending chain of
components), a proper strictly positive law on a productive skeleton finishes from every rule
exactly when, at every component, the system of that component (references leaving it cut) has
local rate at most one at each of its rules: the criterion for finitely many rules read component by
component, by well-founded induction down the components.

At any set of rules, on any countable skeleton, the finishing probabilities of a law are at most
those of the law read on the system of the set, and they are equal where the set is closed under
references, as the reach of a rule is.

## Main definitions

* `CountableSkeleton.ProperLaw.restrictTo` — a law read on the system of a set of rules.

## Main results

* `CountableSkeleton.extinctionVector_le_componentSkeleton` — for a law, at every set `A` of rules,
  the finishing probabilities on `A` are at most the finishing probabilities of the system of `A`.
* `CountableSkeleton.componentSkeleton_extinctionVector_le` — if the law finishes from every rule
  that a rule of `A` references outside `A`, the finishing probabilities of the system of `A` are at
  most the finishing probabilities on `A`.
* `CountableSkeleton.extinctionVector_restrictTo_of_closed` — on a set closed under references
  the finishing probabilities of the system are the law's; `CountableSkeleton.reachSet_closed` — the
  reach of a rule is such a set.
* `CountableSkeleton.isFinishing_iff_forall_component_localRate_le_one` — class WF, `G` productive,
  `Q` strictly positive: `q ≡ 1` iff every component's system has local rate at most one at every
  rule of the component.
* `CountableSkeleton.IsSolvedCharge.isFinishing_pricingOutput_of_isClassWF` — class WF, `G`
  productive, unnormalised shares of share scale at most one: the pricing output at every solved
  charge finishes; no floor.

## Modeling decisions

* **The system of a component** is `CountableSkeleton.componentSkeleton` at the component's rules,
  with the law's rows read there unchanged (`fun R p => Q.rows R.1 p`); its mean matrix is `M_Q`
  restricted to the component, and its local rate is `∞` where the component carries an
  infinite mean between two of its rules (the radius convention of the criterion for finitely many
  rules).
* **Below a component the law finishes** by the induction hypothesis, so a reference leaving the
  component contributes the factor one to the tree system, and the component's finishing
  probabilities are its system's.

## Scope

* The criterion by components and the finishing of the pricing outputs are stated on the
  well-founded class only, whose induction they use; the statements on a set of rules and its system
  hold on every countable skeleton.
* The criterion is stated per component; its single-condition form on the local rates of `M_Q`
  itself (return paths stay in the component) is not stated here.

## Tags

countable skeleton, well-founded class, component, finishing, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open scoped Classical in
/-- The references of a production split into those into `A` (the references of the system of `A`)
and the rest. -/
theorem prod_mult_eq_componentSkeleton_mul (A : Set V) {R : A} (p : G.Production R.1)
    (f : V → ℝ≥0∞) :
    (G.mult R.1 p).prod (fun S k => f S ^ k) =
      ((G.componentSkeleton A).mult R p).prod (fun S k => f S.1 ^ k) *
        ∏ S ∈ (G.mult R.1 p).support.filter (· ∉ A), f S ^ G.mult R.1 p S := by
  classical
  rw [Finsupp.prod, ← Finset.prod_filter_mul_prod_filter_not (G.mult R.1 p).support (· ∈ A)]
  congr 1
  rw [Finsupp.prod, Finsupp.support_subtypeDomain]
  exact (Finset.prod_subtype_eq_prod_filter (fun x => f x ^ G.mult R.1 p x)).symm

/-- The rows of a law read on the system of a set of rules form a law there. -/
theorem tsum_componentSkeleton_rows (Q : G.ProperLaw) (A : Set V) (R : A) :
    ∑' p : (G.componentSkeleton A).Production R, Q.rows R.1 p = 1 := Q.tsum_rows R.1

/-- **The finishing probabilities on a set of rules are at most those of its system**: for a law, at
every set `A` of rules and every rule of `A`, `q(R) ≤ q_A(R)`, the finishing probabilities of the
system of `A` (references leaving `A` cut). -/
theorem extinctionVector_le_componentSkeleton (Q : G.ProperLaw) (A : Set V) (R : A) :
    G.extinctionVector Q.rows R.1 ≤
      (G.componentSkeleton A).extinctionVector (fun R p => Q.rows R.1 p) R := by
  classical
  set qA := (G.componentSkeleton A).extinctionVector (fun R p => Q.rows R.1 p) with hqA
  have hqA1 : qA ≤ 1 := extinctionVector_le_of_generatingMap_le (fun R => by
    rw [generatingMap_apply]
    calc ∑' p, Q.rows R.1 p *
          ((G.componentSkeleton A).mult R p).prod (fun S k => (1 : A → ℝ≥0∞) S ^ k)
        ≤ ∑' p, Q.rows R.1 p := ENNReal.tsum_le_tsum fun p => by
          simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one, le_refl]
      _ = 1 := Q.tsum_rows R.1)
  set s : V → ℝ≥0∞ := fun S => if h : S ∈ A then qA ⟨S, h⟩ else 1 with hsdef
  have hs1 : ∀ S, s S ≤ 1 := fun S => by
    simp only [hsdef]; split_ifs
    · exact hqA1 _
    · exact le_rfl
  have hsup : G.generatingMap Q.rows s ≤ s := fun T => by
    rw [generatingMap_apply]
    by_cases hT : T ∈ A
    · have hfix := congrFun (generatingMap_extinctionVector (G := G.componentSkeleton A)
        (fun R p => Q.rows R.1 p)) ⟨T, hT⟩
      rw [generatingMap_apply] at hfix
      rw [show s T = qA ⟨T, hT⟩ by simp [hsdef, hT]]
      refine le_of_eq (Eq.trans (tsum_congr fun p => congrArg _ ?_) hfix)
      rw [prod_mult_eq_componentSkeleton_mul A (R := ⟨T, hT⟩) p s,
        Finset.prod_eq_one fun S hS => by
          rw [show s S = 1 by simp [hsdef, (Finset.mem_filter.1 hS).2], one_pow], mul_one]
      exact Finset.prod_congr rfl fun S _ => by simp [hsdef, S.2, hqA]
    · rw [show s T = 1 by simp [hsdef, hT]]
      calc ∑' p, Q.rows T p * (G.mult T p).prod (fun S k => s S ^ k)
          ≤ ∑' p, Q.rows T p := ENNReal.tsum_le_tsum fun p =>
            mul_le_of_le_one_right' (Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (hs1 S))
        _ = 1 := Q.tsum_rows T
  have h := extinctionVector_le_of_generatingMap_le hsup R.1
  simpa [hsdef, R.2] using h

/-- **Below a finished boundary the system decides**: for a law, if the finishing probabilities are
one at every rule that a rule of `A` references outside `A`, the finishing probabilities of the
system of `A` are at most the finishing probabilities on `A`. -/
theorem componentSkeleton_extinctionVector_le (Q : G.ProperLaw) (A : Set V)
    (hout : ∀ R ∈ A, ∀ S, S ∉ A → G.Refs R S → G.extinctionVector Q.rows S = 1) (R : A) :
    (G.componentSkeleton A).extinctionVector (fun R p => Q.rows R.1 p) R ≤
      G.extinctionVector Q.rows R.1 := by
  classical
  refine extinctionVector_le_of_generatingMap_le (s := fun S : A => G.extinctionVector Q.rows S.1)
    (fun T => ?_) R
  rw [generatingMap_apply]
  have hfix := congrFun (generatingMap_extinctionVector (G := G) Q.rows) T.1
  rw [generatingMap_apply] at hfix
  refine le_of_eq (Eq.trans (tsum_congr fun p => congrArg _ ?_) hfix)
  rw [prod_mult_eq_componentSkeleton_mul A p, Finset.prod_eq_one fun S hS => ?_, mul_one]
  have hS' := Finset.mem_filter.1 hS
  rw [hout T.1 T.2 S hS'.2 ⟨p, Finsupp.mem_support_iff.1 hS'.1⟩, one_pow]

/-- **A law read on the system of a set `A` of rules**: the same row at every rule of `A`. -/
def ProperLaw.restrictTo (Q : G.ProperLaw) (A : Set V) : (G.componentSkeleton A).ProperLaw where
  productionLaw R := Q.productionLaw R.1

theorem ProperLaw.restrictTo_rows (Q : G.ProperLaw) (A : Set V) (R : A)
    (p : (G.componentSkeleton A).Production R) : (Q.restrictTo A).rows R p = Q.rows R.1 p := rfl

theorem ProperLaw.isPositiveLaw_restrictTo {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (A : Set V) :
    IsPositiveLaw (Q.restrictTo A) := fun R p => hQ R.1 p

/-- **On a set closed under references the system's finishing probabilities are the law's.** -/
theorem extinctionVector_restrictTo_of_closed (Q : G.ProperLaw) {A : Set V}
    (hA : ∀ R ∈ A, ∀ S, G.Refs R S → S ∈ A) (R : A) :
    (G.componentSkeleton A).extinctionVector (Q.restrictTo A).rows R =
      G.extinctionVector Q.rows R.1 :=
  le_antisymm
    (componentSkeleton_extinctionVector_le Q A (fun R hR S hS hRS => absurd (hA R hR S hRS) hS) R)
    (extinctionVector_le_componentSkeleton Q A R)

/-- The reach of a rule is closed under references. -/
theorem reachSet_closed (s : V) : ∀ R ∈ G.reachSet s, ∀ S, G.Refs R S → S ∈ G.reachSet s :=
  fun _ hR _ hRS => Relation.ReflTransGen.tail hR hRS

/-- **Finishing component by component** (class WF): on a productive skeleton in class WF, a
strictly positive law finishes from every rule iff, at every component, the system of the
component has local rate at most one at each of its rules (`ρ(M_Q|_C) ≤ 1`, read as `∞` at an
infinite mean inside `C`). -/
theorem isFinishing_iff_forall_component_localRate_le_one (hWF : G.IsClassWF)
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) :
    G.IsFinishing Q.rows ↔ ∀ (C : G.Component) (R : C.rules),
      (G.componentSkeleton C.rules).localRate (fun R p => Q.rows R.1 p) R ≤ 1 := by
  have hpos : ∀ R, 0 < G.extinctionVector Q.rows R := fun R =>
    extinctionVector_pos (fun R p => (hQ R p).ne') (hG R)
  -- the law read on the system of a component
  let QC : ∀ C : G.Component, (G.componentSkeleton C.rules).ProperLaw := fun C =>
    Q.restrictTo C.rules
  have hQC : ∀ C : G.Component, (QC C).rows = fun R p => Q.rows R.1 p := fun C => rfl
  have hposC : ∀ (C : G.Component) (R : C.rules),
      0 < (G.componentSkeleton C.rules).extinctionVector (QC C).rows R := fun C R =>
    lt_of_lt_of_le (hpos R.1) (by rw [hQC]; exact extinctionVector_le_componentSkeleton Q _ R)
  have hcrit : ∀ C : G.Component, (G.componentSkeleton C.rules).IsFinishing (QC C).rows ↔
      ∀ R : C.rules, (G.componentSkeleton C.rules).localRate (fun R p => Q.rows R.1 p) R ≤ 1 :=
    fun C => by
      have : Finite C.rules := (hWF.finite_rules C).to_subtype
      exact isFinishing_iff_forall_localRate_le_one_of_pos (QC C) (hposC C)
  constructor
  · intro h C
    refine (hcrit C).1 (funext fun R => le_antisymm (extinctionVector_le_one (QC C) R) ?_)
    have := extinctionVector_le_componentSkeleton Q C.rules R
    rw [h, Pi.one_apply] at this
    exact this
  · intro h
    have := hWF.2
    have key : ∀ C : G.Component, ∀ R ∈ C.rules, G.extinctionVector Q.rows R = 1 := by
      intro C
      induction C using WellFoundedLT.induction with
      | _ C ih =>
        intro R hR
        have hfin := (hcrit C).2 (h C)
        have hle := componentSkeleton_extinctionVector_le Q C.rules (fun T hT S hS hrefs =>
          ih _ (toComponent_lt_of_refs hT hrefs hS) S rfl) ⟨R, hR⟩
        rw [← hQC, hfin, Pi.one_apply] at hle
        exact le_antisymm (extinctionVector_le_one Q R) hle
    funext R
    exact key (G.toComponent R) R rfl

/-- **Every pricing output finishes on the well-founded class**: on a productive skeleton in class
WF, at unnormalised shares of share scale at most one at every rule and any charge, the pricing
output at every solved charge finishes from every rule; no charge floor is used. -/
theorem IsSolvedCharge.isFinishing_pricingOutput_of_isClassWF {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hWF : G.IsClassWF) (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) : G.IsFinishing (G.pricingOutput γ m x) := by
  rw [← hx.pricedLaw_rows]
  refine (isFinishing_iff_forall_component_localRate_le_one hWF hG
    (hx.isPositiveLaw_pricedLaw hm)).2 fun C R => ?_
  rw [localRate_eq]
  have hexc := hx.isExcessive_meanMatrix hms
  refine NonnegKernel.convergenceNorm_le_one_of_isExcessive (x := fun S : C.rules => x S.1)
    (fun T => ?_) (hx.pos R.1).ne' (hx.ne_top R.1)
  have hT := hexc T.1
  rw [NonnegKernel.smul_apply] at hT ⊢
  refine le_trans ?_ hT
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun S => G.meanMatrix (G.pricingOutput γ m x) T.1 S * x S)

end CountableSkeleton

end PricedGrammars

end

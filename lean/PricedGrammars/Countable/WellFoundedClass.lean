/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.Components
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SpineRootChoice

/-!
# The well-founded class: one solved charge, component by component

A countable skeleton is in class WF when every component is finite and there is no infinite strictly
descending chain of components. On such a skeleton every component is a system with finitely many
rules once the references into strictly lower components are moved into the charge
(`PricedGrammars/Countable/ComponentSystem.lean`), and well-founded induction up the order of
components carries the results for finitely many rules to the whole skeleton. At a charge positive
on every production and share scale at most one at every rule, two solved charges agree on every
component below which they agree, so they agree everywhere; and the harmonic part of a solved
charge, which vanishes below a component, is harmonic for the component's finite mean matrix and
lies below the component's solved charge, so it vanishes there too. Under the positive rule floor
(RF) on a productive skeleton the least fixed point is a solved charge, hence the only one, and
every profile is exact, so the chart is injective on the profiles with (RF). Finally a skeleton with
finitely many productions at every rule in class WF whose rules the start all reaches has finitely
many rules (Kőnig's argument along the components).

## Main results

* `CountableSkeleton.IsClassWF.finite_rules` — in class WF every component has finitely many rules.
* `CountableSkeleton.IsSolvedCharge.eq_of_isClassWF` — class WF, a charge positive on every
  production, share scale at most one at every rule: two solved charges are equal. No
  productivity, no (RF), no positivity of the shares.
* `CountableSkeleton.isSolvedCharge_iff_eq_chargedLfp_of_isClassWF` — class WF,
  productive, a charge positive on every production, a share profile with (RF): the solved charges
  are exactly the least fixed point `Γ̄_sp`.
* `CountableSkeleton.IsSolvedCharge.chargedLfp_componentSkeleton_of_isClassWF` — the same
  hypotheses as the uniqueness plus (RF): on every component the solved charge is the least fixed
  point of the component's system with finitely many rules at the effective charges.
* `CountableSkeleton.IsSolvedCharge.isExactAt_of_isClassWF` — class WF, a charge positive on every
  production, share scale at most one: the harmonic part at a solved charge vanishes.
* `CountableSkeleton.isExactProfile_of_isClassWF` — class WF, productive, a charge positive on
  every production, a share profile with (RF): the profile is exact.
* `CountableSkeleton.eq_of_chart_eq_of_isClassWF` — class WF, productive, a charge positive on
  every production: two share profiles with (RF) and the same chart are equal.
* `CountableSkeleton.IsClassWF.downClosure_finite`, `CountableSkeleton.IsClassWF.finite_of_reach` —
  class WF and finitely many productions at every rule: the rules below every component are finitely
  many; if moreover every rule is reachable from one start, the rule type is finite.

## Modeling decisions

* **Class WF** is `CountableSkeleton.IsClassWF` on the components of the dependency relation, the
  order being "reached from" (`WellFoundedLT` on `CountableSkeleton.Component`); the induction is
  `WellFoundedLT.induction` on that order.
* **Reference multisets** are finitely supported by type (`V →₀ ℕ`), so every production has
  finitely many references by construction.
* **Share scale at most one** replaces "a profile" where share scale one is not used, as in
  `PricedGrammars/Countable/FiniteRuleUniqueness.lean`: zero shares are allowed in the uniqueness
  and the exactness at a given solved charge.
* **Effective charges.** At a component `C` the system is `G.componentSkeleton C.rules` at
  `G.effectiveCharge γ x C.rules`; the effective charges of two solved charges agreeing strictly
  below `C` coincide (`CountableSkeleton.effectiveCharge_congr`).

## Scope

* Existence of a solved charge is the least fixed point under (RF) on a productive skeleton; no
  bottom-up construction of it from the component systems is given.
* Finishing of the pricing outputs on class WF is not treated here; the injectivity of the chart
  is proved among the share profiles with (RF) only.
* That class WF is closed under masks is `CountableSkeleton.IsClassWF.maskSub`, in
  `PricedGrammars/Countable/Mask.lean`; operations that keep the skeleton keep
  `CountableSkeleton.IsClassWF`, which reads the skeleton alone.
* Exactness is proved here at a solved charge and on a productive skeleton; without one it is in
  `PricedGrammars/Countable/ClassWFExact.lean`.
* The finiteness of the rule type is proved only under finitely many productions at every rule and a
  start reaching every rule; where a rule has infinitely many productions nothing
  is claimed about the number of rules.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer (1963), the decomposable case.
* D. Kőnig, *Theorie der endlichen und unendlichen Graphen* (1936).

## Tags

countable skeleton, class WF, well-founded, component, condensation, solved charge, uniqueness,
exact profile, Kőnig
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x y : V → ℝ≥0∞}

/-- In class WF every component has finitely many rules. -/
theorem IsClassWF.finite_rules (hWF : G.IsClassWF) (C : G.Component) : C.rules.Finite := by
  induction C using Quotient.inductionOn with
  | h R =>
    change (G.toComponent R).rules.Finite
    rw [Component.rules_toComponent]
    exact hWF.1 R

/-- A reference out of a component lands in a strictly lower component. -/
theorem toComponent_lt_of_refs {C : G.Component} {R S : V} (hR : R ∈ C.rules)
    (hRS : G.Refs R S) (hS : S ∉ C.rules) : G.toComponent S < C := by
  have hR' : G.toComponent R = C := hR
  refine lt_of_le_of_ne ?_ fun h => hS h
  rw [← hR']
  exact toComponent_le_toComponent_iff.mpr (Relation.ReflTransGen.single hRS)

/-- **One solved charge on class WF**: on a countable skeleton in class WF, at a charge positive
on every production and shares of share scale at most one at every rule, two fixed points of the
charged operator finite and positive at every rule are equal. -/
theorem IsSolvedCharge.eq_of_isClassWF (hWF : G.IsClassWF) (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) : x = y := by
  have := hWF.2
  have key : ∀ C : G.Component, ∀ R ∈ C.rules, x R = y R := by
    intro C
    induction C using WellFoundedLT.induction with
    | _ C ih =>
      have : Finite C.rules := (hWF.finite_rules C).to_subtype
      have heff : G.effectiveCharge γ x C.rules = G.effectiveCharge γ y C.rules :=
        effectiveCharge_congr fun R hR p S hS hSC =>
          ih _ (toComponent_lt_of_refs hR ⟨p, hS⟩ hSC) S rfl
      have hyC := hy.componentSkeleton C.rules
      rw [← heff] at hyC
      have h := (hx.componentSkeleton C.rules).eq_of_finite hyC (hγ.componentSkeleton _ x)
        fun R => hms R.1
      exact fun R hR => congrFun h ⟨R, hR⟩
  funext R
  exact key _ R rfl

/-- **Under the positive rule floor (RF) the least fixed point is the only solved charge on class
WF**: on a productive skeleton in class WF, at a charge positive on every production and a share
profile with (RF), a vector is a solved charge iff it is `Γ̄_sp`. -/
theorem isSolvedCharge_iff_eq_chargedLfp_of_isClassWF (hWF : G.IsClassWF)
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m)
    (hrf : G.HasPositiveRuleFloor γ m) :
    G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m := by
  have hΓ := isSolvedCharge_chargedLfp hG hm.1 hrf
  refine ⟨fun hy => hy.eq_of_isClassWF hWF hΓ hγ fun R => (hm.2 R).le, ?_⟩
  rintro rfl
  exact hΓ

/-- **Each component is a system with finitely many rules at the effective charges**: on class WF,
at a charge positive on every production, share scale at most one and the positive rule floor (RF),
the restriction of a solved charge to a component is the least fixed point of the component's system
at the effective charges of the solved charge. -/
theorem IsSolvedCharge.chargedLfp_componentSkeleton_of_isClassWF (hWF : G.IsClassWF)
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hrf : G.HasPositiveRuleFloor γ m) (C : G.Component) :
    (G.componentSkeleton C.rules).chargedLfp (G.effectiveCharge γ x C.rules)
      (fun R => m R.1) = fun S => x S.1 := by
  have : Finite C.rules := (hWF.finite_rules C).to_subtype
  exact hx.chargedLfp_componentSkeleton hγ hms hrf

/-- **A solved charge on class WF is exact**: on a countable skeleton in class WF, at a charge
positive on every production and share scale at most one at every rule, the harmonic part at a
solved charge vanishes. -/
theorem IsSolvedCharge.isExactAt_of_isClassWF (hWF : G.IsClassWF) (hx : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) (hms : ∀ R, G.shareScale m R ≤ 1) : G.IsExactAt γ m x := by
  have := hWF.2
  set K := G.meanMatrix (G.pricingOutput γ m x) with hK
  have hexc := hx.isExcessive_meanMatrix hms
  have hharm : K.IsHarmonic (K.harmonicPart x) := NonnegKernel.isHarmonic_harmonicPart hexc
    fun R => ne_top_of_le_ne_top (hx.ne_top R) (hexc R)
  have key : ∀ C : G.Component, ∀ R ∈ C.rules, K.harmonicPart x R = 0 := by
    intro C
    induction C using WellFoundedLT.induction with
    | _ C ih =>
      have : Finite C.rules := (hWF.finite_rules C).to_subtype
      have hxC := hx.componentSkeleton C.rules
      have hoff : ∀ S, S ∉ C.rules → x S ≠ ⊤ := fun S _ => hx.ne_top S
      set KC := (G.componentSkeleton C.rules).meanMatrix
        ((G.componentSkeleton C.rules).pricingOutput (G.effectiveCharge γ x C.rules)
          (fun R => m R.1) (fun S => x S.1)) with hKC
      have hKCe : ∀ R S, KC R S = K R.1 S.1 := fun R S =>
        meanMatrix_pricingOutput_componentSkeleton hoff R S
      have hhC : KC.IsHarmonic fun S => K.harmonicPart x S.1 := by
        funext R
        rw [NonnegKernel.smul_apply]
        simp only [hKCe]
        rw [tsum_subtype C.rules (fun S => K R.1 S * K.harmonicPart x S)]
        conv_rhs => rw [← hharm, NonnegKernel.smul_apply]
        refine tsum_congr fun S => ?_
        by_cases hS : S ∈ C.rules
        · simp [Set.indicator, hS]
        · rw [Set.indicator_of_notMem hS]
          by_cases hRS : K R.1 S = 0
          · rw [hRS, zero_mul]
          · have hrefs : G.Refs R.1 S := by
              by_contra hn
              refine hRS ?_
              rw [hK, meanMatrix_apply]
              refine ENNReal.tsum_eq_zero.mpr fun p => ?_
              have : G.mult R.1 p S = 0 := by
                by_contra h0
                exact hn ⟨p, h0⟩
              rw [this, Nat.cast_zero, mul_zero]
            rw [ih _ (toComponent_lt_of_refs R.2 hrefs hS) S rfl, mul_zero]
      have hle : (fun S : C.rules => K.harmonicPart x S.1) ≤
          KC.harmonicPart (fun S => x S.1) :=
        NonnegKernel.le_harmonicPart hhC fun S => NonnegKernel.harmonicPart_le K x S.1
      have h0 : KC.harmonicPart (fun S => x S.1) = 0 :=
        hxC.isExactAt_of_finite (hγ.componentSkeleton _ x) fun R => hms R.1
      intro R hR
      have := hle ⟨R, hR⟩
      rw [h0] at this
      exact le_antisymm this zero_le
  funext R
  exact key _ R rfl

/-- **Every profile on class WF is exact** under the positive rule floor (RF): on a productive
skeleton in class WF, at a charge positive on every production and a share profile with (RF). -/
theorem isExactProfile_of_isClassWF (hWF : G.IsClassWF) (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hrf : G.HasPositiveRuleFloor γ m) :
    G.IsExactProfile γ m :=
  (isSolvedCharge_chargedLfp hG hm.1 hrf).isExactAt_of_isClassWF hWF hγ
    fun R => (hm.2 R).le

/-- **The chart is injective on class WF** under the positive rule floor (RF): on a productive
skeleton in class WF, at a charge positive on every production, two share profiles each with (RF)
and the same chart are equal. -/
theorem eq_of_chart_eq_of_isClassWF (hWF : G.IsClassWF) (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) {m₁ m₂ : ∀ R, G.Production R → ℝ≥0∞} (hm₁ : G.IsShareProfile m₁)
    (hm₂ : G.IsShareProfile m₂) (hrf₁ : G.HasPositiveRuleFloor γ m₁)
    (hrf₂ : G.HasPositiveRuleFloor γ m₂) (h : G.chart γ m₁ = G.chart γ m₂) : m₁ = m₂ := by
  have hx₁ := isSolvedCharge_chargedLfp hG hm₁.1 hrf₁
  have hx₂ := isSolvedCharge_chargedLfp hG hm₂.1 hrf₂
  have e₁ := hx₁.readOffPricedLaw_eq_of_isExactAt hγ hm₁.isClosedShareProfile
    (hx₁.isExactAt_of_isClassWF hWF hγ fun R => (hm₁.2 R).le)
  have e₂ := hx₂.readOffPricedLaw_eq_of_isExactAt hγ hm₂.isClosedShareProfile
    (hx₂.isExactAt_of_isClassWF hWF hγ fun R => (hm₂.2 R).le)
  rw [← e₁, ← e₂, hx₁.readOffPricedLaw_eq, hx₂.readOffPricedLaw_eq]
  exact readOffPricedLaw_congr h

/-! ### Finitely many rules below a component -/

/-- **The rules below a component are finitely many** in class WF with finitely many productions at
every rule. -/
theorem IsClassWF.downClosure_finite (hWF : G.IsClassWF) (hrow : G.HasFiniteProductions)
    (C : G.Component) : C.downClosure.Finite := by
  have := hWF.2
  induction C using WellFoundedLT.induction with
  | _ C ih =>
    obtain ⟨R₀, rfl⟩ : ∃ R₀, G.toComponent R₀ = C := Quotient.exists_rep C
    set C := G.toComponent R₀
    let T : Set V := ⋃ R ∈ C.rules, ⋃ p : G.Production R,
      ⋃ S ∈ {S | G.mult R p S ≠ 0 ∧ S ∉ C.rules}, (G.toComponent S).downClosure
    have hT : T.Finite := by
      refine (hWF.finite_rules C).biUnion fun R hR => ?_
      have := hrow R
      refine Set.finite_iUnion fun p => ?_
      refine ((G.mult R p).support.finite_toSet.subset fun S hS =>
        Finsupp.mem_support_iff.mpr hS.1).biUnion fun S hS => ?_
      exact ih _ (toComponent_lt_of_refs hR ⟨p, hS.1⟩ hS.2)
    refine (((hWF.finite_rules C).union hT)).subset ?_
    intro R hR
    have hreach : G.Reach R₀ R := hR
    clear hR
    induction hreach with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ihb =>
      obtain ⟨p, hp⟩ := hbc
      rcases ihb with hb | hb
      · by_cases hc : c ∈ C.rules
        · exact Or.inl hc
        · refine Or.inr (Set.mem_biUnion hb (Set.mem_iUnion.mpr ⟨p, ?_⟩))
          exact Set.mem_biUnion (x := c) ⟨hp, hc⟩
            (show G.toComponent c ≤ G.toComponent c from le_rfl)
      · simp only [T, Set.mem_iUnion] at hb
        obtain ⟨R, hR, q, S, hS, hbS⟩ := hb
        refine Or.inr ?_
        simp only [T, Set.mem_iUnion]
        refine ⟨R, hR, q, S, hS, ?_⟩
        exact show G.toComponent c ≤ G.toComponent S from le_trans
          (toComponent_le_toComponent_iff.mpr (Relation.ReflTransGen.single ⟨p, hp⟩)) hbS

/-- **A skeleton with finitely many productions at every rule in class WF reached from one start is
finite**: if every rule is reachable from `s`, the rules are finitely many. -/
theorem IsClassWF.finite_of_reach (hWF : G.IsClassWF) (hrow : G.HasFiniteProductions) {s : V}
    (hs : G.IsPreconditioned s) : Finite V := by
  refine Set.finite_univ_iff.mp ((hWF.downClosure_finite hrow (G.toComponent s)).subset ?_)
  intro R _
  exact toComponent_le_toComponent_iff.mpr (hs R)

end CountableSkeleton

end PricedGrammars

end

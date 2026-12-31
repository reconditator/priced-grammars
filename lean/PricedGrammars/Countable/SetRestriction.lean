/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The restriction of a countable skeleton to a set of rules and kept productions

Keep a set `P` of rules and, at each of them, a nonempty set `A(R)` of productions all of whose
references lie in `P`. The kept rules with their kept productions and the same references are a
countable skeleton, the restriction. A production charge in it is the production charge in the
skeleton. Its charged operator at a rule of `P` is the skeleton's wherever the dropped productions
contribute nothing to the harmonic sum there: at shares that vanish on them, or at a vector that is
`⊤` off `P` when every dropped production references a rule outside `P`. The restriction's least
fixed point is the skeleton's, read on `P`, when the dropped productions contribute nothing at the
skeleton's least fixed point and at every vector that is `⊤` off `P`.

## Main definitions

* `CountableSkeleton.setRestriction` — the skeleton on the rules of `P` with the productions of
  `A` and the same references.

## Main results

* `CountableSkeleton.prodCharge_setRestriction` — the production charge of a kept production is the
  one it has in the skeleton, when the kept productions reference rules of `P` only.
* `CountableSkeleton.chargedPhiAtShares_setRestriction` — when the kept productions reference rules
  of `P` only, at a vector at which every dropped production of a rule of `P` contributes `0` to the
  harmonic sum, the charged operator of the restriction at the rule is that of the skeleton; any
  charge, any shares.
* `CountableSkeleton.chargedLfp_setRestriction` — when the kept productions reference rules of `P`
  only, if this holds at the skeleton's least fixed point and at every vector that is `⊤` off `P`,
  the least fixed point of the restriction is the skeleton's, read on `P`.
* `CountableSkeleton.generatingMap_setRestriction` — the tree system `q ↦ Σ_p Q(p) ∏ q^c` of the
  restriction at a rule of `P` is that of the skeleton, at rows that vanish on the dropped
  productions, when the kept productions reference rules of `P` only.

## Modeling decisions

* **The rules are a subtype.** A vector, a charge or shares on the skeleton are read on the
  restriction by composition with the inclusions; no row is rescaled.
* **References outside `P` are not asked away by the definition**: `Finsupp.comapDomain` drops
  them. The results take the hypothesis that the kept productions have none.
* **One condition for two cases.** A production contributes `m_p / Γ(p)`, which is `0` when its
  share is `0` and when its production charge is `⊤`; the hypotheses ask for the product alone.

## Scope

* Nothing is said about the pricing output, the mean matrix or the derivations of a restriction; of
  its laws only the tree system is read.
* Whether a restriction is productive depends on the set and is not treated here.

## Tags

countable skeleton, restriction, kept productions, charged operator, least fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The restriction to a set `P` of rules and kept productions `A`**: the rules of `P`, each with
the productions of `A(R)`, of which it is asked to have one, and the same references; a reference to
a rule outside `P` is dropped. -/
def setRestriction (P : Set V) (A : ∀ R, Set (G.Production R)) (hA : ∀ R ∈ P, (A R).Nonempty) :
    CountableSkeleton P where
  Production R := A R.1
  countable _ := inferInstance
  nonempty R := (hA R.1 R.2).to_subtype
  mult R p := (G.mult R.1 p.1).comapDomain Subtype.val Subtype.val_injective.injOn

variable {G} {P : Set V} {A : ∀ R, Set (G.Production R)} {hA : ∀ R ∈ P, (A R).Nonempty}

/-- The production charge of a kept production is the one it has in the skeleton, when the kept
productions reference rules of `P` only. -/
theorem prodCharge_setRestriction (hAP : ∀ R ∈ P, ∀ p ∈ A R, ∀ S, G.mult R p S ≠ 0 → S ∈ P)
    (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : P}
    (p : (G.setRestriction P A hA).Production R) :
    (G.setRestriction P A hA).prodCharge (fun R p ↦ γ R.1 p.1) (fun S ↦ x S.1) p =
      G.prodCharge γ x p.1 := by
  rw [prodCharge_eq_tsum, prodCharge_eq_tsum]
  congr 1
  refine tsum_subtype_eq_of_support_subset (s := P)
    (f := fun S ↦ (G.mult R.1 p.1 S : ℝ≥0∞) * x S) fun S hS ↦
      hAP R.1 R.2 p.1 p.2 S fun h0 ↦ hS ?_
  simp [h0]

/-- **The charged operator of the restriction** at a rule of `P` is that of the skeleton, at the
restricted charge, shares and vector, when the kept productions reference rules of `P` only,
wherever the dropped productions of the rule contribute nothing to its harmonic sum. -/
theorem chargedPhiAtShares_setRestriction
    (hAP : ∀ R ∈ P, ∀ p ∈ A R, ∀ S, G.mult R p S ≠ 0 → S ∈ P)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (R : P)
    (h0 : ∀ p ∉ A R.1, m R.1 p / G.prodCharge γ x p = 0) :
    (G.setRestriction P A hA).chargedPhiAtShares (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
      (fun S ↦ x S.1) R = G.chargedPhiAtShares γ m x R.1 := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  congr 1
  simp only [prodCharge_setRestriction hAP]
  exact tsum_subtype_eq_of_support_subset (s := A R.1)
    (f := fun p ↦ m R.1 p / G.prodCharge γ x p) fun p hp ↦ by_contra fun hn ↦ hp (h0 p hn)

/-- **The least fixed point of the restriction** is the skeleton's, read on the rules of `P`, when
the kept productions reference rules of `P` only and the dropped productions of the rules of `P`
contribute nothing to the harmonic sums at the skeleton's least fixed point and at every vector that
is `⊤` off `P`. -/
theorem chargedLfp_setRestriction (hAP : ∀ R ∈ P, ∀ p ∈ A R, ∀ S, G.mult R p S ≠ 0 → S ∈ P)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (hlfp : ∀ R ∈ P, ∀ p ∉ A R, m R p / G.prodCharge γ (G.chargedLfp γ m) p = 0)
    (htop : ∀ x : V → ℝ≥0∞, (∀ S ∉ P, x S = ⊤) →
      ∀ R ∈ P, ∀ p ∉ A R, m R p / G.prodCharge γ x p = 0) :
    (G.setRestriction P A hA).chargedLfp (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) =
      fun R ↦ G.chargedLfp γ m R.1 := by
  classical
  refine le_antisymm (chargedLfp_le_of_isSupersolution (le_of_eq (funext fun R ↦
    (chargedPhiAtShares_setRestriction hAP γ m R (hlfp R.1 R.2)).trans
      (congrFun (chargedPhiAtShares_chargedLfp γ m) R.1)))) fun R ↦ ?_
  set z := (G.setRestriction P A hA).chargedLfp (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
  -- extended by `⊤` off `P`, the restriction's least fixed point is a supersolution
  let y : V → ℝ≥0∞ := fun S ↦ if h : S ∈ P then z ⟨S, h⟩ else ⊤
  have hy : ∀ S ∉ P, y S = ⊤ := fun S hS ↦ dif_neg hS
  have hyz : (fun S : P ↦ y S.1) = z := funext fun S ↦ dif_pos S.2
  have hsup : G.IsSupersolution γ m y := fun S ↦ by
    by_cases hS : S ∈ P
    · have h1 := chargedPhiAtShares_setRestriction (hA := hA) hAP γ m ⟨S, hS⟩ (htop y hy S hS)
      rw [hyz, chargedPhiAtShares_chargedLfp] at h1
      rw [← h1]
      exact (show y S = z ⟨S, hS⟩ from dif_pos hS).ge
    · rw [hy S hS]; exact le_top
  have := chargedLfp_le_of_isSupersolution hsup R.1
  rwa [show y R.1 = z R from dif_pos R.2] at this

/-- The tree system of a restriction is that of the skeleton at the rules of `P`, at rows that
vanish off the kept productions, when the kept productions reference rules of `P` only. -/
theorem generatingMap_setRestriction
    (hAP : ∀ R ∈ P, ∀ p ∈ A R, ∀ S, G.mult R p S ≠ 0 → S ∈ P)
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hQ : ∀ R ∈ P, ∀ p ∉ A R, Q R p = 0) (q : V → ℝ≥0∞) (R : P) :
    (G.setRestriction P A hA).generatingMap (fun R p => Q R.1 p.1) (fun S => q S.1) R =
      G.generatingMap Q q R.1 := by
  rw [generatingMap_apply, generatingMap_apply]
  have h1 : ∀ p : (G.setRestriction P A hA).Production R,
      ((G.setRestriction P A hA).mult R p).prod (fun S k => q S.1 ^ k) =
        (G.mult R.1 p.1).prod fun S k => q S ^ k := fun p =>
    Finset.prod_preimage Subtype.val (G.mult R.1 p.1).support Subtype.val_injective.injOn
      (fun S => q S ^ G.mult R.1 p.1 S) fun S hS hn =>
        absurd ⟨⟨S, hAP R.1 R.2 p.1 p.2 S (Finsupp.mem_support_iff.1 hS)⟩, rfl⟩ hn
  simp_rw [h1]
  exact tsum_subtype_eq_of_support_subset (s := A R.1)
    (f := fun p => Q R.1 p * (G.mult R.1 p).prod fun S k => q S ^ k) fun p hp =>
      by_contra fun hn => hp (by simp [hQ R.1 R.2 p hn])

end CountableSkeleton

end PricedGrammars

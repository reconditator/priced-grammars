/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ValueRefinement

/-!
# The value share profile prices the copy as the base along forgetting

On the rooted labelled copy of a countable skeleton `G` by countably many values `Φ R` at every
rule, the value share profile of a share profile `sp` and a value share vector `ν` gives the
replicated production `⟨p, c⟩` at a copy the share `sp_p·Π_z ν(c_z)`. Read at a vector that
depends on the copies only through their rules (`x∘forget`), the copy's charged operator and the
mean matrix of its pricing output are `G`'s, read through forgetting: `Φ′(x∘forget) = Φ(x)∘forget`
and `M′(y∘forget) = (M y)∘forget` at every copy `⟨R, a⟩`, at the copy charge (`γ₀` at the fresh
start).

## Main results

* `PricedGrammars.CountableSkeleton.meanMatrix_pricingOutput_smul_comp_apply` — the mean matrix of
  the pricing output at a class-constant vector, applied to a class-constant vector, as a mean
  over (charge, class counts of the references); any skeleton, any shares.
* `PricedGrammars.CountableSkeleton.LabeledCopy.tsum_valueShares_mul_comp` — the value share profile
  at a copy, paired with any function of (charge, forgotten reference multiset), is `sp` paired with
  the same function at `G`, for `ν` of total one at every rule.
* `PricedGrammars.CountableSkeleton.LabeledCopy.valueShares_pricing_comp` — the two identities
  `Φ′(x∘forget) = Φ(x)∘forget` and `M′(y∘forget) = (M y)∘forget` at every copy, for any value
  share vector of total one at every rule, any skeleton, any charge.

## Modeling decisions

* `x∘forget` is the vector on the copy that reads `x R` at every copy `⟨R, a⟩` and a free value
  `x₀` at the fresh start, which no production references; for the mean matrix the vector is read
  `0` at the fresh start. Forgetting on rules is `Option.map Sigma.fst`, the rules of `G` sitting
  in `Option V` as `some R`.
* The value shares need total one at every rule; positivity of `ν` and `sp` is not used.

## Scope

* The identities are stated at the copies `⟨R, a⟩`; at the fresh start the copy's pricing reads
  the start values, not a rule of `G`, and nothing is claimed there.
* Exactness of the value share profile is
  `PricedGrammars.CountableSkeleton.LabeledCopy.isExactProfile_valueShares`; nothing more is
  claimed about the solved charges here.

## Tags

labelled copy, value share profile, lumping, charged operator, mean matrix
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v w

section Comp

variable {V W : Type*}

/-- **The mean matrix applied to a class-constant vector**: `(M y∘π)(R)` is
`Σ_p Q(p|R)·Σ_b (class counts of p's mult)(b)·y(b)`; any row function. -/
theorem meanMatrix_smul_comp_apply (G : CountableSkeleton V) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (π : V → W) (y : W → ℝ≥0∞) (R : V) :
    (G.meanMatrix Q • (y ∘ π)) R =
      ∑' p, Q R p * ∑' b, ((G.mult R p).mapDomain π b : ℝ≥0∞) * y b := by
  classical
  rw [NonnegKernel.smul_apply]
  simp_rw [meanMatrix_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  simp_rw [Finsupp.natCast_mapDomain_apply_eq_tsum, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun S => ?_
  simp only [ite_mul, zero_mul, Function.comp_apply]
  exact (tsum_ite_eq (π S) fun b => (G.mult R p S : ℝ≥0∞) * y b).symm.trans
    (tsum_congr fun b => by simp only [eq_comm])

/-- **The mean matrix of the pricing output at a class-constant vector**, applied to a
class-constant vector, as a mean under the shares over (charge, class counts of the references). -/
theorem meanMatrix_pricingOutput_smul_comp_apply (G : CountableSkeleton V)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (π : V → W)
    (x y : W → ℝ≥0∞) (R : V) :
    (G.meanMatrix (G.pricingOutput γ m (x ∘ π)) • (y ∘ π)) R =
      ∑' p, m R p * (fun k : ℝ≥0 × (W →₀ ℕ) => x (π R) /
        ((k.1 : ℝ≥0∞) + ∑' b, (k.2 b : ℝ≥0∞) * x b) * ∑' b, (k.2 b : ℝ≥0∞) * y b)
        (γ R p, (G.mult R p).mapDomain π) := by
  rw [meanMatrix_smul_comp_apply]
  refine tsum_congr fun p => ?_
  rw [pricingOutput_apply, prodCharge_comp, Function.comp_apply, mul_div_assoc, mul_assoc]

/-- The reference multiset of a production read in `Option V` is a sum of one term per reference. -/
theorem mapDomain_some_mult (G : CountableSkeleton V) {R : V} (p : G.Production R) :
    (G.mult R p).mapDomain some =
      ∑ z : Σ S : (G.mult R p).support, Fin (G.mult R p S),
        Finsupp.single (some (z.1.1 : V)) 1 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  rw [Finsupp.mapDomain, Finsupp.sum]
  exact (Finset.sum_coe_sort (G.mult R p).support fun S =>
    Finsupp.single (some S) (G.mult R p S)).symm

end Comp

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **The value share profile is `sp` on (charge, forgotten reference multiset)**: at a copy
`⟨R, a⟩`, the value share profile paired with a function of the copy charge and the forgotten
reference multiset is `sp` paired with the same function of `G`'s charge and references. Here the
value shares `ν` have total one at every rule. -/
theorem tsum_valueShares_mul_comp (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (ν : ∀ R, Φ R → ℝ≥0∞) (hν : ∀ R, ∑' a, ν R a = 1)
    (s : V) (R : V) (a : Φ R) (F : ℝ≥0 × (Option V →₀ ℕ) → ℝ≥0∞) :
    ∑' e : (rootedCopy G Φ s).Production (some ⟨R, a⟩),
        valueShares Φ sp ν s (some ⟨R, a⟩) e * F (copyCharge Φ γ s γ₀ (some ⟨R, a⟩) e,
          ((rootedCopy G Φ s).mult (some ⟨R, a⟩) e).mapDomain (Option.map Sigma.fst)) =
      ∑' p, sp R p * F (γ R p, (G.mult R p).mapDomain some) := by
  classical
  rw [ENNReal.tsum_mul_comp_eq_tsum_fiber, ENNReal.tsum_mul_comp_eq_tsum_fiber (sp R)
    (fun p => (γ R p, (G.mult R p).mapDomain some))]
  refine tsum_congr fun k => ?_
  congr 1
  convert tsum_ite_valueShares_some γ γ₀ sp ν hν s R a k using 3 with p
  rw [mapDomain_some_mult]

/-- **The value share profile prices the copy as `G` along forgetting**: at the copy charge, for a
value share vector of total one at every rule, at every copy `⟨R, a⟩` the copy's charged operator at
`x∘forget` is `G`'s at `x`, and the mean matrix of the copy's pricing output there, applied to
`y∘forget`, is `G`'s applied to `y`. -/
theorem valueShares_pricing_comp (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (ν : ∀ R, Φ R → ℝ≥0∞) (hν : ∀ R, ∑' a, ν R a = 1)
    (s : V) :
    (∀ (x : V → ℝ≥0∞) (x₀ : ℝ≥0∞) (R : V) (a : Φ R),
      (rootedCopy G Φ s).chargedPhiAtShares (copyCharge Φ γ s γ₀) (valueShares Φ sp ν s)
          (fun o : Option ((S : V) × Φ S) => Option.elim o x₀ fun c => x c.1) (some ⟨R, a⟩) =
        G.chargedPhiAtShares γ sp x R) ∧
    ∀ (x y : V → ℝ≥0∞) (x₀ : ℝ≥0∞) (R : V) (a : Φ R),
      ((rootedCopy G Φ s).meanMatrix ((rootedCopy G Φ s).pricingOutput (copyCharge Φ γ s γ₀)
          (valueShares Φ sp ν s)
            (fun o : Option ((S : V) × Φ S) => Option.elim o x₀ fun c => x c.1)) •
          fun o : Option ((S : V) × Φ S) => Option.elim o 0 fun c => y c.1) (some ⟨R, a⟩) =
        (G.meanMatrix (G.pricingOutput γ sp x) • y) R := by
  have hcomp : ∀ (x : V → ℝ≥0∞) (x₀ : ℝ≥0∞),
      (fun o : Option ((S : V) × Φ S) => Option.elim o x₀ fun c => x c.1) =
        (fun o : Option V => Option.elim o x₀ x) ∘ Option.map Sigma.fst :=
    fun x x₀ => funext fun o => by cases o <;> rfl
  refine ⟨fun x x₀ R a => ?_, fun x y x₀ R a => ?_⟩
  · have hG : G.chargedPhiAtShares γ sp x R =
        G.chargedPhiAtShares γ sp ((fun o : Option V => Option.elim o x₀ x) ∘ some) R := rfl
    rw [hcomp, chargedPhiAtShares_comp_apply, hG, chargedPhiAtShares_comp_apply]
    exact congrArg _ (tsum_valueShares_mul_comp γ γ₀ sp ν hν s R a fun k =>
      ((k.1 : ℝ≥0∞) + ∑' b, (k.2 b : ℝ≥0∞) * Option.elim b x₀ x)⁻¹)
  · have hG : (G.meanMatrix (G.pricingOutput γ sp x) • y) R =
        (G.meanMatrix (G.pricingOutput γ sp ((fun o : Option V => Option.elim o x₀ x) ∘ some)) •
          ((fun o : Option V => Option.elim o 0 y) ∘ some)) R := rfl
    rw [hcomp, hcomp y 0, meanMatrix_pricingOutput_smul_comp_apply, hG,
      meanMatrix_pricingOutput_smul_comp_apply]
    exact tsum_valueShares_mul_comp γ γ₀ sp ν hν s R a fun k => x R /
      ((k.1 : ℝ≥0∞) + ∑' b, (k.2 b : ℝ≥0∞) * Option.elim b x₀ x) *
        ∑' b, (k.2 b : ℝ≥0∞) * Option.elim b 0 y

end LabeledCopy

end CountableSkeleton

end PricedGrammars

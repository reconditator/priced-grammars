/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.ReferenceBall
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.ComputableHarmonicPart
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.ComputableTreeSystem
import PricedGrammars.Countable.OneCounterComputable
import PricedGrammars.Countable.OneCounterPricing
import PricedGrammars.Countable.OneCounterRates
import PricedGrammars.Countable.ProductiveRestriction

/-!
# Computable presentations: the solved charge as a computable real, and joined statements

On a computable presentation, at a charge and shares that are computable rows, under a charge floor
at unnormalised shares of share scale at most one, the solved charge is a computable point of
`[0, ∞]` at every rule and is finite exactly at the productive rules. This module states the finite
values in the modulus form — rational approximations within `2⁻¹ ^ k`, computable in the index and
`k` — along any computable family of productive rules, on productive families, and for one-counter
patterns. It also records what the solved charge, the expected charge of the pricing output and the
harmonic part return at a rule that is not productive, the finitely many rows an iterate of a
one-counter pattern reads, and three conjunctions that join facts proved in the modules it imports.

## Main results

* `CountableSkeleton.chargedLfp_expectedCharge_harmonicPart_of_not_isProductive`:
  under a charge floor, at unnormalised shares of share scale at most one, at a rule that is not
  productive the solved charge is `∞`, and the expected charge of the pricing output at the
  solved charge and the harmonic part are `0`.
* `CountableSkeleton.ComputablePresentation.exists_modulus_chargedLfp_comp`: on a
  computable presentation, with the charge and the shares computable rows, a charge floor and
  unnormalised shares of share scale at most one in every skeleton of the family, along a
  computable map `f` from a coded index into the pairs of a parameter and a rule productive in
  its skeleton, there are computable `a`, `d` with `|Γ̄(f i) - a i k / (d i k + 1)| ≤ 2⁻¹ ^ k`.
  `CountableSkeleton.ComputablePresentation.exists_modulus_chargedLfp`: the same over
  every pair of a parameter and a rule, when every skeleton of the family is productive.
* `OneCounterPattern.exists_modulus_chargedLfp_oneCounter`: the modulus form for a
  productive one-counter pattern with finitely many indices of a coded type, at a positive charge
  and unnormalised shares of share scale at most one, share-homogeneous and with values named by
  fraction codes.
* `OneCounterPattern.chargedPhiAtShares_iterate_zero_local_oneCounter`: for a one-counter pattern
  of any index type, the `n`-th iterate of its charged operator from zero at a rule reads the rows
  of a finite set of rules only (every rule has finitely many productions:
  `OneCounterPattern.hasFiniteProductions`).
* `CountableSkeleton.ComputablePresentation.exists_computable_iterate_zero_and_top`,
  `ComputablePresentation.expectedCharge_partialSum_and_isLowerSemicomputable`,
  `ComputablePresentation.isComputable_heightMass_and_isLowerSemicomputable_extinctionVector`:
  conjunctions of two facts each — the iterates of the charged operator from zero and from `∞` are
  computable families of fractions; the partial sums of the expected-charge series of a computable
  row are computable fractions and the expected charge is lower semicomputable; the masses of the
  derivations of bounded height are a computable family and the tree total is lower
  semicomputable. Each asks only that the rows concerned are computable rows.

## Modeling decisions

* **The modulus form is a reading of computability at finite values.** The statements are
  `ENNReal.isComputable_iff_exists_modulus` applied to the computable family of solved charges;
  that equivalence assumes a finite value at every index, and the index runs over productive
  rules: under the stated hypotheses the solved charge is finite exactly there
  (`CountableSkeleton.chargedLfp_eq_top_iff_not_isProductive`).
* **Productive rules through a computable map.** No coded type of the productive rules of a
  skeleton is built; a family of productive rules is given by a computable map from any coded
  index. A productive family is the case of the identity map.
* **The charge and the shares are read** through the presentation, as computable rows; nothing
  here forms a row.
* **Joined statements.** The conjunctions add no mathematics to their parts, which are theorems
  of the modules imported.

## Scope

* The modulus form is not stated where the solved charge is `∞`, and no rate is given: the
  approximations are found by search, with no bound on the search in terms of `k`.
* The statement at a rule that is not productive gives the three values only: the solved charge
  `∞`, the expected charge of the pricing output `0` and the harmonic part `0`. Nothing is stated
  about the three at the productive rules of a skeleton that is not productive.
* `OneCounterPattern.chargedPhiAtShares_iterate_zero_local_oneCounter` is stated for every index
  type; the modulus form for a pattern assumes finitely many indices of a coded type, as the
  computable presentation of a pattern does.

## Tags

computable presentation, computable real, solved charge, one-counter pattern, productive rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

universe u v

namespace PricedGrammars

namespace CountableSkeleton

/-! ### The values at a rule that is not productive -/

/-- **At a rule that is not productive, under a charge floor**, at unnormalised shares of share
scale at most one: the solved charge is `∞`, and the expected charge of the pricing output at
the solved charge and the harmonic part at the solved charge are both `0`. -/
theorem chargedLfp_expectedCharge_harmonicPart_of_not_isProductive {V : Type*}
    {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {R : V} (hR : ¬ G.IsProductive R) :
    G.chargedLfp γ m R = ⊤ ∧
      G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R = 0 ∧
      G.harmonicPart γ m (G.chargedLfp γ m) R = 0 :=
  have hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ m S = ⊤ := fun _ ↦
    (chargedLfp_eq_top_iff_not_isProductive hm hfl hms).2
  ⟨hx R hR, expectedCharge_pricingOutput_eq_zero_of_not_isProductive γ m hx hR,
    harmonicPart_eq_zero_of_not_isProductive γ m hx hR⟩

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-! ### The solved charge as a computable real -/

/-- **The solved charge is a computable real along a computable family of productive rules.** On
a computable presentation, at a charge and shares that are computable rows, with a charge floor
and unnormalised shares of share scale at most one in every skeleton of the family: along a
computable map from a coded index to pairs of a parameter and a rule productive in the
parameter's skeleton, computable fractions `a i k / (d i k + 1)` lie within `2⁻¹ ^ k` of the
solved charge, for every index `i` and every `k`. -/
theorem exists_modulus_chargedLfp_comp (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a)) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) {ι : Type*} [Primcodable ι] {f : ι → α × V}
    (hf : Computable f) (hprod : ∀ i, (G (f i).1).IsProductive (f i).2) :
    ∃ a d : ι → ℕ → ℕ, Computable₂ a ∧ Computable₂ d ∧ ∀ i k,
      |((G (f i).1).chargedLfp (γ (f i).1) (m (f i).1) (f i).2).toReal -
        a i k / (d i k + 1)| ≤ 2⁻¹ ^ k :=
  (ENNReal.isComputable_iff_exists_modulus fun i h ↦
    (chargedLfp_eq_top_iff_not_isProductive (hm' _) (hfl _) (hms _)).1 h (hprod i)).1
    ((P.isComputable_chargedLfp hγ hm hm' hfl hms).comp hf)

/-- **On productive skeletons the solved charge is a computable real, uniformly in the parameter
and the rule.** On a computable presentation of productive skeletons, at a charge and shares
that are computable rows, with a charge floor and unnormalised shares of share scale at most one
in every skeleton of the family, computable fractions `a q k / (d q k + 1)` lie within `2⁻¹ ^ k`
of the solved charge at every pair `q` of a parameter and a rule and every `k`. -/
theorem exists_modulus_chargedLfp (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hG : ∀ a, (G a).Productive) (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hfl : ∀ a, (G a).HasChargeFloor (γ a)) (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ∃ a d : α × V → ℕ → ℕ, Computable₂ a ∧ Computable₂ d ∧ ∀ q k,
      |((G q.1).chargedLfp (γ q.1) (m q.1) q.2).toReal - a q k / (d q k + 1)| ≤
        2⁻¹ ^ k :=
  P.exists_modulus_chargedLfp_comp hγ hm hm' hfl hms Computable.id fun q ↦ hG q.1 q.2

/-! ### Joined statements -/

/-- **The iterates of the charged operator from zero and from `∞` are computable families of
fractions**, jointly in the parameter, the number of iterations and the rule, at a charge and
shares that are computable rows. -/
theorem exists_computable_iterate_zero_and_top (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) :
    (∃ c : α → ℕ × V → FracCode, Computable₂ c ∧ ∀ a n R,
      ENNReal.ofFracCode (c a (n, R)) = ((G a).chargedPhiAtShares (γ a) (m a))^[n] 0 R) ∧
    ∃ c : α → ℕ × V → FracCode, Computable₂ c ∧ ∀ a n R,
      ENNReal.ofFracCode (c a (n, R)) = ((G a).chargedPhiAtShares (γ a) (m a))^[n] ⊤ R :=
  ⟨P.exists_computable_iterate_zero hγ hm, P.exists_computable_iterate_top hγ hm⟩

/-- **The expected charge of a computable row**, at a charge that is a computable row on a
computable presentation: the partial sums of its series are named by fraction codes computable
jointly in the parameter, the number of terms and the rule, and the expected charge is lower
semicomputable, uniformly in the parameter and the rule. The row need not be a law. -/
theorem expectedCharge_partialSum_and_isLowerSemicomputable
    (P : ComputablePresentation G) (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : P.IsComputableRow Q) :
    (∃ c : α → ℕ × V → FracCode, Computable₂ c ∧ ∀ a n R, ENNReal.ofFracCode (c a (n, R)) =
      (∑ k ∈ Finset.range n,
        (G a).meanMatrix (Q a) ^ k • (G a).chargePerNode (γ a) (Q a)) R) ∧
    ENNReal.IsLowerSemicomputable fun q : α × V ↦
      (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 :=
  ⟨P.exists_computable_expectedCharge_partialSum hγ hQ,
    P.isLowerSemicomputable_expectedCharge hγ hQ⟩

/-- **The masses of bounded height and the tree total of a computable row**: the masses of
the derivations of height at most `k` are a computable family of points of `[0, ∞]` in the
parameter, `k` and the rule, and the tree total is lower semicomputable in the parameter
and the rule. The row need not be a law. -/
theorem isComputable_heightMass_and_isLowerSemicomputable_extinctionVector
    (P : ComputablePresentation G) {Q : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hQ : P.IsComputableRow Q) :
    ENNReal.IsComputable (fun q : α × ℕ × V ↦ (G q.1).heightMass (Q q.1) q.2.1 q.2.2) ∧
      ENNReal.IsLowerSemicomputable fun q : α × V ↦ (G q.1).extinctionVector (Q q.1) q.2 :=
  ⟨P.isComputable_heightMass hQ, P.isLowerSemicomputable_extinctionVector hQ⟩

end ComputablePresentation

end CountableSkeleton

/-! ### One-counter patterns -/

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} (O : OneCounterPattern.{u} Φ)

/-- **The iterate of a one-counter pattern's charged operator from zero reads finitely many rows**:
the reference ball of radius `n` at a rule is finite, and every countable skeleton on the same
rules whose rows, charges and shares agree with the pattern's on that ball has the same `n`-th
iterate from zero at the rule. -/
theorem chargedPhiAtShares_iterate_zero_local_oneCounter
    (γ : ∀ R, (oneCounter O).Production R → ℝ≥0) (m : ∀ R, (oneCounter O).Production R → ℝ≥0∞)
    (n : ℕ) (R : ℕ × Φ) :
    ((oneCounter O).refBall n R).Finite ∧
      ∀ (G' : CountableSkeleton (ℕ × Φ)) (γ' : ∀ R, G'.Production R → ℝ≥0)
        (m' : ∀ R, G'.Production R → ℝ≥0∞),
        (oneCounter O).ProductionsAgreeOn G' γ m γ' m' ((oneCounter O).refBall n R) →
        (G'.chargedPhiAtShares γ' m')^[n] 0 R = ((oneCounter O).chargedPhiAtShares γ m)^[n] 0 R :=
  chargedPhiAtShares_iterate_zero_local O.hasFiniteProductions γ m n R

variable [Finite Φ] [Primcodable Φ] {γ : ∀ R, (oneCounter O).Production R → ℝ≥0}
  {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}

/-- **The solved charge of a productive one-counter pattern is a computable real, uniformly in
the rule.** For a productive pattern with finitely many indices of a coded type, at a positive
charge and unnormalised shares of share scale at most one, share-homogeneous and with values
named by fraction codes, computable fractions `a R k / (d R k + 1)` lie within `2⁻¹ ^ k` of the
solved charge at every rule `R = (n, φ)` and every `k`. -/
theorem exists_modulus_chargedLfp_oneCounter (hh : O.IsShareHomogeneous γ sp)
    (hpos : (oneCounter O).IsPositiveCharge γ)
    (hcγ : ∀ R p, ∃ c : FracCode, (γ R p : ℝ≥0∞) = ENNReal.ofFracCode c)
    (hcsp : ∀ R p, ∃ c : FracCode, sp R p = ENNReal.ofFracCode c)
    (hsp : (oneCounter O).IsUnnormalizedShares sp)
    (hms : ∀ R, (oneCounter O).shareScale sp R ≤ 1) (hG : (oneCounter O).Productive) :
    ∃ a d : ℕ × Φ → ℕ → ℕ, Computable₂ a ∧ Computable₂ d ∧ ∀ R k,
      |((oneCounter O).chargedLfp γ sp R).toReal - a R k / (d R k + 1)| ≤ 2⁻¹ ^ k :=
  (ENNReal.isComputable_iff_exists_modulus fun R h ↦
    (chargedLfp_eq_top_iff_not_isProductive hsp (hasChargeFloor_oneCounter hpos hh.1)
      hms).1 h (hG R)).1
    (O.isComputable_chargedLfp_oneCounter hh hpos hcγ hcsp hsp hms)

end OneCounterPattern

end PricedGrammars

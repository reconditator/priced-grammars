/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CutTableDerivations
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.PhantomShare
public import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Countable.ComputableHarmonicPart
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.ProductiveRestrictionHarmonicPart

/-!
# Derivations and laws on the productive restriction

Every finite derivation of a countable skeleton visits productive rules only and applies at each
node a production whose references are all productive. So the finite derivations from a productive
rule are exactly the derivations of the productive restriction from it, read with the same
productions at the same nodes, and a row function of the restriction equal to the skeleton's rows
on the kept productions gives every derivation the same mass, height mass and tree total. At a
rule that is not productive there is no finite derivation, and the tree total of every row
function is zero.

Under a charge floor at unnormalised shares of share scale at most one at every rule, the least
fixed point of the restriction is the restricted least fixed point of the skeleton and a solved
charge there, so the pricing output of the skeleton is read on the restriction: it is a probability
row and finishes from every productive rule, and its height conditionals from any start tend to the
law itself, on a skeleton that need not be productive.

## Main definitions

* `CountableSkeleton.Derivation.ofProductiveRestriction`,
  `CountableSkeleton.Derivation.toProductiveRestriction` — a derivation read across the inclusion of
  the productive restriction, in both directions.
* `CountableSkeleton.productiveRestrictionDerivationEquiv` — the derivations of the restriction
  from a productive rule and the derivations of the skeleton from it, in bijection.

## Main results

* `CountableSkeleton.Derivation.staysIn_isProductive` — every finite derivation stays among the
  productive rules.
* `CountableSkeleton.Derivation.derivMass_ofProductiveRestriction`,
  `CountableSkeleton.Derivation.height_ofProductiveRestriction`,
  `CountableSkeleton.heightMass_productiveRestriction`,
  `CountableSkeleton.extinctionVector_productiveRestriction` — masses, heights, height masses and
  tree totals are kept, for row functions of the restriction equal to the skeleton's rows on the
  kept productions; any rows.
* `CountableSkeleton.Derivation.accumulatedCharge_ofProductiveRestriction` — the accumulated
  charge is kept.
* `CountableSkeleton.extinctionVector_eq_zero_of_not_isProductive` — the tree total of every row
  function is zero at a rule that is not productive.
* `CountableSkeleton.chargePerNode_productiveRestriction`,
  `CountableSkeleton.expectedCharge_productiveRestriction` — at a vector `∞` at every rule that is
  not productive, the charge per node and the
  expected charge of the pricing output at a productive rule are the restriction's; any charge and
  shares.
* Under a charge floor, at unnormalised shares of share scale at most one at every rule, with no
  productive skeleton: `CountableSkeleton.isSolvedCharge_chargedLfp_productiveRestriction` (the
  restricted least fixed point is a solved charge of the restriction),
  `CountableSkeleton.pricingOutput_chargedLfp_productiveRestriction` (the restriction's pricing
  output is the skeleton's on the kept productions),
  `CountableSkeleton.tsum_pricingOutput_chargedLfp_of_isProductive` (a probability row at every
  productive rule), `CountableSkeleton.extinctionVector_pricingOutput_chargedLfp_of_isProductive`
  (finishing from every productive rule) and
  `CountableSkeleton.tendsto_tsum_heightConditioned_absDiff_pricingOutput_of_shareScale_le_one`
  (from every start the height conditionals tend to the pricing output in summed absolute
  difference), and at a share profile
  `CountableSkeleton.tendsto_tsum_heightConditioned_absDiff_of_isShareProfile`;
  `CountableSkeleton.tendsto_heightConditioned_expectedCharge_pricingOutput_of_shareScale_le_one`
  and, at a share profile,
  `CountableSkeleton.tendsto_heightConditioned_expectedCharge_of_isShareProfile` (from every start
  the height-conditioned expected charge tends to the expected charge);
  `CountableSkeleton.potential_phantomShare_eq_top_of_not_isProductive` (the potential of the
  phantoms is `∞` at a rule that is not productive).

## Modeling decisions

* The productive restriction is `CountableSkeleton.productiveRestriction`: rules the productive
  rules, productions those whose references are all productive. Rows, charges and shares are
  carried to it by composition with the inclusions; a statement about rows takes rows of the
  restriction with the equality on kept productions as a hypothesis, so it applies to the pricing
  output at the restricted least fixed point and at the restriction's own least fixed point alike.
* Under a charge floor at shares of share scale at most one the least fixed point is `∞` exactly
  at the rules that are not productive, so its pricing output is the zero row at such a rule and
  gives zero to a production that references one (`pricingOutput_eq_zero_of_not_isProductive`,
  `pricingOutput_eq_zero_of_mult_ne_zero`); it is therefore not a proper law of the skeleton when a
  rule is not productive, and its laws are read from a start. "Finishes" is stated at the
  productive rules (tree total one); at the other rules the tree total is zero.
* The height conditionals are written with the absolute difference of `[0, ∞]` as the sum of the two
  truncated differences. From a start that is
  not productive the sum is over no derivation and is zero.

## Scope

* The pricing statements assume a charge floor. Without one they are not stated here, also on
  finitely many rules, where the least fixed point is still `∞` at the rules that are not
  productive (`chargedLfp_eq_top_of_not_isProductive_of_finite`).
* Shares of share scale at most one are allowed; the restricted shares are not a share profile at
  a rule that loses a production, and no statement here needs one.
* The identity `x = Γ̄^γ_P + 𝔥` is not claimed without a productive skeleton: it fails at every
  rule that is not productive (there `x = ∞` and both terms are `0`), and at a productive rule from
  which a phantom is reached, as at the productive rule of the phantom skeleton
  (`CountableSkeleton.ProductiveSkeletonNeededWitness.phantomSkeleton_isExactProfile_ne`: an exact
  profile, `Γ̄^γ_P = 1` and `x = 2` there). The decomposition with the potential of the phantoms,
  which holds at every rule, and its criterion are in
  `PricedGrammars.Countable.UnpaidShareSplitFixedPoint`.
* Only finite derivations are read; nothing is said about the infinite derivations of the
  skeleton or about the law of a start that is not productive beyond its zero tree total.

## Tags

countable skeleton, productive rule, derivation, tree total, finishing, pricing output, height
conditional, charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- On the productive restriction, the references of a production, read back on the skeleton, are
the references the production has there. -/
theorem map_support_mult_productiveRestriction {R : {R : V // G.IsProductive R}}
    (p : G.productiveRestriction.Production R) :
    (G.productiveRestriction.mult R p).support.map (Function.Embedding.subtype _) =
      (G.mult R.1 p.1).support := by
  ext S
  simp only [Finset.mem_map, Finsupp.mem_support_iff, productiveRestriction_mult_apply,
    Function.Embedding.subtype_apply]
  exact ⟨fun ⟨S', hS', h⟩ => h ▸ hS', fun hS => ⟨⟨S, p.2 S hS⟩, hS, rfl⟩⟩

namespace Derivation

/-- **Every derivation stays among the productive rules**: the rule at every node of a finite
derivation is productive. -/
theorem staysIn_isProductive : ∀ {R : V} (τ : G.Derivation R),
    τ.StaysIn {R | G.IsProductive R}
  | _, node p ch => ⟨G.isProductive_of_derivation (node p ch), fun _ _ => staysIn_isProductive _⟩

/-- **A derivation of the productive restriction, read on the skeleton**: the same productions at
the same nodes. -/
def ofProductiveRestriction :
    ∀ {R : {R : V // G.IsProductive R}}, G.productiveRestriction.Derivation R → G.Derivation R.1
  | _, node p ch => node p.1 fun S i =>
      ofProductiveRestriction (ch ⟨S, p.2 S (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))⟩ i)

/-- **A derivation of the skeleton, read on the productive restriction**: every rule it visits is
productive and every production it applies references productive rules only. -/
def toProductiveRestriction :
    ∀ {R : V} (τ : G.Derivation R),
      G.productiveRestriction.Derivation ⟨R, G.isProductive_of_derivation τ⟩
  | _, node p ch => node (G := G.productiveRestriction)
      ⟨p, fun S hS => G.isProductive_of_derivation (ch S ⟨0, Nat.pos_of_ne_zero hS⟩)⟩
      fun S i => toProductiveRestriction (ch S.1 i)

/-- Reading a derivation on the restriction and back gives the derivation. -/
theorem ofProductiveRestriction_toProductiveRestriction :
    ∀ {R : V} (τ : G.Derivation R), (toProductiveRestriction τ).ofProductiveRestriction = τ
  | _, node p ch => by
    simp only [toProductiveRestriction, ofProductiveRestriction]
    congr 1
    funext S i
    exact ofProductiveRestriction_toProductiveRestriction (ch S i)

/-- Reading a derivation of the restriction on the skeleton and back gives the derivation. -/
theorem toProductiveRestriction_ofProductiveRestriction :
    ∀ {R : {R : V // G.IsProductive R}} (τ : G.productiveRestriction.Derivation R),
      toProductiveRestriction τ.ofProductiveRestriction = τ
  | _, node p ch => by
    simp only [toProductiveRestriction, ofProductiveRestriction]
    congr 1
    funext S i
    exact toProductiveRestriction_ofProductiveRestriction (ch S i)

/-- **The mass is kept**: under rows of the restriction equal to the rows of the skeleton on the
kept productions, a derivation of the restriction and its reading on the skeleton have the same
mass. -/
theorem derivMass_ofProductiveRestriction (Q : ∀ R, G.Production R → ℝ≥0∞)
    {Q' : ∀ R, G.productiveRestriction.Production R → ℝ≥0∞} (hQ : ∀ R p, Q' R p = Q R.1 p.1) :
    ∀ {R : {R : V // G.IsProductive R}} (τ : G.productiveRestriction.Derivation R),
      G.derivMass Q τ.ofProductiveRestriction = G.productiveRestriction.derivMass Q' τ
  | R, node p ch => by
    rw [ofProductiveRestriction, derivMass_node, derivMass_node, hQ,
      ← map_support_mult_productiveRestriction p, Finset.prod_map]
    congr 1
    exact Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun i _ =>
      derivMass_ofProductiveRestriction Q hQ (ch S i)

/-- **The height is kept** by the reading on the skeleton. -/
theorem height_ofProductiveRestriction :
    ∀ {R : {R : V // G.IsProductive R}} (τ : G.productiveRestriction.Derivation R),
      τ.ofProductiveRestriction.height = τ.height
  | R, node p ch => by
    rw [ofProductiveRestriction, height_node, height_node,
      ← map_support_mult_productiveRestriction p, Finset.sup_map]
    congr 1
    exact Finset.sup_congr rfl fun S _ => Finset.sup_congr rfl fun i _ =>
      height_ofProductiveRestriction (ch S i)

/-- **The accumulated charge is kept** by the reading on the skeleton, each production at its
charge. -/
theorem accumulatedCharge_ofProductiveRestriction (γ : ∀ R, G.Production R → ℝ≥0) :
    ∀ {R : {R : V // G.IsProductive R}} (τ : G.productiveRestriction.Derivation R),
      τ.ofProductiveRestriction.accumulatedCharge γ =
        τ.accumulatedCharge fun (R : {R : V // G.IsProductive R})
          (p : G.productiveRestriction.Production R) ↦ γ R.1 p.1
  | R, node p ch => by
    rw [ofProductiveRestriction, accumulatedCharge_node, accumulatedCharge_node,
      ← map_support_mult_productiveRestriction p, Finset.sum_map]
    congr 1
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ =>
      accumulatedCharge_ofProductiveRestriction γ (ch S i)

end Derivation

/-- **The derivations of the productive restriction from a productive rule are the derivations of
the skeleton from it**, read with the same productions at the same nodes. -/
def productiveRestrictionDerivationEquiv (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.Derivation R ≃ G.Derivation R.1 where
  toFun := Derivation.ofProductiveRestriction
  invFun τ := Derivation.toProductiveRestriction τ
  left_inv := Derivation.toProductiveRestriction_ofProductiveRestriction
  right_inv := Derivation.ofProductiveRestriction_toProductiveRestriction

/-- **The mass of the derivations of height at most `n` is kept**: under rows of the restriction
equal to the rows of the skeleton on the kept productions, at every productive rule. -/
theorem heightMass_productiveRestriction (Q : ∀ R, G.Production R → ℝ≥0∞)
    {Q' : ∀ R, G.productiveRestriction.Production R → ℝ≥0∞} (hQ : ∀ R p, Q' R p = Q R.1 p.1)
    (n : ℕ) (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.heightMass Q' n R = G.heightMass Q n R.1 := by
  rw [heightMass, heightMass, ← (productiveRestrictionDerivationEquiv R).tsum_eq]
  refine tsum_congr fun τ => ?_
  simp only [productiveRestrictionDerivationEquiv, Equiv.coe_fn_mk,
    Derivation.height_ofProductiveRestriction, Derivation.derivMass_ofProductiveRestriction Q hQ]

/-- **The tree total is kept**: under rows of the restriction equal to the rows of the skeleton on
the kept productions, at every productive rule. -/
theorem extinctionVector_productiveRestriction (Q : ∀ R, G.Production R → ℝ≥0∞)
    {Q' : ∀ R, G.productiveRestriction.Production R → ℝ≥0∞} (hQ : ∀ R p, Q' R p = Q R.1 p.1)
    (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.extinctionVector Q' R = G.extinctionVector Q R.1 := by
  rw [← tsum_derivMass, ← tsum_derivMass, ← (productiveRestrictionDerivationEquiv R).tsum_eq]
  exact tsum_congr fun τ => (Derivation.derivMass_ofProductiveRestriction Q hQ τ).symm

/-- **At a rule that is not productive the tree total is zero**, for every row function: there is
no finite derivation from it. -/
theorem extinctionVector_eq_zero_of_not_isProductive (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (hR : ¬ G.IsProductive R) : G.extinctionVector Q R = 0 := by
  have : IsEmpty (G.Derivation R) := ⟨fun τ => hR (G.isProductive_of_derivation τ)⟩
  rw [← tsum_derivMass, tsum_empty]

/-- **The charge per node on the productive restriction**: at a vector `∞` at every rule that is
not productive, the charge per node of the pricing output at a productive rule is the
restriction's. -/
theorem chargePerNode_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤)
    (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.chargePerNode (fun R p ↦ γ R.1 p.1)
      (G.productiveRestriction.pricingOutput (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
        (fun S ↦ x S.1)) R = G.chargePerNode γ (G.pricingOutput γ m x) R.1 := by
  rw [chargePerNode, chargePerNode]
  simp only [pricingOutput_productiveRestriction]
  refine tsum_subtype_eq_of_support_subset
    (s := {p : G.Production R.1 | ∀ S, G.mult R.1 p S ≠ 0 → G.IsProductive S})
    (f := fun p ↦ G.pricingOutput γ m x R.1 p * (γ R.1 p : ℝ≥0∞)) fun p hp T hT ↦ ?_
  by_contra hTp
  exact hp (by simp only [pricingOutput_eq_zero_of_mult_ne_zero γ m hx hT hTp, zero_mul])

/-- **The expected charge on the productive restriction**: at a vector `∞` at every rule that is
not productive, the expected charge of the pricing output at a productive rule is the
restriction's; any charge and shares. -/
theorem expectedCharge_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤)
    (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.expectedCharge (fun R p ↦ γ R.1 p.1)
      (G.productiveRestriction.pricingOutput (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
        (fun S ↦ x S.1)) R = G.expectedCharge γ (G.pricingOutput γ m x) R.1 := by
  rw [expectedCharge, expectedCharge, NonnegKernel.potential, NonnegKernel.potential]
  refine tsum_congr fun n => ?_
  rw [← pow_smul_comp_productiveRestriction γ m hx _ n R,
    show (G.productiveRestriction.chargePerNode (fun R p ↦ γ R.1 p.1)
      (G.productiveRestriction.pricingOutput (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
        (fun S ↦ x S.1))) = fun S ↦ G.chargePerNode γ (G.pricingOutput γ m x) S.1 from
      funext fun S => chargePerNode_productiveRestriction γ m hx S]

/-! ### The pricing output of the least fixed point under a charge floor -/

section ChargeFloor

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **On the productive restriction the least fixed point is a solved charge**, under a charge
floor at unnormalised shares of share scale at most one at every rule: the restricted least fixed
point of the skeleton is finite, positive and fixed by the charged operator of the restriction. -/
theorem isSolvedCharge_chargedLfp_productiveRestriction (hm : G.IsUnnormalizedShares m)
    (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1) :
    G.productiveRestriction.IsSolvedCharge (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
      (fun S ↦ G.chargedLfp γ m S.1) := by
  have hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ m S = ⊤ := fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hm hfl hs).2 hS
  refine ⟨fun S ↦ ?_, fun S ↦ chargedLfp_ne_top_of_isProductive γ hm S.2, ?_⟩
  · exact ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).trans_le
      ((leastCharge_le_chargedPhiAtShares γ (hs S.1) _).trans_eq
        (congrFun (chargedPhiAtShares_chargedLfp γ m) S.1))
  · rw [← chargedLfp_productiveRestriction γ m hx]
    exact chargedPhiAtShares_chargedLfp _ _

/-- **The restriction's own pricing output is the skeleton's on the kept productions**, under a
charge floor at unnormalised shares of share scale at most one at every rule: the least fixed point
of the restriction is the restricted least fixed point of the skeleton. With
`Derivation.derivMass_ofProductiveRestriction`, `heightMass_productiveRestriction` and
`extinctionVector_productiveRestriction` the two outputs give the same derivation masses, height
masses and tree totals from every productive rule. -/
theorem pricingOutput_chargedLfp_productiveRestriction (hm : G.IsUnnormalizedShares m)
    (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1)
    (R : {R : V // G.IsProductive R}) (p : G.productiveRestriction.Production R) :
    G.productiveRestriction.pricingOutput (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
        (G.productiveRestriction.chargedLfp (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)) R p =
      G.pricingOutput γ m (G.chargedLfp γ m) R.1 p.1 := by
  rw [chargedLfp_productiveRestriction γ m fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hm hfl hs).2 hS]
  exact pricingOutput_productiveRestriction γ m _ R p

/-- **The pricing output finishes from every productive rule**, under a charge floor at
unnormalised shares of share scale at most one at every rule; no productive skeleton. -/
theorem extinctionVector_pricingOutput_chargedLfp_of_isProductive
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1)
    {R : V} (hR : G.IsProductive R) :
    G.extinctionVector (G.pricingOutput γ m (G.chargedLfp γ m)) R = 1 := by
  have hsol := isSolvedCharge_chargedLfp_productiveRestriction hm hfl hs
  have hfl' : G.productiveRestriction.HasChargeFloor fun R p ↦ γ R.1 p.1 := by
    obtain ⟨c, hc, h⟩ := hfl
    exact ⟨c, hc, fun R p ↦ h R.1 p.1⟩
  have hs' : ∀ R, G.productiveRestriction.shareScale (fun R p ↦ m R.1 p.1) R ≤ 1 := fun R ↦
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (hs R.1)
  have hfin := isFinishing_of_hasFiniteExpectedSize hsol.pricedLaw
    (hsol.hasFiniteExpectedSize_pricingOutput hs' hfl')
  rw [← extinctionVector_productiveRestriction _
    (pricingOutput_productiveRestriction γ m (G.chargedLfp γ m)) ⟨R, hR⟩]
  exact congrFun hfin ⟨R, hR⟩

/-- **The pricing output is a probability row at every productive rule**, under a charge floor at
unnormalised shares of share scale at most one at every rule; no productive skeleton. (At a rule
that is not productive it is the zero row: `pricingOutput_eq_zero_of_not_isProductive`.) -/
theorem tsum_pricingOutput_chargedLfp_of_isProductive
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1)
    {R : V} (hR : G.IsProductive R) :
    ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p = 1 := by
  have hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ m S = ⊤ := fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hm hfl hs).2 hS
  have hsol := isSolvedCharge_chargedLfp_productiveRestriction hm hfl hs
  have h1 := tsum_pricingOutput (G := G.productiveRestriction) (R := ⟨R, hR⟩)
    (hsol.pos ⟨R, hR⟩) (hsol.ne_top ⟨R, hR⟩) (congrFun hsol.fixed ⟨R, hR⟩)
  simp only [pricingOutput_productiveRestriction] at h1
  rw [← h1]
  refine (tsum_subtype_eq_of_support_subset
    (s := {p : G.Production R | ∀ S, G.mult R p S ≠ 0 → G.IsProductive S})
    (f := fun p ↦ G.pricingOutput γ m (G.chargedLfp γ m) R p) fun p hp ↦ ?_).symm
  by_contra hn
  simp only [Set.mem_ofPred_eq, not_forall] at hn
  obtain ⟨S, hS, hSp⟩ := hn
  exact hp (pricingOutput_eq_zero_of_mult_ne_zero γ m hx hS hSp)

/-- **Under a charge floor the height conditionals of a pricing output tend to the pricing output
itself, read from the start, on every skeleton**: at unnormalised shares of share scale at most
one at every rule and a charge with a charge floor, the summed absolute difference between
`P(τ | height ≤ K)` and `P(τ)` over the finite derivations `τ` from `s` tends to zero, `P` the
pricing output at the least fixed point. From a productive start the derivations are those of the
productive restriction, where the least fixed point is a solved charge and its law finishes; from
a start that is not productive there is no finite derivation and every sum is zero. -/
theorem tendsto_tsum_heightConditioned_absDiff_pricingOutput_of_shareScale_le_one
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1)
    (s : V) :
    let P := G.pricingOutput γ m (G.chargedLfp γ m)
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (((if τ.height ≤ K then G.derivMass P τ else 0) / G.heightMass P K s -
            G.derivMass P τ) +
          (G.derivMass P τ -
            (if τ.height ≤ K then G.derivMass P τ else 0) / G.heightMass P K s)))
      atTop (𝓝 0) := by
  intro P
  by_cases hs0 : G.IsProductive s
  · set R : {R : V // G.IsProductive R} := ⟨s, hs0⟩
    have hsol := isSolvedCharge_chargedLfp_productiveRestriction hm hfl hs
    have hP := pricingOutput_productiveRestriction γ m (G.chargedLfp γ m)
    have hq1 : ∀ S, G.productiveRestriction.extinctionVector hsol.pricedLaw.rows S = 1 := fun S =>
      (extinctionVector_productiveRestriction _ hP S).trans
        (extinctionVector_pricingOutput_chargedLfp_of_isProductive hm hfl hs S.2)
    have hq : ∀ S, G.productiveRestriction.extinctionVector hsol.pricedLaw.rows S ≠ 0 :=
      fun S => by rw [hq1 S]; exact one_ne_zero
    have h := tendsto_tsum_heightConditioned_absDiff hsol.pricedLaw hq R
    rw [(extinctionDualRows_eq_iff_isFinishing hsol.pricedLaw hq).mpr (funext hq1)] at h
    refine h.congr fun K => ?_
    rw [← (productiveRestrictionDerivationEquiv R).tsum_eq]
    refine tsum_congr fun τ => ?_
    have hd : G.derivMass P τ.ofProductiveRestriction =
        G.productiveRestriction.derivMass hsol.pricedLaw.rows τ :=
      Derivation.derivMass_ofProductiveRestriction _ hP τ
    have hh : G.heightMass P K s = G.productiveRestriction.heightMass hsol.pricedLaw.rows K R :=
      (heightMass_productiveRestriction _ hP K R).symm
    simp only [productiveRestrictionDerivationEquiv, Equiv.coe_fn_mk,
      Derivation.height_ofProductiveRestriction, hd, hh]
  · have : IsEmpty (G.Derivation s) := ⟨fun τ => hs0 (G.isProductive_of_derivation τ)⟩
    simp only [tsum_empty]
    exact tendsto_const_nhds

/-- **At every share profile under a charge floor the height conditionals of the pricing output
tend to the pricing output itself**, from every start, on a skeleton that need not be
productive. -/
theorem tendsto_tsum_heightConditioned_absDiff_of_isShareProfile (hfl : G.HasChargeFloor γ)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) (s : V) :
    let P := G.pricingOutput γ sp (G.chargedLfp γ sp)
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (((if τ.height ≤ K then G.derivMass P τ else 0) / G.heightMass P K s -
            G.derivMass P τ) +
          (G.derivMass P τ -
            (if τ.height ≤ K then G.derivMass P τ else 0) / G.heightMass P K s)))
      atTop (𝓝 0) :=
  tendsto_tsum_heightConditioned_absDiff_pricingOutput_of_shareScale_le_one hsp.1 hfl
    (fun R => (hsp.2 R).le) s

/-- **The height-conditioned expected charge of the pricing output tends to its expected charge,
from every start, on every skeleton**: under a charge floor at unnormalised shares of share scale
at most one at every rule, the expected accumulated charge of `P` conditioned on height at most
`K`, from `s`, tends to the expected charge `Γ̄^γ_P(s)` of `P` at `s`, `P` the pricing output at the
least fixed point. From a start that is not productive both sides are `0`. -/
theorem tendsto_heightConditioned_expectedCharge_pricingOutput_of_shareScale_le_one
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1)
    (s : V) :
    let P := G.pricingOutput γ m (G.chargedLfp γ m)
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (if τ.height ≤ K then G.derivMass P τ else 0) / G.heightMass P K s *
          τ.accumulatedCharge γ) atTop (𝓝 (G.expectedCharge γ P s)) := by
  intro P
  have hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ m S = ⊤ := fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hm hfl hs).2 hS
  by_cases hs0 : G.IsProductive s
  · set R : {R : V // G.IsProductive R} := ⟨s, hs0⟩
    have hsol := isSolvedCharge_chargedLfp_productiveRestriction hm hfl hs
    have hP := pricingOutput_productiveRestriction γ m (G.chargedLfp γ m)
    have hq1 : ∀ S, G.productiveRestriction.extinctionVector hsol.pricedLaw.rows S = 1 := fun S =>
      (extinctionVector_productiveRestriction _ hP S).trans
        (extinctionVector_pricingOutput_chargedLfp_of_isProductive hm hfl hs S.2)
    have hq : ∀ S, 0 < G.productiveRestriction.extinctionVector hsol.pricedLaw.rows S :=
      fun S => by rw [hq1 S]; exact one_pos
    have h := tendsto_tsum_heightConditioned_mul_accumulatedCharge
      (fun (R : {R : V // G.IsProductive R}) (p : G.productiveRestriction.Production R) ↦
        γ R.1 p.1) hsol.pricedLaw hq R
    rw [(extinctionDualRows_eq_iff_isFinishing hsol.pricedLaw fun S => (hq S).ne').mpr
      (funext hq1)] at h
    rw [show G.productiveRestriction.expectedCharge _ hsol.pricedLaw.rows R =
        G.expectedCharge γ P s from expectedCharge_productiveRestriction γ m hx R] at h
    refine h.congr fun K => ?_
    rw [← (productiveRestrictionDerivationEquiv R).tsum_eq]
    refine tsum_congr fun τ => ?_
    have hd : G.derivMass P τ.ofProductiveRestriction =
        G.productiveRestriction.derivMass hsol.pricedLaw.rows τ :=
      Derivation.derivMass_ofProductiveRestriction _ hP τ
    have hh : G.heightMass P K s = G.productiveRestriction.heightMass hsol.pricedLaw.rows K R :=
      (heightMass_productiveRestriction _ hP K R).symm
    simp only [productiveRestrictionDerivationEquiv, Equiv.coe_fn_mk,
      Derivation.height_ofProductiveRestriction, hd, hh,
      Derivation.accumulatedCharge_ofProductiveRestriction]
  · have : IsEmpty (G.Derivation s) := ⟨fun τ => hs0 (G.isProductive_of_derivation τ)⟩
    simp only [tsum_empty]
    rw [show G.expectedCharge γ P s = 0 from
      expectedCharge_pricingOutput_eq_zero_of_not_isProductive γ m hx hs0]
    exact tendsto_const_nhds

/-- **At every share profile under a charge floor the height-conditioned expected charge of the
pricing output tends to its expected charge**, from every start, on a skeleton that need not be
productive. -/
theorem tendsto_heightConditioned_expectedCharge_of_isShareProfile (hfl : G.HasChargeFloor γ)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) (s : V) :
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (if τ.height ≤ K then G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ
          else 0) / G.heightMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) K s *
          τ.accumulatedCharge γ) atTop
      (𝓝 (G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) s)) :=
  tendsto_heightConditioned_expectedCharge_pricingOutput_of_shareScale_le_one hsp.1 hfl
    (fun R => (hsp.2 R).le) s

/-- **At a rule that is not productive the potential of the phantoms is `∞`**, under a charge floor
at unnormalised shares of share scale at most one at every rule: every production there is a
phantom, so the phantoms' share there is positive and the least fixed point there is `∞`. -/
theorem potential_phantomShare_eq_top_of_not_isProductive (hm : G.IsUnnormalizedShares m)
    (hfl : G.HasChargeFloor γ) (hs : ∀ R, G.shareScale m R ≤ 1) {R : V}
    (hR : ¬ G.IsProductive R) :
    (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).potential
      (fun S ↦ G.phantomShare γ m (G.chargedLfp γ m) S * G.chargedLfp γ m S) R = ⊤ := by
  classical
  have hx : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ m S = ⊤ := fun S hS =>
    (chargedLfp_eq_top_iff_not_isProductive hm hfl hs).2 hS
  obtain ⟨p⟩ := G.nonempty R
  have hph : G.IsPhantom γ (G.chargedLfp γ m) p := by
    rw [isPhantom_iff]
    by_contra hn
    push Not at hn
    exact hR (IsProductive.step p fun S hS => by
      by_contra hSp
      exact hn S hS (hx S hSp))
  have hdft : G.phantomShare γ m (G.chargedLfp γ m) R ≠ 0 := by
    refine (lt_of_lt_of_le (hm R p).1 ?_).ne'
    refine le_trans ?_ (ENNReal.le_tsum p)
    rw [if_pos hph]
  refine top_le_iff.1 (le_trans ?_ (ENNReal.le_tsum 0))
  simp [hx R hR, ENNReal.mul_top hdft]

end ChargeFloor

end CountableSkeleton

end PricedGrammars

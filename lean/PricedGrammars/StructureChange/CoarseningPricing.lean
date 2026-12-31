/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.StructureChange.CarriedTriple

/-!
# Pricing carried along a coarsening

Let `c : Coarsening G' G` be a coarsening of a fine grammar `G'` onto a coarse grammar `G`
whose production maps are all onto. Pull a charge `γ` of `G` back along the production maps,
spread the shares `m` of `G` over the fibres of the production maps (the tied share lift: the shares
of every fine production tied to its image's), and let every fine rule read the value of a
state of `G` at its image (the tied state: a state carried along forgetting). On a
duplication or an annotation these are the refined shares and the matched values. Then the
charged operator of `G'` at the pulled data, applied to a pulled-back state, is the
pulled-back value of the charged operator of `G`. Everything the pricing produces is therefore
carried exactly: fixed points, from-zero solves, production charges, and the pricing
output (divided evenly over each fiber).

## Main results

* `GrammarCoarsening.Coarsening.sum_mult_comp_vmap` — the fine multiplicity-weighted sum of a
  pulled-back function is the coarse one (any coarsening).
* `GrammarCoarsening.Coarsening.prodCharge_pullProdFun` — production charges are
  carried (any coarsening).
* `GrammarCoarsening.Coarsening.sum_tiedShareLift_mul` — the tied shares sum, fiber by fiber,
  to the coarse shares rescaled by the production counts (onto production maps).
* `GrammarCoarsening.Coarsening.chargedPhiAtShares_tiedShareLift` — the charged operator commutes
  with the pullback (onto production maps).
* `GrammarCoarsening.Coarsening.isNonnegFixedPoint_tiedState`,
  `GrammarCoarsening.Coarsening.chargedLfp_tiedShareLift` — fixed points and the from-zero solve are
  carried (onto production maps).
* `GrammarCoarsening.Coarsening.prodChargeFun_tiedState`,
  `GrammarCoarsening.Coarsening.pricingOutput_tiedState` — production charges are
  carried, and the pricing output is the coarse one divided by the fiber size;
  `GrammarCoarsening.Coarsening.pricingOutput_tiedState_of_injective` — along injective
  production maps it is the coarse one.
* `GrammarCoarsening.Coarsening.tiedShareLift_eq_pullProdFun`,
  `GrammarCoarsening.Coarsening.tiedShareLift_equalShares`,
  `GrammarCoarsening.Coarsening.chargedLfp_pullProdFun_of_bijective` — when every
  production map is a bijection the tied share lift is the plain pullback, equal shares lift to
  equal
  shares, and the from-zero solve at the pulled charge and shares is the coarse one.
* `GrammarCoarsening.Coarsening.isShareVector_tiedShareLift` — along onto production maps the tied
  share lift of a share vector is a share vector.
* `GrammarCoarsening.Coarsening.chargedLfp_eq_tiedState` — along onto production
  maps the fine from-zero solves are the tied states of the coarse ones.
* `Merge.bisimulation_roundTrip` — across a bisimulation merge the tied share lift is the pullback
  and the pricing output at every state is carried; erasing the values of a node annotation returns
  every derivation, and the erasure reads the pulled charge and the tied state of any state as the
  base values.

## Modeling decisions

* **Pricing coordinates only.** The carried objects are a charge, shares and a state; no
  probability row is read, copied or edited. The fine pricing output is computed by the fine
  grammar's own pricing and is shown to equal the coarse output spread over the fiber.
* **No positivity is assumed.** The operator identity holds for every real charge, share and
  state; the junk values of the operator (zero on a zero
  denominator) agree on both sides.

## Scope

The operator identity needs onto production maps: a coarse production with no fine preimage would
carry share that the fine grammar cannot see. The two production-charge identities (at a pulled-back
state and at the tied state) hold for every coarsening. Nothing is claimed about uniqueness of fixed
points.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GrammarCoarsening

namespace Coarsening

variable {V V' : Type*} [Fintype V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'}

/-- **Multiplicity sums are carried**: summing a pulled-back function over the children of a
fine production gives the sum of the function over the children of its image. -/
theorem sum_mult_comp_vmap (c : Coarsening G' G) (R' : V') (p' : G'.Production R') (x : V → ℝ) :
    ∑ S' : V', (G'.mult R' p' S' : ℝ) * x (c.vmap S') =
      ∑ S : V, (G.mult (c.vmap R') (c.emap R' p') S : ℝ) * x S := by
  have hfine : ∑ S' : V', (G'.mult R' p' S' : ℝ) * x (c.vmap S') =
      ∑ y : (Σ S' : V', Fin (G'.mult R' p' S')), x (c.vmap y.1) := by
    rw [Fintype.sum_sigma]
    simp
  have hcoarse : ∑ S : V, (G.mult (c.vmap R') (c.emap R' p') S : ℝ) * x S =
      ∑ z : (Σ S : V, Fin (G.mult (c.vmap R') (c.emap R' p') S)), x z.1 := by
    rw [Fintype.sum_sigma]
    simp
  rw [hfine, hcoarse]
  exact (Fintype.sum_equiv (c.ref R' p') _ _ fun z => by rw [c.ref_fst R' p' z]).symm

/-- **Production charges are carried**: at the pulled-back charge and a
pulled-back state, a fine production has the production charge of its image. -/
theorem prodCharge_pullProdFun (c : Coarsening G' G) (γ : G.ProdFun) (x : V → ℝ) {R' : V'}
    (p' : G'.Production R') :
    G'.prodCharge (c.pullProdFun γ) (fun S' => x (c.vmap S')) p' =
      G.prodCharge γ x (c.emap R' p') := by
  unfold Skeleton.prodCharge
  rw [c.sum_mult_comp_vmap R' p' x, pullProdFun_apply]

/-- **The tied shares sum fiber by fiber**: when the production map of the fine rule `R'` is onto,
the sum over the fine productions of the tied shares against a pulled-back function is the sum of
the coarse shares against it, rescaled from the coarse production count to the fine one. -/
theorem sum_tiedShareLift_mul (c : Coarsening G' G) {R' : V'}
    (hsurj : Function.Surjective (c.emap R')) (m : G.ProdFun)
    (g : G.Production (c.vmap R') → ℝ) :
    ∑ p' : G'.Production R', c.tiedShareLift m R' p' * g (c.emap R' p') =
      (G'.n R' : ℝ) / (G.n (c.vmap R') : ℝ) *
        ∑ p : G.Production (c.vmap R'), m (c.vmap R') p * g p := by
  classical
  rw [← Fintype.sum_fiberwise (c.emap R'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcard : ∀ q : {q : G'.Production R' // c.emap R' q = p},
      Nat.card {q' : G'.Production R' // c.emap R' q' = c.emap R' q.1} =
        Fintype.card {q : G'.Production R' // c.emap R' q = p} := by
    intro q
    rw [q.2, Nat.card_eq_fintype_card]
  have hpos : (Fintype.card {q : G'.Production R' // c.emap R' q = p} : ℝ) ≠ 0 := by
    obtain ⟨q, hq⟩ := hsurj p
    have : 0 < Fintype.card {q : G'.Production R' // c.emap R' q = p} :=
      Fintype.card_pos_iff.mpr ⟨⟨q, hq⟩⟩
    exact_mod_cast this.ne'
  calc ∑ q : {q : G'.Production R' // c.emap R' q = p},
        c.tiedShareLift m R' q.1 * g (c.emap R' q.1)
      = ∑ _q : {q : G'.Production R' // c.emap R' q = p},
          m (c.vmap R') p * (G'.n R' : ℝ) /
            ((G.n (c.vmap R') : ℝ) *
              (Fintype.card {q : G'.Production R' // c.emap R' q = p} : ℝ)) * g p := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [tiedShareLift_apply, hcard q, q.2]
    _ = (G'.n R' : ℝ) / (G.n (c.vmap R') : ℝ) * (m (c.vmap R') p * g p) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp


/-- **The charged operator commutes with the pullback**: along a coarsening with onto
production maps, the charged operator of the fine grammar at the pulled-back charge and the
tied shares, applied to a pulled-back vector, is the pulled-back value of the coarse operator. -/
theorem chargedPhiAtShares_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (γ m : G.ProdFun) (x : V → ℝ)
    (R' : V') :
    G'.chargedPhiAtShares (c.pullProdFun γ) (c.tiedShareLift m) (fun S' => x (c.vmap S')) R' =
      G.chargedPhiAtShares γ m x (c.vmap R') := by
  unfold Skeleton.chargedPhiAtShares
  simp_rw [c.prodCharge_pullProdFun γ x]
  rw [c.sum_tiedShareLift_mul (hsurj R') m (fun p => (G.prodCharge γ x p)⁻¹)]
  have h' : G'.n R' ≠ 0 := G'.n_ne_zero R'
  have h := G.n_ne_zero (c.vmap R')
  set S := ∑ p : G.Production (c.vmap R'), m (c.vmap R') p * (G.prodCharge γ x p)⁻¹
  have h'r : (G'.n R' : ℝ) ≠ 0 := by exact_mod_cast h'
  have hr : (G.n (c.vmap R') : ℝ) ≠ 0 := by exact_mod_cast h
  by_cases hS : S = 0
  · rw [hS, mul_zero, div_zero, div_zero]
  · field_simp

/-- **Iterates are carried**: the from-zero iterates of the fine charged operator at the pulled
charge and tied shares are the pulled-back iterates of the coarse operator. Here every production
map of the coarsening is onto. -/
theorem iterate_chargedPhiAtShares_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (γ m : G.ProdFun) (k : ℕ) (R' : V') :
    ((G'.chargedPhiAtShares (c.pullProdFun γ) (c.tiedShareLift m))^[k] 0) R' =
      ((G.chargedPhiAtShares γ m)^[k] 0) (c.vmap R') := by
  induction k generalizing R' with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (G'.chargedPhiAtShares (c.pullProdFun γ) (c.tiedShareLift m))^[k] 0 =
        fun S' => ((G.chargedPhiAtShares γ m)^[k] 0) (c.vmap S') := funext ih
    rw [hfun, c.chargedPhiAtShares_tiedShareLift hsurj]

/-- **The from-zero solve is carried**: at the pulled charge and tied shares the fine from-zero
solve is the coarse one read at the image rule (junk values included). Here every production map of
the coarsening is onto. -/
theorem chargedLfp_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (γ m : G.ProdFun) (R' : V') :
    G'.chargedLfp (c.pullProdFun γ) (c.tiedShareLift m) R'
        = G.chargedLfp γ m (c.vmap R') := by
  rw [Skeleton.chargedLfp_apply, Skeleton.chargedLfp_apply]
  simp_rw [c.iterate_chargedPhiAtShares_tiedShareLift hsurj]

/-- **Fixed points are carried**: the tied state of a nonnegative fixed point of the coarse charged
operator is a nonnegative fixed point of the fine one at the pulled charge and the tied shares. Here
every production map of the coarsening is onto. -/
theorem isNonnegFixedPoint_tiedState (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    G'.IsNonnegFixedPoint (c.pullProdFun γ) (c.tiedShareLift m) (c.tiedState Γ) :=
  ⟨fun R' => hΓ.1 (c.vmap R'), fun R' =>
    (c.chargedPhiAtShares_tiedShareLift hsurj γ m Γ R').trans (hΓ.2 (c.vmap R'))⟩

/-- **Production charges are carried**: at the pulled charge and the tied state of a coarse state
`Γ` a fine production has the production charge of its image (any coarsening). -/
theorem prodChargeFun_tiedState (c : Coarsening G' G) (γ : G.ProdFun) (Γ : V
    → ℝ) (R' : V')
    (p' : G'.Production R') :
    G'.prodChargeFun (c.pullProdFun γ) (c.tiedState Γ) R' p' =
      G.prodChargeFun γ Γ (c.vmap R') (c.emap R' p') :=
  c.prodCharge_pullProdFun γ Γ p'

/-- **The pricing output is spread over the fiber**: at the pulled charge, the tied shares and the
tied state of a coarse state `Γ`, a fine production receives the pricing output of its image divided
by the number of fine productions of its rule with that image (any coarsening). -/
theorem pricingOutput_tiedState (c : Coarsening G' G) (γ m : G.ProdFun) (Γ : V
    → ℝ) (R' : V')
    (p' : G'.Production R') :
    G'.pricingOutput (c.pullProdFun γ) (c.tiedShareLift m) (c.tiedState Γ) R' p' =
      G.pricingOutput γ m Γ (c.vmap R') (c.emap R' p') /
        (Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} : ℝ) := by
  rw [Skeleton.pricingOutput_apply, Skeleton.pricingOutput_apply,
    tiedShareLift_apply]
  have hcm : G'.prodCharge (c.pullProdFun γ) (c.tiedState Γ) p' =
      G.prodCharge γ Γ (c.emap R' p') := c.prodCharge_pullProdFun γ Γ p'
  rw [hcm, tiedState_apply]
  have h'r : (G'.n R' : ℝ) ≠ 0 := by
    have : G'.n R' ≠ 0 := (Fintype.card_pos_iff.mpr ⟨p'⟩).ne'
    exact_mod_cast this
  rw [div_div, div_mul_eq_mul_div, div_div, mul_comm (G'.n R' : ℝ) _]
  rw [mul_right_comm (m (c.vmap R') (c.emap R' p')) (G'.n R' : ℝ)]
  rw [show (G.n (c.vmap R') : ℝ) *
        (Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} : ℝ) *
        (G.prodCharge γ Γ (c.emap R' p') * (G'.n R' : ℝ)) =
      (G.n (c.vmap R') : ℝ) * G.prodCharge γ Γ (c.emap R' p') *
        (Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} : ℝ) * (G'.n R' : ℝ) by ring]
  rw [mul_div_mul_right _ _ h'r]

/-- Along an injective production map every fiber is a single production. -/
theorem natCard_emap_fiber_eq_one (c : Coarsening G' G) {R' : V'}
    (hinj : Function.Injective (c.emap R')) (p' : G'.Production R') :
    Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨p', rfl⟩, fun q => Subtype.ext (hinj q.2)⟩

/-- **The pricing output is carried** along injective production maps: at the pulled charge, the
tied shares and the tied state of a coarse state `Γ`, a fine production receives the pricing output
of its image. -/
theorem pricingOutput_tiedState_of_injective (c : Coarsening G' G)
    (hinj : ∀ R' : V', Function.Injective (c.emap R')) (γ m : G.ProdFun) (Γ : V → ℝ) (R' : V')
    (p' : G'.Production R') :
    G'.pricingOutput (c.pullProdFun γ) (c.tiedShareLift m) (c.tiedState Γ) R' p' =
      G.pricingOutput γ m Γ (c.vmap R') (c.emap R' p') := by
  rw [c.pricingOutput_tiedState γ m Γ R' p', c.natCard_emap_fiber_eq_one (hinj R') p',
    Nat.cast_one, div_one]

/-- **Along bijective production maps the tied share lift is the pullback**: each fiber is a
single production and the production counts agree. -/
theorem tiedShareLift_eq_pullProdFun (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (m : G.ProdFun) :
    c.tiedShareLift m = c.pullProdFun m := by
  funext R' p'
  rw [tiedShareLift_apply, pullProdFun_apply]
  have hn : G'.n R' = G.n (c.vmap R') := Fintype.card_of_bijective (hbij R')
  have hfib := c.natCard_emap_fiber_eq_one (hbij R').1 p'
  have h'r : (G'.n R' : ℝ) ≠ 0 := by
    have : G'.n R' ≠ 0 := (Fintype.card_pos_iff.mpr ⟨p'⟩).ne'
    exact_mod_cast this
  rw [hfib, hn, Nat.cast_one, mul_one, mul_div_assoc, div_self (hn ▸ h'r), mul_one]

/-- **Equal shares lift to equal shares** along bijective production maps. -/
theorem tiedShareLift_equalShares (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) :
    c.tiedShareLift G.equalShares = G'.equalShares := by
  rw [c.tiedShareLift_eq_pullProdFun hbij]
  rfl

/-- **The from-zero solve at the pulled charge and shares** along bijective production
maps is the coarse from-zero solve read at the image rule (junk values included). -/
theorem chargedLfp_pullProdFun_of_bijective (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (γ m : G.ProdFun) (R' : V') :
    G'.chargedLfp (c.pullProdFun γ) (c.pullProdFun m) R'
        = G.chargedLfp γ m (c.vmap R') := by
  rw [← c.tiedShareLift_eq_pullProdFun hbij m]
  exact c.chargedLfp_tiedShareLift (fun R' => (hbij R').2) γ m R'

/-- **Tied shares are shares**: along a coarsening whose production maps are onto, the tied share
lift of a share vector is a share vector. -/
theorem isShareVector_tiedShareLift {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G)
    (hsurj : ∀ (R' : V'), Function.Surjective (c.emap R')) {m : G.ProdFun}
    (hm : G.IsShareVector m) :
    G'.IsShareVector (c.tiedShareLift m) := by
  refine ⟨fun R' p' => ?_, fun R' => ?_⟩
  · rw [tiedShareLift_apply]
    have hn' : (0 : ℝ) < G'.n R' := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨p'⟩
    have hn : (0 : ℝ) < G.n (c.vmap R') := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨c.emap R' p'⟩
    have hk : (0 : ℝ) < Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} := by
      have : 0 < Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} :=
        Nat.card_pos_iff.mpr ⟨⟨⟨p', rfl⟩⟩, inferInstance⟩
      exact_mod_cast this
    exact div_pos (mul_pos (hm.1 _ _) hn') (mul_pos hn hk)
  · have h := c.sum_tiedShareLift_mul (hsurj R') m (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    have hs : G.n (c.vmap R') ≠ 0 := Fintype.card_ne_zero
    rw [hm.2 _]
    have hn : (G.n (c.vmap R') : ℝ) ≠ 0 := by exact_mod_cast hs
    field_simp

end Coarsening

end GrammarCoarsening

/-- **Round trips at other shares.** Across a bisimulation merge the tied share lift is the pullback
of the shares, and the pricing output at the pulled charge, the tied shares and the tied state of
any state is the coarse pricing output at that state. Erasing the values of an annotation returns
every derivation it annotated, reads the pulled charge as the base charge and the tied state of any
state as its values at the base rules. -/
theorem Merge.bisimulation_roundTrip {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V']
    (G : PricedGrammars.Skeleton V) (G' : PricedGrammars.Skeleton V')
    (s' : V') (μ : PricedGrammars.Merge G' s' G) (hbis : μ.IsBisimulation) : (∀ (m :
    G.ProdFun), μ.tiedShareLift m = μ.pullProdFun m) ∧ (∀ (γ m : G.ProdFun) (Γ : V → ℝ),
    ∀ (R' : V') (p' : G'.Production R'),
        G'.pricingOutput (μ.pullProdFun γ)
    (μ.tiedShareLift m) (μ.tiedState Γ) R' p'
        = G.pricingOutput γ m Γ (μ.vmap R') (μ.emap R' p')) ∧
    ∀ (Φ : V → Type) [(R : V) → Fintype (Φ R)] [(R : V) → DecidableEq (Φ R)]
    [∀ (R : V), Nonempty (Φ R)] (s : V) (φ :
    PricedGrammars.ReplicatingAnnotation.NodeAnnotation G Φ s) (j : Φ s), (∀ (τ :
    G.Derivation s), PricedGrammars.ReplicatingAnnotation.eraseValues
    (PricedGrammars.ReplicatingAnnotation.annotateDerivAt φ j τ) = τ) ∧ (∀ (γ : G.ProdFun)
    (R : V) (jj : Φ R) (p : G.Production R) (c :
        PricedGrammars.ReplicatingDuplication.ValueTuple
    G Φ p), (PricedGrammars.ReplicatingAnnotation.eraseCoarsening G Φ).pullProdFun γ
    (Sigma.mk R jj) (Sigma.mk p c) = γ R p) ∧
    ∀ (Γ : V → ℝ) (R : V) (jj : Φ R) (p : G.Production R) (_ :
    PricedGrammars.ReplicatingDuplication.ValueTuple G Φ p),
    (PricedGrammars.ReplicatingAnnotation.eraseCoarsening G Φ).tiedState Γ
        (Sigma.mk R jj)
    = Γ R :=
  ⟨μ.toCoarsening.tiedShareLift_eq_pullProdFun hbis,
    fun γ m Γ => μ.toCoarsening.pricingOutput_tiedState_of_injective (fun R =>
        (hbis R).1) γ m Γ,
    fun _ _ _ _ _ φ j => ⟨ReplicatingAnnotation.eraseValues_annotateDerivAt φ j,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩

open PricedGrammars.Skeleton in
/-- **The fine from-zero solve is the tied coarse one.** Along a coarsening whose production
maps are onto, the from-zero solves of the fine grammar at the pulled-back charge and
the tied shares are the coarse from-zero solves read at the image rule. -/
theorem GrammarCoarsening.Coarsening.chargedLfp_eq_tiedState {V : Type*}
    {V' : Type*} [Fintype V] [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G)
    (hsurj : ∀ (R' : V'), Function.Surjective (c.emap R')) (γ m : G.ProdFun) :
    G'.chargedLfp (c.pullProdFun γ) (c.tiedShareLift m) = c.tiedState
    (G.chargedLfp γ m) :=
  funext (c.chargedLfp_tiedShareLift hsurj γ m)

end PricedGrammars

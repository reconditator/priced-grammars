/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FragmentLimit
public import PricedGrammars.Countable.SkeletonRuleIso

/-!
# The limit of INLINE is the grammar inlined onto the core rule set, as a skeleton

The stable fragments at a set `V₀` of rules, read on `V₀`, form a fragment system whose rows are
the blocks at `V₀` (`CountableSkeleton.FragmentSystem.inlineOntoSystem`). Here its fragment
skeleton is shown isomorphic, as a countable skeleton, to the grammar inlined onto `V₀`
(`CountableSkeleton.inlineOnto`): a block corresponds to its fragment, and the core-rule leaves of
the block to the holes of the fragment, leaf for hole. Under the isomorphism the expansion of the
fragment skeleton is the expansion of the inlined grammar (`CountableSkeleton.inlineOntoExpand`),
so the cut at the core-rule nodes (`CountableSkeleton.inlineOntoDerivationEquiv`) followed by the
isomorphism inverts the expansion of the fragment skeleton. The block law is carried to the
carried rows and the inlined charge to the accumulated charge, so every statement on the derivations
of the inlined grammar transfers to the fragment skeleton by one rewrite.

## Main definitions

* `CountableSkeleton.Block.leafOf` — the core-rule leaf of a block at a hole of its fragment.
* `CountableSkeleton.Block.leafFiberEquiv` — at every rule, the holes of the fragment of a block
  there and the block's core-rule leaves there are in bijection.
* `CountableSkeleton.FragmentSystem.inlineOntoSystemIso` — the isomorphism of the grammar inlined
  onto `V₀` with the fragment skeleton of the limit system.

## Main results

* `CountableSkeleton.Block.fill_toFragment` — filling the holes of a block's fragment is plugging
  the block's core-rule leaves, hole for leaf.
* `CountableSkeleton.FragmentSystem.fragmentExpand_inlineOntoSystemIso` — under the isomorphism,
  the expansion of the fragment skeleton is the expansion of the inlined grammar.
* `CountableSkeleton.FragmentSystem.fragmentExpand_inlineOntoSystemIso_inlineOntoDerivationEquiv`
  — cutting a derivation of `G` at the core-rule nodes and reading the cut through the
  isomorphism gives the derivation of the fragment skeleton whose expansion is the derivation.
* `CountableSkeleton.FragmentSystem.isTiling_inlineOntoSystem` — the limit system tiles `G` at
  every rule of `V₀`, read off the bijection of the inlined grammar's expansion through the
  isomorphism.
* `CountableSkeleton.FragmentSystem.derivMass_inlineOntoSystemIso`,
  `CountableSkeleton.FragmentSystem.accumulatedCharge_inlineOntoSystemIso` — the mass under the
  block law and the accumulated inlined charge are the mass under the carried rows and the
  accumulated charge.

The results on the limit system take a block at every rule of `V₀`; no finiteness of `V₀`, of rows
or of rules.

## Modeling decisions

* **The isomorphism is on the rules `V₀`.** Both skeletons have the rule type `V₀`; a block
  corresponds to its fragment (`CountableSkeleton.FragmentSystem.inlineOntoSystemFragmentSetEquiv`).
* **Leaf for hole.** The inlined grammar numbers the core-rule leaves of a block by the order in
  which it plugs them; the fragment skeleton numbers the holes of a fragment by its own
  enumeration. `leafOf` matches the two at every block, so that the two expansions agree, not only
  the reference multisets.

## Scope

Only the limit system is treated; the depth systems and single steps are not compared with
another construction here.

## Tags

countable skeleton, inlining, core rule set, block, fragment, isomorphism
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace Fragment

/-- The rule of a hole is unchanged when the fragment is read through an equality. -/
theorem holeRule_cast {R : V} {F F' : G.Fragment R} (h : F = F') (h' : F.Hole = F'.Hole)
    (s : F.Hole) : F'.holeRule (cast h' s) = F.holeRule s := by
  subst h
  rfl

theorem holeRule_of_eq_hole {R : V} {F : G.Fragment R} (h : F = .hole R) (s : F.Hole) :
    F.holeRule s = R := by
  subst h
  rfl

theorem subsingleton_hole_of_eq_hole {R : V} {F : G.Fragment R} (h : F = .hole R) :
    Subsingleton F.Hole := by
  subst h
  exact inferInstanceAs (Subsingleton PUnit)

theorem cast_injective_hole {R : V} {F F' : G.Fragment R} (h' : F.Hole = F'.Hole) :
    Function.Injective (cast h' : F.Hole → F'.Hole) := by
  intro a b hab
  simpa using hab

end Fragment

namespace Block

variable (V₀ : Set V)

open Classical in
/-- **The core-rule leaf of a block at a hole of its fragment**: the rule of the hole and the
index of the leaf among the block's leaves at that rule, in the order of
`CountableSkeleton.plugAtCore`. -/
def leafOf : ∀ {R : V} (b : G.Block V₀ R), (toFragment V₀ b).Hole →
    Σ S, Fin (G.blockMult V₀ b S)
  | _, .node p ch => fun ⟨x, t⟩ =>
      if hT : x.1.1 ∈ V₀ then
        ⟨x.1.1, G.leafSplitEquiv V₀ p ch x.1.1 (.inl ⟨x.2.1, G.lt_coreRef V₀ hT x.2⟩)⟩
      else
        ⟨(leafOf (ch x.1.1 ⟨x.2.1, G.lt_killedRegion_mult V₀ hT x.2⟩)
            (cast (by dsimp only; rw [dif_neg hT]) t)).1,
          G.leafSplitEquiv V₀ p ch _ (.inr ⟨⟨⟨x.1.1, G.mem_killedRegion_support V₀ hT x.2⟩,
            ⟨x.2.1, G.lt_killedRegion_mult V₀ hT x.2⟩⟩,
            (leafOf (ch x.1.1 ⟨x.2.1, G.lt_killedRegion_mult V₀ hT x.2⟩)
              (cast (by dsimp only; rw [dif_neg hT]) t)).2⟩)⟩

open Classical in
theorem leafOf_node_of_mem {R : V} (p : (G.killedRegion V₀).Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T)
    (s : (toFragment V₀ (.node p ch : G.Block V₀ R)).Hole) (hT : s.1.1.1 ∈ V₀) :
    leafOf V₀ (.node p ch) s =
      ⟨s.1.1.1, G.leafSplitEquiv V₀ p ch s.1.1.1 (.inl ⟨s.1.2.1, G.lt_coreRef V₀ hT s.1.2⟩)⟩ := by
  obtain ⟨x, t⟩ := s
  exact dif_pos hT

open Classical in
theorem leafOf_node_of_notMem {R : V} (p : (G.killedRegion V₀).Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T)
    (s : (toFragment V₀ (.node p ch : G.Block V₀ R)).Hole) (hT : s.1.1.1 ∉ V₀)
    (h' : _ = (toFragment V₀ (ch s.1.1.1 ⟨s.1.2.1, G.lt_killedRegion_mult V₀ hT s.1.2⟩)).Hole) :
    leafOf V₀ (.node p ch) s =
      ⟨(leafOf V₀ (ch s.1.1.1 ⟨s.1.2.1, G.lt_killedRegion_mult V₀ hT s.1.2⟩) (cast h' s.2)).1,
        G.leafSplitEquiv V₀ p ch _ (.inr ⟨⟨⟨s.1.1.1, G.mem_killedRegion_support V₀ hT s.1.2⟩,
          ⟨s.1.2.1, G.lt_killedRegion_mult V₀ hT s.1.2⟩⟩,
          (leafOf V₀ (ch s.1.1.1 ⟨s.1.2.1, G.lt_killedRegion_mult V₀ hT s.1.2⟩)
            (cast h' s.2)).2⟩)⟩ := by
  obtain ⟨x, t⟩ := s
  exact dif_neg hT

/-- The leaf of a hole is at the rule of the hole. -/
theorem fst_leafOf : ∀ {R : V} (b : G.Block V₀ R) (s : (toFragment V₀ b).Hole),
    (leafOf V₀ b s).1 = (toFragment V₀ b).holeRule s
  | _, .node p ch, s => by
      classical
      by_cases hT : s.1.1.1 ∈ V₀
      · rw [leafOf_node_of_mem V₀ p ch s hT]
        exact (Fragment.holeRule_of_eq_hole (dif_pos hT) s.2).symm
      · rw [leafOf_node_of_notMem V₀ p ch s hT (by dsimp only; rw [dif_neg hT])]
        dsimp only
        rw [fst_leafOf]
        exact Fragment.holeRule_cast (dif_neg hT) _ s.2

open Classical in
/-- The split of a leaf of a node block into the node's own core-rule references and the leaves of
its killed children, as a classification. -/
def leafClass {R : V} (p : (G.killedRegion V₀).Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T)
    (z : Σ S, Fin (G.blockMult V₀ (.node p ch : G.Block V₀ R) S)) :
    (V × ℕ) ⊕ Σ y : G.KilledRef V₀ p, Σ S, Fin (G.blockMult V₀ (ch y.1 y.2) S) :=
  match (G.leafSplitEquiv V₀ p ch z.1).symm z.2 with
  | .inl k => .inl (z.1, k.1)
  | .inr y => .inr ⟨y.1, z.1, y.2⟩

theorem leafOf_injective : ∀ {R : V} (b : G.Block V₀ R), Function.Injective (leafOf V₀ b)
  | _, .node p ch, s₁, s₂, h => by
      classical
      have hc := congrArg (leafClass V₀ p ch) h
      by_cases h₁ : s₁.1.1.1 ∈ V₀ <;> by_cases h₂ : s₂.1.1.1 ∈ V₀
      · rw [leafOf_node_of_mem V₀ p ch s₁ h₁, leafOf_node_of_mem V₀ p ch s₂ h₂] at hc
        simp only [leafClass, Equiv.symm_apply_apply, Sum.inl.injEq, Prod.mk.injEq] at hc
        obtain ⟨⟨⟨T₁, m₁⟩, i₁⟩, t₁⟩ := s₁
        obtain ⟨⟨⟨T₂, m₂⟩, i₂⟩, t₂⟩ := s₂
        obtain ⟨hT, hi⟩ := hc
        dsimp only at hT hi h₁
        subst hT
        obtain rfl : i₁ = i₂ := Fin.ext hi
        have := Fragment.subsingleton_hole_of_eq_hole
          (dif_pos h₁ : (if hT : T₁ ∈ V₀ then (Fragment.hole T₁ : G.Fragment T₁) else
            toFragment V₀ (ch T₁ ⟨i₁.1, G.lt_killedRegion_mult V₀ hT i₁⟩)) = _)
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
      · rw [leafOf_node_of_mem V₀ p ch s₁ h₁,
          leafOf_node_of_notMem V₀ p ch s₂ h₂ (by dsimp only; rw [dif_neg h₂])] at hc
        simp [leafClass] at hc
      · rw [leafOf_node_of_notMem V₀ p ch s₁ h₁ (by dsimp only; rw [dif_neg h₁]),
          leafOf_node_of_mem V₀ p ch s₂ h₂] at hc
        simp [leafClass] at hc
      · rw [leafOf_node_of_notMem V₀ p ch s₁ h₁ (by dsimp only; rw [dif_neg h₁]),
          leafOf_node_of_notMem V₀ p ch s₂ h₂ (by dsimp only; rw [dif_neg h₂])] at hc
        simp only [leafClass, Equiv.symm_apply_apply, Sum.inr.injEq] at hc
        obtain ⟨hy, hq⟩ := Sigma.mk.inj_iff.mp hc
        obtain ⟨⟨⟨T₁, m₁⟩, i₁⟩, t₁⟩ := s₁
        obtain ⟨⟨⟨T₂, m₂⟩, i₂⟩, t₂⟩ := s₂
        have hT : T₁ = T₂ := congrArg (fun y : G.KilledRef V₀ p => (y.1 : V)) hy
        subst hT
        have hi : i₁ = i₂ := Fin.ext (congrArg (fun y : G.KilledRef V₀ p => y.2.1) hy)
        subst hi
        have := leafOf_injective _ (eq_of_heq hq)
        exact Sigma.ext rfl (heq_of_eq (Fragment.cast_injective_hole _ this))

/-- **The holes of a block's fragment at a rule are the block's leaves there.** -/
def leafFiberEquiv {R : V} (b : G.Block V₀ R) (S : V) :
    {s : (toFragment V₀ b).Hole // (toFragment V₀ b).holeRule s = S} ≃ Fin (G.blockMult V₀ b S) :=
  Equiv.ofBijective
    (fun s => Fin.cast (congrArg (G.blockMult V₀ b) ((fst_leafOf V₀ b s.1).trans s.2))
      (leafOf V₀ b s.1).2) <| by
    classical
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s₁ s₂ h => ?_, ?_⟩
    · refine Subtype.ext (leafOf_injective V₀ b (Sigma.ext ?_ ?_))
      · rw [fst_leafOf, fst_leafOf, s₁.2, s₂.2]
      · rw [Fin.heq_ext_iff (by rw [fst_leafOf, fst_leafOf, s₁.2, s₂.2])]
        simpa using congrArg Fin.val h
    · rw [Fintype.card_fin, ← holes_toFragment V₀ b, Fragment.holes_apply]

theorem leafFiberEquiv_apply {R : V} (b : G.Block V₀ R) (S : V)
    (s : {s : (toFragment V₀ b).Hole // (toFragment V₀ b).holeRule s = S}) :
    (leafFiberEquiv V₀ b S s : ℕ) = (leafOf V₀ b s.1).2 := rfl

theorem fill_of_eq_hole {R : V} {F : G.Fragment R} (hF : F = .hole R)
    (g : ∀ s, G.Derivation (F.holeRule s)) (d : G.Derivation R) (hg : ∀ s, g s ≍ d) :
    F.fill g = d := by
  subst hF
  exact eq_of_heq (hg PUnit.unit)

/-- **Filling the holes of a block's fragment is plugging the block's leaves**, hole for leaf. -/
theorem fill_toFragment : ∀ {R : V} (b : G.Block V₀ R) (fl : G.BlockFill V₀ b)
    (f : ∀ s, G.Derivation ((toFragment V₀ b).holeRule s)),
    (∀ s, f s ≍ fl (leafOf V₀ b s).1 (leafOf V₀ b s).2) →
      (toFragment V₀ b).fill f = G.plugAtCore V₀ b fl
  | _, .node p ch, fl, f, hf => by
      classical
      change Derivation.node (G := G) p _ = Derivation.node (G := G) p _
      congr 1
      funext T i
      by_cases hT : T ∈ V₀
      · conv_rhs => rw [dif_pos hT]
        refine fill_of_eq_hole (dif_pos hT) _ _ fun t => ?_
        have := hf ⟨⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩, t⟩
        rw [leafOf_node_of_mem V₀ p ch ⟨⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩, t⟩ hT] at this
        exact this
      · conv_rhs => rw [dif_neg hT]
        have key : ∀ (F : G.Fragment T)
            (hF : F = toFragment V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩))
            (h' : F.Hole = (toFragment V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩)).Hole)
            (g : ∀ t, G.Derivation (F.holeRule t))
            (fl' : G.BlockFill V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩)),
            (∀ t, g t ≍ fl' (leafOf V₀ _ (cast h' t)).1 (leafOf V₀ _ (cast h' t)).2) →
              F.fill g = G.plugAtCore V₀ _ fl' := by
          intro F hF h' g fl' hg
          subst hF
          exact fill_toFragment _ fl' g hg
        refine key _ (dif_neg hT) (by dsimp only; rw [dif_neg hT]) _ _ fun t => ?_
        have := hf ⟨⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩, t⟩
        rw [leafOf_node_of_notMem V₀ p ch ⟨⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩, t⟩ hT
          (by dsimp only; rw [dif_neg hT])] at this
        exact this

end Block

namespace FragmentSystem

variable {V₀ : Set V}

/-- **The grammar inlined onto `V₀` is isomorphic to the fragment skeleton of the limit system**: a
block corresponds to its fragment, a core-rule leaf of the block to the hole of the fragment at it.
Here every rule of `V₀` has a block. -/
def inlineOntoSystemIso (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) :
    (G.inlineOnto V₀ hne).SkeletonRuleIso (fragmentSkeleton (inlineOntoSystem V₀ hne)) :=
  SkeletonRuleIso.ofSameRules (fun R => inlineOntoSystemFragmentSetEquiv hne R) fun _ b S =>
    (Block.leafFiberEquiv V₀ b S.1).symm.trans ((Block.toFragment V₀ b).holeEquiv S.1)

theorem inlineOntoSystemIso_productionEquiv (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀)
    (b : G.Block V₀ R) :
    ((inlineOntoSystemIso hne).productionEquiv R b).1 = Block.toFragment V₀ b := rfl

open Classical in
/-- **Under the isomorphism, the expansion of the fragment skeleton is the expansion of the inlined
grammar.** Here every rule of `V₀` has a block. -/
theorem fragmentExpand_inlineOntoSystemIso (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) {R : V₀}
    (σ : (G.inlineOnto V₀ hne).Derivation R) :
    fragmentExpand (inlineOntoSystem V₀ hne) ((inlineOntoSystemIso hne).mapDerivation σ) =
      G.inlineOntoExpand V₀ hne σ := by
  change fragmentExpand (inlineOntoSystem V₀ hne) (R := R)
    ((inlineOntoSystemIso hne).mapDerivation σ) = _
  induction σ with
  | node b ch ih =>
    rw [show (inlineOntoSystemIso hne).mapDerivation (.node b ch) = _ from
      SkeletonRuleIso.mapDerivation_ofSameRules_node _ _ b ch]
    erw [fragmentExpand_node]
    rw [inlineOntoExpand_node]
    refine Block.fill_toFragment V₀ b _ _ fun s => ?_
    erw [ih]
    have aux : ∀ (y : Σ S, Fin (G.blockMult V₀ b S))
        (hy : y.1 = (Block.toFragment V₀ b).holeRule s)
        (k' : Fin ((G.inlineOnto V₀ hne).mult _ b
          ⟨(Block.toFragment V₀ b).holeRule s, (Block.isClosed_toFragment V₀ b) s⟩))
        (_ : (k' : ℕ) = y.2),
        G.inlineOntoExpand V₀ hne (ch ⟨_, (Block.isClosed_toFragment V₀ b) s⟩ k') ≍
          ((if hS : y.1 ∈ V₀ then G.inlineOntoExpand V₀ hne (ch ⟨y.1, hS⟩ y.2)
          else Fin.elim0 (Fin.cast (G.blockMult_apply_of_notMem V₀ hS b) y.2)) :
            G.Derivation y.1) := by
      rintro ⟨S', k⟩ hy k' hk
      dsimp only at hy hk ⊢
      subst hy
      obtain rfl : k' = k := Fin.ext hk
      rw [dif_pos ((Block.isClosed_toFragment V₀ b) s)]
    refine aux _ (Block.fst_leafOf V₀ b s) _ ?_
    change ((Block.leafFiberEquiv V₀ b _) (((Block.toFragment V₀ b).holeEquiv _).symm
      ((Block.toFragment V₀ b).holeEquiv _ ⟨s, rfl⟩)) : ℕ) = _
    rw [Equiv.symm_apply_apply, Block.leafFiberEquiv_apply]

/-- **The cut at the core-rule nodes, read through the isomorphism, inverts the expansion of the
fragment skeleton**: a derivation of `G` from a rule of `V₀`, cut at its core-rule nodes and read in
the fragment skeleton, expands back to itself. Here every rule of `V₀` has a block. -/
theorem fragmentExpand_inlineOntoSystemIso_inlineOntoDerivationEquiv
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) {R : V₀} (τ : G.Derivation R) :
    fragmentExpand (inlineOntoSystem V₀ hne)
        ((inlineOntoSystemIso hne).mapDerivation (G.inlineOntoDerivationEquiv V₀ hne R τ)) = τ := by
  rw [fragmentExpand_inlineOntoSystemIso, inlineOntoExpand_inlineOntoDerivationEquiv]

/-- **The block law is the carried rows**: the mass of a derivation of the inlined grammar under the
block law is the mass of its image in the fragment skeleton under the carried rows. Here every rule
of `V₀` has a block. -/
theorem derivMass_inlineOntoSystemIso (Q : ∀ R, G.Production R → ℝ≥0∞)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) {R : V₀}
    (σ : (G.inlineOnto V₀ hne).Derivation R) :
    (fragmentSkeleton (inlineOntoSystem V₀ hne)).derivMass
        (fragmentRows Q (inlineOntoSystem V₀ hne)) ((inlineOntoSystemIso hne).mapDerivation σ) =
      (G.inlineOnto V₀ hne).derivMass (fun R b => G.blockLaw Q V₀ R b) σ :=
  (inlineOntoSystemIso hne).derivMass_mapDerivation
    (fun R b => fragmentRows_inlineOntoSystem Q hne R b) σ

/-- **The inlined charge is the accumulated charge**: the accumulated inlined charge of a derivation
of the inlined grammar is the accumulated charge of its image in the fragment skeleton. Here every
rule of `V₀` has a block. -/
theorem accumulatedCharge_inlineOntoSystemIso (γ : ∀ R, G.Production R → ℝ≥0)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) {R : V₀}
    (σ : (G.inlineOnto V₀ hne).Derivation R) :
    ((inlineOntoSystemIso hne).mapDerivation σ).accumulatedCharge
        (fragmentCharge γ (inlineOntoSystem V₀ hne)) =
      σ.accumulatedCharge (G.inlineOntoCharge γ V₀) :=
  (inlineOntoSystemIso hne).accumulatedCharge_mapDerivation
    (fun R b => fragmentCharge_inlineOntoSystem γ hne R b) σ

/-- **The limit system tiles `G` at the rules of `V₀`**, read off the bijection of the inlined
grammar's expansion through the isomorphism. Here every rule of `V₀` has a block. -/
theorem isTiling_inlineOntoSystem (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) :
    (inlineOntoSystem V₀ hne).IsTiling := by
  intro R
  have h : fragmentExpand (inlineOntoSystem V₀ hne) (R := R) =
      G.inlineOntoExpand V₀ hne ∘ ((inlineOntoSystemIso hne).derivationEquiv R).symm := by
    funext d
    obtain ⟨σ, rfl⟩ := ((inlineOntoSystemIso hne).derivationEquiv R).surjective d
    rw [Function.comp_apply, Equiv.symm_apply_apply, SkeletonRuleIso.derivationEquiv_apply]
    exact fragmentExpand_inlineOntoSystemIso hne σ
  rw [h]
  exact Function.Bijective.comp
    ⟨G.inlineOntoExpand_injective V₀ hne, G.inlineOntoExpand_surjective V₀ hne⟩
    ((inlineOntoSystemIso hne).derivationEquiv R).symm.bijective

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end

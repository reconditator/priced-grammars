/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FragmentLimitIso
public import PricedGrammars.Countable.FragmentStepOrder

/-!
# INLINE taken to its limit: the statements whole

The facts on single INLINE steps, the depth systems and their limit at a set `V₀` of rules are
proved one by one in the fragment modules; here each group that one statement about INLINE at
rules with countably many productions makes is stated as one theorem.

## Main results

* `CountableSkeleton.FragmentSystem.inline_steps_and_limit` — every step is a lift and then a mask
  and keeps tiling, the expansion carries the mass of every row function; each depth is one lift and
  one mask of the previous depth and tiles; the liminf of the depths is the set of stable fragments,
  and, given a block at every rule of `V₀`, its fragment skeleton is isomorphic to the grammar
  inlined onto `V₀` with the expansions agreeing; a marked unit production `T → ⟨T⟩` with `T ∉ V₀`
  leaves a unit cycle at every depth, and every fragment of the limit has its holes in `V₀`.
* `CountableSkeleton.FragmentSystem.inline_lift_and_mask_halves` — a lift of `G` keeps the reach
  and the condensation; every reference of a fragment skeleton is a path of `G`; a mask only
  removes references.
* `CountableSkeleton.FragmentSystem.inline_charge_rule` — the expansion carries the accumulated
  charge, a fragment being charged the sum over its nodes, and under the step charge a fragment is
  cheaper than its expansion by its size less one; any system, any charge.
* `CountableSkeleton.FragmentSystem.inline_order_free` — two lifts in either order give the same
  fragments; two steps at distinct fragments of a tiling system of a skeleton with productive rules
  commute when neither reads the row the other rewrites; the limit is the set of stable fragments.
* `CountableSkeleton.FragmentSystem.inline_keep_row` — KEEP's row of a graft is the product of the
  two rows; over the indexed grafts the row total changes by `F`'s row times (the hole's row total
  less one); iterated to the limit, given a block at every rule of `V₀`, KEEP's row of a block is
  the block law.

## Modeling decisions

The statements are conjunctions of the named theorems; each conjunct keeps the hypotheses of its
theorem. Shares and laws enter only as row functions `Q`; nothing is normalised.

## Scope

That each depth is a finite word of single steps where the rows within that depth are finite is
not part of these statements. The shape of a component (acyclic, linear, branching) is not
compared; only the reference relation and its transitive closure are.

## Tags

countable skeleton, inlining, core rule set, lift, mask, KEEP
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace FragmentSystem

/-- **INLINE at rules with countably many productions, step by step and in the limit.** Every single
step is a lift and then a mask and keeps tiling, and the expansion carries the mass of every row
function; each depth system is one lift and one mask of the previous one and tiles `G`; the liminf
of the depth systems is the set of stable fragments; given a block at every rule of `V₀`, the
limit's fragment skeleton is isomorphic to the grammar inlined onto `V₀`, its expansion being the
inlined grammar's; a marked unit production `T → ⟨T⟩` with `T ∉ V₀` gives a unit cycle in every
depth system, while every fragment of the limit has its holes in `V₀`. -/
theorem inline_steps_and_limit (V₀ : Set V) :
    (∀ {W : Set V} (K : G.FragmentSystem W) {R : W} (F : K.FragmentSet R) (i : F.1.Hole),
      (K.inlineAt F i).frags =
        (K.lift (K.graftsAt F i) (K.graftsAt_isNode F i) (K.graftsAt_holeRule_mem F i)).frags \
          {⟨R, F.1⟩} ∧
      (K.IsTiling → (K.inlineAt F i).IsTiling)) ∧
    (∀ {W : Set V} (K : G.FragmentSystem W) (Q : ∀ R, G.Production R → ℝ≥0∞) {R : W}
      (d : (fragmentSkeleton K).Derivation R),
      G.derivMass Q (fragmentExpand K d) = (fragmentSkeleton K).derivMass (fragmentRows Q K) d) ∧
    (∀ h : ℕ, (depthSystem (G := G) V₀ (h + 1)).frags =
      ((depthSystem V₀ h).frags ∪ (depthSystem V₀ (h + 1)).frags) \
        {x | x ∈ (depthSystem V₀ h).frags ∧ ¬ Fragment.IsClosed V₀ x.2}) ∧
    (∀ h : ℕ, (depthSystem (G := G) V₀ h).IsTiling) ∧
    liminf (depthSystem (G := G) V₀) = {x | Fragment.IsBlockFragment V₀ x.2} ∧
    (∀ (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) {R : V₀}
      (σ : (G.inlineOnto V₀ hne).Derivation R),
      fragmentExpand (inlineOntoSystem V₀ hne) ((inlineOntoSystemIso hne).mapDerivation σ) =
        G.inlineOntoExpand V₀ hne σ) ∧
    (∀ (U : ∀ R, Set (G.Production R)) {T : V} (_ : T ∉ V₀) {p : G.Production T} (_ : p ∈ U T)
      (_ : G.mult T p = Finsupp.single T 1) (h : ℕ),
      unitRel U (depthSystem V₀ h) ⟨T, trivial⟩ ⟨T, trivial⟩) ∧
    (∀ x ∈ liminf (depthSystem (G := G) V₀), Fragment.IsClosed V₀ x.2) :=
  ⟨fun K _ F i => ⟨K.inlineAt_eq_mask_lift F i, fun hK => hK.inlineAt F i⟩,
    fun K Q _ d => derivMass_fragmentExpand Q K d, depthSystem_succ_frags V₀,
    isTiling_depthSystem V₀, liminf_depthSystem V₀,
    fun hne _ σ => fragmentExpand_inlineOntoSystemIso hne σ,
    fun U _ hT _ hp hb h => unitRel_depthSystem U V₀ hT hp hb h,
    fun _ hx => isClosed_of_mem_liminf V₀ hx⟩

/-- **The lift half and the mask half of a step.** A system on all rules holding every one-node
fragment (a lift of `G`) has the transitive closure of references of `G`: the reach and the
condensation are kept; every reference of a fragment skeleton is a path of references of `G`; a
mask only removes references. -/
theorem inline_lift_and_mask_halves :
    (∀ (K : G.FragmentSystem Set.univ)
      (_ : ∀ R, ∀ p : G.Production R, ⟨R, Fragment.ofProduction p⟩ ∈ K.frags)
      (R S : (Set.univ : Set V)),
      Relation.TransGen (fragmentSkeleton K).Refs R S ↔ Relation.TransGen G.Refs R S) ∧
    (∀ {W : Set V} (K : G.FragmentSystem W) {R S : W}, (fragmentSkeleton K).Refs R S →
      Relation.TransGen G.Refs R S) ∧
    (∀ {W : Set V} (K : G.FragmentSystem W) (M : Set (Σ R : V, G.Fragment R))
      (hM : ∀ R ∈ W, ∃ F : G.Fragment R, ⟨R, F⟩ ∈ K.frags \ M) {R S : W},
      (fragmentSkeleton (K.mask M hM)).Refs R S → (fragmentSkeleton K).Refs R S) :=
  ⟨fun K hK R S => transGen_refs_lift_oneNode_iff K hK R S,
    fun K _ _ h => transGen_refs_of_refs K h, fun K M hM _ _ h => refs_mask K M hM h⟩

/-- **The charge rule of a lifted production.** Under a data charge the expansion carries the
accumulated charge as the accumulated charge of the fragments (the node sum of each block); under
the step charge `1 + c` a fragment applied as one production is cheaper than its expansion by its
size less one. Any system, any charge. -/
theorem inline_charge_rule {W : Set V} (K : G.FragmentSystem W) {R : W}
    (d : (fragmentSkeleton K).Derivation R) :
    (∀ γ : ∀ R, G.Production R → ℝ≥0,
      (fragmentExpand K d).accumulatedCharge γ = d.accumulatedCharge (fragmentCharge γ K)) ∧
    (∀ c : ∀ R, G.Production R → ℝ≥0,
      (fragmentExpand K d).accumulatedCharge (fun R p => 1 + c R p) + d.nodeCount =
        d.accumulatedCharge (fun R F => 1 + fragmentCharge c K R F) +
          (fragmentExpand K d).nodeCount) :=
  ⟨fun γ => accumulatedCharge_fragmentExpand γ K d,
    fun c => accumulatedCharge_stepCharge_fragmentExpand c K d⟩

/-- **INLINE is order-free.** Two lifts in either order give the same fragments; two steps at
distinct fragments of a tiling system of a skeleton with productive rules commute when neither reads
the row the other rewrites; and the limit of the depth systems is the set of stable fragments, which
names no order. -/
theorem inline_order_free (V₀ : Set V) :
    (∀ {W : Set V} (K : G.FragmentSystem W) (B₁ B₂ : Set (Σ R : V, G.Fragment R))
      (h₁ : ∀ x ∈ B₁, x.2.IsNode) (h₁W : ∀ x ∈ B₁, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W)
      (h₂ : ∀ x ∈ B₂, x.2.IsNode) (h₂W : ∀ x ∈ B₂, x.1 ∈ W → ∀ s, x.2.holeRule s ∈ W),
      ((K.lift B₁ h₁ h₁W).lift B₂ h₂ h₂W).frags = ((K.lift B₂ h₂ h₂W).lift B₁ h₁ h₁W).frags) ∧
    (∀ {W : Set V} {K : G.FragmentSystem W} (_ : K.IsTiling) (_ : ∀ S ∈ W, G.IsProductive S)
      {R₁ R₂ : W} (F₁ : K.FragmentSet R₁) (i₁ : F₁.1.Hole) (F₂ : K.FragmentSet R₂) (i₂ : F₂.1.Hole)
      (hF : (⟨R₂.1, F₂.1⟩ : Σ R : V, G.Fragment R) ≠ ⟨R₁.1, F₁.1⟩),
      F₁.1.holeRule i₁ ≠ R₂.1 → F₂.1.holeRule i₂ ≠ R₁.1 →
      (K.inlineAt F₁ i₁).inlineAt (FragmentSet.ofInlineAt F₁ i₁ F₂ hF) i₂ =
        (K.inlineAt F₂ i₂).inlineAt (FragmentSet.ofInlineAt F₂ i₂ F₁ (Ne.symm hF)) i₁) ∧
    liminf (depthSystem (G := G) V₀) = {x | Fragment.IsBlockFragment V₀ x.2} :=
  ⟨fun K B₁ B₂ h₁ h₁W h₂ h₂W => lift_lift K B₁ B₂ h₁ h₁W h₂ h₂W,
    fun hK hW => hK.inlineAt_comm hW,
    liminf_depthSystem V₀⟩

/-- **KEEP multiplies shares.** KEEP's row of a graft `F[i := H]` is the product of the two rows;
over the grafts indexed by the fragments of the hole's row, the total of `R`'s row after the step
plus `F`'s row is the total before plus `F`'s row times the total of the hole's row (unchanged where
that total is one); iterated to the limit, given a block at every rule of `V₀`, the carried row of a
block is the block law. -/
theorem inline_keep_row (Q : ∀ R, G.Production R → ℝ≥0∞) :
    (∀ {R : V} (F : G.Fragment R) (i : F.Hole) (H : G.Fragment (F.holeRule i)),
      (F.graftAt i H).mass Q = F.mass Q * H.mass Q) ∧
    (∀ {W : Set V} (K : G.FragmentSystem W) {R : W} (F : K.FragmentSet R) (i : F.1.Hole),
      ∑' F' : {F' : K.FragmentSet R // F' ≠ F}, F'.1.1.mass Q +
          ∑' H : K.FragmentSet ⟨F.1.holeRule i, F.holeRule_mem i⟩, (F.1.graftAt i H.1).mass Q +
          F.1.mass Q =
        ∑' F' : K.FragmentSet R, F'.1.mass Q +
          F.1.mass Q * ∑' H : K.FragmentSet ⟨F.1.holeRule i, F.holeRule_mem i⟩, H.1.mass Q) ∧
    (∀ {V₀ : Set V} (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀) (b : G.Block V₀ R),
      fragmentRows Q (inlineOntoSystem V₀ hne) R (inlineOntoSystemFragmentSetEquiv hne R b) =
        G.blockLaw Q V₀ R b) :=
  ⟨fun F i H => Fragment.mass_graftAt Q F i H, fun K _ F i => tsum_mass_inlineAt_indexed Q K F i,
    fun hne R b => fragmentRows_inlineOntoSystem Q hne R b⟩

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end

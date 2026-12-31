/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FragmentDepth
public import PricedGrammars.Countable.InliningDerivations

/-!
# The limit of INLINE: the stable fragments are the blocks

The stable fragments at a set `V₀` of rules (the liminf of the depth systems,
`PricedGrammars/Countable/FragmentDepth.lean`) are exactly the blocks of `G` at `V₀`, read as
fragments whose holes are their core-rule leaves. Read on `V₀`, given a block at every rule of `V₀`,
they form a fragment system whose fragment skeleton is the grammar inlined onto `V₀`: its rows are
the blocks, with the block's reference multiset, its block law as carried row and its accumulated
charge. So the grammar inlined onto `V₀` is the liminf of the steps of INLINE, and its definition
names no order of the steps.

## Main definitions

* `CountableSkeleton.Block.toFragment` — a block at `V₀` read as a fragment, with a hole at each
  core-rule leaf.
* `CountableSkeleton.FragmentSystem.inlineOntoSystem` — the liminf of the depth systems, read on
  `V₀`, given a block at every rule of `V₀`.
* `CountableSkeleton.FragmentSystem.inlineOntoSystemFragmentSetEquiv` — the blocks at `R ∈ V₀` and
  the row of `R` in the limit system.

## Main results

* `CountableSkeleton.Block.isBlockFragment_iff` — a fragment is stable exactly when it is a block
  read as a fragment; any `V₀`.
* `CountableSkeleton.Block.holes_toFragment`, `CountableSkeleton.Block.mass_toFragment`,
  `CountableSkeleton.Block.charge_toFragment`, `CountableSkeleton.Block.nodeCount_toFragment` — the
  fragment of a block has the block's reference multiset, block law, accumulated charge and size.
* `CountableSkeleton.FragmentSystem.mult_inlineOntoSystem`,
  `CountableSkeleton.FragmentSystem.fragmentRows_inlineOntoSystem`,
  `CountableSkeleton.FragmentSystem.fragmentCharge_inlineOntoSystem` — along
  `inlineOntoSystemFragmentSetEquiv`, the fragment skeleton of the limit system has the reference
  multisets, the carried rows (the block law `Q^{V₀}`) and the charges (the accumulated charge) of
  `CountableSkeleton.inlineOnto`.
* `CountableSkeleton.FragmentSystem.isClosed_of_mem_liminf` — every fragment of the limit has its
  holes in `V₀`: a unit cycle outside `V₀` has no fragment left in the limit.

## Modeling decisions

* **The limit is the liminf.** `inlineOntoSystem` has as fragments the liminf of the depth
  systems itself; `FragmentSystem.liminf_depthSystem` turns membership into stability.
* **A block at every rule of `V₀`** is the hypothesis of `inlineOnto`; on a productive skeleton it
  holds (`CountableSkeleton.Productive.nonempty_block`); without it a rule of `V₀` may have no
  block (`PricedGrammars/Witness/CountableEmptyCoreWitness.lean`).

## Scope

The correspondence is stated on productions (reference multisets, carried rows, charges); the tiling
of `G` by the limit system (`CountableSkeleton.FragmentSystem.isTiling_inlineOntoSystem`) is proved
through the isomorphism with the inlined grammar, not here. The derivation bijection of
`inlineOnto` is `CountableSkeleton.inlineOntoDerivationEquiv`, not re-derived from the expansion
here.

## Tags

countable skeleton, inlining, core rule set, block, liminf, fragment
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace Block

open Classical in
/-- **A block read as a fragment**: the block's productions, with a hole at every core-rule
leaf. -/
def toFragment (V₀ : Set V) : ∀ {R : V}, G.Block V₀ R → G.Fragment R
  | _, .node p ch => .node p fun T i =>
      if hT : T ∈ V₀ then .hole T else toFragment V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩)

variable (V₀ : Set V)

theorem killedRegion_mult_eq {R : V} (p : G.Production R) {T : V} (hT : T ∉ V₀) :
    G.mult R p T = (G.killedRegion V₀).mult R p T := by
  classical
  rw [killedRegion_mult_apply, if_neg hT]

open Classical in
theorem prod_toFragment_children {M : Type*} [CommMonoid M] {R : V} (p : G.Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T)
    (f : ∀ S, G.Fragment S → M) (hf : ∀ T ∈ V₀, f T (.hole T) = 1) :
    ∏ T ∈ (G.mult R p).support, ∏ i : Fin (G.mult R p T),
        f T (if hT : T ∈ V₀ then .hole T else
          toFragment V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩)) =
      ∏ T ∈ ((G.killedRegion V₀).mult R p).support, ∏ j, f T (toFragment V₀ (ch T j)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (G.mult R p).support (· ∈ V₀),
    Finset.prod_eq_one (fun T hT => Finset.prod_eq_one fun i _ => by
      rw [dif_pos (Finset.mem_filter.mp hT).2]; exact hf T (Finset.mem_filter.mp hT).2), one_mul]
  refine Finset.prod_congr rfl fun T hT => ?_
  have hT' : T ∉ V₀ := (Finset.mem_filter.mp hT).2
  simp_rw [dif_neg hT']
  exact Fintype.prod_equiv (finCongr (killedRegion_mult_eq V₀ p hT')) _ _ fun _ => rfl

open Classical in
theorem sum_toFragment_children {M : Type*} [AddCommMonoid M] {R : V} (p : G.Production R)
    (ch : ∀ T, Fin ((G.killedRegion V₀).mult R p T) → G.Block V₀ T)
    (f : ∀ S, G.Fragment S → M) :
    ∑ T ∈ (G.mult R p).support, ∑ i : Fin (G.mult R p T),
        f T (if hT : T ∈ V₀ then .hole T else
          toFragment V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩)) =
      ∑ T ∈ (G.mult R p).support.filter (· ∈ V₀), (G.mult R p T) • f T (.hole T) +
        ∑ T ∈ ((G.killedRegion V₀).mult R p).support, ∑ j, f T (toFragment V₀ (ch T j)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (G.mult R p).support (· ∈ V₀)]
  congr 1
  · refine Finset.sum_congr rfl fun T hT => ?_
    simp_rw [dif_pos (Finset.mem_filter.mp hT).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hT' : T ∉ V₀ := (Finset.mem_filter.mp hT).2
    simp_rw [dif_neg hT']
    exact Fintype.sum_equiv (finCongr (killedRegion_mult_eq V₀ p hT')) _ _ fun _ => rfl

/-- **The fragment of a block has the block law as its mass**, for every row function. -/
theorem mass_toFragment (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (b : G.Block V₀ R) :
    (toFragment V₀ b).mass Q = G.blockLaw Q V₀ R b := by
  induction b with
  | node p ch ih =>
    rw [blockLaw, derivMass_node]
    change Q _ p * _ = _
    congr 1
    rw [prod_toFragment_children (G := G) V₀ p ch (fun _ F => F.mass Q) (fun _ _ => rfl)]
    exact Finset.prod_congr rfl fun T _ => Finset.prod_congr rfl fun j _ => ih T j

/-- **The fragment of a block has the block's accumulated charge.** -/
theorem charge_toFragment (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (b : G.Block V₀ R) :
    (toFragment V₀ b).charge γ = Derivation.accumulatedCharge (G := G.killedRegion V₀) γ b := by
  classical
  induction b with
  | node p ch ih =>
    rw [Derivation.accumulatedCharge_node]
    change (γ _ p : ℝ≥0∞) + _ = _
    congr 1
    rw [sum_toFragment_children (G := G) V₀ p ch (fun _ F => F.charge γ)]
    simp only [Fragment.charge_hole, smul_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun j _ => ih T j

/-- **The fragment of a block has the block's size.** -/
theorem nodeCount_toFragment {R : V} (b : G.Block V₀ R) :
    (toFragment V₀ b).nodeCount = Derivation.nodeCount (G := G.killedRegion V₀) b := by
  classical
  induction b with
  | node p ch ih =>
    rw [Derivation.nodeCount_node]
    change 1 + _ = _
    congr 1
    rw [sum_toFragment_children (G := G) V₀ p ch (fun _ F => F.nodeCount)]
    simp only [Fragment.nodeCount_hole, smul_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun j _ => ih T j

/-- **The fragment of a block has the block's reference multiset**: its holes are the core-rule
leaves. -/
theorem holes_toFragment {R : V} (b : G.Block V₀ R) :
    (toFragment V₀ b).holes = G.blockMult V₀ b := by
  classical
  induction b with
  | node p ch ih =>
    rw [blockMult_node]
    change Fragment.holes (Fragment.node (G := G) p _) = _
    rw [Fragment.holes_node]
    refine (Fragment.sum_ref_node (G := G) p (fun T (i : Fin (G.mult _ p T)) => Fragment.holes
      (if hT : T ∈ V₀ then Fragment.hole T else
        toFragment V₀ (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩)))).trans ?_
    rw [sum_toFragment_children (G := G) V₀ p ch (fun _ F => F.holes)]
    congr 1
    · simp only [Fragment.holes_hole, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact (Finsupp.filter_eq_sum _ _).symm
    · exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun j _ => ih T j

/-- The fragment of a block is closed at `V₀`. -/
theorem isClosed_toFragment {R : V} (b : G.Block V₀ R) :
    Fragment.IsClosed V₀ (toFragment V₀ b) := by
  classical
  induction b with
  | node p ch ih =>
    refine (Fragment.isClosed_node_iff (G := G) p _).mpr fun T i => ?_
    by_cases hT : T ∈ V₀
    · simp only [dif_pos hT]
      exact (Fragment.isClosed_hole_iff T).mpr hT
    · simp only [dif_neg hT]
      exact ih T _

/-- The fragment of a block of height at most `h + 1` is in the depth-`h` system. -/
theorem isDepthFragment_toFragment :
    ∀ (h : ℕ) {R : V} (b : G.Block V₀ R), Derivation.height (G := G.killedRegion V₀) b ≤ h + 1 →
      Fragment.IsDepthFragment V₀ h (toFragment V₀ b)
  | 0, _, .node p ch, hb => fun T i => by
      classical
      by_cases hT : T ∈ V₀
      · simp only [dif_pos hT]
      · exfalso
        have := (Derivation.height_child_lt (G := G.killedRegion V₀) p ch T
          ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩).trans_le hb
        have := Derivation.one_le_height (G := G.killedRegion V₀)
          (ch T ⟨i.1, G.lt_killedRegion_mult V₀ hT i⟩)
        omega
  | h + 1, _, .node p ch, hb => fun T i => by
      classical
      by_cases hT : T ∈ V₀
      · exact Or.inl ⟨hT, by simp only [dif_pos hT]⟩
      · refine Or.inr ⟨hT, ?_⟩
        simp only [dif_neg hT]
        exact isDepthFragment_toFragment h _ (Nat.lt_succ_iff.mp
          ((Derivation.height_child_lt (G := G.killedRegion V₀) p ch T _).trans_le hb))

/-- **A block is determined by its fragment.** -/
theorem toFragment_injective {R : V} : Function.Injective (toFragment (G := G) V₀ (R := R)) := by
  classical
  intro b₁
  induction b₁ with
  | node p ch ih =>
    intro b₂ he
    cases b₂ with
    | node p₂ ch₂ =>
      simp only [toFragment] at he
      injection he with e1 e2 e3
      subst e2
      have e3 := eq_of_heq e3
      congr 1
      funext T j
      have hT := G.notMem_of_killedRef V₀ j
      have := congrFun (congrFun e3 T) ⟨j.1, lt_of_lt_of_le j.2 (G.killedRegion_mult_le V₀ p T)⟩
      simp only [dif_neg hT] at this
      exact ih T j this

/-- **The stable fragments are the blocks.** -/
theorem isBlockFragment_iff {R : V} (F : G.Fragment R) :
    Fragment.IsBlockFragment V₀ F ↔ ∃ b : G.Block V₀ R, toFragment V₀ b = F := by
  constructor
  · rintro ⟨h, hd, hc⟩
    induction h generalizing R with
    | zero =>
      cases F with
      | hole => exact (Fragment.not_isDepthFragment_hole _ _ hd).elim
      | node p ch =>
        refine ⟨.node p fun T j => absurd ((Fragment.isClosed_node_iff p ch).mp hc T
          ⟨j.1, lt_of_lt_of_le j.2 (G.killedRegion_mult_le V₀ p T)⟩) ?_, ?_⟩
        · rw [hd T _]
          exact fun h => G.notMem_of_killedRef V₀ j ((Fragment.isClosed_hole_iff T).mp h)
        · classical
          simp only [toFragment]
          congr 1
          funext T i
          rw [hd T i]
          by_cases hT : T ∈ V₀
          · rw [dif_pos hT]
          · exact absurd (by rw [← hd T i]; exact (Fragment.isClosed_node_iff p ch).mp hc T i)
              (fun h => hT ((Fragment.isClosed_hole_iff T).mp h))
    | succ h ih =>
      cases F with
      | hole => exact (Fragment.not_isDepthFragment_hole _ _ hd).elim
      | node p ch =>
        classical
        have hch : ∀ T (i : Fin (G.mult R p T)), T ∉ V₀ →
            ∃ b : G.Block V₀ T, toFragment V₀ b = ch T i := fun T i hT => by
          rcases hd T i with ⟨hT', -⟩ | ⟨-, hd'⟩
          · exact absurd hT' hT
          · exact ih (ch T i) hd' ((Fragment.isClosed_node_iff p ch).mp hc T i)
        choose b hb using hch
        refine ⟨.node p fun T j => b T ⟨j.1, lt_of_lt_of_le j.2 (G.killedRegion_mult_le V₀ p T)⟩
          (G.notMem_of_killedRef V₀ j), ?_⟩
        simp only [toFragment]
        congr 1
        funext T i
        by_cases hT : T ∈ V₀
        · rw [dif_pos hT]
          rcases hd T i with ⟨-, he⟩ | ⟨hT', -⟩
          · exact he.symm
          · exact absurd hT hT'
        · rw [dif_neg hT]
          exact hb T i hT
  · rintro ⟨b, rfl⟩
    exact ⟨_, isDepthFragment_toFragment V₀ _ b (Nat.le_succ _), isClosed_toFragment V₀ b⟩

end Block

namespace FragmentSystem

variable (V₀ : Set V)

/-- Every fragment of the limit of the depth systems has its holes in `V₀`. -/
theorem isClosed_of_mem_liminf {x : Σ R : V, G.Fragment R}
    (hx : x ∈ liminf (depthSystem (G := G) V₀)) : Fragment.IsClosed V₀ x.2 := by
  rw [liminf_depthSystem] at hx
  exact hx.choose_spec.2

/-- **The grammar inlined onto `V₀` as a fragment system**: the liminf of the depth systems, read
on `V₀`, given a block at every rule of `V₀`. -/
def inlineOntoSystem (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) : G.FragmentSystem V₀ where
  frags := liminf (depthSystem V₀)
  isNode x hx := by
    rw [liminf_depthSystem] at hx
    obtain ⟨h, hd, -⟩ := hx
    exact hd.isNode
  holeRule_mem x hx _ s := isClosed_of_mem_liminf V₀ hx s
  nonempty R hR := by
    obtain ⟨b⟩ := hne ⟨R, hR⟩
    refine ⟨Block.toFragment V₀ b, ?_⟩
    rw [liminf_depthSystem]
    exact (Block.isBlockFragment_iff V₀ _).mpr ⟨b, rfl⟩

variable {V₀}

/-- **The blocks at a rule are the fragment set of the limit system there.** Here every rule of `V₀`
has a block. -/
def inlineOntoSystemFragmentSetEquiv (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀) :
    G.Block V₀ R ≃ (inlineOntoSystem V₀ hne).FragmentSet R :=
  Equiv.ofBijective (fun b => ⟨Block.toFragment V₀ b, by
      change _ ∈ liminf _
      rw [liminf_depthSystem]
      exact (Block.isBlockFragment_iff V₀ _).mpr ⟨b, rfl⟩⟩)
    ⟨fun _ _ h => Block.toFragment_injective V₀ (congrArg Subtype.val h), fun F => by
      have hF : _ ∈ liminf _ := F.2
      rw [liminf_depthSystem] at hF
      obtain ⟨b, hb⟩ := (Block.isBlockFragment_iff V₀ _).mp hF
      exact ⟨b, Subtype.ext hb⟩⟩

theorem inlineOntoSystemFragmentSetEquiv_apply (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀)
    (b : G.Block V₀ R) : (inlineOntoSystemFragmentSetEquiv hne R b).1 = Block.toFragment V₀ b := rfl

/-- **The reference multisets of the limit system are those of the grammar inlined onto `V₀`.** Here
every rule of `V₀` has a block. -/
theorem mult_inlineOntoSystem (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀)
    (b : G.Block V₀ R) :
    (fragmentSkeleton (inlineOntoSystem V₀ hne)).mult R (inlineOntoSystemFragmentSetEquiv hne R b) =
      (G.inlineOnto V₀ hne).mult R b := by
  ext S
  rw [fragmentSkeleton_mult_apply, inlineOntoSystemFragmentSetEquiv_apply, Block.holes_toFragment,
    inlineOnto_mult_apply]

/-- **The carried rows of the limit system are the block law** `Q^{V₀}`. Here every rule of `V₀` has
a block. -/
theorem fragmentRows_inlineOntoSystem (Q : ∀ R, G.Production R → ℝ≥0∞)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀) (b : G.Block V₀ R) :
    fragmentRows Q (inlineOntoSystem V₀ hne) R (inlineOntoSystemFragmentSetEquiv hne R b) =
      G.blockLaw Q V₀ R b :=
  Block.mass_toFragment V₀ Q b

/-- **The accumulated charge of the limit system is the charge of the grammar inlined onto `V₀`.**
Here every rule of `V₀` has a block. -/
theorem fragmentCharge_inlineOntoSystem (γ : ∀ R, G.Production R → ℝ≥0)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (R : V₀) (b : G.Block V₀ R) :
    fragmentCharge γ (inlineOntoSystem V₀ hne) R (inlineOntoSystemFragmentSetEquiv hne R b) =
      G.inlineOntoCharge γ V₀ R b := by
  rw [← ENNReal.coe_inj, coe_fragmentCharge, coe_inlineOntoCharge,
      inlineOntoSystemFragmentSetEquiv_apply,
    Block.charge_toFragment]

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end

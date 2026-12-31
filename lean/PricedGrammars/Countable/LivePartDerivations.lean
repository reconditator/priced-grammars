/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LabeledCopy
public import PricedGrammars.Countable.WeightTable
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.Countable.Finishing

/-!
# The derivations of the live part of a weight table

The live part of a weight table `ω` from a start `s` (`CountableSkeleton.livePart`) keeps the
productions of nonzero weight at the live rules. Its derivations are derivations of the skeleton:
*embedding* sends a derivation of the live part to the derivation of the skeleton applying the same
productions. Embedding keeps the weight and the accumulated charge, is injective, and reaches every
derivation of nonzero weight from a live rule; so a weighted sum over the derivations of the live
part is the same sum over the derivations of the skeleton. In particular the expected charge of the
named law on the live part is the `ω`-weighted accumulated charge divided by the tree total.

On the rooted labelled copy, the *copy charge* reads the charge of the base production at every copy
and a constant charge at the root; forgetting keeps the accumulated charge below the root and drops
the root's.

## Main definitions

* `CountableSkeleton.liveEmbed` — embedding a derivation of the live part.
* `CountableSkeleton.LabeledCopy.copyCharge` — the copy charge.

## Main results

* `CountableSkeleton.derivMass_liveEmbed`, `CountableSkeleton.accumulatedCharge_liveEmbed` —
  embedding keeps the weight and the accumulated charge.
* `CountableSkeleton.liveEmbed_injective`, `CountableSkeleton.exists_liveEmbed_eq` — embedding is
  injective and reaches every derivation of nonzero weight.
* `CountableSkeleton.tsum_liveEmbed` — weighted sums over the live part are weighted sums over the
  skeleton; any table.
* `CountableSkeleton.expectedCharge_liveLaw` — the expected charge of the named law on the live
  part, at the charge read from the skeleton, is `Σ_τ ω(τ)·Γ(τ) / Z_ω(R)`.
* `CountableSkeleton.LabeledCopy.accumulatedCharge_forget` — forgetting keeps the copy charge
  below the root; from the root it drops the root's charge.
* `CountableSkeleton.LabeledCopy.tsum_derivMass_mul_accumulatedCharge_some`,
  `CountableSkeleton.LabeledCopy.tsum_derivMass_mul_accumulatedCharge_none` — the charge-weighted
  tree totals of any table on the copy, through the fibre masses.

## Modeling decisions

* **The charge on the live part** is the charge of the skeleton read on the kept productions; every
  statement holds at every charge.
* **The copy charge** at the root is one constant `γ₀`, the fresh start's charge.

## Scope

* Nothing here needs finiteness of rows or finishing; the live part is formed where every live rule
  has a nonzero tree total, and the expected charge of the named law needs the totals finite
  besides, as the named law does.

## Tags

live part, weight table, derivation, embedding, named law, expected charge, labelled copy,
forgetting
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section LivePart

variable {V : Type*} {G : CountableSkeleton V} (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
  (h0 : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ 0)

/-- **Embedding a derivation of the live part**: the derivation of the skeleton applying the same
productions at every node. -/
def liveEmbed : ∀ {R : {R // G.IsLive ω s R}}, (G.livePart ω s h0).Derivation R → G.Derivation R.1
  | R, .node p ch => .node p.1 fun S i =>
      liveEmbed (ch ⟨S, R.2.of_mult p.2 (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))⟩ i)

variable {ω s h0}

theorem liveEmbed_node {R : {R // G.IsLive ω s R}} (p : (G.livePart ω s h0).Production R)
    (ch : ∀ S, Fin ((G.livePart ω s h0).mult R p S) → (G.livePart ω s h0).Derivation S) :
    liveEmbed ω s h0 (.node p ch) = .node p.1 fun S i =>
      liveEmbed ω s h0
        (ch ⟨S, R.2.of_mult p.2 (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))⟩ i) := by
  rw [liveEmbed]

open Classical in
/-- A product over the support of a kept production's references, read on the live part. Here every
live rule has a nonzero tree total. -/
theorem prod_livePart_support {R : {R // G.IsLive ω s R}} (p : (G.livePart ω s h0).Production R)
    (F : {R // G.IsLive ω s R} → ℝ≥0∞) :
    ∏ S ∈ ((G.livePart ω s h0).mult R p).support, F S =
      ∏ S ∈ (G.mult R.1 p.1).support,
        if hS : G.IsLive ω s S then F ⟨S, hS⟩ else 1 := by
  classical
  calc ∏ S ∈ ((G.livePart ω s h0).mult R p).support, F S
      = ∏ S ∈ (G.mult R.1 p.1).support.subtype (G.IsLive ω s),
          (fun S => if hS : G.IsLive ω s S then F ⟨S, hS⟩ else 1) S.1 := by
        refine Finset.prod_congr ?_ fun S _ => by simp only [dif_pos S.2]
        exact Finsupp.support_subtypeDomain
    _ = ∏ S ∈ (G.mult R.1 p.1).support.filter (G.IsLive ω s),
          (fun S => if hS : G.IsLive ω s S then F ⟨S, hS⟩ else 1) S :=
        Finset.prod_subtype_eq_prod_filter
          (fun S => if hS : G.IsLive ω s S then F ⟨S, hS⟩ else 1)
    _ = _ := by
        rw [Finset.filter_true_of_mem fun S hS =>
          R.2.of_mult p.2 (Finsupp.mem_support_iff.mp hS)]

open Classical in
/-- A sum over the support of a kept production's references, read on the live part. Here every live
rule has a nonzero tree total. -/
theorem sum_livePart_support {R : {R // G.IsLive ω s R}} (p : (G.livePart ω s h0).Production R)
    (F : {R // G.IsLive ω s R} → ℝ≥0∞) :
    ∑ S ∈ ((G.livePart ω s h0).mult R p).support, F S =
      ∑ S ∈ (G.mult R.1 p.1).support,
        if hS : G.IsLive ω s S then F ⟨S, hS⟩ else 0 := by
  classical
  calc ∑ S ∈ ((G.livePart ω s h0).mult R p).support, F S
      = ∑ S ∈ (G.mult R.1 p.1).support.subtype (G.IsLive ω s),
          (fun S => if hS : G.IsLive ω s S then F ⟨S, hS⟩ else 0) S.1 := by
        refine Finset.sum_congr ?_ fun S _ => by simp only [dif_pos S.2]
        exact Finsupp.support_subtypeDomain
    _ = ∑ S ∈ (G.mult R.1 p.1).support.filter (G.IsLive ω s),
          (fun S => if hS : G.IsLive ω s S then F ⟨S, hS⟩ else 0) S :=
        Finset.sum_subtype_eq_sum_filter
          (fun S => if hS : G.IsLive ω s S then F ⟨S, hS⟩ else 0)
    _ = _ := by
        rw [Finset.filter_true_of_mem fun S hS =>
          R.2.of_mult p.2 (Finsupp.mem_support_iff.mp hS)]

/-- **Embedding keeps the weight.** Here every live rule has a nonzero tree total. -/
theorem derivMass_liveEmbed {R : {R // G.IsLive ω s R}} (τ : (G.livePart ω s h0).Derivation R) :
    G.derivMass ω (liveEmbed ω s h0 τ) = (G.livePart ω s h0).derivMass (G.liveTable ω s h0) τ := by
  induction τ with
  | @node R p ch ih =>
    rw [liveEmbed_node, derivMass_node, derivMass_node, prod_livePart_support]
    refine congrArg (ω R.1 p.1 * ·) (Finset.prod_congr rfl fun S hS => ?_)
    have hS' : G.IsLive ω s S := R.2.of_mult p.2 (Finsupp.mem_support_iff.mp hS)
    rw [dif_pos hS']
    exact Finset.prod_congr rfl fun i _ => ih ⟨S, hS'⟩ i

/-- **Embedding keeps the accumulated charge**, the charge of the live part being the charge of the
skeleton on the kept productions. Here every live rule has a nonzero tree total. -/
theorem accumulatedCharge_liveEmbed (γ : ∀ R, G.Production R → ℝ≥0) {R : {R // G.IsLive ω s R}}
    (τ : (G.livePart ω s h0).Derivation R) :
    (liveEmbed ω s h0 τ).accumulatedCharge γ = τ.accumulatedCharge
      (fun (R : {R // G.IsLive ω s R}) (p : (G.livePart ω s h0).Production R) => γ R.1 p.1) := by
  induction τ with
  | @node R p ch ih =>
    rw [liveEmbed_node, Derivation.accumulatedCharge_node, Derivation.accumulatedCharge_node,
      sum_livePart_support]
    refine congrArg ((γ R.1 p.1 : ℝ≥0∞) + ·) (Finset.sum_congr rfl fun S hS => ?_)
    have hS' : G.IsLive ω s S := R.2.of_mult p.2 (Finsupp.mem_support_iff.mp hS)
    rw [dif_pos hS']
    exact Finset.sum_congr rfl fun i _ => ih ⟨S, hS'⟩ i

/-- **Embedding is injective.** Here every live rule has a nonzero tree total. -/
theorem liveEmbed_injective {R : {R // G.IsLive ω s R}} :
    Function.Injective (liveEmbed ω s h0 (R := R)) := by
  intro τ₁ τ₂ h
  induction τ₁ with
  | @node R p ch ih =>
    cases τ₂ with
    | node p' ch' =>
      rw [liveEmbed_node, liveEmbed_node] at h
      obtain ⟨hp, hch⟩ := Derivation.node.inj h
      obtain rfl : p = p' := Subtype.ext hp
      have hch' := eq_of_heq hch
      congr 1
      funext S i
      exact ih S i (congrFun (congrFun hch' S.1) i)

/-- **Embedding reaches every derivation of nonzero weight** from a live rule. Here every live rule
has a nonzero tree total. -/
theorem exists_liveEmbed_eq {R : V} (τ : G.Derivation R) (hR : G.IsLive ω s R)
    (hτ : G.derivMass ω τ ≠ 0) :
    ∃ τ' : (G.livePart ω s h0).Derivation ⟨R, hR⟩, liveEmbed ω s h0 τ' = τ := by
  induction τ with
  | @node R p ch ih =>
    rw [derivMass_node] at hτ
    have hp : ω R p ≠ 0 := left_ne_zero_of_mul hτ
    have hch : ∀ S i, G.derivMass ω (ch S i) ≠ 0 := by
      intro S i
      have hS : S ∈ (G.mult R p).support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
      exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hτ) S hS)
        i (Finset.mem_univ i)
    have key : ∀ (S : {R // G.IsLive ω s R}) (i : Fin (G.mult R p S.1)),
        ∃ τ' : (G.livePart ω s h0).Derivation S, liveEmbed ω s h0 τ' = ch S.1 i :=
      fun S i => ih S.1 i S.2 (hch S.1 i)
    choose f hf using key
    refine ⟨Derivation.node (G := G.livePart ω s h0) (R := ⟨R, hR⟩) ⟨p, hp⟩ f, ?_⟩
    change Derivation.node p _ = Derivation.node p ch
    congr 1
    funext S i
    exact hf ⟨S, hR.of_mult hp (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))⟩ i

/-- **Weighted sums over the live part are weighted sums over the skeleton**: for every function `f`
of the derivations of `G` from a live rule `R`, `Σ_{τ'} ω_live(τ')·f(embed τ') = Σ_τ ω(τ)·f(τ)`.
Here every live rule has a nonzero tree total. -/
theorem tsum_liveEmbed (R : {R // G.IsLive ω s R}) (f : G.Derivation R.1 → ℝ≥0∞) :
    ∑' τ' : (G.livePart ω s h0).Derivation R,
        (G.livePart ω s h0).derivMass (G.liveTable ω s h0) τ' * f (liveEmbed ω s h0 τ') =
      ∑' τ : G.Derivation R.1, G.derivMass ω τ * f τ := by
  simp_rw [← derivMass_liveEmbed]
  refine liveEmbed_injective.tsum_eq (f := fun τ => G.derivMass ω τ * f τ) fun τ hτ => ?_
  exact exists_liveEmbed_eq τ R.2 (left_ne_zero_of_mul hτ)

/-- **The expected charge of the named law on the live part**: where the tree total of `ω` is
finite and nonzero at every live rule, at every charge `γ` of the skeleton read on the kept
productions, the expected charge at a live rule `R` is `Σ_τ ω(τ)·Γ(τ) / Z_ω(R)`, over the
derivations of `G` from `R`. -/
theorem expectedCharge_liveLaw (γ : ∀ R, G.Production R → ℝ≥0)
    (htop : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ ⊤) (R : {R // G.IsLive ω s R}) :
    (G.livePart ω s h0).expectedCharge (fun R p => γ R.1 p.1) (G.liveLaw ω s h0 htop).rows R =
      (∑' τ : G.Derivation R.1, G.derivMass ω τ * τ.accumulatedCharge γ) /
        G.extinctionVector ω R.1 := by
  rw [show (G.liveLaw ω s h0 htop).rows = (G.livePart ω s h0).extinctionDualRows
      (G.liveTable ω s h0) from rfl,
    expectedCharge_extinctionDualRows _ _ (extinctionVector_liveTable_ne_zero ω s h0)
      (extinctionVector_liveTable_ne_top ω s h0 htop), extinctionVector_liveTable]
  congr 1
  rw [← tsum_liveEmbed R fun τ => τ.accumulatedCharge γ]
  exact tsum_congr fun τ' => by rw [accumulatedCharge_liveEmbed]

end LivePart

/-! ### The copy charge and forgetting -/

namespace LabeledCopy

universe u v w

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

variable (Φ) in
/-- **The copy charge** of a charge `γ` with a root charge `γ₀`: `γ₀` at every root production and
`γ(p)` at every replicated production `⟨p, c⟩`. -/
def copyCharge (γ : ∀ R, G.Production R → ℝ≥0) (s : V) (γ₀ : ℝ≥0) :
    ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0
  | none, _ => γ₀
  | some x, e => γ x.1 (e : ReplicatedProduction G Φ x.1).1

/-- **Forgetting keeps the copy charge below the root and drops the root's**: a derivation of the
copy from a copy `⟨R, a⟩` has the accumulated charge of its image, and one from the root has it
plus `γ₀`. -/
theorem accumulatedCharge_forget (γ : ∀ R, G.Production R → ℝ≥0) (s : V) (γ₀ : ℝ≥0)
    {x : Option (Σ R : V, Φ R)} (τ' : (rootedCopy G Φ s).Derivation x) :
    τ'.accumulatedCharge (copyCharge Φ γ s γ₀) =
      (forget s τ').accumulatedCharge γ + (if x.isNone then (γ₀ : ℝ≥0∞) else 0) := by
  induction τ' with
  | @node x e ch ih =>
    cases x with
    | none =>
      cases e with
      | up a =>
        rw [Derivation.accumulatedCharge_node_eq_sum_ref, Fintype.sum_eq_single
          ⟨⟨some ⟨s, a⟩, by simp⟩, ⟨0, zero_lt_rootedCopy_mult_none s (ULift.up a)⟩⟩
          (fun y hy => absurd (eq_rootRef s a y) hy)]
        have := ih (some ⟨s, a⟩) ⟨0, zero_lt_rootedCopy_mult_none s (ULift.up a)⟩
        simp only [Option.isNone_some, Bool.false_eq_true, if_false, add_zero] at this
        simp only [Option.isNone_none, if_true]
        rw [add_comm]
        exact congrArg (· + (γ₀ : ℝ≥0∞)) this
    | some x =>
      rw [Derivation.accumulatedCharge_node_eq_sum_ref]
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, add_zero]
      change _ + _ = (Derivation.node (e : ReplicatedProduction G Φ x.1).1
        ((G.childrenEquiv _).symm fun z =>
          forget s (ch (refToCopy (e : ReplicatedProduction G Φ x.1) z).1.1
            (refToCopy (e : ReplicatedProduction G Φ x.1) z).2))).accumulatedCharge γ
      rw [Derivation.accumulatedCharge_node_eq_sum_ref, Equiv.apply_symm_apply,
        ← Equiv.sum_comp (refEquiv (e : ReplicatedProduction G Φ x.1))]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun z _ => ?_)
      have := ih (refToCopy (e : ReplicatedProduction G Φ x.1) z).1.1
        (refToCopy (e : ReplicatedProduction G Φ x.1) z).2
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, add_zero] at this
      exact this

open Classical in
/-- **The charge-weighted tree total at a copy through the fibres**: under any table `ω` on the
rooted labelled copy, `Σ_{τ'} ω(τ')·Γ(τ')` over the derivations from `⟨R, a⟩`, at the copy
charge, is `Σ_τ (fibre mass of τ at a)·Γ(τ)` over the derivations of `G` from `R`. -/
theorem tsum_derivMass_mul_accumulatedCharge_some (γ : ∀ R, G.Production R → ℝ≥0) (s : V)
    (γ₀ : ℝ≥0) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) (R : V) (a : Φ R) :
    ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
        (rootedCopy G Φ s).derivMass ω τ' * τ'.accumulatedCharge (copyCharge Φ γ s γ₀) =
      ∑' τ : G.Derivation R, fiberMass s ω τ a * τ.accumulatedCharge γ := by
  calc ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
        (rootedCopy G Φ s).derivMass ω τ' * τ'.accumulatedCharge (copyCharge Φ γ s γ₀)
      = ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩), ∑' τ : G.Derivation R,
          (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' else 0) *
            τ.accumulatedCharge γ := by
        refine tsum_congr fun τ' => ?_
        rw [tsum_eq_single (forget s τ') fun τ hτ => by rw [if_neg (Ne.symm hτ), zero_mul],
          if_pos rfl, accumulatedCharge_forget]
        simp
    _ = ∑' τ : G.Derivation R, ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
          (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' else 0) *
            τ.accumulatedCharge γ := ENNReal.tsum_comm
    _ = _ := by
        refine tsum_congr fun τ => ?_
        rw [ENNReal.tsum_mul_right, tsum_fiber_eq_fiberMass]

open Classical in
/-- **The charge-weighted tree total at the root through the fibres**: under any table `ω` on the
rooted labelled copy, `Σ_{τ'} ω(τ')·Γ(τ')` over the derivations from the root, at the copy
charge, is `Σ_τ (Σ_a ω(root → ⟨s, a⟩)·(fibre mass of τ at a))·(Γ(τ) + γ₀)`. -/
theorem tsum_derivMass_mul_accumulatedCharge_none (γ : ∀ R, G.Production R → ℝ≥0) (s : V)
    (γ₀ : ℝ≥0) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) :
    ∑' τ' : (rootedCopy G Φ s).Derivation none,
        (rootedCopy G Φ s).derivMass ω τ' * τ'.accumulatedCharge (copyCharge Φ γ s γ₀) =
      ∑' τ : G.Derivation s, (∑' a : Φ s, ω none (ULift.up a) * fiberMass s ω τ a) *
        (τ.accumulatedCharge γ + γ₀) := by
  calc ∑' τ' : (rootedCopy G Φ s).Derivation none,
        (rootedCopy G Φ s).derivMass ω τ' * τ'.accumulatedCharge (copyCharge Φ γ s γ₀)
      = ∑' τ' : (rootedCopy G Φ s).Derivation none, ∑' τ : G.Derivation s,
          (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' else 0) *
            (τ.accumulatedCharge γ + γ₀) := by
        refine tsum_congr fun τ' => ?_
        rw [tsum_eq_single (forget s τ') fun τ hτ => by rw [if_neg (Ne.symm hτ), zero_mul],
          if_pos rfl, accumulatedCharge_forget]
        simp
    _ = ∑' τ : G.Derivation s, ∑' τ' : (rootedCopy G Φ s).Derivation none,
          (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' else 0) *
            (τ.accumulatedCharge γ + γ₀) := ENNReal.tsum_comm
    _ = _ := by
        refine tsum_congr fun τ => ?_
        rw [ENNReal.tsum_mul_right, tsum_fiber_none_eq]

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end

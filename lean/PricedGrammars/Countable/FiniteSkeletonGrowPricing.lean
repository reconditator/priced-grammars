/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.FiniteSkeletonGrowGrammar
public import PricedGrammars.Countable.PricingSystem
public import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.Countable.SkeletonRuleIsoPricing

/-!
# The pricing of the finite grow grammar as the countable grow values

Across the isomorphism `Skeleton.growGrammarRuleIso` of the finite grow grammar at the bound `K`
with the countable grow grammar preconditioned at `(s, 0)`, the finite copied charge
(`Skeleton.growCharge`) is the countable charge `CountableSkeleton.growCharge` and the finite
KEEP shares (`Skeleton.depthKeepShares`, each row rescaled to its production count) read as
countable shares are the countable KEEP shares `CountableSkeleton.growShares`. So the countable
least fixed point of the finite grow grammar at the copy `(R, d)` is the countable grow value
`z_{K−d}(R)`, and on a productive grow grammar at a positive charge and unnormalised shares the
finite solved charge of the grow grammar, read in `[0, ∞]`, is that grow value.

## Main results

* `Skeleton.growCharge_growGrammarRuleIso`, `Skeleton.growShares_growGrammarRuleIso` — the copied
  charge and the KEEP shares are carried by the isomorphism (shares: nonnegative `m`).
* `Skeleton.chargedLfp_growGrammar_toCountableSkeleton` — the countable least fixed
  point of the finite grow grammar is the countable grow value; any real charge, nonnegative
  shares.
* `Skeleton.ofReal_chargedLfp_growGrammar` — the finite solved charge of a productive
  grow grammar at a positive charge and unnormalised shares, read in `[0, ∞]`, is the countable
  grow value.

## Modeling decisions

* **Shares read as `m_p / n_R`.** The finite KEEP shares rescale each kept row to the copy's
  production count; read as countable shares (divided by that count) they are the kept shares
  over their row total, which is the countable KEEP rescaling to share scale one.
* **Where both sides speak.** The isomorphism is stated at a start of
  productive depth at most `K`; the finite solved charge is read through
  `Skeleton.chargedLfp_toCountableSkeleton`, which assumes a productive skeleton, a
  positive charge and unnormalised shares.

## Scope

* The finite statements on the grow grammar's pricing (`Skeleton.depthLimit_keep_recursion`, the
  level reads and their limits) keep their own proofs and are not re-derived here; the finite
  theorems hold at every admissible grammar.
* Nothing is said at a refused start.

## Tags

countable skeleton, finite skeleton, grow grammar, KEEP shares, grow values, least fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {K : ℕ} (s : V) [NeZero K]

/-- **The copied charge is carried** by the grow-grammar isomorphism to the countable grow charge
read on the kept copies. Here `s` is productive with `depth s ≤ K`. -/
theorem growCharge_growGrammarRuleIso
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K)
    (γ : G.ProdFun)
    (x : G.GrowRule s K (not_isGrowRefused_of_isProductive s hs))
    (e : (G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).Production x) :
    (G.toCountableSkeleton).growCharge K (G.toCountableCharge γ)
        ((growGrammarRuleIso s hs).ruleEquiv x).1
        ((growGrammarRuleIso s hs).productionEquiv x e) =
      (G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).toCountableCharge
        (G.growCharge s γ K (not_isGrowRefused_of_isProductive s hs)) x e :=
  rfl

/-- **The KEEP shares are carried** by the grow-grammar isomorphism: the finite KEEP shares, read as
countable shares, are the countable KEEP shares read on the kept copies; nonnegative shares. Here
`s` is productive with `depth s ≤ K`. -/
theorem growShares_growGrammarRuleIso
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K)
    {m : G.ProdFun}
    (hm : ∀ R p, 0 ≤ m R p) (x : G.GrowRule s K (not_isGrowRefused_of_isProductive s hs))
    (e : (G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).Production x) :
    (G.toCountableSkeleton).growShares K (G.toCountableShares m)
        ((growGrammarRuleIso s hs).ruleEquiv x).1
        ((growGrammarRuleIso s hs).productionEquiv x e) =
      (G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).toCountableShares
        (G.depthKeepShares s K (not_isGrowRefused_of_isProductive s hs) m) x e := by
  have hr := not_isGrowRefused_of_isProductive s hs
  set R := x.1.1
  set T : ℝ := ∑ q : (G.growGrammar s K hr).Production x, m R q.1.1 with hT
  have hn : (0 : ℝ) < (G.n R : ℕ) := Nat.cast_pos.mpr (G.n_pos R)
  have hN : (0 : ℝ) < ((G.growGrammar s K hr).n x : ℕ) :=
    Nat.cast_pos.mpr ((G.growGrammar s K hr).n_pos x)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun q _ => hm _ _
  have hsum : ∑' q : {p : G.Production R // (G.toCountableSkeleton).IsGrowKept (K - x.1.2) p},
      G.toCountableShares m R q.1 = ENNReal.ofReal (T / (G.n R : ℕ)) := by
    rw [← (growKeptEquiv x.1.1 x.1.2).tsum_eq, tsum_fintype, hT, Finset.sum_div,
      ENNReal.ofReal_sum_of_nonneg fun q _ => div_nonneg (hm _ _) hn.le]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [toCountableShares_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hn]
    rfl
  change G.toCountableShares m R e.1.1 / (∑' q : {p : G.Production R //
      (G.toCountableSkeleton).IsGrowKept (K - x.1.2) p}, G.toCountableShares m R q.1) = _
  rw [hsum, toCountableShares_apply, toCountableShares_apply,
    depthKeepShares, rescaleRows_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos hn, ← ENNReal.ofReal_div_of_pos hN]
  change ENNReal.ofReal (m R e.1.1 / (G.n R : ℕ)) / _ = ENNReal.ofReal
    (((G.growGrammar s K hr).n x : ℕ) * m R e.1.1 / T / ((G.growGrammar s K hr).n x : ℕ))
  rcases hT0.eq_or_lt with h0 | hpos
  · have hp : m R e.1.1 = 0 := le_antisymm
      (h0 ▸ Finset.single_le_sum (fun q _ => hm R q.1.1) (Finset.mem_univ e)) (hm _ _)
    rw [hp, zero_div, ENNReal.ofReal_zero, ENNReal.zero_div, mul_zero, zero_div, zero_div,
      ENNReal.ofReal_zero]
  · rw [← ENNReal.ofReal_div_of_pos (div_pos hpos hn)]
    congr 1
    field_simp

/-- **The countable least fixed point of the finite grow grammar is the countable grow value**: at
the copy `(R, d)`, at the copied charge and the KEEP shares read as countable data, it is
`z_{K−d}(R)` of the countable skeleton of `G`; any real charge, nonnegative shares. Here `s` is
productive with `depth s ≤ K`. -/
theorem chargedLfp_growGrammar_toCountableSkeleton
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K)
    (γ : G.ProdFun)
    {m : G.ProdFun} (hm : ∀ R p, 0 ≤ m R p)
    (x : G.GrowRule s K (not_isGrowRefused_of_isProductive s hs)) :
    ((G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).toCountableSkeleton).chargedLfp
        ((G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).toCountableCharge
          (G.growCharge s γ K (not_isGrowRefused_of_isProductive s hs)))
        ((G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).toCountableShares
          (G.depthKeepShares s K (not_isGrowRefused_of_isProductive s hs) m)) x =
      (G.toCountableSkeleton).growValue (G.toCountableCharge γ)
        (G.toCountableShares m) (K - x.1.2) x.1.1 := by
  set ι := growGrammarRuleIso s hs
  rw [← ι.chargedLfp_ruleEquiv
    (γ' := fun y q => (G.toCountableSkeleton).growCharge K (G.toCountableCharge γ) y.1 q)
    (fun x e => growCharge_growGrammarRuleIso s hs γ x e)
    (m' := fun y q => (G.toCountableSkeleton).growShares K (G.toCountableShares m) y.1 q)
    (fun x e => growShares_growGrammarRuleIso s hs hm x e) x,
    CountableSkeleton.chargedLfp_precondition, Function.comp_apply,
    CountableSkeleton.chargedLfp_growGrammar]
  rfl

/-- **The finite solved charge of the grow grammar is the countable grow value**: on a productive
grow grammar, at a positive charge and unnormalised shares, the finite solved charge at the copy
`(R, d)`, read in `[0, ∞]`, is `z_{K−d}(R)` of the countable skeleton of `G`. Here `s` is productive
with `depth s ≤ K`. -/
theorem ofReal_chargedLfp_growGrammar
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K)
    (hFP : (G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).Productive)
    {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (x : G.GrowRule s K (not_isGrowRefused_of_isProductive s hs)) :
    ENNReal.ofReal
        ((G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).chargedLfp
          (G.growCharge s γ K (not_isGrowRefused_of_isProductive s hs))
          (G.depthKeepShares s K (not_isGrowRefused_of_isProductive s hs) m) x) =
      (G.toCountableSkeleton).growValue (G.toCountableCharge γ)
        (G.toCountableShares m) (K - x.1.2) x.1.1 := by
  have hr := not_isGrowRefused_of_isProductive s hs
  have hγ' : (G.growGrammar s K hr).IsPositiveCharge (G.growCharge s γ K hr) :=
    fun _ _ => hγ _ _
  rw [← chargedLfp_growGrammar_toCountableSkeleton s hs γ
    (fun R p => (hm R p).le) x,
    chargedLfp_toCountableSkeleton hFP hγ' (isShareVector_depthKeepShares hm).1]

end Skeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawFamily
import PricedGrammars.Countable.NamedLaw

/-!
# Laws on the inlined grammar are more than the block laws

The chain `R_0 → ⟨R_1⟩ | ⟨R_1⟩′`, `R_1 → a | b` (two productions at every rule; the productions of
`R_0` reference `R_1` once, those of every other rule are terminal), read at the core rule set
`{R_0}`. The blocks at `R_0` are the four pairs `(p, c)`: the production `p` of `R_0` and the
terminal production `c` of `R_1` below it. Every block law gives the block `(p, c)` the mass
`Q(p|R_0)·Q(c|R_1)`, so the masses of the four blocks satisfy the product relation
`L(ff)·L(tt) = L(ft)·L(tf)`. The law on the inlined grammar giving `(false, false)` the mass `5/8`
and the three other blocks `1/8` each is proper and strictly positive and violates it: it is the
block law of no row function.

## Main definitions

* `chainG` — the chain; `leaf`, `blockOf` — the blocks at `R_0`.
* `uniformLaw`, `pureLaw` — the equal law and the law always choosing `false`.
* `nonProductLaw` — the law on the inlined grammar with masses `5/8, 1/8, 1/8, 1/8`.

## Main results

* `blockLaw_blockOf` — `Q^{V₀}(p, c) = Q(p|R_0)·Q(c|R_1)`, every row function.
* `blockLaw_mul_blockLaw_eq` — the product relation of every block law.
* `isPositiveLaw_nonProductLaw`, `blockLaw_ne_nonProductLaw` — the law is strictly positive and is
  the block law of no row function.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The chain builder** `CountableSkeleton.chain` with `Bool` productions at every rule; the
  rules `R_n`, `n ≥ 2`, are unreachable from `R_0` and terminal.
* **The witness law** is written as half the block law of the equal law plus half the block law of
  the law choosing `false`; it is a law on the inlined grammar that is read, not a law of the
  chain, and it is no block law.

## Scope

This module is a witness: one hand-built grammar; nothing here is a result about every admissible
grammar.

## Tags

witness, countable skeleton, core rule set, inlining, block law, product form
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BlockLawImageWitness

/-- **The chain**: two productions at every rule; those of `R_0` reference `R_1` once, all
others are terminal. -/
abbrev chainG : CountableSkeleton ℕ := chain (fun _ => Bool) fun n _ => if n = 0 then 1 else 0

/-- The killed region of the chain at `{R_0}` cuts nothing from the productions of `R_0`. -/
theorem killedRegion_mult_zero (p : Bool) (S : ℕ) :
    (chainG.killedRegion {0}).mult 0 p S = if S = 1 then 1 else 0 := by
  rw [killedRegion_mult_apply, chain_mult_apply]
  by_cases h : S = 1 <;> simp [h]

/-- The rules other than `R_0` are terminal in the killed region of the chain at `{R_0}`. -/
theorem killedRegion_mult_succ (n : ℕ) (p : Bool) (S : ℕ) :
    (chainG.killedRegion {0}).mult (n + 1) p S = 0 := by
  rw [killedRegion_mult_apply, chain_mult_apply]
  split_ifs <;> simp_all

/-- **The one-node block at `R_1`** of the terminal production `c`. -/
def leaf (c : Bool) : chainG.Block {0} 1 :=
  .node c fun S i => (Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 (killedRegion_mult_succ 0 c S))).elim

/-- **The block `(p, c)` at `R_0`**: the production `p` of `R_0` and the terminal production `c` of
`R_1` below it. -/
def blockOf (p c : Bool) : chainG.Block {0} 0 :=
  .node p fun S i => if h : S = 1 then h ▸ leaf c
    else (Nat.not_lt_zero _ (lt_of_lt_of_eq i.2
      ((killedRegion_mult_zero p S).trans (if_neg h)))).elim

/-- **The block law of the block `(p, c)`**: on the chain at the core rule set `{R_0}` it is
`Q(p|R_0)·Q(c|R_1)`, for every row function `Q`. -/
theorem blockLaw_blockOf (Q : ∀ n, chainG.Production n → ℝ≥0∞) (p c : Bool) :
    chainG.blockLaw Q {0} 0 (blockOf p c) = Q 0 p * Q 1 c := by
  have hs : ((chainG.killedRegion {0}).mult 0 p).support = {1} := by
    ext S
    rw [Finsupp.mem_support_iff, killedRegion_mult_zero, Finset.mem_singleton]
    by_cases h : S = 1 <;> simp [h]
  have hl : (chainG.killedRegion {0}).derivMass Q (leaf c) = Q 1 c := by
    rw [leaf, derivMass_node]
    have hs1 : ((chainG.killedRegion {0}).mult 1 c).support = ∅ := by
      ext S
      rw [Finsupp.mem_support_iff, killedRegion_mult_succ 0 c S]
      simp
    rw [hs1, Finset.prod_empty, mul_one]
  rw [blockLaw, blockOf, derivMass_node, hs, Finset.prod_singleton]
  have h1 : (chainG.killedRegion {0}).mult 0 p 1 = 1 := by rw [killedRegion_mult_zero, if_pos rfl]
  rw [Fintype.prod_eq_single ⟨0, by rw [h1]; exact Nat.one_pos⟩ fun i hi => absurd
    (Fin.ext (by have := lt_of_lt_of_eq i.2 h1; simp only; omega)) hi]
  simp only [dif_pos]
  exact congrArg _ hl

/-- **The product relation of every block law**: `L(ff)·L(tt) = L(ft)·L(tf)` for the block law
`L = Q^{V₀}` of any row function `Q` of the chain at `V₀ = {R_0}`, `L(pc)` the mass of the block
`(p, c)`. -/
theorem blockLaw_mul_blockLaw_eq (Q : ∀ n, chainG.Production n → ℝ≥0∞) :
    chainG.blockLaw Q {0} 0 (blockOf false false) * chainG.blockLaw Q {0} 0 (blockOf true true) =
      chainG.blockLaw Q {0} 0 (blockOf false true) *
        chainG.blockLaw Q {0} 0 (blockOf true false) := by
  simp only [blockLaw_blockOf]
  ring

/-- The blocks `(p, c)` are distinct. -/
theorem blockOf_injective {p c p' c' : Bool} (h : blockOf p c = blockOf p' c') :
    p = p' ∧ c = c' := by
  classical
  have h1 := blockLaw_blockOf (fun n b => if n = 0 then (if b = p then 1 else 0)
    else (if b = c then 1 else 0)) p c
  rw [h, blockLaw_blockOf] at h1
  simp only [one_ne_zero, if_false] at h1
  by_contra hne
  rcases not_and_or.mp hne with hp | hc
  · simp [Ne.symm hp] at h1
  · simp [Ne.symm hc] at h1

/-- **The equal law** of the chain. -/
def uniformLaw : chainG.ProperLaw := ⟨fun _ => PMF.uniformOfFintype Bool⟩

/-- **The law choosing `false`** at every rule. -/
def pureLaw : chainG.ProperLaw := ⟨fun _ => PMF.pure false⟩

theorem uniformLaw_rows (n : ℕ) (b : Bool) : uniformLaw.rows n b = 2⁻¹ := by
  simp [uniformLaw, ProperLaw.rows_apply, PMF.uniformOfFintype_apply]

theorem pureLaw_rows (n : ℕ) (b : Bool) : pureLaw.rows n b = if b = false then 1 else 0 := by
  simp [pureLaw, ProperLaw.rows_apply, PMF.pure_apply]

/-- On the chain, every rule of the core rule set `{R_0}` has a block. -/
theorem nonempty_block : ∀ R : ({0} : Set ℕ), Nonempty (chainG.Block {0} R) := fun R => by
  obtain ⟨r, hr⟩ := R
  rw [Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨blockOf false false⟩

/-- The row mass at `R_0` of a proper law of the chain, at the core rule set `{R_0}`, is one if the
masses of the four blocks `(p, c)` sum to one. -/
theorem rowMass_eq_one_of_sum (Q : chainG.ProperLaw)
    (h : ∑ pc : Bool × Bool, chainG.blockLaw Q.rows {0} 0 (blockOf pc.1 pc.2) = 1)
    (R : ({0} : Set ℕ)) : chainG.rowMass Q.rows {0} R = 1 := by
  classical
  obtain ⟨r, hr⟩ := R
  rw [Set.mem_singleton_iff] at hr
  subst hr
  refine le_antisymm (rowMass_le_one Q {0} 0) ?_
  have hinj : Set.InjOn (fun pc : Bool × Bool => blockOf pc.1 pc.2)
      ((Finset.univ : Finset (Bool × Bool)) : Set (Bool × Bool)) := by
    intro a _ b _ hab
    obtain ⟨h1, h2⟩ := blockOf_injective hab
    exact Prod.ext h1 h2
  rw [← h, ← Finset.sum_image (f := fun blk => chainG.blockLaw Q.rows {0} 0 blk) hinj]
  exact ENNReal.sum_le_tsum _

theorem rowMass_uniformLaw (R : ({0} : Set ℕ)) : chainG.rowMass uniformLaw.rows {0} R = 1 := by
  refine rowMass_eq_one_of_sum uniformLaw ?_ R
  simp only [blockLaw_blockOf, uniformLaw_rows, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← two_mul, ← two_mul, ← mul_assoc, ← mul_assoc, mul_assoc 2 2 2⁻¹,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem rowMass_pureLaw (R : ({0} : Set ℕ)) : chainG.rowMass pureLaw.rows {0} R = 1 := by
  refine rowMass_eq_one_of_sum pureLaw ?_ R
  simp only [blockLaw_blockOf, pureLaw_rows, Fintype.sum_prod_type, Fintype.sum_bool]
  simp

/-- **The non-product law** on the grammar inlined onto `{R_0}`: the block `(false, false)` has
mass `5/8`, the three other blocks `1/8` each (half the block law of the equal law plus half the
block law of the law choosing `false`). -/
def nonProductLaw : (chainG.inlineOnto {0} nonempty_block).ProperLaw :=
  ⟨fun R => ⟨fun blk => 2⁻¹ * chainG.blockLaw uniformLaw.rows {0} R blk +
      2⁻¹ * chainG.blockLaw pureLaw.rows {0} R blk, by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    change 2⁻¹ * chainG.rowMass uniformLaw.rows {0} R + 2⁻¹ * chainG.rowMass pureLaw.rows {0} R = 1
    rw [rowMass_uniformLaw, rowMass_pureLaw, mul_one, ENNReal.inv_two_add_inv_two]⟩⟩

theorem nonProductLaw_rows (R : ({0} : Set ℕ)) (blk : chainG.Block {0} R) :
    nonProductLaw.rows R blk = 2⁻¹ * chainG.blockLaw uniformLaw.rows {0} R blk +
      2⁻¹ * chainG.blockLaw pureLaw.rows {0} R blk := rfl

/-- **The non-product law is strictly positive.** -/
theorem isPositiveLaw_nonProductLaw : IsPositiveLaw nonProductLaw := fun R blk => by
  change 0 < nonProductLaw.rows R blk
  rw [nonProductLaw_rows]
  refine lt_of_lt_of_le ?_ le_self_add
  refine ENNReal.mul_pos (by norm_num) ?_
  exact derivMass_ne_zero (G := chainG.killedRegion {0}) (P := uniformLaw.rows)
    (fun T p => by rw [uniformLaw_rows]; norm_num) blk

/-- **The non-product law is the block law of no row function** of the chain at the core rule set
`{R_0}`. -/
theorem blockLaw_ne_nonProductLaw (Q : ∀ n, chainG.Production n → ℝ≥0∞) :
    (fun (R : ({0} : Set ℕ)) blk => chainG.blockLaw Q {0} R blk) ≠ nonProductLaw.rows := by
  intro h
  have hR : ∀ blk : chainG.Block {0} 0,
      chainG.blockLaw Q {0} 0 blk = nonProductLaw.rows ⟨0, rfl⟩ blk := fun blk =>
    congrFun (congrFun h ⟨0, rfl⟩) blk
  have hrel := blockLaw_mul_blockLaw_eq Q
  simp only [hR, nonProductLaw_rows, blockLaw_blockOf, uniformLaw_rows, pureLaw_rows] at hrel
  simp only [if_true, mul_one, Bool.true_eq_false, if_false, mul_zero, add_zero] at hrel
  set a : ℝ≥0∞ := 2⁻¹ * (2⁻¹ * 2⁻¹)
  have ha0 : a ≠ 0 := by simp [a]
  have hat : a ≠ ⊤ := by simp [a, ENNReal.mul_eq_top]
  have h2 : (a + 2⁻¹) * a = a * a := hrel
  rw [ENNReal.mul_left_inj ha0 hat] at h2
  have : (2⁻¹ : ℝ≥0∞) = 0 := by
    have := h2.trans (add_zero a).symm
    exact (ENNReal.add_right_inj hat).mp this
  exact absurd this (by norm_num)

end BlockLawImageWitness

end CountableSkeleton

end PricedGrammars

end

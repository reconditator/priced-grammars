/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Classical.NonnegKernel.Lumping
import PricedGrammars.Classical.Probability.GaltonWatson.WeightedProgeny
import PricedGrammars.Countable.ChargeTilt
import PricedGrammars.Countable.InliningDerivations

/-!
# The size tail at a core rule through its blocks

At a rule `o` of a countable skeleton every finite derivation from `o` is a block at `{o}` (a
finite derivation of the region with `o` killed) whose `o`-leaves carry finite derivations from `o`
again (`CountableSkeleton.inlineOntoDerivationEquiv`). So the size generating function
`F(x) = Σ_τ Q(τ)·x^{|τ|}` over the finite derivations from `o` solves
`F = Σ_blk Q^{{o}}(blk)·x^{|blk|}·F^{c_blk(o)}`: the equation of the weighted total progeny of the
one-type tree of blocks, with the `o`-leaves as offspring and the block size as weight. Through
`GaltonWatson.tendsto_sqrt_mul_tail_of_genFun_eq`: when the block law at `{o}` from `o` is proper,
critical (mean one `o`-leaf), of finite positive second factorial moment `vr` and of finite mean
block size `mb`, the law finishes from `o` and `√n · Q_o(|τ| > n) → √(2·mb / (π·vr))`.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_pow_nodeCount_eq` — the block equation of the size
  generating function; every row function, every `x ∈ [0, ∞]`.
* `CountableSkeleton.tendsto_sqrt_mul_sizeTail_of_blockLaw` — the size tail at `o`: a law, the
  block law at `{o}` proper with mean `1`, second factorial moment `vr ≠ 0` and mean size `mb`,
  both finite.

## Modeling decisions

* `Q_o(|τ| > n)` is the mass of the finished derivations from `o` with more than `n` nodes; the
  first conclusion (the law finishes from `o`) makes it the size tail.
* The moments of the block law are sums over the blocks at `{o}` (`CountableSkeleton.blockLaw`,
  `CountableSkeleton.blockMult`, `CountableSkeleton.Derivation.nodeCount` of the block), the values
  `vr` and `mb` given as nonnegative reals.
* No hypothesis of irreducibility, positivity, finitely many productions at every rule or finiteness
  on the skeleton is used.

## Scope

* The hypotheses are read on the block law at one rule; class D supplies them at every rule
  (`CountableSkeleton.IsClassD.tendsto_sqrt_mul_sizeTail`). Without a finite mean block size the
  conclusion can fail: the two laws of `PricedGrammars.CountableSkeleton.InlinedSizeTailWitness`
  share the
  inlined row, and the size tail of the one with infinite mean block size is at least
  `n^{-α/2}`, `α < 1`.
* Several core rules, and the local form of the size law, are not treated.

## Tags

countable skeleton, core rule set, block, inlining, size tail, weighted progeny, Otter
-/

@[expose] public section

noncomputable section

open Filter Topology Real
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The size generating function solves the block equation** at a rule `o`: with
`F(x) = Σ_τ mass(τ)·x^{|τ|}` over the finite derivations from `o`,
`F(x) = Σ_blk Q^{{o}}(blk)·x^{|blk|}·F(x)^{c_blk(o)}` over the blocks at `{o}` from `o`, for every
row function and every `x ∈ [0, ∞]`. -/
theorem tsum_derivMass_mul_pow_nodeCount_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V)
    (hne : Nonempty (G.Block {o} o)) (x : ℝ≥0∞) :
    ∑' τ : G.Derivation o, G.derivMass Q τ * x ^ τ.nodeCount =
      ∑' blk : G.Block {o} o, G.blockLaw Q {o} o blk * x ^ blk.nodeCount *
        (∑' τ : G.Derivation o, G.derivMass Q τ * x ^ τ.nodeCount) ^ (G.blockMult {o} blk o) := by
  have hne' : ∀ R : ({o} : Set V), Nonempty (G.Block {o} R) := fun R => by
    obtain ⟨R, hR⟩ := R
    rw [Set.mem_singleton_iff] at hR
    subst hR
    exact hne
  set H := G.inlineOnto {o} hne' with hH
  set o' : ({o} : Set V) := ⟨o, rfl⟩ with ho'
  set γ : ∀ R : ({o} : Set V), H.Production R → ℝ≥0 :=
    fun _ blk => (Derivation.nodeCount blk : ℝ≥0) with hγ
  set Q' : ∀ R : ({o} : Set V), H.Production R → ℝ≥0∞ :=
    fun R blk => G.blockLaw Q {o} R blk * x ^ (γ R blk : ℝ) with hQ'
  have key : ∀ R : ({o} : Set V), ∑' τ : G.Derivation R, G.derivMass Q τ * x ^ τ.nodeCount =
      ∑' σ : H.Derivation R, H.derivMass Q' σ := by
    intro R
    rw [← (G.inlineOntoDerivationEquiv {o} hne' R).tsum_eq]
    refine tsum_congr fun τ => ?_
    rw [hQ', derivMass_chargeTable, derivMass_inlineOntoDerivationEquiv,
      ← nodeCount_eq_accumulatedCharge_inlineOntoDerivationEquiv, ENNReal.toReal_natCast,
      ENNReal.rpow_natCast]
  conv_lhs => rw [key o', tsum_derivMass_eq_generatingMap, generatingMap_apply]
  refine tsum_congr fun blk => ?_
  rw [Finsupp.prod_unique (by simp), ← key default, Subsingleton.elim (default : ({o} : Set V)) o']
  simp only [hQ', hγ, NNReal.coe_natCast, ENNReal.rpow_natCast]
  rfl

/-- **The size tail at a core rule through its critical block law.** Let `Q` be a law on a
countable skeleton and `o` a rule whose block law at `{o}` from `o` (the law of the grammar
inlined onto `{o}`) is proper, has mean number of `o`-leaves one, second factorial moment
`vr > 0` and finite mean block size `mb`. Then `Q` finishes from `o` and
`√n · Q_o(|τ| > n) → √(2·mb / (π·vr))`. -/
theorem tendsto_sqrt_mul_sizeTail_of_blockLaw (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0} (hvr : vr ≠ 0)
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr)
    {mb : ℝ≥0} (hmb : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (Derivation.nodeCount blk : ℝ≥0∞) = mb) :
    ∑' τ : G.Derivation o, G.derivMass Q.rows τ = 1 ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * (∑' τ : G.Derivation o,
        if n < τ.nodeCount then G.derivMass Q.rows τ else 0).toReal) atTop
        (𝓝 √(2 * mb / (π * vr))) := by
  classical
  set bl : G.Block {o} o → ℝ≥0∞ := fun blk => G.blockLaw Q.rows {o} o blk with hbl
  have hrow' : ∑' blk, bl blk = 1 := hrow
  have hne : Nonempty (G.Block {o} o) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [tsum_empty] at hrow'
    exact zero_ne_one hrow'
  -- the block law in real form
  set p : G.Block {o} o → ℝ := fun blk => (bl blk).toReal with hp
  have hconv : ∀ (c : G.Block {o} o → ℕ) (r : ℝ≥0∞), r ≠ ⊤ →
      ∑' blk, bl blk * (c blk : ℝ≥0∞) = r →
        HasSum (fun blk => (c blk : ℝ) * p blk) r.toReal := by
    intro c r hr h
    have hfin : ∀ blk, bl blk * (c blk : ℝ≥0∞) ≠ ⊤ := fun blk =>
      ne_top_of_le_ne_top (h ▸ hr) (ENNReal.le_tsum blk)
    have := ENNReal.hasSum_toReal (h.symm ▸ hr)
    rw [← ENNReal.tsum_toReal_eq hfin, h] at this
    refine this.congr_fun fun blk => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
  have hp0 : ∀ blk, 0 ≤ p blk := fun blk => ENNReal.toReal_nonneg
  have hp1 : HasSum p 1 := by
    have := hconv (fun _ => 1) 1 ENNReal.one_ne_top (by simpa using hrow')
    simpa using this
  have hmean' : HasSum (fun blk => (G.blockMult {o} blk o : ℝ) * p blk) 1 := by
    simpa using hconv (fun blk => G.blockMult {o} blk o) 1 ENNReal.one_ne_top hmean
  have hcast : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * (k - 1) := by
    intro k
    cases k <;> simp
  have hvar' : HasSum (fun blk => (G.blockMult {o} blk o : ℝ) *
      (G.blockMult {o} blk o - 1) * p blk) (√(vr : ℝ) ^ 2) := by
    have := hconv (fun blk => G.blockMult {o} blk o * (G.blockMult {o} blk o - 1)) vr
      ENNReal.coe_ne_top hvar
    rw [Real.sq_sqrt vr.coe_nonneg]
    simpa only [hcast, ENNReal.coe_toReal] using this
  have hσ : √(vr : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (lt_of_le_of_ne vr.coe_nonneg (by exact_mod_cast hvr.symm))
  have hw' : HasSum (fun blk => (Derivation.nodeCount blk : ℝ) * p blk) (mb : ℝ) := by
    simpa using hconv (fun blk => Derivation.nodeCount blk) mb ENNReal.coe_ne_top hmb
  -- the size law in real form
  set a : ℕ → ℝ≥0∞ := fun n => ∑' τ : G.Derivation o,
    if τ.nodeCount = n then G.derivMass Q.rows τ else 0 with ha
  have hfib : ∀ g : ℕ → ℝ≥0∞, ∑' τ : G.Derivation o, G.derivMass Q.rows τ * g τ.nodeCount =
      ∑' n, a n * g n := fun g =>
    ENNReal.tsum_mul_comp_eq_tsum_fiber _ _ g
  have htot : ∑' τ : G.Derivation o, G.derivMass Q.rows τ ≤ 1 := tsum_derivMass_le_one Q o
  have hasum : ∑' n, a n = ∑' τ : G.Derivation o, G.derivMass Q.rows τ := by
    have := hfib fun _ => 1
    simp only [mul_one] at this
    exact this.symm
  have hane : ∀ n, a n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hasum ▸ htot))
      (ENNReal.le_tsum n)
  set t : ℕ → ℝ := fun n => (a n).toReal with ht
  have hts : Summable t := ENNReal.summable_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hasum ▸ htot))
  have htsum : ∑' n, t n = (∑' τ : G.Derivation o, G.derivMass Q.rows τ).toReal := by
    rw [← hasum, ENNReal.tsum_toReal_eq hane]
  have ht1 : ∑' n, t n ≤ 1 := by
    rw [htsum]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using htot)
  -- the generating function equation in real form
  have hgf : ∀ s, 0 ≤ s → s < 1 → ∑' n, t n * s ^ n =
      ∑' blk, p blk * (s ^ (Derivation.nodeCount blk) *
        (∑' n, t n * s ^ n) ^ (G.blockMult {o} blk o)) := by
    intro s hs0 hs1
    set X := ENNReal.ofReal s with hX
    have hX1 : X ≤ 1 := ENNReal.ofReal_le_one.2 hs1.le
    set F := ∑' τ : G.Derivation o, G.derivMass Q.rows τ * X ^ τ.nodeCount with hF
    have hFle : F ≤ 1 := (ENNReal.tsum_le_tsum fun τ =>
      mul_le_of_le_one_right' (pow_le_one₀ zero_le hX1)).trans htot
    have hFne : F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hFle
    have hFreal : (F).toReal = ∑' n, t n * s ^ n := by
      rw [hF, hfib fun n => X ^ n, ENNReal.tsum_toReal_eq fun n =>
        ENNReal.mul_ne_top (hane n) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine tsum_congr fun n => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs0]
    rw [← hFreal]
    have hfix := tsum_derivMass_mul_pow_nodeCount_eq Q.rows o hne X
    rw [← hF] at hfix
    conv_lhs => rw [hfix]
    have hbl1 : ∀ blk, bl blk ≠ ⊤ := fun blk =>
      ne_top_of_le_ne_top (hrow' ▸ ENNReal.one_ne_top) (ENNReal.le_tsum blk)
    rw [ENNReal.tsum_toReal_eq fun blk => ENNReal.mul_ne_top (ENNReal.mul_ne_top (hbl1 blk)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (ENNReal.pow_ne_top hFne)]
    refine tsum_congr fun blk => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs0, mul_assoc]
  obtain ⟨h1, h2⟩ := GaltonWatson.tendsto_sqrt_mul_tail_of_genFun_eq hp0 hp1 hmean' hvar' hσ
    hw' (fun n => ENNReal.toReal_nonneg) hts ht1 hgf
  refine ⟨?_, ?_⟩
  · rw [htsum, ENNReal.toReal_eq_one_iff] at h1
    exact h1
  · rw [Real.sq_sqrt vr.coe_nonneg] at h2
    refine h2.congr fun n => ?_
    congr 1
    have htail : (∑' τ : G.Derivation o, if n < τ.nodeCount then G.derivMass Q.rows τ else 0) =
        ∑' m, a m * (if n < m then 1 else 0) := by
      rw [← hfib]
      exact tsum_congr fun τ => by rw [mul_ite, mul_one, mul_zero]
    rw [htail, ENNReal.tsum_toReal_eq fun m => ENNReal.mul_ne_top (hane m) (by split_ifs <;> simp)]
    set g : ℕ → ℝ := fun m => if n < m then t m else 0 with hg
    have hgs : Summable g := Summable.of_nonneg_of_le
      (fun m => by simp only [hg]; split_ifs <;> simp [ht]) (fun m => by
        simp only [hg]; split_ifs <;> simp [ht]) hts
    have hsplit := Summable.sum_add_tsum_nat_add (n + 1) hgs
    have hzero : ∑ i ∈ Finset.range (n + 1), g i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [hg]
        rw [if_neg (by simp at hi; omega)]
    rw [hzero, zero_add] at hsplit
    have hgt : ∀ m, (a m * (if n < m then 1 else 0)).toReal = g m := fun m => by
      simp only [hg, ht]
      split_ifs <;> simp
    simp_rw [hgt]
    rw [← hsplit]
    exact tsum_congr fun k => by simp only [hg]; rw [if_pos (by omega)]

end CountableSkeleton

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.DelayedSurvival
public import PricedGrammars.Countable.BlockDelays
public import PricedGrammars.Countable.BoundedBlocks
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.ClassTTrichotomy
import PricedGrammars.Countable.ConditionedLawChart

/-!
# The depth tail at a core rule through its blocks

At a rule `o` of a countable skeleton the probability `Q_o(a node at depth n)` is
`1 - Q_o(height ≤ n)`, and the block recursion of the height masses makes it the survival sequence
of the block law at `{o}`: a block of height above `n` has a node at depth `n`, and otherwise some
`o`-leaf, at delay `d`, has a derivation below it with a node at depth `n - d`. Where the block law
at `{o}` from `o` is proper and critical (mean number of `o`-leaves one) with second factorial
moment `vr` in `(0, ∞)`, the scale of this probability is `1 / n` and its constant reads the *mean
delay* `mdl`, the mean total depth of the `o`-leaves of a block, provided the blocks are not too
deep.

## Main results

* `CountableSkeleton.isDelayedSurvival_blockLaw` — the depth tail at `o` solves the delayed survival
  recursion of its block law.
* `CountableSkeleton.tsum_derivMass_eq_one_of_blockLaw` — the law finishes from `o`; no condition on
  the depth or the size of the blocks.
* `CountableSkeleton.tendsto_mul_one_sub_heightMass_of_blockLaw` —
  `n · Q_o(a node at depth n) → 2 · mdl / vr`, where the probability of a block of height at least
  `n` and the expected number of `o`-leaves at depth at least `n` are `o(n^{-2})`.
* `CountableSkeleton.tendsto_mul_one_sub_heightMass_of_height_le` — the same limit for blocks of
  bounded depth; `CountableSkeleton.height_le_of_hasBoundedBlocks` gives the bound from bounded
  blocks.
* `CountableSkeleton.tendsto_mul_one_sub_heightMass_of_height_tail` — with
  `n² · Q^{{o}}(height ≥ n) → htc` in place of the first tail condition the limit is
  `(mdl + √(mdl² + 2·htc·vr)) / vr`.
* `CountableSkeleton.eventually_lt_mul_one_sub_heightMass_of_blockLaw`,
  `CountableSkeleton.tendsto_mul_one_sub_heightMass_atTop_of_blockLaw` — without a condition on the
  depths, every number below `2 · mdl / vr` is a lower bound from some `n` on; an infinite mean
  delay gives `n · Q_o(a node at depth n) → ∞`.
* `CountableSkeleton.tendsto_mul_one_sub_heightMass_atTop_of_heavy_height` — boundedly many
  `o`-leaves per block and `n² · Q^{{o}}(height > n) → ∞` give the same divergence, at a finite mean
  delay too.

## Modeling decisions

* The root of a derivation is at depth zero, so `Q_o(a node at depth n)` is the probability that the
  height, counted in nodes, exceeds `n`; an unfinished derivation has a node at every depth.
* The moments and the tails of the block law are sums over the blocks at `{o}`, the values `vr` and
  `mdl` given as nonnegative reals. The condition on the `o`-leaves at large depth forces the mean
  delay to be finite, so the equation for `mdl` names it.
* No hypothesis of irreducibility, positivity, finitely many productions at every rule or finiteness
  on the skeleton is used.

## Scope

* One core rule, and a finite second factorial moment. Neither the law of the generation at depth
  `n` given that it is not empty nor a rate of convergence is treated.
* A finite mean delay alone does not give the limit:
  `CountableSkeleton.DelayedBranchWitness.tendsto_mul_one_sub_heightMass_atTop`. The order `n^{-2}`
  of the height tail in place of `o(n^{-2})` does not either:
  `CountableSkeleton.InlinedSizeTailWitness.tendsto_mul_one_sub_heightMass_branchChain_two`.

## Tags

countable skeleton, core rule set, block, delay, depth tail, critical, Kolmogorov
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

theorem heightMass_le_one (Q : G.ProperLaw) (n : ℕ) (R : V) : G.heightMass Q.rows n R ≤ 1 :=
  (heightMass_le_extinctionVector Q.rows n R).trans (extinctionVector_le_one Q R)

/-- A block-law series of finite total in real form. -/
theorem hasSum_toReal_blockLaw_mul {Q : ∀ R, G.Production R → ℝ≥0∞} {o : V}
    {f : G.Block {o} o → ℕ} {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (h : ∑' blk : G.Block {o} o, G.blockLaw Q {o} o blk * (f blk : ℝ≥0∞) = r) :
    HasSum (fun blk => (G.blockLaw Q {o} o blk).toReal * (f blk : ℝ)) r.toReal := by
  have hfin : ∀ blk, G.blockLaw Q {o} o blk * (f blk : ℝ≥0∞) ≠ ⊤ := fun blk =>
    ne_top_of_le_ne_top (h ▸ hr) (ENNReal.le_tsum blk)
  have := ENNReal.hasSum_toReal (h.symm ▸ hr)
  rw [← ENNReal.tsum_toReal_eq hfin, h] at this
  refine this.congr_fun fun blk => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- **The depth tail at a core rule solves a delayed survival recursion**: at a proper block law at
`{o}` with mean number of `o`-leaves one and second factorial moment `vr`, the sequence
`Q_o(a node at depth n) = 1 - Q_o(height ≤ n)` with the block probabilities, the block heights and
the delays is such a solution. -/
theorem isDelayedSurvival_blockLaw (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0}
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr) :
    DelayedSurvival.IsDelayedSurvival (fun blk => (G.blockLaw Q.rows {o} o blk).toReal)
      Derivation.height (G.blockDelays {o}) (vr : ℝ)
      (fun n => 1 - (G.heightMass Q.rows n o).toReal) := by
  have hcast : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * (k - 1) := by
    intro k
    cases k <;> simp
  have hle : ∀ n, (G.heightMass Q.rows n o).toReal ≤ 1 := fun n =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using heightMass_le_one Q n o)
  have hne : ∀ n, G.heightMass Q.rows n o ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (heightMass_le_one Q n o)
  have hp : HasSum (fun blk => (G.blockLaw Q.rows {o} o blk).toReal) 1 := by
    simpa using hasSum_toReal_blockLaw_mul (f := fun _ => 1) ENNReal.one_ne_top
      (by simpa [rowMass] using hrow)
  have hblk : ∀ blk, G.blockLaw Q.rows {o} o blk ≠ ⊤ := fun blk =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hrow ▸ ENNReal.le_tsum blk)
  refine ⟨fun _ => ENNReal.toReal_nonneg, hp, ?_, ?_, fun blk d => one_le_of_mem_blockDelays _ blk,
    fun blk d => le_height_of_mem_blockDelays _ blk, fun n => by linarith [hle n],
    fun n => by linarith [ENNReal.toReal_nonneg (a := G.heightMass Q.rows n o)],
    fun m n hmn => ?_, fun n => ?_⟩
  · simp only [card_blockDelays_singleton]
    simpa using hasSum_toReal_blockLaw_mul ENNReal.one_ne_top hmean
  · simp only [card_blockDelays_singleton, ← hcast]
    simpa using hasSum_toReal_blockLaw_mul ENNReal.coe_ne_top hvar
  · have := ENNReal.toReal_mono (hne n) (monotone_heightMass Q.rows o hmn)
    exact sub_le_sub_left this 1
  · -- the block recursion in real form
    have hterm : ∀ blk : G.Block {o} o, (if Derivation.height blk ≤ n then
        G.blockLaw Q.rows {o} o blk * ((G.blockDelays {o} blk).map
          fun d => G.heightMass Q.rows (n - d) o).prod else 0).toReal =
        (G.blockLaw Q.rows {o} o blk).toReal * (if Derivation.height blk ≤ n then
          ((G.blockDelays {o} blk).map
            fun d => 1 - (1 - (G.heightMass Q.rows (n - d) o).toReal)).prod else 0) := by
      intro blk
      split_ifs
      · rw [ENNReal.toReal_mul]
        congr 1
        have := map_multiset_prod ENNReal.toRealHom
          ((G.blockDelays {o} blk).map fun d => G.heightMass Q.rows (n - d) o)
        rw [Multiset.map_map] at this
        refine this.trans (congrArg Multiset.prod (Multiset.map_congr rfl fun d _ => ?_))
        exact (sub_sub_cancel _ _).symm
      · simp
    have hrec := congrArg ENNReal.toReal (heightMass_eq_tsum_blockLaw Q.rows o n o)
    have hfin := heightMass_eq_tsum_blockLaw Q.rows o n o ▸ hne n
    rw [ENNReal.tsum_toReal_eq fun blk => ne_top_of_le_ne_top hfin (ENNReal.le_tsum blk)] at hrec
    have hsum := ENNReal.summable_toReal hfin
    simp only [hterm] at hrec hsum
    refine (congrArg _ hrec).trans ((hp.sub hsum.hasSum).tsum_eq.symm.trans ?_)
    exact tsum_congr fun blk => by ring

/-- If `n² · f(n) → r` in `[0, ∞]` with `r` finite, then `n² · f(n)`, read in the reals, tends to
`r`: the real form of a tail of a block-law series. -/
theorem tendsto_sq_mul_toReal {f : ℕ → ℝ≥0∞} {r : ℝ≥0}
    (h : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * f n) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (f n).toReal) atTop (𝓝 r) := by
  have := (ENNReal.tendsto_toReal ENNReal.coe_ne_top).comp h
  simpa [Function.comp_def, ENNReal.toReal_mul] using this

/-- **The law finishes from a core rule with a proper critical block law** of finite second
factorial moment, at which the number of `o`-leaves is not almost surely one: no condition on the
depth or the size of the blocks. -/
theorem tsum_derivMass_eq_one_of_blockLaw (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0} (hvr : vr ≠ 0)
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr) :
    ∑' τ : G.Derivation o, G.derivMass Q.rows τ = 1 := by
  have h := ((isDelayedSurvival_blockLaw Q o hrow hmean hvar).tendsto_zero
    (by exact_mod_cast hvr)).const_sub 1
  simp only [sub_sub_cancel, sub_zero] at h
  have hq := extinctionVector_le_one Q o
  have h2 := (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hq)).comp
    (tendsto_heightMass Q.rows o)
  have := tendsto_nhds_unique h2 h
  rw [tsum_derivMass]
  exact (ENNReal.toReal_eq_one_iff _).1 this

/-- **The depth tail at a core rule with a height tail of order `n^{-2}`.** Let the block law at
`{o}` from `o` be proper, with mean number of `o`-leaves one, second factorial moment `vr > 0` and
mean delay `mdl`, let the expected number of `o`-leaves at depth at least `n` be `o(n^{-2})`, and
let `n² · Q^{{o}}(height ≥ n) → htc`. Then
`n · Q_o(a node at depth n) → (mdl + √(mdl² + 2 · htc · vr)) / vr`. -/
theorem tendsto_mul_one_sub_heightMass_of_height_tail (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0} (hvr : vr ≠ 0)
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr)
    {mdl : ℝ≥0} (hmdl : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockDelays {o} blk).sum : ℝ≥0∞) = mdl)
    {htc : ℝ≥0}
    (hheight : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : G.Block {o} o,
      if n ≤ Derivation.height blk then G.blockLaw Q.rows {o} o blk else 0) atTop (𝓝 htc))
    (hdelay : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : G.Block {o} o,
      G.blockLaw Q.rows {o} o blk * ((G.blockDelays {o} blk).countP (n ≤ ·) : ℝ≥0∞)) atTop
      (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (G.heightMass Q.rows n o).toReal)) atTop
      (𝓝 ((mdl + √((mdl : ℝ) ^ 2 + 2 * htc * vr)) / vr)) := by
  have hblk : ∀ blk, G.blockLaw Q.rows {o} o blk ≠ ⊤ := fun blk =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hrow ▸ ENNReal.le_tsum blk)
  refine (isDelayedSurvival_blockLaw Q o hrow hmean hvar).tendsto_mul_of_height
    (by exact_mod_cast hvr) (by simpa using hasSum_toReal_blockLaw_mul ENNReal.coe_ne_top hmdl)
    ?_ ?_
  · refine (tendsto_sq_mul_toReal hheight).congr fun n => ?_
    rw [ENNReal.tsum_toReal_eq fun blk => by split_ifs; exacts [hblk blk, ENNReal.zero_ne_top]]
    congr 1
    exact tsum_congr fun blk => by split_ifs <;> simp
  · refine (tendsto_sq_mul_toReal (r := 0) hdelay).congr fun n => ?_
    rw [ENNReal.tsum_toReal_eq fun blk =>
      ENNReal.mul_ne_top (hblk blk) (ENNReal.natCast_ne_top _)]
    simp

/-- **The depth tail at a core rule through its critical block law.** Let `Q` be a law on a
countable skeleton and `o` a rule whose block law at `{o}` from `o` is proper, has mean number of
`o`-leaves one, second factorial moment `vr > 0` and mean delay `mdl` (the mean total depth of the
`o`-leaves of a block). Where the probability of a block of height at least `n` and the expected
number of `o`-leaves at depth at least `n` are both `o(n^{-2})`, `Q` finishes from `o` and
`n · Q_o(a node at depth n) → 2 · mdl / vr`. -/
theorem tendsto_mul_one_sub_heightMass_of_blockLaw (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0} (hvr : vr ≠ 0)
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr)
    {mdl : ℝ≥0} (hmdl : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockDelays {o} blk).sum : ℝ≥0∞) = mdl)
    (hheight : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : G.Block {o} o,
      if n ≤ Derivation.height blk then G.blockLaw Q.rows {o} o blk else 0) atTop (𝓝 0))
    (hdelay : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : G.Block {o} o,
      G.blockLaw Q.rows {o} o blk * ((G.blockDelays {o} blk).countP (n ≤ ·) : ℝ≥0∞)) atTop
      (𝓝 0)) :
    ∑' τ : G.Derivation o, G.derivMass Q.rows τ = 1 ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - (G.heightMass Q.rows n o).toReal)) atTop
        (𝓝 (2 * mdl / vr)) := by
  refine ⟨tsum_derivMass_eq_one_of_blockLaw Q o hrow hmean hvr hvar, ?_⟩
  have := tendsto_mul_one_sub_heightMass_of_height_tail Q o hrow hmean hvr hvar hmdl (htc := 0)
    hheight hdelay
  rwa [NNReal.coe_zero, mul_zero, zero_mul, add_zero, Real.sqrt_sq mdl.coe_nonneg,
    ← two_mul] at this

/-- A line of references through a block: below a block of height above `n` there are `n`
consecutive references to rules outside `V₀`. -/
theorem exists_refs_of_lt_height (V₀ : Set V) {R : V} (blk : G.Block V₀ R) :
    ∀ n < Derivation.height blk, ∃ f : ℕ → V, f 0 = R ∧
      ∀ k < n, G.Refs (f k) (f (k + 1)) ∧ f (k + 1) ∉ V₀ := by
  classical
  induction blk with
  | @node R p ch ih =>
    intro n hn
    cases n with
    | zero => exact ⟨fun _ => R, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ n =>
      rw [Derivation.height_node, Nat.add_lt_add_iff_right] at hn
      obtain ⟨S, hS, hn⟩ := Finset.lt_sup_iff.1 hn
      obtain ⟨i, _, hn⟩ := Finset.lt_sup_iff.1 hn
      obtain ⟨g, hg0, hg⟩ := ih S i n hn
      have hmul := Finsupp.mem_support_iff.1 hS
      rw [killedRegion_mult_apply] at hmul
      have hSV : S ∉ V₀ := fun h => hmul (if_pos h)
      rw [if_neg hSV] at hmul
      refine ⟨fun k => Nat.casesOn k R g, rfl, fun k hk => ?_⟩
      cases k with
      | zero => exact ⟨⟨p, by simpa [hg0] using hmul⟩, by simpa [hg0] using hSV⟩
      | succ k => exact hg k (by omega)

/-- **Bounded blocks have bounded height**: at most `n₀ + 2` where the blocks at `V₀` are bounded
by `n₀`. -/
theorem height_le_of_hasBoundedBlocks {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀)
    {R : V} (blk : G.Block V₀ R) : Derivation.height blk ≤ n₀ + 2 := by
  by_contra hlt
  obtain ⟨f, -, hf⟩ := exists_refs_of_lt_height V₀ blk (n₀ + 2) (not_le.1 hlt)
  obtain ⟨k, hk, hne⟩ := hB.2 (fun k => f (k + 1)) fun k hk => (hf k (by omega)).2
  exact hne (hf (k + 1) (by omega)).1

/-- **The depth tail at a core rule with blocks of bounded depth**: the limit
`n · Q_o(a node at depth n) → 2 · mdl / vr` where the blocks of positive probability at `{o}` from
`o` have heights at most some `D`. Here the block law at `{o}` from `o` is proper, has mean number
of `o`-leaves one, finite second factorial moment `vr > 0` and finite mean delay `mdl`. -/
theorem tendsto_mul_one_sub_heightMass_of_height_le (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0} (hvr : vr ≠ 0)
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr)
    {mdl : ℝ≥0} (hmdl : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockDelays {o} blk).sum : ℝ≥0∞) = mdl)
    {D : ℕ} (hD : ∀ blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk ≠ 0 →
      Derivation.height blk ≤ D) :
    ∑' τ : G.Derivation o, G.derivMass Q.rows τ = 1 ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - (G.heightMass Q.rows n o).toReal)) atTop
        (𝓝 (2 * mdl / vr)) := by
  refine tendsto_mul_one_sub_heightMass_of_blockLaw Q o hrow hmean hvr hvar hmdl ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop D] with n hn
    refine (mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun blk => ?_)).symm
    split_ifs with h
    · by_contra hne
      have := hD blk hne
      omega
    · rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop D] with n hn
    refine (mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun blk => ?_)).symm
    by_cases hne : G.blockLaw Q.rows {o} o blk = 0
    · rw [hne, zero_mul]
    · rw [Multiset.countP_eq_zero.2, Nat.cast_zero, mul_zero]
      intro d hd
      have := le_height_of_mem_blockDelays _ blk hd
      have := hD blk hne
      omega

/-- **A lower bound without a condition on the block depths**: at a proper critical block law with
second factorial moment `vr`, every `a ≥ 0` with `a · vr / 2` below the mean delay (which may be
infinite) lies below `n · Q_o(a node at depth n)` from some `n` on. -/
theorem eventually_lt_mul_one_sub_heightMass_of_blockLaw (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0}
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr)
    {a : ℝ≥0} (ha : ((a * vr / 2 : ℝ≥0) : ℝ≥0∞) < ∑' blk : G.Block {o} o,
      G.blockLaw Q.rows {o} o blk * ((G.blockDelays {o} blk).sum : ℝ≥0∞)) :
    ∀ᶠ n : ℕ in atTop, (a : ℝ) < n * (1 - (G.heightMass Q.rows n o).toReal) := by
  have H := isDelayedSurvival_blockLaw Q o hrow hmean hvar
  have hblk : ∀ blk, G.blockLaw Q.rows {o} o blk ≠ ⊤ := fun blk =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hrow ▸ ENNReal.le_tsum blk)
  -- some cut of the delays already has its mean above the bound
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ((a * vr / 2 : ℝ≥0) : ℝ≥0∞) < ∑' blk : G.Block {o} o,
      G.blockLaw Q.rows {o} o blk * (((G.blockDelays {o} blk).map (min · J)).sum : ℝ≥0∞) := by
    rw [← lt_iSup_iff, ← ENNReal.tsum_iSup_of_monotone fun blk => ?_]
    · refine ha.trans_le (ENNReal.tsum_le_tsum fun blk => ?_)
      refine le_iSup_of_le (G.blockDelays {o} blk).sum (le_of_eq ?_)
      congr 3
      conv_lhs => rw [← Multiset.map_id (G.blockDelays {o} blk)]
      exact Multiset.map_congr rfl fun d hd =>
        (min_eq_left (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) d hd)).symm
    · intro J J' hJ
      refine mul_le_mul_right ?_ _
      exact_mod_cast Multiset.sum_map_le_sum_map _ _ fun d _ => min_le_min_left d hJ
  refine H.eventually_lt_mul a.2 J ?_
  have hsum := H.summable_sum_min J
  have hreal : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (((G.blockDelays {o} blk).map (min · J)).sum : ℝ≥0∞) = ENNReal.ofReal
        (∑' blk : G.Block {o} o, (G.blockLaw Q.rows {o} o blk).toReal *
          (((G.blockDelays {o} blk).map (min · J)).sum : ℝ)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun blk => by positivity) hsum]
    refine tsum_congr fun blk => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hblk blk),
      ENNReal.ofReal_natCast]
  rw [hreal, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hJ
  simpa using hJ.1

/-- **An infinite mean delay**: at a proper critical block law of finite second factorial moment,
`n · Q_o(a node at depth n) → ∞`. -/
theorem tendsto_mul_one_sub_heightMass_atTop_of_blockLaw (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0}
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr)
    (hmdl : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockDelays {o} blk).sum : ℝ≥0∞) = ⊤) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (G.heightMass Q.rows n o).toReal)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_lt_mul_one_sub_heightMass_of_blockLaw Q o hrow hmean hvar
    (a := a.toNNReal) (hmdl ▸ ENNReal.coe_lt_top)] with n hn
  exact (Real.le_coe_toNNReal a).trans hn.le

/-- **A heavy tail of the block heights lifts the depth tail above the order `n^{-1}`**: at a proper
critical block law with second factorial moment `vr > 0` whose blocks have at most `K` `o`-leaves,
if `n² · Q^{{o}}(height > n) → ∞` then `n · Q_o(a node at depth n) → ∞`, whatever the mean delay. -/
theorem tendsto_mul_one_sub_heightMass_atTop_of_heavy_height (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    {vr : ℝ≥0} (hvr : vr ≠ 0)
    (hvar : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) = vr)
    {K : ℕ} (hK : ∀ blk : G.Block {o} o, G.blockMult {o} blk o ≤ K)
    (hheight : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : G.Block {o} o,
      if n < Derivation.height blk then G.blockLaw Q.rows {o} o blk else 0) atTop (𝓝 ⊤)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (G.heightMass Q.rows n o).toReal)) atTop atTop := by
  have H := isDelayedSurvival_blockLaw Q o hrow hmean hvar
  have hblk : ∀ blk, G.blockLaw Q.rows {o} o blk ≠ ⊤ := fun blk =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hrow ▸ ENNReal.le_tsum blk)
  have hs1 : ∀ n : ℕ, Summable fun blk : G.Block {o} o => (G.blockLaw Q.rows {o} o blk).toReal *
      (if n < Derivation.height blk then (1 : ℝ) else 0) := fun n =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg ENNReal.toReal_nonneg
      (by split_ifs <;> norm_num)) (fun b => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by split_ifs <;> norm_num)) H.hasSum_prob.summable
  refine H.tendsto_mul_atTop (by exact_mod_cast hvr) K (fun n => ?_) ?_
  · rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun blk => ?_) ?_ ((hs1 n).mul_left _)
    · rw [card_blockDelays_singleton, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs
      · simpa using hK blk
      · simp
    · refine Summable.of_nonneg_of_le (fun b => mul_nonneg ENNReal.toReal_nonneg
        (by split_ifs <;> positivity)) (fun b => mul_le_mul_of_nonneg_left
          (by split_ifs; exacts [le_rfl, Nat.cast_nonneg _]) ENNReal.toReal_nonneg)
          H.hasSum_card.summable
  · refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hheight.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := a)))] with n hn
    have hreal : (n : ℝ≥0∞) ^ 2 * ∑' blk : G.Block {o} o,
        (if n < Derivation.height blk then G.blockLaw Q.rows {o} o blk else 0) =
        ENNReal.ofReal ((n : ℝ) ^ 2 * ∑' blk : G.Block {o} o,
          (G.blockLaw Q.rows {o} o blk).toReal *
            (if n < Derivation.height blk then (1 : ℝ) else 0)) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg n),
        ENNReal.ofReal_natCast, ENNReal.ofReal_tsum_of_nonneg
          (fun b => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) (hs1 n)]
      congr 1
      refine tsum_congr fun blk => ?_
      split_ifs
      · rw [mul_one, ENNReal.ofReal_toReal (hblk blk)]
      · simp
    rw [hreal, ENNReal.ofReal_lt_ofReal_iff'] at hn
    exact hn.1.le

end CountableSkeleton

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterion
public import PricedGrammars.Countable.BranchingProcess
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.Analysis.ENNRealUnionBound
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.FirstReturnRadius
import PricedGrammars.Countable.BlocksFromRowMass
import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.InliningDerivations
import PricedGrammars.Countable.InliningMeans
import PricedGrammars.Countable.InliningShareScale

/-!
# Finishing at a core rule set: the embedded process, the block split and the killed region

At a core rule set `V₀` the finishing of a law splits into a mean half and a block half. Through the
inlined grammar (whose finishing probabilities are those of the law on `V₀`,
`CountableSkeleton.extinctionVector_inlineOnto`), finishing on a finite `V₀` is, on a productive
skeleton for a strictly positive law: proper blocks (`rm_{V₀} ≡ 1`) and the first-entrance mean
matrix `M^{V₀}` of convergence norm at most one. At a one-rule core this is the one-type criterion:
`q(o) = 1` iff `em_{{o}}(o) = 0` and `frm_o(1) ≤ 1`. Where the core-rule leaves of the piece have
finite mean (in particular at a one-rule core of local rate at most one) no unfinished mass sits on
infinite pieces with infinitely many core-rule leaves; so at a one-rule core `{o}` of local rate at
most one, on a productive skeleton for a strictly positive law, finishing from `o` is a zero
open-block bit. At finitely many rules the killed region has its own finishing criterion.

## Main results

* `CountableSkeleton.firstReturnMass_le_one_iff_localRate_le_one` — any rows: `frm_o(1) ≤ 1` iff
  `ρ_loc(o) ≤ 1`; `CountableSkeleton.firstEntranceKernel_singleton_le_one_iff` — the same for
  `M^{{o}}(o, o)`.
* `CountableSkeleton.unfinishedMass_eq_zero_of_extinctionVector_eq_one` — for a law, `q(R) = 1`
  forces `em_{V₀}(R) = 0` (from `q ≤ rm_{V₀}`,
  `CountableSkeleton.extinctionVector_apply_le_rowMass`).
* `CountableSkeleton.extinctionVector_eq_one_on_iff_of_pos` — a law, `V₀` finite, a block and
  `q > 0` at every rule of `V₀`: `q ≡ 1` on `V₀` iff `rm_{V₀} ≡ 1` on `V₀` and the convergence norm
  of `M^{V₀}` is at most one at every rule of `V₀`.
* `CountableSkeleton.convergenceNorm_firstEntranceKernel_le_one_of_extinctionVector_eq_one`,
  `CountableSkeleton.firstReturnMass_le_one_of_extinctionVector_eq_one` — every law: `q ≡ 1` on a
  finite `V₀` bounds that convergence norm by one, and `q(o) = 1` gives `frm_o(1) ≤ 1`.
* `CountableSkeleton.extinctionVector_eq_one_on_iff` — `G` productive, `Q` strictly positive, `V₀`
  finite: `q ≡ 1` on `V₀` iff `rm_{V₀} ≡ 1` on `V₀` and the convergence norm of `M^{V₀}` is at
  most one at every rule of `V₀`.
* `CountableSkeleton.extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one`
  — the same hypotheses: `q(o) = 1` iff `em_{{o}}(o) = 0` and `frm_o(1) ≤ 1`.
* `CountableSkeleton.infiniteLeafUnfinishedMass_eq_zero` — for a law, where the expected number of
  core-rule leaves of the piece is finite, `em^∞_{V₀} = 0`;
  `CountableSkeleton.infiniteLeafUnfinishedMass_singleton_eq_zero` — at `ρ_loc(o) ≤ 1`,
  `em^∞_{{o}}(o) = 0`.
* `CountableSkeleton.not_hasOpenBlock_of_isFinishing` — a finishing law has no open block, at every
  `V₀`.
* `CountableSkeleton.extinctionVector_eq_one_iff_not_hasOpenBlock_singleton`,
  `CountableSkeleton.isFinishing_iff_not_hasOpenBlock_singleton` — `G` productive, `Q` strictly
  positive, `ρ_loc(o) ≤ 1` (and `M_Q` irreducible for the second): finishing iff the open-block bit
  at `{o}` is zero.
* `CountableSkeleton.not_isFinalSet_killedRegion`,
  `CountableSkeleton.rowMass_eq_one_iff_forall_localRate_killedRegion_le_one` — finitely many
  rules, `G` productive, `Q` strictly positive: the killed region has no final set, and its cut
  derivations finish iff its local rates are at most one.

## Modeling decisions

* **The killed region** (`CountableSkeleton.killedRegion`) cuts every reference into `V₀`; its
  finishing probabilities are the row mass `rm_{V₀}` and its mean matrix the taboo kernel of `M_Q`
  (`CountableSkeleton.meanMatrix_killedRegion`).
* **The embedded process** is the inlined grammar at the block law; with proper blocks its law is
  `CountableSkeleton.inlinedLaw` and its mean matrix is `M^{V₀}`
  (`CountableSkeleton.meanMatrix_inlineOnto_blockLaw`), so the criterion for finitely many rules
  applies on `V₀`.
* **The block split** is read on the built limit objects: `finiteLeafMass` (the supremum over
  `s < 1` of the decreasing limits of the killed region's tree system with a factor `s` per
  core-rule reference); the bound `1 − (1 − s)·E ≤ finiteLeafMass` with `E` the expected number of
  core-rule leaves is a union bound at each node.

## Scope

* The independence of the open-block bit of `V₀` and of the start, the reading of the bit on
  `localExtinctionProb`, the "visited finitely often" clause, the spectral radius of `M^{V₀}`
  against the local rate at several core rules, and every statement about events of infinite
  derivations are not proved here.
* The one-bit statement is proved at a one-rule core `{o}`; at a general core rule set only
  `em^∞ = 0` is proved, where the expected number of core-rule leaves is finite
  (`CountableSkeleton.infiniteLeafUnfinishedMass_eq_zero`).

## Tags

countable skeleton, core rule set, killed region, embedded process, first return, open block,
finishing, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The mean half at a one-rule core -/

/-- **The first-return mass is at most one iff the local rate is**: for any row function,
`frm_o(1) ≤ 1` iff `ρ_loc(o) ≤ 1`. -/
theorem firstReturnMass_le_one_iff_localRate_le_one (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    G.firstReturnMass Q o ≤ 1 ↔ G.localRate Q o ≤ 1 := by
  rw [firstReturnMass_eq, localRate_eq, NonnegKernel.evalENNReal_firstReturnSeries_one_le_one_iff]

/-- **The one-rule core's first-entrance mean is at most one iff the local rate is**: for any row
function, `M^{{o}}(o, o) ≤ 1` iff `ρ_loc(o) ≤ 1`. -/
theorem firstEntranceKernel_singleton_le_one_iff (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    (G.meanMatrix Q).firstEntranceKernel {o} ⟨o, rfl⟩ ⟨o, rfl⟩ ≤ 1 ↔ G.localRate Q o ≤ 1 := by
  rw [NonnegKernel.firstEntranceKernel_singleton_apply_self, ← firstReturnMass_eq,
    firstReturnMass_le_one_iff_localRate_le_one]

/-! ### No unfinished mass where the law finishes -/

/-- **A rule that finishes has no unfinished mass**: for a law, `q(R) = 1` forces
`em_{V₀}(R) = 0` at every set `V₀`. -/
theorem unfinishedMass_eq_zero_of_extinctionVector_eq_one (Q : G.ProperLaw) (V₀ : Set V) {R : V}
    (h : G.extinctionVector Q.rows R = 1) : G.unfinishedMass Q.rows V₀ R = 0 := by
  have hrm : G.rowMass Q.rows V₀ R = 1 :=
    le_antisymm (rowMass_le_one Q V₀ R) (h ▸ extinctionVector_apply_le_rowMass V₀ Q R)
  have := rowMass_add_unfinishedMass Q V₀ R
  rw [hrm] at this
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (this.trans (add_zero 1).symm)

/-! ### The embedded process at a core rule set -/

/-- **Finishing on a finite core rule set, at every law** (the embedded process): for a law and a
finite set `V₀` of rules with a block and a positive finishing probability at every rule of `V₀`,
the law finishes from every rule of `V₀` iff the blocks at `V₀` are proper (`rm_{V₀} ≡ 1` on `V₀`)
and the first-entrance mean matrix `M^{V₀}` has convergence norm at most one at every rule of
`V₀`. -/
theorem extinctionVector_eq_one_on_iff_of_pos (Q : G.ProperLaw) (V₀ : Set V) [Finite V₀]
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hpos : ∀ R ∈ V₀, 0 < G.extinctionVector Q.rows R) :
    (∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) ↔
      (∀ R ∈ V₀, G.rowMass Q.rows V₀ R = 1) ∧
        ∀ R : V₀, ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm R ≤ 1 := by
  have key : ∀ hrm : (∀ R : V₀, G.rowMass Q.rows V₀ R = 1),
      ((∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) ↔
        ∀ R : V₀, ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm R ≤ 1) := by
    intro hrm
    set L := inlinedLaw Q V₀ hne hrm with hLdef
    have hL : L.rows = fun (R : V₀) blk => G.blockLaw Q.rows V₀ R blk :=
      funext fun R => funext fun blk => inlinedLaw_rows Q V₀ hne hrm R blk
    have hq : ∀ R : V₀, (G.inlineOnto V₀ hne).extinctionVector L.rows R =
        G.extinctionVector Q.rows R := fun R => by
      rw [hL]
      exact extinctionVector_inlineOnto V₀ hne Q.rows R
    have hK : (G.inlineOnto V₀ hne).meanMatrix L.rows =
        (G.meanMatrix Q.rows).firstEntranceKernel V₀ := by
      rw [hL]
      exact meanMatrix_inlineOnto_blockLaw V₀ hne Q hrm
    have hcrit := isFinishing_iff_forall_localRate_le_one_of_pos L (fun R => by
      rw [hq]
      exact hpos R R.2)
    simp only [localRate_eq, hK, IsFinishing] at hcrit
    rw [← hcrit]
    constructor
    · intro h
      funext R
      rw [hq, Pi.one_apply]
      exact h R R.2
    · intro h R hR
      have := congrFun h ⟨R, hR⟩
      rwa [hq] at this
  constructor
  · intro h
    have hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1 := fun R =>
      le_antisymm (rowMass_le_one Q V₀ R) ((h R R.2) ▸ extinctionVector_apply_le_rowMass V₀ Q R)
    exact ⟨fun R hR => hrm ⟨R, hR⟩, (key hrm).1 h⟩
  · rintro ⟨hrm, hρ⟩
    exact (key fun R => hrm R R.2).2 hρ

/-- **Finishing on a finite core rule set** (the embedded process): on a productive skeleton, for a
strictly positive law and a finite set `V₀` of rules, the law finishes from every rule of `V₀` iff
the blocks at `V₀` are proper (`rm_{V₀} ≡ 1` on `V₀`) and the first-entrance mean matrix `M^{V₀}`
has convergence norm at most one at every rule of `V₀` (`ρ(M^{V₀}) ≤ 1`, read as `∞` at an
infinite first-entrance mean inside a class). -/
theorem extinctionVector_eq_one_on_iff (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (V₀ : Set V) [Finite V₀] :
    (∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) ↔
      (∀ R ∈ V₀, G.rowMass Q.rows V₀ R = 1) ∧
        ∀ R : V₀, ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm R ≤ 1 :=
  extinctionVector_eq_one_on_iff_of_pos Q V₀ (Productive.nonempty_block hG V₀) fun R _ =>
    extinctionVector_pos (fun R p => (hQ R p).ne') (hG R)

/-- **A law that finishes on a finite core rule set has first-entrance rate at most one there**: for
every law and every finite set `V₀`, `q ≡ 1` on `V₀` bounds the convergence norm of `M^{V₀}` by one
at every rule of `V₀`. Zero rows and unproductive rules are allowed. -/
theorem convergenceNorm_firstEntranceKernel_le_one_of_extinctionVector_eq_one (Q : G.ProperLaw)
    (V₀ : Set V) [Finite V₀] (h : ∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) (R : V₀) :
    ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm R ≤ 1 :=
  ((extinctionVector_eq_one_on_iff_of_pos Q V₀
    (nonempty_block_of_rowMass_eq_one fun R => le_antisymm (rowMass_le_one Q V₀ R)
      ((h R R.2) ▸ extinctionVector_apply_le_rowMass V₀ Q R))
    fun R hR => (h R hR).symm ▸ zero_lt_one).1 h).2 R

/-- **A rule that finishes has first-return mass at most one**: for every law, `q(o) = 1` gives
`frm_o(1) ≤ 1`. Zero rows and unproductive rules are allowed. -/
theorem firstReturnMass_le_one_of_extinctionVector_eq_one (Q : G.ProperLaw) {o : V}
    (h : G.extinctionVector Q.rows o = 1) : G.firstReturnMass Q.rows o ≤ 1 := by
  have hle := convergenceNorm_firstEntranceKernel_le_one_of_extinctionVector_eq_one Q ({o} : Set V)
    (fun R hR => (Set.mem_singleton_iff.1 hR).symm ▸ h) ⟨o, rfl⟩
  rwa [NonnegKernel.convergenceNorm_eq_apply_of_subsingleton,
    NonnegKernel.firstEntranceKernel_singleton_apply_self, ← firstReturnMass_eq] at hle

/-- For a law, the row mass is one exactly where the unfinished mass is zero. -/
theorem rowMass_eq_one_iff_unfinishedMass_eq_zero (Q : G.ProperLaw) (V₀ : Set V) (R : V) :
    G.rowMass Q.rows V₀ R = 1 ↔ G.unfinishedMass Q.rows V₀ R = 0 := by
  have hsum := rowMass_add_unfinishedMass Q V₀ R
  constructor
  · intro h1
    rw [h1] at hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (hsum.trans (add_zero 1).symm)
  · intro h0
    rwa [h0, add_zero] at hsum

/-- **Finishing at a one-rule core** (the embedded one-type process): on a productive skeleton,
for a strictly positive law, `q(o) = 1` iff `em_{{o}}(o) = 0` and `frm_o(1) ≤ 1`. -/
theorem extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (o : V) :
    G.extinctionVector Q.rows o = 1 ↔
      G.unfinishedMass Q.rows {o} o = 0 ∧ G.firstReturnMass Q.rows o ≤ 1 := by
  have h := extinctionVector_eq_one_on_iff hG hQ ({o} : Set V)
  have hcn : ∀ R : ({o} : Set V),
      ((G.meanMatrix Q.rows).firstEntranceKernel {o}).convergenceNorm R =
        G.firstReturnMass Q.rows o := fun R => by
    rw [NonnegKernel.convergenceNorm_eq_apply_of_subsingleton, Subsingleton.elim R ⟨o, rfl⟩,
      NonnegKernel.firstEntranceKernel_singleton_apply_self, firstReturnMass_eq]
  simp only [Set.mem_singleton_iff, forall_eq, hcn, forall_const] at h
  rw [h, rowMass_eq_one_iff_unfinishedMass_eq_zero]

/-! ### No infinite piece with infinitely many core leaves where the leaves have finite mean -/

open Classical in
/-- **The tree system with a factor `s` lifts `1 − (1 − s)·E`**: for a law, a set `V₀` and
`s ≤ 1`, with `E` the expected number of core-rule leaves of the piece (the potential under the
taboo kernel of the mean number of references into `V₀`), `1 − (1 − s)E` lies below its image
under the killed region's tree system at the table with a factor `s` per core-rule reference. -/
theorem one_sub_mul_le_generatingMap_killedRegion (Q : G.ProperLaw) (V₀ : Set V) {s : ℝ≥0∞}
    (hs : s ≤ 1) :
    (fun T => 1 - (1 - s) * ((G.meanMatrix Q.rows).taboo V₀).potential
        (G.meanMatrix Q.rows • V₀.indicator 1) T) ≤
      (G.killedRegion V₀).generatingMap
        (fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree)
        (fun T => 1 - (1 - s) * ((G.meanMatrix Q.rows).taboo V₀).potential
          (G.meanMatrix Q.rows • V₀.indicator 1) T) := by
  set K := G.meanMatrix Q.rows with hK
  set E := (K.taboo V₀).potential (K • V₀.indicator 1) with hE
  set v : V → ℝ≥0∞ := fun T => 1 - (1 - s) * E T with hv
  intro T
  rw [tsub_le_iff_right]
  -- the expected number of core-rule leaves splits at the root
  have hEsplit : E T = ∑' p, Q.rows T p * ∑' S, (G.mult T p S : ℝ≥0∞) * V₀.indicator 1 S +
      ∑' p, Q.rows T p * ∑' S, (((G.mult T p).filter (· ∉ V₀)) S : ℝ≥0∞) * E S := by
    have h := congrFun (NonnegKernel.potential_eq (K.taboo V₀) (K • V₀.indicator 1)) T
    rw [← hE] at h
    rw [h, Pi.add_apply, ← meanMatrix_killedRegion, NonnegKernel.smul_apply,
      NonnegKernel.smul_apply]
    simp only [hK, meanMatrix_apply, ENNReal.tsum_tsum_mul_assoc]
  -- the union bound at each production
  have hp : ∀ p : G.Production T, 1 ≤ s ^ ((G.mult T p).filter (· ∈ V₀)).degree *
      ((G.mult T p).filter (· ∉ V₀)).prod (fun S k => v S ^ k) +
      (1 - s) * (∑' S, (G.mult T p S : ℝ≥0∞) * V₀.indicator 1 S +
        ∑' S, (((G.mult T p).filter (· ∉ V₀)) S : ℝ≥0∞) * E S) := by
    intro p
    set t : V → ℝ≥0∞ := fun S => if S ∈ V₀ then s else v S with ht
    have ht1 : t ≤ 1 := fun S => by
      simp only [ht]
      split_ifs
      · exact hs
      · exact tsub_le_self
    have hb := Finsupp.one_le_prod_pow_add_tsum (G.mult T p) ht1
    have hprod : (G.mult T p).prod (fun S k => t S ^ k) =
        s ^ ((G.mult T p).filter (· ∈ V₀)).degree *
          ((G.mult T p).filter (· ∉ V₀)).prod (fun S k => v S ^ k) := by
      rw [← Finsupp.prod_filter_mul_prod_filter_not (· ∈ V₀) (G.mult T p)]
      congr 1
      · rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun S hS => by
          rw [Finsupp.support_filter, Finset.mem_filter] at hS
          rw [show t S = s from if_pos hS.2]
      · rw [Finsupp.prod, Finsupp.prod]
        exact Finset.prod_congr rfl fun S hS => by
          rw [Finsupp.support_filter, Finset.mem_filter] at hS
          rw [show t S = v S from if_neg hS.2]
    have hsum : ∑' S, (G.mult T p S : ℝ≥0∞) * (1 - t S) ≤
        (1 - s) * (∑' S, (G.mult T p S : ℝ≥0∞) * V₀.indicator 1 S +
          ∑' S, (((G.mult T p).filter (· ∉ V₀)) S : ℝ≥0∞) * E S) := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun S => ?_
      by_cases hS : S ∈ V₀
      · simp [ht, hS, mul_comm]
      · simp only [ht, if_neg hS, Set.indicator_of_notMem hS, mul_zero, zero_add,
          Finsupp.filter_apply, hS, not_false_eq_true, if_true]
        calc (G.mult T p S : ℝ≥0∞) * (1 - v S) ≤ (G.mult T p S : ℝ≥0∞) * ((1 - s) * E S) :=
              mul_le_mul' le_rfl tsub_tsub_le
          _ = (1 - s) * ((G.mult T p S : ℝ≥0∞) * E S) := mul_left_comm _ _ _
    rw [hprod] at hb
    exact hb.trans (add_le_add le_rfl hsum)
  calc (1 : ℝ≥0∞) = ∑' p, Q.rows T p * 1 := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
    _ ≤ ∑' p, Q.rows T p * (s ^ ((G.mult T p).filter (· ∈ V₀)).degree *
          ((G.mult T p).filter (· ∉ V₀)).prod (fun S k => v S ^ k) +
          (1 - s) * (∑' S, (G.mult T p S : ℝ≥0∞) * V₀.indicator 1 S +
            ∑' S, (((G.mult T p).filter (· ∉ V₀)) S : ℝ≥0∞) * E S)) :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (hp p)
    _ = _ := by
        rw [generatingMap_apply, hEsplit]
        conv_rhs => rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
          ← ENNReal.tsum_add, ← ENNReal.tsum_add]
        refine tsum_congr fun p => ?_
        ring

open Classical in
/-- **No infinite-leaf unfinished mass where the core-rule leaves have finite mean**: for a law,
at a rule `R` where the expected number of core-rule leaves of the piece is finite,
`em^∞_{V₀}(R) = 0`. -/
theorem infiniteLeafUnfinishedMass_eq_zero (Q : G.ProperLaw) (V₀ : Set V) {R : V}
    (hE : ((G.meanMatrix Q.rows).taboo V₀).potential (G.meanMatrix Q.rows • V₀.indicator 1) R ≠ ⊤) :
    G.infiniteLeafUnfinishedMass Q.rows V₀ R = 0 := by
  set E := ((G.meanMatrix Q.rows).taboo V₀).potential (G.meanMatrix Q.rows • V₀.indicator 1)
    with hEdef
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε → ε ≤ 1 →
      G.infiniteLeafUnfinishedMass Q.rows V₀ R ≤ ε * E R := by
    intro ε hε0 hε1
    set s : ℝ≥0∞ := 1 - ε with hsdef
    have hs1 : s < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε0.ne'
    have hsε : 1 - s = ε := ENNReal.sub_sub_cancel ENNReal.one_ne_top hε1
    set f := (G.killedRegion V₀).generatingMap
      (fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree)
    have hv := one_sub_mul_le_generatingMap_killedRegion Q V₀ hs1.le
    have hit : ∀ n, (fun T => 1 - (1 - s) * E T) ≤ f^[n] 1 := by
      intro n
      induction n with
      | zero => exact fun T => tsub_le_self
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hv.trans (f.monotone ih)
    have hfl : 1 - (1 - s) * E R ≤ G.finiteLeafMass Q.rows V₀ R :=
      le_trans (le_iInf fun n => hit n R) (le_iSup (f := fun s : Set.Iio (1 : ℝ≥0∞) =>
        ⨅ n : ℕ, ((G.killedRegion V₀).generatingMap
          (fun T p => Q.rows T p * (s : ℝ≥0∞) ^ ((G.mult T p).filter (· ∈ V₀)).degree))^[n] 1 R)
        ⟨s, hs1⟩)
    rw [infiniteLeafUnfinishedMass, tsub_le_iff_right, add_comm, ← hsε]
    exact tsub_le_iff_right.1 hfl
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹ * E R) Filter.atTop
      (nhds (0 * E R)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hE)
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  rw [zero_mul] at htend
  exact le_antisymm (ge_of_tendsto' htend fun n => hbound _ (ENNReal.inv_pos.2
    (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩))
    (ENNReal.inv_le_one.2 le_add_self)) zero_le

/-- **The expected number of core-rule leaves of a piece at a core rule** is the row sum of the
first-entrance mean matrix: at `R ∈ V₀`, `E(R) = Σ_{S ∈ V₀} M^{V₀}(R, S)`. -/
theorem potential_taboo_apply_eq_firstEntranceKernel_smul (Q : ∀ R, G.Production R → ℝ≥0∞)
    (V₀ : Set V) (R : V₀) :
    ((G.meanMatrix Q).taboo V₀).potential (G.meanMatrix Q • V₀.indicator 1) R =
      ((G.meanMatrix Q).firstEntranceKernel V₀ • fun _ : V₀ => (1 : ℝ≥0∞)) R := by
  rw [NonnegKernel.potential_smul, NonnegKernel.green_taboo_mul_smul_indicator_apply]
  rfl

/-- **No infinite-leaf unfinished mass at a one-rule core of local rate at most one**: for a law,
if `ρ_loc(o) ≤ 1`, then `em^∞_{{o}}(o) = 0`. -/
theorem infiniteLeafUnfinishedMass_singleton_eq_zero (Q : G.ProperLaw) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) : G.infiniteLeafUnfinishedMass Q.rows {o} o = 0 := by
  refine infiniteLeafUnfinishedMass_eq_zero Q {o} ?_
  have h := potential_taboo_apply_eq_firstEntranceKernel_smul Q.rows {o} ⟨o, rfl⟩
  simp only at h
  rw [h, NonnegKernel.smul_apply, tsum_eq_single (⟨o, rfl⟩ : ({o} : Set V))
    fun j hj => absurd (Subsingleton.elim j _) hj, mul_one,
    NonnegKernel.firstEntranceKernel_singleton_apply_self, ← firstReturnMass_eq]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    ((firstReturnMass_le_one_iff_localRate_le_one Q.rows o).2 hloc)

/-- **A finishing law has no open block**: for a law that finishes from every rule, at every set
`V₀`, the finite-leaf unfinished mass vanishes at every rule (`eb = 0`). -/
theorem not_hasOpenBlock_of_isFinishing (Q : G.ProperLaw) (V₀ : Set V)
    (h : G.IsFinishing Q.rows) : ¬ G.HasOpenBlock Q.rows V₀ := by
  rintro ⟨R, -, hR⟩
  refine hR ?_
  have hrm : G.rowMass Q.rows V₀ R = 1 := le_antisymm (rowMass_le_one Q V₀ R)
    (by
      have h1 := extinctionVector_apply_le_rowMass V₀ Q R
      rwa [h, Pi.one_apply] at h1)
  rw [finiteLeafUnfinishedMass, hrm]
  exact tsub_eq_zero_of_le (finiteLeafMass_le_one Q.rows V₀ R)

/-- **At a one-rule core of local rate at most one, finishing is no open block**: on a productive
skeleton, for a strictly positive law with `ρ_loc(o) ≤ 1`, `q(o) = 1` iff the open-block bit at
`{o}` is zero. -/
theorem extinctionVector_eq_one_iff_not_hasOpenBlock_singleton (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o : V} (hloc : G.localRate Q.rows o ≤ 1) :
    G.extinctionVector Q.rows o = 1 ↔ ¬ G.HasOpenBlock Q.rows {o} := by
  have hem : G.unfinishedMass Q.rows {o} o = G.finiteLeafUnfinishedMass Q.rows {o} o := by
    rw [← finiteLeafUnfinishedMass_add_infiniteLeafUnfinishedMass Q {o} o,
      infiniteLeafUnfinishedMass_singleton_eq_zero Q hloc, add_zero]
  rw [extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one hG hQ o, hem]
  simp only [HasOpenBlock, Set.mem_singleton_iff, exists_eq_left, not_not,
    (firstReturnMass_le_one_iff_localRate_le_one Q.rows o).2 hloc, and_true]

/-- Where a strictly positive law finishes from a rule, it finishes from every rule that rule
reaches. -/
theorem extinctionVector_eq_one_of_reach {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {R T : V}
    (hRT : G.Reach R T) (hR : G.extinctionVector Q.rows R = 1) :
    G.extinctionVector Q.rows T = 1 := by
  induction hRT with
  | refl => exact hR
  | tail _ hST ih =>
    obtain ⟨p, hp⟩ := hST
    exact extinctionVector_eq_one_of_mem_support Q ih (hQ _ p).ne' (Finsupp.mem_support_iff.2 hp)

/-- **At an irreducible law of local rate at most one, finishing is one bit**: on a productive
skeleton, for a strictly positive law with `M_Q` irreducible and `ρ_loc(o) ≤ 1` at a rule `o`, the
law finishes from every rule iff the open-block bit at `{o}` is zero. -/
theorem isFinishing_iff_not_hasOpenBlock_singleton (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) :
    G.IsFinishing Q.rows ↔ ¬ G.HasOpenBlock Q.rows {o} := by
  rw [← extinctionVector_eq_one_iff_not_hasOpenBlock_singleton hG hQ hloc]
  refine ⟨fun h => congrFun h o, fun h => funext fun T => ?_⟩
  exact extinctionVector_eq_one_of_reach hQ
    ((isIrreducible_meanMatrix_iff hQ).1 hirr o T).to_reflTransGen h

/-! ### The killed region at finitely many rules -/

variable [Finite V]

/-- **The killed region has no final set** (finitely many rules): on a productive skeleton, for a
strictly positive law, no set of rules has, almost surely, exactly one child in the set under the
killed region's offspring laws (every rule of the killed region can finish). -/
theorem not_isFinalSet_killedRegion (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (V₀ : Set V) (C : Finset V) :
    ¬ MultitypeGaltonWatson.IsFinalSet (Q.toKilledRegion V₀).offspringMeasure C :=
  not_isFinalSet_offspringMeasure _ (fun R => by
    rw [ProperLaw.toKilledRegion_rows]
    exact extinctionVector_pos (G := G.killedRegion V₀) (fun R p => (hQ R p).ne')
      ((hG R).killedRegion V₀)) C

/-- **The cut derivations finish iff the killed region's local rates are at most one** (finitely
many rules): on a productive skeleton, for a strictly positive law, `rm_{V₀} ≡ 1` iff the local
rate of the killed region (the taboo kernel of `M_Q` at `V₀`) is at most one at every rule. -/
theorem rowMass_eq_one_iff_forall_localRate_killedRegion_le_one (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (V₀ : Set V) :
    G.rowMass Q.rows V₀ = 1 ↔ ∀ R, (G.killedRegion V₀).localRate Q.rows R ≤ 1 := by
  have h := isFinishing_iff_forall_localRate_le_one_of_pos (Q.toKilledRegion V₀) (fun R => by
    rw [ProperLaw.toKilledRegion_rows]
    exact extinctionVector_pos (G := G.killedRegion V₀) (fun R p => (hQ R p).ne')
      ((hG R).killedRegion V₀))
  rw [ProperLaw.toKilledRegion_rows] at h
  rw [rowMass_eq_extinctionVector]
  exact h

end CountableSkeleton

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.KeptRestriction
import PricedGrammars.DerivationLaw.Census.OrderOneGap
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.StructureChange.SupportRestriction

/-!
# The size-tilted reading below the radius of convergence: live support and named law

A *weight table* is a real production function `ω ≥ 0` on a grammar `G`; it gives a derivation `τ`
the weight `Π_τ ω` (`Skeleton.Derivation.prob`). A proper law, a weighted grammar and the
row-normalised rows of a weight file are all weight tables. The size transform
`Z^x_R = Σ_τ x^{|τ|}·Π_τ ω` (`BranchingGap.sizeTransform`) has a radius of
convergence `x_ω` (`Skeleton.sizeWall`), and the size-tilt rows `Skeleton.sizeTiltRows ω x` name the
law giving `τ` the mass `x^{|τ|}·Π_τ ω / Z^x_s`.

A rule is *live* when it carries a derivation of positive weight (`Z_ω(R) ≠ 0`, read through
`NamedLaw.treeTotal`). The *live support* of the table is the restriction along the support of its
live weight at the start: the rules reached from the start through productions of positive weight
whose every child is live and can finish, each with those productions. This module shows
that the table, its transforms, its radius of convergence, its expected size and its sizes of
positive weight are the same on the live support as on `G`, and that below the radius of convergence
the size-tilted reading, read on the live support, is the named law of the table `x·ω`: a proper,
strictly positive, subcritical law, priced at every positive charge by exactly one share vector.

## Main definitions

* `Skeleton.liveTableWeight` — the table at productions whose references are all live, and `0`
  elsewhere.
* `Skeleton.liveTableSkeleton`, `Skeleton.liveTableRead`,
  `Skeleton.liveTableStart` — the live support (formed under the proof that the start derives
  within the support of the live weight), a production function read on it, and its start.

## Main results

* `Skeleton.prob_liveTableWeight` — at `ω ≥ 0` the live weight gives every derivation its
  weight under the table.
* `Skeleton.isMaskProductive_liveTable` — on a grammar, at `ω ≥ 0`, a live start
  derives within the support of the live weight, so the live support is formed.
* `Skeleton.productive_liveTableSkeleton` — the live support is productive wherever it
  is formed.
* `Skeleton.tsum_liveTableSkeleton_of_treeTotal_ne_zero`,
  `Skeleton.sizeTransform_liveTableRead_of_treeTotal_ne_zero` — at `ω ≥ 0`, at every formed live
  support, from every rule of it: sums of a weight of the size times the likelihood, and the size
  transform at every real multiplier, agree on the live support and on `G`.
* `Skeleton.treeTotal_liveTableRead`,
  `Skeleton.tsum_liveTableSkeleton`, `Skeleton.sizeWall_liveTableRead`,
  `Skeleton.sizeTiltExpectedSize_liveTableRead`,
  `Skeleton.strataSum_ne_zero_iff_liveTable` — on a grammar, from a live start:
  the tree totals and transforms at every rule of the live support, the sums over the derivations
  from its start, the radius of convergence, the expected size and the sizes of positive weight
  agree with those of `G`.
* The mass formula — at nonnegative rows and `x > 0`, the size tilt gives a derivation from a rule
  of finite transform the mass `x^{|τ|}·Π_τ ω / Z^x_R`, with no hypothesis at the other rules, and
  the masses sum to one where the transform is also nonzero — is
  `Skeleton.prob_sizeTiltRows_of_ne_top` and
  `Skeleton.tsum_ofReal_prob_sizeTiltRows_of_ne_top` of
  `PricedGrammars.DerivationLaw.Census.SizeTilt`.
* `Skeleton.sizeWall_pos` — the radius of convergence of a nonnegative table is positive.
* `Skeleton.toReal_sizeWall_pos` — where it is finite, that radius is positive as a real.
* `Skeleton.sizeTransform_liveTable_of_lt_sizeWall` — for `0 < x` below the radius of convergence,
  at every rule the live start reaches through productions of positive live weight the transform
  is finite and positive and is the tree total of `x·ω`.
* `Skeleton.sizeTiltRows_odds_and_sizeLaw` — below the radius of convergence the reading keeps the
  table's odds within each size, moves them by `x^{n−n′}` across sizes, and has size law
  `x^n·W_n / Z^x_s`.
* `Skeleton.eq_one_of_sizeTiltRows_odds` — if two sizes carry positive weight, a reading below
  the radius of convergence that keeps every odds of the table is the reading at `x = 1`.
* `Skeleton.sizeTiltRows_liveTable_door` — on a grammar, from a live start, for
  `0 < x` below the radius of convergence: the masses of the reading, their total one, and on the
  live support the identity with the named law of `x·ω`, properness, strict positivity,
  subcriticality and the shares the chart reads off it as the one share vector pricing to it at
  every positive charge.

## Modeling decisions

* **The caller's table is never installed.** Below the radius of convergence the size-tilt rows are
  the recast table (the reading's rows); they and the named rows only name the
  destination law, and the object installed for it, IMPORT reading the recast table exactly, is the
  share vector `chartInv γ` the chart reads off those rows at a positive charge `γ` of the live
  support, which the chart prices to the named law.
* **Liveness is the tree total.** A rule is live when `NamedLaw.treeTotal ω R ≠ 0`, the least
  solution of the tree system of the table, which is the transform at the parameter `x = 1`
  (`NamedLaw.treeTotal_eq_sizeTransform`).
* **The live support is the restriction along a family**: `restrictToKept` along `supportMask` of
  the live weight at the start, with `keptProdFun` to read a production function there and
  `keptStart` for its start; it adds no skeleton operation. It is formed only under the proof
  that the start derives within that support, so every rule of it keeps a production.
* **Reach within the support is a relation on `G`**: where a statement needs the rules the start
  reaches through productions of positive live weight, it reads them through
  `CountFlow.UsedReaches` on `G`, and forms no masked grammar.
* **Masses are read on the derivations of `G`.** On a grammar a derivation through a
  dropped production or a rule of tree total zero has weight zero under the table and mass zero
  under the reading, so statements over the derivations of `G` from `s` carry the same content as
  over those of the live support.
* **Odds are multiplied out**, so a derivation of zero weight is read without a division by zero.

## Scope

* The live support is formed only where the start derives within the support of the live weight;
  where it does not, no live support is formed and nothing is stated there. Every transfer from the
  live support to `G` and the chart theorem for named laws carry `Z_ω(s) ≠ 0` or the proof that the
  live support is formed (`Skeleton.isMaskProductive_liveTable` forms it from a live start). The
  mass formula, the odds, the size law and the positivity of the radius of convergence do not carry
  it.
* Sums over derivations, tree totals and transforms are transferred at every rule of the live
  support.
* Nothing is claimed at the radius of convergence itself or beyond it; the parameter rule
  (continuity, monotonicity, limits of the expected size) is
  `PricedGrammars.Pricing.SizeTargetParameter`.

## Tags

size tilt, weight table, live support, named law, partition function, share vector, chart
-/
@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The live part of a weight table -/

open Classical in
variable (G) in
/-- **The live weight of a table**: `ω(p)` at a production every referenced rule of which is live
(`Z_ω(S) ≠ 0`), and `0` at every other production. -/
noncomputable def liveTableWeight (ω : G.ProdFun) : G.ProdFun :=
  fun R p => if ∀ S, G.mult R p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0 then ω R p else 0

variable (G) in
/-- **The live support of a weight table**: the restriction along the support of the live weight
at the start `s` — the rules reached from `s` through productions of positive live weight whose
every child derives within that support, each with those productions. It is formed under the proof
`hk` that `s` derives within the support of the live weight. -/
noncomputable abbrev liveTableSkeleton (ω : G.ProdFun) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s) :
    Skeleton {R : V // R ∈ G.keptReachSet (G.supportMask (G.liveTableWeight ω)) s hk} :=
  G.restrictToKept (G.supportMask (G.liveTableWeight ω)) s hk

variable (G) in
/-- **A production function read on the live support of a table**: its value at a kept
production. -/
noncomputable abbrev liveTableRead (ω f : G.ProdFun) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s) :
    (G.liveTableSkeleton ω s hk).ProdFun :=
  G.keptProdFun (G.supportMask (G.liveTableWeight ω)) s hk f

variable (G) in
/-- **The start of the live support of a table.** -/
noncomputable abbrev liveTableStart (ω : G.ProdFun) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s) :
    {R : V // R ∈ G.keptReachSet (G.supportMask (G.liveTableWeight ω)) s hk} :=
  G.keptStart (G.supportMask (G.liveTableWeight ω)) s hk

/-- The live weight of a nonnegative table is nonnegative. -/
theorem liveTableWeight_nonneg {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (R : V) (p : G.Production R) : 0 ≤ G.liveTableWeight ω R p := by
  unfold liveTableWeight
  split_ifs
  · exact hω R p
  · exact le_rfl

/-- A production of positive live weight has live references, and its live weight is `ω`. -/
theorem liveTableWeight_of_pos {ω : G.ProdFun} {R : V} {p : G.Production R}
    (hp : 0 < G.liveTableWeight ω R p) :
    (∀ S, G.mult R p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0) ∧ G.liveTableWeight ω R p = ω R p := by
  unfold liveTableWeight at hp ⊢
  split_ifs at hp ⊢ with h
  · exact ⟨h, rfl⟩
  · exact absurd hp (lt_irrefl 0)

/-- Every derivation from a dead rule has weight zero. Here the table `ω` is nonnegative. -/
theorem prob_eq_zero_of_treeTotal_eq_zero {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {S : V} (hS : NamedLaw.treeTotal ω S = 0)
    (σ : G.Derivation S) : σ.prob ω = 0 := by
  rw [NamedLaw.treeTotal_eq_sizeTransform ω hω, sizeTransform_one] at hS
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 (ENNReal.tsum_eq_zero.1 hS σ))
    (Derivation.prob_nonneg hω σ)

/-- **The live weight gives every derivation its weight under the table.** Here the table `ω` is
nonnegative. -/
theorem prob_liveTableWeight {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {R : V}
    (τ : G.Derivation R) : τ.prob (G.liveTableWeight ω) = τ.prob ω := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.prob_node, Derivation.prob_node, Finset.prod_congr rfl fun c _ => ih c.1 c.2]
    by_cases hl : ∀ S, G.mult _ p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0
    · rw [liveTableWeight, if_pos hl]
    · push Not at hl
      obtain ⟨S, hm, h0⟩ := hl
      rw [Finset.prod_eq_zero (i := (⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩ : Σ S : V, Fin (G.mult _ p S)))
        (Finset.mem_univ _) (prob_eq_zero_of_treeTotal_eq_zero hω h0 _), mul_zero, mul_zero]

/-- The live weight has the size transform of the table. Here the table `ω` is nonnegative. -/
theorem sizeTransform_liveTableWeight {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (x : ℝ) (R : V) : sizeTransform G (G.liveTableWeight ω) x R = sizeTransform G ω x R :=
  tsum_congr fun τ => by rw [prob_liveTableWeight hω]

/-- Every rule the start reaches through productions of positive live weight is live. Here the start
`s` is live. -/
theorem treeTotal_ne_zero_of_reach_liveTable {ω : G.ProdFun} {s R : V}
    (hs : NamedLaw.treeTotal ω s ≠ 0)
    (h : CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask (G.liveTableWeight ω) T) s R) :
    NamedLaw.treeTotal ω R ≠ 0 := by
  induction h with
  | refl => exact hs
  | step _ q hq hm _ =>
    exact (liveTableWeight_of_pos ((G.mem_supportMask _ q).1 hq)).1 _ hm

/-- **A live start derives within the support of the live weight**, on a grammar: the live support
of the table at `s` is formed. Here the table `ω` is nonnegative. -/
theorem isMaskProductive_liveTable {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0) :
    G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s := by
  refine (G.isMaskProductive_support_iff (G.liveTableWeight ω) s).2 ?_
  rw [NamedLaw.treeTotal_eq_sizeTransform _ (liveTableWeight_nonneg hω),
    sizeTransform_liveTableWeight hω, ← NamedLaw.treeTotal_eq_sizeTransform ω hω]
  exact hs

/-- At a live rule some production has positive live weight. Here the table `ω` is nonnegative. -/
theorem exists_mem_supportMask_liveTableWeight {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {R : V} (hR : NamedLaw.treeTotal ω R ≠ 0) :
    ∃ p : G.Production R, p ∈ G.supportMask (G.liveTableWeight ω) R := by
  rw [NamedLaw.treeTotal_eq_sizeTransform ω hω, sizeTransform_node hω 1 R] at hR
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
  refine ⟨p, (G.mem_supportMask _ p).2 ?_⟩
  have hω0 : ω R p ≠ 0 := fun h => hp (by simp [h])
  have hS : ∀ S, G.mult R p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0 := by
    intro S hm h0
    rw [NamedLaw.treeTotal_eq_sizeTransform ω hω] at h0
    exact hp (by rw [Finset.prod_eq_zero (Finset.mem_univ S) (by rw [h0, zero_pow hm])]; simp)
  rw [liveTableWeight, if_pos hS]
  exact lt_of_le_of_ne (hω R p) (Ne.symm hω0)

/-- **The live support is productive** wherever it is formed. -/
theorem productive_liveTableSkeleton {ω : G.ProdFun} {s : V}
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s) :
    (G.liveTableSkeleton ω s hk).Productive :=
  (restrictToKept_isPreconditioned_productive G _ hk).2

/-- The table read on its live support is its live weight read there. -/
theorem liveTableRead_self (ω : G.ProdFun) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s) :
    G.liveTableRead ω ω s hk = G.liveTableRead ω (G.liveTableWeight ω) s hk := by
  funext R p
  exact ((liveTableWeight_of_pos ((G.mem_supportMask _ p.1).1
    ((G.mem_keptProductiveMask _).1 p.2).1)).2).symm

/-- A positive multiple of the table is strictly positive on its live support. -/
theorem liveTableRead_const_mul_pos (ω : G.ProdFun) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s) {c : ℝ} (hc : 0 < c)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask (G.liveTableWeight ω)) s hk})
    (p : (G.liveTableSkeleton ω s hk).Production R) :
    0 < G.liveTableRead ω (fun T q => c * ω T q) s hk R p := by
  have hp := (G.mem_supportMask _ p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1
  change 0 < c * ω R.1 p.1
  rw [← (liveTableWeight_of_pos hp).2]
  exact mul_pos hc hp

/-- The table is strictly positive on its live support. -/
theorem liveTableRead_pos (ω : G.ProdFun) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask (G.liveTableWeight ω)) s hk})
    (p : (G.liveTableSkeleton ω s hk).Production R) : 0 < G.liveTableRead ω ω s hk R p := by
  have h := liveTableRead_const_mul_pos ω s hk one_pos R p
  simpa using h

/-- **Sums over the live support from one of its rules are sums over `G`**: any weight of the size
times the likelihood under the table. Here the table `ω` is nonnegative and the start `s` has a
derivation within the support of the live weight of `ω`. -/
theorem tsum_liveTableSkeleton_of_treeTotal_ne_zero {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask (G.liveTableWeight ω)) s hk})
    (φ : ℕ → ℝ≥0∞) :
    ∑' t : (G.liveTableSkeleton ω s hk).Derivation R,
      φ (nodeCount t) * ENNReal.ofReal (t.prob (G.liveTableRead ω ω s hk)) =
      ∑' τ : G.Derivation R.1, φ (nodeCount τ) * ENNReal.ofReal (τ.prob ω) := by
  have h : ∑' t : (G.liveTableSkeleton ω s hk).Derivation R,
      φ (nodeCount t) * ENNReal.ofReal (t.prob (G.liveTableRead ω (G.liveTableWeight ω) s hk)) =
      ∑' τ : G.Derivation R.1, φ (nodeCount τ) * ENNReal.ofReal (τ.prob (G.liveTableWeight ω)) :=
    tsum_restrictToKept_support (G.liveTableWeight ω) (liveTableWeight_nonneg hω) hk φ R
  rw [← liveTableRead_self ω s hk] at h
  simpa only [prob_liveTableWeight hω] using h

/-- **The size transform at a rule of the live support is the one on `G`**, at every real
multiplier. -/
theorem sizeTransform_liveTableRead_of_treeTotal_ne_zero {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask (G.liveTableWeight ω)) s hk}) (x : ℝ) :
    sizeTransform (G.liveTableSkeleton ω s hk) (G.liveTableRead ω ω s hk) x R =
      sizeTransform G ω x R.1 :=
  tsum_liveTableSkeleton_of_treeTotal_ne_zero hω s hk R (fun n => ENNReal.ofReal x ^ n)

/-- **The tree system of the live support is the tree system of `G`**: at `x ≥ 0` the tree total of
`x·ω` read on the live support, at any of its rules, is the size transform of `ω` at `x` from that
rule of `G`. Here `ω` is nonnegative and the start `s` is live. -/
theorem treeTotal_liveTableRead {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0)
    {x : ℝ} (hx : 0 ≤ x)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask (G.liveTableWeight ω)) s
      (isMaskProductive_liveTable hω hs)}) :
    NamedLaw.treeTotal
        (G.liveTableRead ω (fun T q => x * ω T q) s (isMaskProductive_liveTable hω hs)) R =
      sizeTransform G ω x R.1 := by
  rw [show G.liveTableRead ω (fun T q => x * ω T q) s (isMaskProductive_liveTable hω hs) =
      fun T q => x * G.liveTableRead ω ω s (isMaskProductive_liveTable hω hs) T q from rfl,
    NamedLaw.treeTotal_mul_eq_sizeTransform _
      (fun T p => (liveTableRead_pos ω s _ T p).le) hx]
  exact sizeTransform_liveTableRead_of_treeTotal_ne_zero hω s _ R x

/-! ### The size transform at one rule -/

/-- A derivation of positive weight from `R` puts the transform at a positive parameter above zero.
Here the table is nonnegative. -/
theorem sizeTransform_pos_of_treeTotal_ne_zero {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {z : ℝ} (hz : 0 < z) {R : V}
    (hR : NamedLaw.treeTotal Q R ≠ 0) : 0 < sizeTransform G Q z R := by
  rw [NamedLaw.treeTotal_eq_sizeTransform Q hQ, sizeTransform_one] at hR
  obtain ⟨τ, hτ⟩ := not_forall.1 fun h => hR (ENNReal.tsum_eq_zero.2 h)
  exact lt_of_lt_of_le (ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.2 hz).ne') hτ)
    (ENNReal.le_tsum (f := fun τ : G.Derivation R =>
      ENNReal.ofReal z ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) τ)

/-! ### The radius of convergence, the tree system below it, and what the reading keeps -/

/-- **The radius of convergence of a nonnegative table is positive**: the transform at `x·ω` is
dominated by the counting series at `x·M` for a bound `M` on the table. -/
theorem sizeWall_pos {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    0 < G.sizeWall ω s := by
  obtain ⟨y, -, hy0, hyw⟩ := ENNReal.lt_iff_exists_real_btwn.1 (sizeWall_unitCharge_pos (G := G) s)
  have hy : 0 < y := ENNReal.ofReal_pos.1 hy0
  set M : ℝ := 1 + ∑ R, ∑ p : G.Production R, ω R p with hMdef
  have hsum0 : 0 ≤ ∑ R, ∑ p : G.Production R, ω R p :=
    Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => hω R p
  have hM : 0 < M := by linarith
  have hωM : ∀ T (p : G.Production T), ω T p ≤ (1 + (M - 1)) * G.unitCharge T p := by
    intro T p
    have h1 : ω T p ≤ ∑ p : G.Production T, ω T p :=
      Finset.single_le_sum (f := fun q => ω T q) (fun q _ => hω T q) (Finset.mem_univ p)
    have h2 : ∑ p : G.Production T, ω T p ≤ ∑ R, ∑ p : G.Production R, ω R p :=
      Finset.single_le_sum (f := fun R => ∑ p : G.Production R, ω R p)
        (fun R _ => Finset.sum_nonneg fun p _ => hω R p) (Finset.mem_univ T)
    simp only [unitCharge, mul_one, add_sub_cancel]
    linarith
  have hle : sizeTransform G ω (y / M) s ≤ sizeTransform G G.unitCharge y s := by
    refine ENNReal.tsum_le_tsum fun τ => ?_
    have hτ := prob_le_pow_mul_prob hω hωM τ
    rw [add_sub_cancel, Derivation.prob_unitCharge, mul_one] at hτ
    rw [Derivation.prob_unitCharge, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_pow
      (div_nonneg hy.le hM.le), ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hy.le hM.le) _),
      ← ENNReal.ofReal_pow hy.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (y / M) ^ nodeCount τ * τ.prob ω ≤ (y / M) ^ nodeCount τ * M ^ nodeCount τ :=
          mul_le_mul_of_nonneg_left hτ (pow_nonneg (div_nonneg hy.le hM.le) _)
      _ = y ^ nodeCount τ := by rw [← mul_pow, div_mul_cancel₀ _ hM.ne']
  have hxpos : 0 < y / M := div_pos hy hM
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hxpos)
    (ofReal_le_sizeWall hxpos (ne_top_of_le_ne_top (sizeTransform_ne_top_of_lt_sizeWall hyw) hle))

/-- **The size radius is positive as a real**, where it is finite: for a table `P` nonnegative on
every production of `G` and a rule `s` at which the size radius of `P` is below `∞`, its real value
is positive. -/
theorem toReal_sizeWall_pos {P : G.ProdFun} (hP : ∀ T (p : G.Production T), 0 ≤ P T p)
    {s : V} (hinf : G.sizeWall P s < ⊤) : 0 < (G.sizeWall P s).toReal :=
  ENNReal.toReal_pos (sizeWall_pos hP s).ne' hinf.ne

/-- **The tree system below the radius of convergence on the live support**: for `0 < x` below the
radius of convergence, at every rule the start reaches through productions of positive live weight,
the transform at `x` is finite and positive and is the tree total of the table `x·ω`. Here `ω` is
nonnegative and the start `s` is live. -/
theorem sizeTransform_liveTable_of_lt_sizeWall {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0) :
    ∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall ω s →
      ∀ R : V,
        CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask (G.liveTableWeight ω) T) s R →
        sizeTransform G ω x R ≠ ⊤ ∧ 0 < sizeTransform G ω x R ∧
        NamedLaw.treeTotal (G := G) (fun T p => x * ω T p) R = sizeTransform G ω x R := by
  intro x hx hxw R hreach
  refine ⟨?_, sizeTransform_pos_of_treeTotal_ne_zero hω hx
    (treeTotal_ne_zero_of_reach_liveTable hs hreach),
    NamedLaw.treeTotal_mul_eq_sizeTransform ω hω hx.le R⟩
  induction hreach with
  | refl => exact sizeTransform_ne_top_of_lt_sizeWall hxw
  | @step T S _ q hq hm ih =>
    intro hS
    have hp := (G.mem_supportMask _ q).1 hq
    obtain ⟨hlive, heq⟩ := liveTableWeight_of_pos hp
    rw [heq] at hp
    exact ih (sizeTransform_eq_top_of_mult hω hx hp hm hS fun U hU =>
      (sizeTransform_pos_of_treeTotal_ne_zero hω hx (hlive U hU)).ne')

/-- **What the size-tilted reading keeps.** Below the radius of convergence, within a size the odds
of two derivations are the table's; across sizes they move by `x^{n−n′}`; and the size law is
`x^n W_n / Z^x_s`. -/
theorem sizeTiltRows_odds_and_sizeLaw {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (s : V) :
    ∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall ω s →
      (∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
        τ.prob (G.sizeTiltRows ω x) * τ'.prob ω = τ'.prob (G.sizeTiltRows ω x) * τ.prob ω) ∧
      (∀ τ τ' : G.Derivation s,
        τ.prob (G.sizeTiltRows ω x) * (x ^ nodeCount τ' * τ'.prob ω) =
          τ'.prob (G.sizeTiltRows ω x) * (x ^ nodeCount τ * τ.prob ω)) ∧
      ∀ n : ℕ, G.strataSum (G.sizeTiltRows ω x) s n 1 =
        ENNReal.ofReal x ^ n * G.strataSum ω s n 1 / sizeTransform G ω x s := by
  intro x hx hxw
  have hfin := sizeTransform_ne_top_of_lt_sizeWall hxw
  have hp := prob_sizeTiltRows_of_ne_top hω hx (R := s)
  refine ⟨fun τ τ' hn => ?_, fun τ τ' => ?_, fun n => ?_⟩
  · rw [hp τ hfin, hp τ' hfin, hn]
    ring
  · rw [hp τ hfin, hp τ' hfin]
    ring
  · rw [strataSum_one_eq, strataSum_one_eq]
    by_cases h0 : sizeTransform G ω x s = 0
    · have hW : (∑' τ : G.Derivation s, if nodeCount τ = n then ENNReal.ofReal (τ.prob ω) else 0)
          = 0 := ENNReal.tsum_eq_zero.2 fun τ => by
        rw [prob_eq_zero_of_sizeTransform_eq_zero hω hx h0 τ]
        simp
      rw [hW, h0, mul_zero, ENNReal.zero_div]
      refine ENNReal.tsum_eq_zero.2 fun τ => ?_
      rw [hp τ hfin, h0, ENNReal.toReal_zero, div_zero]
      simp
    · have hpos := ENNReal.toReal_pos h0 hfin
      have hterm : ∀ τ : G.Derivation s, (if nodeCount τ = n then
          ENNReal.ofReal (τ.prob (G.sizeTiltRows ω x)) else 0) =
          (ENNReal.ofReal x ^ n / sizeTransform G ω x s) *
            (if nodeCount τ = n then ENNReal.ofReal (τ.prob ω) else 0) := fun τ => by
        split_ifs with hτ
        · rw [hp τ hfin, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal hfin,
            ENNReal.ofReal_mul (pow_nonneg hx.le _), ENNReal.ofReal_pow hx.le, hτ,
            div_eq_mul_inv, div_eq_mul_inv]
          ring
        · rw [mul_zero]
      rw [tsum_congr hterm, ENNReal.tsum_mul_left, div_eq_mul_inv, div_eq_mul_inv]
      ring

/-- A size of positive weight is the size of a derivation of positive weight. Here the table `ω` is
nonnegative. -/
theorem exists_prob_pos_of_strataSum_ne_zero {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {n : ℕ}
    (hn : G.strataSum ω s n 1 ≠ 0) : ∃ τ : G.Derivation s, nodeCount τ = n ∧ 0 < τ.prob ω := by
  rw [strataSum_one_eq] at hn
  obtain ⟨τ, hτ⟩ := not_forall.1 fun h => hn (ENNReal.tsum_eq_zero.2 h)
  by_cases h : nodeCount τ = n
  · rw [if_pos h] at hτ
    exact ⟨τ, h, lt_of_le_of_ne (Derivation.prob_nonneg hω τ)
      (Ne.symm fun h0 => hτ (by rw [h0, ENNReal.ofReal_zero]))⟩
  · exact absurd (if_neg h) hτ

/-- **Keeping the odds across sizes forces `x = 1`**: if the reading at `x` below the radius of
convergence agrees with the table on the odds of every pair of derivations from `s`, and two sizes
carry positive weight, then `x = 1`. Here the table `ω` is nonnegative and `x > 0`. -/
theorem eq_one_of_sizeTiltRows_odds {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (s : V) :
    ∀ x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s},
      ¬ {n : ℕ | G.strataSum ω s n 1 ≠ 0}.Subsingleton →
      (∀ τ τ' : G.Derivation s,
        τ.prob (G.sizeTiltRows ω x) * τ'.prob ω = τ'.prob (G.sizeTiltRows ω x) * τ.prob ω) →
      x = 1 := by
  intro x ⟨hx, hxw⟩ hL hodds
  obtain ⟨n₁, h₁, n₂, h₂, hne⟩ := Set.not_subsingleton_iff.1 hL
  obtain ⟨τ₁, hτ₁, hp₁⟩ := exists_prob_pos_of_strataSum_ne_zero hω h₁
  obtain ⟨τ₂, hτ₂, hp₂⟩ := exists_prob_pos_of_strataSum_ne_zero hω h₂
  have hfin := sizeTransform_ne_top_of_lt_sizeWall hxw
  have hZ : sizeTransform G ω x s ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (ENNReal.le_tsum (f := fun τ : G.Derivation s =>
      ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) τ₁)).ne'
    exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.2 hx).ne')
      (ENNReal.ofReal_pos.2 hp₁).ne'
  have hZr := (ENNReal.toReal_pos hZ hfin).ne'
  have h := hodds τ₁ τ₂
  rw [prob_sizeTiltRows_of_ne_top hω hx τ₁ hfin, prob_sizeTiltRows_of_ne_top hω hx τ₂ hfin] at h
  have hpow : x ^ nodeCount τ₁ = x ^ nodeCount τ₂ := by
    field_simp at h
    have hpp : 0 < τ₁.prob ω * τ₂.prob ω := mul_pos hp₁ hp₂
    nlinarith [h, hpp]
  by_contra hx1
  exact hne (hτ₁ ▸ hτ₂ ▸ pow_right_injective₀ hx hx1 hpow)

/-! ### The named law of `x·ω` on the live support -/

/-- **Sums over the derivations of the live support are sums over `G`**: any weight of the size
times the likelihood under the table sums to the same value over the derivations from the start of
the live support and over the derivations of `G` from `s`. Here `ω` is nonnegative and the start `s`
is live. -/
theorem tsum_liveTableSkeleton {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0)
    (φ : ℕ → ℝ≥0∞) :
    ∑' t : (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).Derivation
        (G.liveTableStart ω s (isMaskProductive_liveTable hω hs)),
      φ (nodeCount t) *
        ENNReal.ofReal (t.prob (G.liveTableRead ω ω s (isMaskProductive_liveTable hω hs))) =
      ∑' τ : G.Derivation s, φ (nodeCount τ) * ENNReal.ofReal (τ.prob ω) :=
  tsum_liveTableSkeleton_of_treeTotal_ne_zero hω s _ _ φ

/-- **The named law of `x·ω` is the size tilt, read on the live support.** Here `ω` is nonnegative,
the start `s` is live and `x > 0`. -/
theorem namedRows_liveTableRead {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).namedRows
        (G.liveTableRead ω (fun T p => x * ω T p) s (isMaskProductive_liveTable hω hs)) =
      G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs) := by
  funext R p
  rw [NamedLaw.namedRows_apply_treeTotal _
    (fun T q => (liveTableRead_const_mul_pos ω s _ hx T q).le)]
  simp only [treeTotal_liveTableRead hω hs hx.le]
  rw [prod_pow_restrictToKept_mult G s (G.supportMask (G.liveTableWeight ω)) _ R p
    (fun y => sizeTransform G ω x y)]
  change _ = G.sizeTiltRows ω x R.1 p.1
  rw [sizeTiltRows_apply, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_pow]
  change x * ω R.1 p.1 * _ / _ = ω R.1 p.1 * x * _ / _
  ring

/-- **The size-tilted reading below the radius of convergence** of a nonnegative table `ω` from a
live start, on a grammar: the reading gives a derivation from `s` the mass
`x^{|τ|}·Π_τ ω / Z^x_s`, these masses sum to one, and on the live support (formed from the live
start; it is productive) the reading is the named law of `x·ω`, a proper, strictly
positive, subcritical law, priced at every positive charge by exactly one share vector, the one
the chart reads off it. -/
theorem sizeTiltRows_liveTable_door [DecidableEq V] (ω : G.ProdFun)
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) (hs : NamedLaw.treeTotal ω s ≠ 0) :
    ∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall ω s →
      (∀ τ : G.Derivation s, τ.prob (G.sizeTiltRows ω x) =
        x ^ nodeCount τ * τ.prob ω / (sizeTransform G ω x s).toReal) ∧
      ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob (G.sizeTiltRows ω x)) = 1 ∧
      (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).Productive ∧
      (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).namedRows
          (G.liveTableRead ω (fun T p => x * ω T p) s (isMaskProductive_liveTable hω hs)) =
        G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs) ∧
      (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).IsProperLaw
        (G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs)) ∧
      (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).IsPositiveLaw
        (G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs)) ∧
      (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).IsSubcriticalLaw
        (G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs)) ∧
      ∀ γ : (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).ProdFun,
        (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).IsPositiveCharge γ →
        (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).IsShareVector
          ((G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).chartInv γ
            (G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs))) ∧
        (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).chart γ
          ((G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).chartInv γ
            (G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs))) =
          G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs) ∧
        ∀ m : (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).ProdFun,
          (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).IsShareVector m →
          (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).chart γ m =
            G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs) →
          m = (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).chartInv γ
            (G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω hs)) := by
  intro x hx hxw
  have hk := isMaskProductive_liveTable hω hs
  have hfin := sizeTransform_ne_top_of_lt_sizeWall hxw
  have hne := (sizeTransform_pos_of_treeTotal_ne_zero hω hx hs).ne'
  obtain ⟨hpre, hP⟩ := restrictToKept_isPreconditioned_productive G _ hk
  have hrows := namedRows_liveTableRead hω hs hx
  have hpos := liveTableRead_const_mul_pos ω s hk hx
  have hsize0 : NamedLaw.sizeTotal (G.liveTableRead ω (fun T q => x * ω T q) s hk)
      (G.liveTableStart ω s hk) ≠ ⊤ := by
    have hconv : NamedLaw.sizeTotal (G.liveTableRead ω (fun T q => x * ω T q) s hk)
        (G.liveTableStart ω s hk) =
        ∑' t : (G.liveTableSkeleton ω s hk).Derivation (G.liveTableStart ω s hk),
          (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal x ^ n) (nodeCount t) *
            ENNReal.ofReal (t.prob (G.liveTableRead ω ω s hk)) := by
      unfold NamedLaw.sizeTotal
      refine tsum_congr fun t => ?_
      rw [show G.liveTableRead ω (fun T q => x * ω T q) s hk =
          fun T q => x * G.liveTableRead ω ω s hk T q from rfl, Derivation.prob_const_mul,
        ENNReal.ofReal_mul (pow_nonneg hx.le _), ENNReal.ofReal_pow hx.le]
      ring
    refine ne_of_eq_of_ne (hconv.trans ((tsum_liveTableSkeleton hω hs
      (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal x ^ n)).trans
      (tsum_congr fun τ => ?_))) (tsum_nodeCount_mul_sizeTerm_ne_top hx.le hxw)
    ring
  obtain ⟨-, -, hPp, hPpos, hPsub, -, -⟩ :=
    NamedLaw.door hP hpos (NamedLaw.door_of_start hP hpre hpos hsize0)
  rw [hrows] at hPp hPpos hPsub
  exact ⟨fun τ => prob_sizeTiltRows_of_ne_top hω hx τ hfin,
    tsum_ofReal_prob_sizeTiltRows_of_ne_top hω hx hfin hne, hP, hrows, hPp, hPpos, hPsub,
    fun γ hγ => ⟨ChargedChartBijection.isShareVector_chartInv hγ hPp hPpos hPsub,
      ChargedChartBijection.chart_chartInv hγ hPp hPpos hPsub,
      fun m hm hc => ImportedLaw.eq_chartInv_of_chart_eq hP hγ hm hc⟩⟩

/-! ### The radius of convergence, the expected size and the sizes on the live support -/

/-- **The radius of convergence on the live support is the radius of convergence on `G`.** Here `ω`
is nonnegative and the start `s` is live. -/
theorem sizeWall_liveTableRead {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0) :
    (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).sizeWall
        (G.liveTableRead ω ω s (isMaskProductive_liveTable hω hs))
        (G.liveTableStart ω s (isMaskProductive_liveTable hω hs)) =
      G.sizeWall ω s := by
  unfold sizeWall
  refine iSup_congr fun x => iSup_congr fun hx => ?_
  rw [sizeTransform_liveTableRead_of_treeTotal_ne_zero hω]
  rfl

/-- **The expected size of the tilt on the live support is the one on `G`.** Here `ω` is nonnegative
and the start `s` is live. -/
theorem sizeTiltExpectedSize_liveTableRead {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0)
    (x : ℝ) :
    (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).sizeTiltExpectedSize
        (G.liveTableRead ω ω s (isMaskProductive_liveTable hω hs)) x
        (G.liveTableStart ω s (isMaskProductive_liveTable hω hs)) =
      G.sizeTiltExpectedSize ω x s := by
  unfold sizeTiltExpectedSize
  rw [sizeTransform_liveTableRead_of_treeTotal_ne_zero hω]
  congr 1
  refine ((tsum_congr fun t => ?_).trans (tsum_liveTableSkeleton hω hs
    (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal x ^ n))).trans (tsum_congr fun τ => ?_)
  · ring
  · ring

/-- **The sizes of positive weight are the sizes of the live support**: a size carries positive
weight from `s` exactly when some derivation of the live support from its start has that size. Here
`ω` is nonnegative and the start `s` is live. -/
theorem strataSum_ne_zero_iff_liveTable {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0)
    (n : ℕ) :
    G.strataSum ω s n 1 ≠ 0 ↔
      ∃ t : (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).Derivation
        (G.liveTableStart ω s (isMaskProductive_liveTable hω hs)), nodeCount t = n := by
  classical
  have h := tsum_liveTableSkeleton hω hs (fun k => if k = n then 1 else 0)
  have hL : G.strataSum ω s n 1 = ∑' τ : G.Derivation s,
      (fun k : ℕ => if k = n then (1 : ℝ≥0∞) else 0) (nodeCount τ) *
        ENNReal.ofReal (τ.prob ω) := by
    rw [strataSum_one_eq]
    refine tsum_congr fun τ => ?_
    by_cases hτ : nodeCount τ = n <;> simp [hτ]
  rw [hL, ← h]
  constructor
  · intro hne
    obtain ⟨t, ht⟩ := not_forall.1 fun h' => hne (ENNReal.tsum_eq_zero.2 h')
    refine ⟨t, ?_⟩
    by_contra hn
    exact ht (by simp [hn])
  · rintro ⟨t, ht⟩ h0
    have := ENNReal.tsum_eq_zero.1 h0 t
    simp only [ht, if_true, one_mul, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (RootConditioning.prob_pos (liveTableRead_pos ω s _) t))

end Skeleton

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.DepthLimitDerivations
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.StructureChange.Annotation
import PricedGrammars.StructureChange.DepthEnvelope

/-!
# Depth-limited skeletons: exact as the bound grows

The grow skeleton at a bound `K` copies every rule of `G` once per depth `d < K`, keeps at the copy
`(R, d)` the productions whose children all sit at depth `d + 1` (the depth kept set), and restricts
along that kept set to the copies reached from the start at depth `0`; it is formed only at a bound
where that start derives within the depth kept set (the grow skeleton is not refused). It is priced
at the copied charge (every copy of a production charged as the production it copies) and at shares
that read a function `m` of `G` (`Skeleton.IsGrowShares`): above the largest productive depth a copy
takes the row of `m` at its rule, and one positive constant bounds the shares at every bound from
below. This file proves that, on an admissible grammar, the grow skeletons are exact as the bound
grows: far enough above the deepest level nothing is cut, the solved charges satisfy the recursion
of `G` at `m` level by level, and the solved charges, the production probabilities and the
probability of every base derivation converge to those of `G` at `m`. The equal shares of the grow
skeletons, which read the equal shares of `G`, are the case stated separately.

Write `dpt` for the largest productive depth of `G`, the largest least productive stage of a rule. A
rule of the productive stage `n` has a derivation of height at most `n`, so a copy `(R, k)` with
`dpt + k ≤ K` derives within the depth kept set of the depth replication; above that level every
production of a rule survives at each of its copies.

## Main definitions

* `Skeleton.levelRead` — a vector on the surviving copies, read at a level as a vector on
  the rules of `G`, `0` at a copy that does not survive.
* `Skeleton.IsGrowShares` — shares for the grow skeletons at every unrefused bound that read a
  function `m` of `G`.
* `Skeleton.shareLevelFactor` — the node factor of a level at an unrefused bound: the value of `m`
  at a production times the from-zero solve at `(R, k)`, over the production count of `R` times the
  production charge of the production at the next level.
* `Skeleton.factorProb` — the probability of a derivation from depth-indexed node factors.

## Main results

* `mem_prodStage_of_isMaskProductive_depthUnrolled` — a copy `(R, d)` deriving within the depth kept
  set at the bound `K` has `R` in the productive stage `K − d`.
* `isMaskProductive_next_of_sup_depth_add_lt` — on a productive skeleton, above the largest
  productive depth every copy one level down derives within the depth kept set.
* `not_isGrowRefused_of_lt` — on an admissible grammar the grow skeleton is not refused at a
  bound exceeding the largest productive depth.
* `isNonnegFixedPoint_chargedLfp_growGrammar` — on an admissible grammar, at an unrefused bound, the
  from-zero solves of the grow skeleton at the copied charge and positive shares are a fixed point
  of its charged operator.
* `growGrammar_n_of_sup_depth`, `eq_chargedPhiAtShares_levelRead_of_row`,
  `chart_growGrammar_eq_of_row` — on a productive skeleton, above the largest productive depth a
  surviving copy has the production count of its rule, and, at the copied charge, at a copy whose
  row of shares is the row of `m` a nonnegative fixed point of the grow skeleton obeys the one-level
  recursion of the charged operator of `G` at `m`, and the chart of the grow skeleton is the node
  factor at `m`.
* `exists_stage_bound_growGrammar_of_le` — at the copied charge of a positive charge and at shares
  bounded below by a constant `c > 0`, the nonnegative fixed points of all the grow skeletons are
  bounded uniformly, stage by stage.
* `isGrowShares_equalShares` — the equal shares of the grow skeletons read the equal shares of `G`.
* `levelRead_eq_iterate_of_isGrowShares` — on an admissible grammar, at the rules reached from the
  start in as many steps as the level is deep, the solved charges of the level are an iterate of the
  charged operator of `G` at `m` applied to a deeper level, as long as the deeper level leaves room
  for the largest productive depth.
* `tendsto_levelRead_of_isGrowShares`, `tendsto_shareLevelFactor`,
  `tendsto_factorProb_of_isGrowShares` — on an admissible grammar, at positive `m`, from one
  unrefused bound `K₀` on, along the bounds `K₀ + j`: the limits of the solved charges, of the node
  factors and of the node-factor probabilities.
* `prob_growGrammar_eq_factorProb_of_isGrowShares` — on an admissible grammar, the probability of a
  grow derivation whose image is low enough to stay above the largest productive depth is the
  node-factor probability of its image.
* `mem_growReachSet_iff_reach`, `growGrammar_n_of_lt`,
  `growGrammar_chargedLfp_eq_chargedPhiAtShares_of_row`,
  `growGrammar_chargedLfp_eq_chargedPhiAtShares` — above the largest productive depth: on a
  productive grammar survival is reach and production counts are kept, and on an admissible grammar
  the solved charges at the copied charge recurse one level down, at a row of `m` and at equal
  shares.
* `tendsto_chargedLfp_of_isGrowShares`, `tendsto_chart_of_isGrowShares`,
  `tendsto_prob_of_isGrowShares` — on an admissible grammar, at positive `m`, from one unrefused
  bound `K₀` on, along the bounds `K₀ + j`: the limits of the solved charges, of the production
  probabilities and of the probability of every base derivation; `tendsto_growGrammar_chargedLfp`,
  `tendsto_growGrammar_chart` and `tendsto_growGrammar_prob` are these limits at equal shares.

## Modeling decisions

* **Pricing coordinates only.** Nothing here edits a probability: the grow skeleton is a structure
  change, it is re-charged by copying the charge of `G`, given shares, and priced by its own
  harmonic fixed point, and its chart is compared with the chart of `G` at `m`.
* **What the shares must satisfy.** Near the deepest level a copy may lose productions, so its row
  cannot be asked to be the row of its rule; there only a positive lower bound that does not depend
  on the bound `K` is asked. Above the largest productive depth the row is asked to be the row of
  `m`. These two clauses are all that `Skeleton.IsGrowShares` contains, and every limit here reads
  the shares of the grow skeletons through them alone.
* **Levels as vectors on the base rules.** The solved charges of a grow skeleton live on its
  surviving copies; `levelRead` reads them at one depth as a vector on the rules of `G`, with `0` at
  a copy that does not survive. No production of a surviving copy references such a copy, so the
  recursion reads the zeros nowhere it matters.
* **Limits from one unrefused bound.** The grow skeleton exists only at a bound where the start
  derives, and refusal is monotone in the bound (`Skeleton.not_isGrowRefused_of_le`). A limit as the
  bound grows takes one bound `K₀` at which the grow skeleton is not refused and runs along the
  bounds `K₀ + j`, each with the proof obtained by monotonicity; no value is read at a refused
  bound. The limit is the same whichever unrefused `K₀` is chosen, and on an admissible grammar
  every bound above the largest productive depth is one (`not_isGrowRefused_of_lt`).
* **The squeeze, not a shift.** The deep levels are compared, not identified: the solved charges
  at the level `K - dpt` lie between `0` and a constant that does not depend on `K`, and the
  iterates of the charged operator of `G` from both converge to its fixed point.

## Scope

Proved at every admissible grammar, every charge positive on the active productions, every positive
function `m` on the productions of `G` and all shares for the grow skeletons that read `m`; besides
the equal shares, no such shares are constructed here. The limits are plain limits: no rate is
stated. The sequences start at an unrefused bound;
the bounds below the first unrefused one carry no grow skeleton and are not stated. The full
skeletons, whose derivation sets grow with the bound, are not treated, and nothing is said about
the ramped family. The deep level vector is not shown to be the same for every bound.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening DerivationLaw

section Grow

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (s : V) {K : ℕ} [NeZero K]
  (hr : ¬ G.IsGrowRefused s K)

variable (G) in
/-- **A vector on the surviving copies, read at a level**: the value at the rule `S` is the value of
the copy `(S, k)` when that copy survives, and `0` otherwise (also when `k` is not a depth below the
bound). Here the grow skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
noncomputable def levelRead (v : G.GrowRule s K hr → ℝ) (k : ℕ) (S : V) : ℝ :=
  if hk : k < K then
    if h : (⟨S, ⟨k, hk⟩⟩ : Σ _ : V, Fin K) ∈
        G.growReachSet s K hr then v ⟨_, h⟩
    else 0
  else 0

/-- Reading a vector at the level of a surviving copy returns its value there. Here the grow
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem levelRead_self (v : G.GrowRule s K hr → ℝ) (x : G.GrowRule s K hr) :
    G.levelRead s hr v (x.1.2 : ℕ) x.1.1 = v x := by
  rw [levelRead, dif_pos x.1.2.isLt, dif_pos x.2]

/-- Reading a vector at a level where the copy survives returns its value there. Here the grow
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem levelRead_of_mem (v : G.GrowRule s K hr → ℝ) {k : ℕ} {S : V} (hk : k < K)
    (h : (⟨S, ⟨k, hk⟩⟩ : Σ _ : V, Fin K) ∈
      G.growReachSet s K hr) :
    G.levelRead s hr v k S = v ⟨_, h⟩ := by
  rw [levelRead, dif_pos hk, dif_pos h]

/-- Reading a nonnegative vector at a level is nonnegative. Here the grow skeleton from the start
`s` is not refused at the bound `K ≥ 1`. -/
theorem levelRead_nonneg {v : G.GrowRule s K hr → ℝ} (hv : ∀ x, 0 ≤ v x) (k : ℕ) (S : V) :
    0 ≤ G.levelRead s hr v k S := by
  unfold levelRead
  split_ifs
  · exact hv _
  · exact le_rfl
  · exact le_rfl

/-- **A copy referenced by a production of a surviving copy survives.** Here the grow skeleton from
the start `s` is not refused at the bound `K ≥ 1`. -/
theorem mem_reachSet_of_growGrammar_mult (x : G.GrowRule s K hr)
    (e : (G.growGrammar s K hr).Production x)
    (y : Σ _ : V, Fin K) (h : (G.depthReplicate K).mult x.1 e.1 y ≠ 0) :
    y ∈ G.growReachSet s K hr :=
  ((G.depthReplicate K).mem_keptReachSet _ _).2
    ((((G.depthReplicate K).mem_keptReachSet _ _).1 x.2).step e.1 e.2 h)

/-- **The references of a production of a surviving copy, read one level down**: summing a vector on
the surviving copies against the multiplicities of a production of a copy `(R, d)` above the deepest
level is summing its reading at the level `d + 1` against the multiplicities of the production of
`R` it copies. A copy one level down that does not survive is read as `0`, and no production of a
surviving copy references one. Here the grow skeleton from the start `s` is not refused at the bound
`K ≥ 1`. -/
theorem sum_growGrammar_mult_mul_levelRead (x : G.GrowRule s K hr) (hx : (x.1.2 : ℕ) + 1 < K)
    (e : (G.growGrammar s K hr).Production x) (v : G.GrowRule s K hr → ℝ) :
    ∑ S', ((G.growGrammar s K hr).mult x e S' : ℝ) * v S' =
      ∑ S, (G.mult x.1.1 (G.depthForgetProduction e.1) S : ℝ) *
        G.levelRead s hr v ((x.1.2 : ℕ) + 1) S := by
  classical
  have he := (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1
  obtain ⟨⟨R, d⟩, hmem⟩ := x
  dsimp only at hx he ⊢
  set v' : (Σ _ : V, Fin K) → ℝ := fun y => if h : y ∈
    G.growReachSet s K hr then v ⟨y, h⟩ else 0
    with hv'
  have h1 : ∑ S', ((G.growGrammar s K hr).mult ⟨⟨R, d⟩, hmem⟩ e S' : ℝ) * v S' =
      ∑ y ∈ G.growReachSet s K hr,
        ((G.depthReplicate K).mult ⟨R, d⟩ e.1 y : ℝ) * v' y := by
    rw [← Finset.sum_coe_sort _ (fun y => ((G.depthReplicate K).mult ⟨R, d⟩ e.1 y : ℝ) * v' y)]
    refine Fintype.sum_congr _ _ fun S' => ?_
    simp only [hv', dif_pos S'.2]
    rfl
  have h2 : ∑ y ∈ G.growReachSet s K hr,
        ((G.depthReplicate K).mult ⟨R, d⟩ e.1 y : ℝ) * v' y =
      ∑ y, ((G.depthReplicate K).mult ⟨R, d⟩ e.1 y : ℝ) * v' y :=
    Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
      rw [hv']
      dsimp only
      rw [dif_neg hy, mul_zero]
  rw [h1, h2, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun S => ?_
  rw [Finset.sum_eq_single (⟨(d : ℕ) + 1, hx⟩ : Fin K)]
  · rw [depthReplicate_mult_succ hx he S]
    congr 1
    simp only [hv', levelRead, dif_pos hx]
  · intro k _ hk
    rw [depthReplicate_mult_of_ne he S k (fun h => hk (Fin.ext h)), Nat.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq V] [NeZero K] in
include s in
/-- **Above the largest productive depth a copy has room below it**: on a productive skeleton, a
copy `(R, d)` at the bound `K` with `dpt + d < K` for the largest productive depth `dpt` lies above
the deepest level. -/
theorem succ_lt_of_sup_depth_add_lt (hprod : G.Productive) {d : ℕ}
    (hd : Finset.univ.sup G.depth + d < K) : d + 1 < K := by
  have := one_le_sup_depth hprod s
  omega

/-- **Above the largest productive depth every copy one level down derives within the depth kept
set**: on a productive skeleton, at a bound `K ≥ 1` and a depth `d` with `dpt + d < K` for the
largest productive depth `dpt`, every copy `(S, d + 1)` derives within the depth kept set of the
depth replication. -/
theorem isMaskProductive_next_of_sup_depth_add_lt (hprod : G.Productive) {d : ℕ}
    (hd : Finset.univ.sup G.depth + d < K) (S : V) :
    (G.depthReplicate K).IsMaskProductive (G.depthMask K)
      ⟨S, ⟨d + 1, succ_lt_of_sup_depth_add_lt s hprod hd⟩⟩ :=
  isMaskProductive_depthMask_of_sup_depth hprod S _ (by dsimp only; omega)

/-- **Above the largest productive depth a surviving copy keeps every production of its rule**: on a
productive skeleton, the productions of a surviving copy `(R, d)` with `dpt + d < K` for the largest
productive depth `dpt` correspond, by forgetting the depth, to the productions of `R`. Here the grow
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
noncomputable def growProductionEquivOfSupDepth (hprod : G.Productive)
    (x : G.GrowRule s K hr) (hd : Finset.univ.sup G.depth + (x.1.2 : ℕ) < K) :
    (G.growGrammar s K hr).Production x ≃ G.Production x.1.1 :=
  G.growProductionEquivOfLt s hr x (succ_lt_of_sup_depth_add_lt s hprod hd)
    fun _ S _ => isMaskProductive_next_of_sup_depth_add_lt s hprod hd S

/-- **Above the largest productive depth a surviving copy has the production count of its rule**: on
a productive skeleton, a surviving copy `(R, d)` with `dpt + d < K` for the largest productive depth
`dpt` has as many productions as `R`. Here the grow skeleton from the start `s` is not refused at
the bound `K ≥ 1`. -/
theorem growGrammar_n_of_sup_depth (hprod : G.Productive)
    (x : G.GrowRule s K hr) (hd : Finset.univ.sup G.depth + (x.1.2 : ℕ) < K) :
    (G.growGrammar s K hr).n x = G.n x.1.1 :=
  Fintype.card_congr (growProductionEquivOfSupDepth s hr hprod x hd)

/-- **The production charge of a production of a surviving copy, read one level down**: at a copied
charge, the production charge of a production of a copy `(R, d)` above the deepest level is the one
of the production it copies in `G`, read against the vector at the level `d + 1`. Here the grow
skeleton from the start `s` is not refused at the bound `K ≥ 1`.
-/
theorem prodCharge_growGrammar_levelRead {γ : G.ProdFun} {γg : (G.growGrammar s K hr).ProdFun}
    (hγg : ∀ x e, γg x e = γ x.1.1 (G.depthForgetProduction e.1)) (v : G.GrowRule s K hr → ℝ)
    (x : G.GrowRule s K hr) (hx : (x.1.2 : ℕ) + 1 < K) (e : (G.growGrammar s K hr).Production x) :
    (G.growGrammar s K hr).prodCharge γg v e =
      G.prodCharge γ (G.levelRead s hr v ((x.1.2 : ℕ) + 1)) (G.depthForgetProduction e.1) := by
  rw [prodCharge, prodCharge, sum_growGrammar_mult_mul_levelRead s hr x hx e v, hγg]

/-- **The one-level recursion above the largest productive depth, at shares copying a row**: on a
productive skeleton, a nonnegative fixed point of the charged operator of the grow skeleton at a
copied charge and at shares `mg` takes, at a surviving copy `(R, d)` with `dpt + d < K` (`dpt` the
largest productive depth) whose row of `mg` is the row at `R` of a function `m` on the productions
of `G`, the value of the charged operator of `G` at `m` applied to its reading at the level `d + 1`.
Here the grow skeleton from the start `s` is not refused at the bound `K ≥ 1`.
-/
theorem eq_chargedPhiAtShares_levelRead_of_row (hprod : G.Productive)
    {γ m : G.ProdFun} {γg mg : (G.growGrammar s K hr).ProdFun}
    (hγg : ∀ x e, γg x e = γ x.1.1 (G.depthForgetProduction e.1)) {Γg : G.GrowRule s K hr → ℝ}
    (hfix : (G.growGrammar s K hr).IsNonnegFixedPoint γg mg Γg)
    (x : G.GrowRule s K hr) (hd : Finset.univ.sup G.depth + (x.1.2 : ℕ) < K)
    (hmg : ∀ e, mg x e = m x.1.1 (G.depthForgetProduction e.1)) :
    Γg x = G.chargedPhiAtShares γ m (G.levelRead s hr Γg ((x.1.2 : ℕ) + 1)) x.1.1 := by
  have hx := succ_lt_of_sup_depth_add_lt s hprod hd
  have hn := growGrammar_n_of_sup_depth s hr hprod x hd
  rw [← hfix.2 x, chargedPhiAtShares, chargedPhiAtShares, hn]
  refine congrArg _ ?_
  refine Fintype.sum_equiv (growProductionEquivOfSupDepth s hr hprod x hd) _ _ fun e => ?_
  rw [prodCharge_growGrammar_levelRead s hr hγg Γg x hx e, hmg e]
  rfl

/-- **The chart of the grow skeleton above the largest productive depth, at shares copying a row**:
on a productive skeleton, at shares `mg` of the grow skeleton and a surviving copy `(R, d)` with
`dpt + d < K` (`dpt` the largest productive depth) whose row of `mg` is the row at `R` of a function
`m` on the productions of `G`, the pricing output of a production at the copied charge and at `mg`
is the share of the production of `R` it copies times the reading of the from-zero solve at
`(R, d)`, over the production count of `R` times the production charge of that production at the
reading of the level `d + 1`. Here the grow skeleton from the start `s` is not refused at the bound
`K ≥ 1`. -/
theorem chart_growGrammar_eq_of_row (hprod : G.Productive)
    {γ m : G.ProdFun} {γg mg : (G.growGrammar s K hr).ProdFun}
    (hγg : ∀ x e, γg x e = γ x.1.1 (G.depthForgetProduction e.1))
    (x : G.GrowRule s K hr) (hd : Finset.univ.sup G.depth + (x.1.2 : ℕ) < K)
    (hmg : ∀ e, mg x e = m x.1.1 (G.depthForgetProduction e.1))
    (e : (G.growGrammar s K hr).Production x) :
    (G.growGrammar s K hr).chart γg mg x e =
      m x.1.1 (G.depthForgetProduction e.1) *
          G.levelRead s hr ((G.growGrammar s K hr).chargedLfp γg mg) (x.1.2 : ℕ) x.1.1 /
        ((G.n x.1.1 : ℝ) * G.prodCharge γ (G.levelRead s hr ((G.growGrammar s K hr).chargedLfp
          γg mg) ((x.1.2 : ℕ) + 1)) (G.depthForgetProduction e.1)) := by
  rw [chart_eq, pricingOutput_apply, levelRead_self, growGrammar_n_of_sup_depth s hr hprod x hd,
    prodCharge_growGrammar_levelRead s hr hγg _ x (succ_lt_of_sup_depth_add_lt s hprod hd) e,
    hmg e]

/-- **A uniform bound on the nonnegative fixed points of the grow skeletons, by productive stage, at
shares bounded below**: on a skeleton, at a positive charge and a constant `c > 0`,
there is a nonnegative sequence `b` such that, at every unrefused bound `K`, every nonnegative
fixed point of the charged operator of the grow skeleton at the copied charge and at shares all at
least `c` is at most `b n` at every surviving copy `(R, d)` with `R` in the productive stage `n`
and `n + d ≤ K`. The bound reads only `G`, the charge and `c`. -/
theorem exists_stage_bound_growGrammar_of_le {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {c : ℝ} (hc : 0 < c) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K)
      (γg mg : (G.growGrammar s K hr).ProdFun),
      (∀ x e, γg x e = γ x.1.1 (G.depthForgetProduction e.1)) → (∀ x e, c ≤ mg x e) →
      ∀ Γg : G.GrowRule s K hr → ℝ, (G.growGrammar s K hr).IsNonnegFixedPoint γg mg Γg →
      ∀ (n : ℕ) (x : G.GrowRule s K hr), x.1.1 ∈ G.prodStage n → n + (x.1.2 : ℕ) ≤ K →
        Γg x ≤ b n := by
  set N : ℝ := ∑ R, (G.n R : ℝ) with hNdef
  set Γ : ℝ := ∑ R, ∑ p : G.Production R, γ R p with hΓdef
  set M : ℝ := ∑ R, ∑ p : G.Production R, ∑ S, (G.mult R p S : ℝ) with hMdef
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hΓ : 0 ≤ Γ := Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => (hγ R p).le
  have hM : 0 ≤ M := Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
  let b : ℕ → ℝ := fun n => Nat.rec 0 (fun _ bn => N * (Γ + M * bn) / c) n
  have hbs : ∀ n, b (n + 1) = N * (Γ + M * b n) / c := fun _ => rfl
  have hb0 : ∀ n, 0 ≤ b n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [hbs]; exact div_nonneg (mul_nonneg hN (add_nonneg hΓ (mul_nonneg hM ih))) hc.le
  have hbm : ∀ n, b n ≤ b (n + 1) := by
    intro n
    induction n with
    | zero => exact hb0 1
    | succ n ih =>
      calc b (n + 1) = N * (Γ + M * b n) / c := hbs n
        _ ≤ N * (Γ + M * b (n + 1)) / c := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hM)) hN)
            hc.le
        _ = b (n + 1 + 1) := (hbs (n + 1)).symm
  refine ⟨b, hb0, fun K _ hr γg mg hγg hmg Γg hfix n => ?_⟩
  have hγg' : ∀ x e, 0 < γg x e := fun x e => by rw [hγg]; exact hγ _ _
  have hw : ∀ (x : G.GrowRule s K hr) (e' : (G.growGrammar s K hr).Production x),
      0 < (G.growGrammar s K hr).prodCharge γg Γg e' :=
    fun _ e' => prodCharge_pos_of_pos_charge hγg' hfix.1 e'
  induction n with
  | zero =>
    intro x hx
    exact absurd hx (DepthEnvelope.not_mem_prodStage_zero _)
  | succ n ih =>
    intro x hx hK
    rcases (DepthEnvelope.mem_prodStage_succ_iff n _).1 hx with hx' | ⟨p, hp⟩
    · exact (ih x hx' (by omega)).trans (hbm n)
    obtain ⟨⟨R, d⟩, hmem⟩ := x
    dsimp only at hp hK ⊢
    have hn1 : ∀ S, G.mult R p S ≠ 0 → 1 ≤ n := by
      intro S hS
      by_contra h0
      have h0' : n = 0 := by omega
      subst h0'
      exact DepthEnvelope.not_mem_prodStage_zero S (hp S hS)
    have hk' : ∀ y : Σ S : V, Fin (G.mult R p S), (d : ℕ) + 1 < K := by
      intro y
      have := hn1 y.1 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.2))
      omega
    let e₀ : (G.depthReplicate K).Production ⟨R, d⟩ := G.depthCopy p d hk'
    have he₀m : e₀ ∈ G.depthMask K ⟨R, d⟩ := G.depthCopy_mem_depthMask p d _
    have he₀ : e₀ ∈ (G.depthReplicate K).keptProductiveMask (G.depthMask K) ⟨R, d⟩ := by
      refine ((G.depthReplicate K).mem_keptProductiveMask _).2 ⟨he₀m, fun U hU => ?_⟩
      obtain ⟨hd, hm⟩ := depthReplicate_mult_ne_zero he₀m hU
      exact isMaskProductive_depthMask_of_mem_prodStage n (hp U.1 hm) U.2
        (by dsimp only at hd; omega)
    let e : (G.growGrammar s K hr).Production ⟨⟨R, d⟩, hmem⟩ := ⟨e₀, he₀⟩
    have hHM : Γg ⟨⟨R, d⟩, hmem⟩ ≤ ((G.growGrammar s K hr).n ⟨⟨R, d⟩, hmem⟩ : ℝ) *
        (G.growGrammar s K hr).prodCharge γg Γg e / c := by
      have hwe := hw _ e
      rw [← hfix.2 ⟨⟨R, d⟩, hmem⟩, chargedPhiAtShares]
      calc ((G.growGrammar s K hr).n ⟨⟨R, d⟩, hmem⟩ : ℝ) / ∑ e' : (G.growGrammar s K hr).Production
            ⟨⟨R, d⟩, hmem⟩, mg ⟨⟨R, d⟩, hmem⟩ e' * ((G.growGrammar s K hr).prodCharge γg Γg e')⁻¹
          ≤ ((G.growGrammar s K hr).n ⟨⟨R, d⟩, hmem⟩ : ℝ) /
              (c * ((G.growGrammar s K hr).prodCharge γg Γg e)⁻¹) := by
            refine div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (mul_pos hc (inv_pos.2 hwe)) ?_
            calc c * ((G.growGrammar s K hr).prodCharge γg Γg e)⁻¹
                ≤ mg ⟨⟨R, d⟩, hmem⟩ e * ((G.growGrammar s K hr).prodCharge γg Γg e)⁻¹ :=
                  mul_le_mul_of_nonneg_right (hmg _ e) (inv_nonneg.2 hwe.le)
              _ ≤ _ := Finset.single_le_sum (f := fun e' => mg ⟨⟨R, d⟩, hmem⟩ e' *
                    ((G.growGrammar s K hr).prodCharge γg Γg e')⁻¹)
                  (fun e' _ => mul_nonneg (hc.le.trans (hmg _ e')) (inv_nonneg.2 (hw _ e').le))
                  (Finset.mem_univ e)
        _ = _ := by field_simp
    have hnx : ((G.growGrammar s K hr).n ⟨⟨R, d⟩, hmem⟩ : ℝ) ≤ N := by
      have h1 : (G.growGrammar s K hr).n ⟨⟨R, d⟩, hmem⟩ ≤ G.n R :=
        Fintype.card_le_of_injective (fun e' : (G.growGrammar s K hr).Production ⟨⟨R, d⟩, hmem⟩ =>
          G.depthForgetProduction e'.1) fun a a' h => Subtype.ext
            (eq_of_mem_depthMask (((G.depthReplicate K).mem_keptProductiveMask _).1 a.2).1
              (((G.depthReplicate K).mem_keptProductiveMask _).1 a'.2).1 h)
      calc ((G.growGrammar s K hr).n ⟨⟨R, d⟩, hmem⟩ : ℝ) ≤ (G.n R : ℝ) := by exact_mod_cast h1
        _ ≤ N := Finset.single_le_sum (f := fun R => (G.n R : ℝ)) (fun _ _ => Nat.cast_nonneg _)
            (Finset.mem_univ R)
    have hγle : γ R p ≤ Γ :=
      (Finset.single_le_sum (f := fun p => γ R p) (fun p _ => (hγ R p).le)
        (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, γ R p)
        (fun R _ => Finset.sum_nonneg fun p _ => (hγ R p).le) (Finset.mem_univ R))
    have hMle : ∑ S, (G.mult R p S : ℝ) ≤ M :=
      (Finset.single_le_sum (f := fun p => ∑ S, (G.mult R p S : ℝ))
        (fun p _ => Finset.sum_nonneg fun S _ => Nat.cast_nonneg _) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, ∑ S, (G.mult R p S : ℝ))
        (fun R _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun S _ => Nat.cast_nonneg _)
        (Finset.mem_univ R))
    have hwe : (G.growGrammar s K hr).prodCharge γg Γg e ≤ Γ + M * b n := by
      by_cases hx : (d : ℕ) + 1 < K
      · rw [prodCharge_growGrammar_levelRead s hr hγg Γg ⟨⟨R, d⟩, hmem⟩ hx e]
        refine add_le_add hγle ?_
        calc ∑ S, (G.mult R p S : ℝ) * G.levelRead s hr Γg ((d : ℕ) + 1) S
            ≤ ∑ S, (G.mult R p S : ℝ) * b n := Finset.sum_le_sum fun S _ => by
              by_cases hm : G.mult R p S = 0
              · rw [hm, Nat.cast_zero, zero_mul, zero_mul]
              have hS : (⟨S, ⟨(d : ℕ) + 1, hx⟩⟩ : Σ _ : V, Fin K) ∈
                  G.growReachSet s K hr :=
                mem_reachSet_of_growGrammar_mult s hr ⟨⟨R, d⟩, hmem⟩ e _ (by
                  rw [depthReplicate_mult_succ hx he₀m S]
                  exact hm)
              rw [levelRead_of_mem s hr Γg hx hS]
              exact mul_le_mul_of_nonneg_left (ih _ (hp S hm) (by dsimp only; omega))
                (Nat.cast_nonneg _)
          _ = (∑ S, (G.mult R p S : ℝ)) * b n := (Finset.sum_mul _ _ _).symm
          _ ≤ M * b n := mul_le_mul_of_nonneg_right hMle (hb0 n)
      · have h0 : ∀ S' : G.GrowRule s K hr,
            (((G.growGrammar s K hr).mult ⟨⟨R, d⟩, hmem⟩ e S' : ℕ) : ℝ) * Γg S' = 0 := by
          intro S'
          have hm : (G.growGrammar s K hr).mult ⟨⟨R, d⟩, hmem⟩ e S' = 0 := by
            by_contra hne
            obtain ⟨hd, -⟩ := depthReplicate_mult_ne_zero he₀m hne
            have := S'.1.2.isLt
            dsimp only at hd
            omega
          rw [hm, Nat.cast_zero, zero_mul]
        rw [prodCharge, Finset.sum_eq_zero fun S' _ => h0 S', add_zero, hγg]
        exact hγle.trans (le_add_of_nonneg_right (mul_nonneg hM (hb0 n)))
    calc Γg ⟨⟨R, d⟩, hmem⟩ ≤ _ := hHM
      _ ≤ N * (Γ + M * b n) / c :=
          div_le_div_of_nonneg_right (mul_le_mul hnx hwe (hw _ e).le hN) hc.le
      _ = b (n + 1) := (hbs n).symm

end Grow

section Limits

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (s : V) {γ m : G.ProdFun}
  {mg : ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K), (G.growGrammar s K hr).ProdFun}

variable (G) in
/-- **Shares for the grow skeletons that read a function `m` of `G`**: a function `mg K` on the
productions of the grow skeleton at every unrefused bound `K`, which gives a production of a copy
`(R, d)` above the largest productive depth `dpt` (`dpt + d < K`) the value of `m` at the production
of `R` it copies, and whose values at all bounds are at least one positive constant. Nothing else is
asked of the copies near the deepest level, where productions are lost. -/
structure IsGrowShares (m : G.ProdFun)
    (mg : ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K), (G.growGrammar s K hr).ProdFun) :
    Prop where
  /-- Above the largest productive depth the row of a copy is the row of its rule. -/
  eq_of_sup_depth : ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr),
    Finset.univ.sup G.depth + (x.1.2 : ℕ) < K →
      ∀ e, mg K hr x e = m x.1.1 (G.depthForgetProduction e.1)
  /-- One positive constant bounds the values at every bound from below. -/
  exists_pos_le : ∃ c : ℝ, 0 < c ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K)
    (x : G.GrowRule s K hr) (e : (G.growGrammar s K hr).Production x), c ≤ mg K hr x e

/-- Shares for the grow skeletons that read a function `m` of `G` are positive at every bound where
the grow skeleton is not refused. -/
theorem IsGrowShares.isUnnormalizedShares (h : G.IsGrowShares s m mg) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsGrowRefused s K) : (G.growGrammar s K hr).IsUnnormalizedShares (mg K hr) := by
  obtain ⟨c, hc, hle⟩ := h.exists_pos_le
  exact fun x e => hc.trans_le (hle K hr x e)

/-- **The equal shares of the grow skeletons read the equal shares of `G`.** -/
theorem isGrowShares_equalShares :
    G.IsGrowShares s G.equalShares fun K _ hr => (G.growGrammar s K hr).equalShares :=
  ⟨fun _ _ _ _ _ _ => rfl, 1, one_pos, fun _ _ _ _ _ => le_rfl⟩

/-- **Above the largest productive depth the grow skeleton is not refused**: on an admissible
grammar, at a bound `K` exceeding the largest productive depth, the start `(s, 0)` of the
depth replication derives within the depth kept set. -/
theorem not_isGrowRefused_of_lt (hadm : G.IsAdmissibleGrammar s γ) {K : ℕ} [NeZero K]
    (hK : Finset.univ.sup G.depth < K) : ¬ G.IsGrowRefused s K :=
  not_isGrowRefused_of_sup_depth_le hadm.productive s hK.le

/-- **The grow skeleton prices at any positive shares**: on an admissible grammar, at an unrefused
bound, the from-zero solves of the grow skeleton at the copied charge and positive shares are a
fixed point of its charged operator. -/
theorem isNonnegFixedPoint_chargedLfp_growGrammar (hadm : G.IsAdmissibleGrammar s γ) {K : ℕ}
    [NeZero K] (hr : ¬ G.IsGrowRefused s K) {μ : (G.growGrammar s K hr).ProdFun}
    (hμ : (G.growGrammar s K hr).IsUnnormalizedShares μ) :
    (G.growGrammar s K hr).IsNonnegFixedPoint (G.growCharge s γ K hr) μ
      ((G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr) μ) := by
  have hA := growGrammar_isAdmissibleGrammar s hadm.activeCharge hr
  exact ChargedLfp.isNonnegFixedPoint_chargedLfp hA.charge_pos hμ hA.productive

/-- **The solved charges of a level are an iterate of the charged operator of `G`**: on an
admissible grammar, at shares for the grow skeletons that read `m`, at a rule `R` reached from `s`
in exactly `k` steps, the solved charge of the grow skeleton at `(R, k)` at the copied charge is the
`i`-th iterate of the charged operator of `G` at `m` applied to the reading of the solved charges at
the level `k + i`, when `k < K` and `dpt + k + i ≤ K` for the largest productive depth `dpt`. Here
the grow skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem levelRead_eq_iterate_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (h : G.IsGrowShares s m mg) (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) :
    ∀ (i k : ℕ) {R : V}, G.ReachesIn s k R → Finset.univ.sup G.depth + k + i ≤ K → k < K →
      G.levelRead s hr ((G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr) (mg K hr)) k R =
        (G.chargedPhiAtShares γ m)^[i] (G.levelRead s hr
          ((G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr) (mg K hr)) (k + i)) R := by
  have hprod := hadm.productive
  have h1 := one_le_sup_depth hprod s
  intro i
  induction i with
  | zero => intro k R _ _ _; rfl
  | succ i ih =>
    intro k R hR hki hk
    have hmem := mem_reachSet_of_reachesIn hprod s hR hk (by omega)
    have hd : Finset.univ.sup G.depth + ((⟨_, hmem⟩ : G.GrowRule s K hr).1.2 : ℕ) < K := by
      dsimp only; omega
    rw [levelRead_of_mem s hr _ hk hmem,
      eq_chargedPhiAtShares_levelRead_of_row s hr hprod (fun _ _ => rfl)
        (isNonnegFixedPoint_chargedLfp_growGrammar s hadm hr (h.isUnnormalizedShares s K hr))
        ⟨_, hmem⟩ hd (h.eq_of_sup_depth K hr _ hd),
      Function.iterate_succ_apply']
    refine chargedPhiAtShares_congr_on (D := fun S => ∃ p, G.mult R p S ≠ 0) (fun _ => rfl)
      (fun p _ S hS => ⟨p, hS⟩) fun S ⟨p, hS⟩ => ?_
    rw [ih (k + 1) (hR.step p hS) (by omega) (by omega), show k + (i + 1) = k + 1 + i by omega]

/-- **The solved charges of the grow skeletons converge**: on an admissible grammar, at positive
shares `m` of `G` and shares for the grow skeletons that read `m`, from a bound `K₀` at which the
grow skeleton is not refused, at a rule `R` reached from `s` in exactly `d` steps, the solved charge
of the grow skeleton at the bound `K₀ + j` at the copy `(R, d)`, at the copied charge, tends to the
solved charge of `R` in `G` at `m` as `j → ∞`. -/
theorem tendsto_levelRead_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsUnnormalizedShares m) (h : G.IsGrowShares s m mg) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀) {d : ℕ} {R : V} (hR : G.ReachesIn s d R) :
    Tendsto (fun j : ℕ => G.levelRead s (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)
        ((G.growGrammar s (K₀ + j)
            (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chargedLfp
          (G.growCharge s γ (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
          (mg (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))) d R)
      atTop (𝓝 (G.chargedLfp γ m R)) := by
  have hprod := hadm.productive
  have hγ := hadm.charge_pos
  have hK₀ : 0 < K₀ := Nat.pos_of_ne_zero (NeZero.ne K₀)
  obtain ⟨c, hc, hcle⟩ := h.exists_pos_le
  obtain ⟨b, hb0, hb⟩ := exists_stage_bound_growGrammar_of_le s hγ hc
  have hfix := fun j : ℕ => isNonnegFixedPoint_chargedLfp_growGrammar s hadm
    (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀) (h.isUnnormalizedShares s (K₀ + j) _)
  set dpt := Finset.univ.sup G.depth with hdpt
  have hW := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hprod
  have hL : Tendsto (fun i : ℕ => (G.chargedPhiAtShares γ m)^[i] 0 R) atTop
      (𝓝 (G.chargedLfp γ m R)) :=
    tendsto_pi_nhds.1 (ChargedLfp.tendsto_iterate_zero_chargedLfp hγ hm hprod) R
  have hU : Tendsto (fun i : ℕ => (G.chargedPhiAtShares γ m)^[i] (fun _ => b dpt) R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
    have h := ChargedSolveDynamics.tendsto_chargedIter hγ hm hW isFair_const_univ
      (x₀ := fun _ => b dpt) (fun _ => hb0 dpt)
    exact tendsto_pi_nhds.1 (h.congr fun t => chargedIter_univ_eq_iterate G γ _ _ t) R
  have hi : Tendsto (fun j : ℕ => K₀ + j - dpt - d) atTop atTop :=
    tendsto_atTop_atTop.2 fun c => ⟨c + dpt + d, fun j hj => by omega⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hL.comp hi) (hU.comp hi) ?_ ?_
  · filter_upwards [eventually_ge_atTop (dpt + d)] with j hj
    rw [Function.comp_apply, levelRead_eq_iterate_of_isGrowShares s hadm h (K₀ + j) _
      (K₀ + j - dpt - d) d hR (by omega) (by omega)]
    exact iterate_chargedPhiAtShares_mono hγ hm (fun _ => le_rfl)
      (levelRead_nonneg s _ (hfix j).1 _) _ R
  · filter_upwards [eventually_ge_atTop (dpt + d)] with j hj
    rw [Function.comp_apply, levelRead_eq_iterate_of_isGrowShares s hadm h (K₀ + j) _
      (K₀ + j - dpt - d) d hR (by omega) (by omega)]
    refine iterate_chargedPhiAtShares_mono hγ hm (levelRead_nonneg s _ (hfix j).1 _)
      (fun S => ?_) _ R
    unfold levelRead
    split_ifs with h1 h2
    · exact hb (K₀ + j) _ _ _ (fun _ _ => rfl) (hcle (K₀ + j) _) _ (hfix j) dpt
        ⟨_, h2⟩ (G.prodStage_mono (Finset.le_sup (Finset.mem_univ S))
          (G.mem_prodStage_depth (hprod S))) (by dsimp only; omega)
    · exact hb0 dpt
    · exact hb0 dpt

variable (G) in
/-- **The node factor of a level**: at a bound `K` where the grow skeleton is not refused and at
shares `μ` of the grow skeleton, the value of a function `m` on the productions of `G` at a
production `p` of a rule `R` times the from-zero solve of the grow skeleton at `(R, k)`, over the
production count of `R` times the production charge of `p` at the from-zero solve read at the level
`k + 1`, all at the copied charge. On a productive skeleton, at a surviving copy `(R, k)` above the
largest productive depth whose row of `μ` is the row of `m` at `R`, it is the probability the grow
skeleton gives the copy of `p` there (`Skeleton.chart_growGrammar_eq_of_row`). -/
noncomputable def shareLevelFactor (γ m : G.ProdFun) {K : ℕ} [NeZero K]
    (hr : ¬ G.IsGrowRefused s K) (μ : (G.growGrammar s K hr).ProdFun) (k : ℕ) (R : V)
    (p : G.Production R) : ℝ :=
  m R p * G.levelRead s hr ((G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr) μ) k R /
    ((G.n R : ℝ) * G.prodCharge γ (G.levelRead s hr ((G.growGrammar s K hr).chargedLfp
      (G.growCharge s γ K hr) μ) (k + 1)) p)

/-- **The node factors converge to the chart**: on an admissible grammar, at positive shares `m` of
`G` and shares for the grow skeletons that read `m`, from a bound `K₀` at which the grow skeleton is
not refused, at a rule `R` reached from `s` in exactly `k` steps, the node factor of a production
`p` of `R` at the level `k` and the bound `K₀ + j` tends to the probability of `p` at `R` in `G` at
`m` as `j → ∞`. -/
theorem tendsto_shareLevelFactor (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsUnnormalizedShares m) (h : G.IsGrowShares s m mg) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀) {k : ℕ} {R : V} (hR : G.ReachesIn s k R) (p : G.Production R) :
    Tendsto (fun j => G.shareLevelFactor s γ m
      (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀) (mg (K₀ + j) _) k R p) atTop
      (𝓝 (G.chart γ m R p)) := by
  have hγ := hadm.charge_pos
  have hW0 : ∀ S, 0 ≤ G.chargedLfp γ m S :=
    ChargedLfp.chargedLfp_nonneg (fun R p => (hγ R p).le) fun R p => (hm R p).le
  have hc : Tendsto (fun j => G.prodCharge γ (G.levelRead s
      (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)
      ((G.growGrammar s (K₀ + j) _).chargedLfp (G.growCharge s γ (K₀ + j) _)
        (mg (K₀ + j) _)) (k + 1)) p) atTop
      (𝓝 (G.prodCharge γ (G.chargedLfp γ m) p)) := by
    unfold prodCharge
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ => ?_)
    by_cases hS : G.mult R p S = 0
    · simp only [hS, Nat.cast_zero, zero_mul]
      exact tendsto_const_nhds
    · exact (tendsto_levelRead_of_isGrowShares s hadm hm h h₀ (hR.step p hS)).const_mul _
  have hne : (G.n R : ℝ) * G.prodCharge γ (G.chargedLfp γ m) p ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (G.n_ne_zero R))
      (prodCharge_pos_of_pos_charge hγ hW0 p).ne'
  have h := ((tendsto_levelRead_of_isGrowShares s hadm hm h h₀ hR).const_mul (m R p)).div
    (tendsto_const_nhds.mul hc) hne
  rw [chart_eq, pricingOutput_apply]
  exact h

variable (G) in
/-- **The probability of a derivation from node factors**: a family `c` of node factors indexed
by the depth gives a derivation from a node at depth `k` the product, over its nodes, of the
factor of the production applied at the node's depth. -/
noncomputable def factorProb (c : ℕ → ∀ R : V, G.Production R → ℝ) :
    ∀ {R : V}, G.Derivation R → ℕ → ℝ
  | _, .node p ch, k =>
    c k _ p * ∏ y : (Σ S : V, Fin (G.mult _ p S)), factorProb c (ch y.1 y.2) (k + 1)

omit [DecidableEq V] in
/-- The probability from node factors does not see a relabelling of the root. -/
theorem factorProb_relabel (c : ℕ → ∀ R : V, G.Production R → ℝ) {U S : V} (h : U = S)
    (t : G.Derivation U) (k : ℕ) : G.factorProb c (relabel h t) k = G.factorProb c t k := by
  subst h
  rfl

/-- **The node-factor probabilities converge to the derivation probability**: on an admissible
grammar, at positive shares `m` of `G` and shares for the grow skeletons that read `m`, from a bound
`K₀` at which the grow skeleton is not refused, for every derivation from a rule reached from `s` in
exactly `k` steps, the probability from the node factors at the bound `K₀ + j`, started at the
depth `k`, tends to its probability in `G` at `m` as `j → ∞`. -/
theorem tendsto_factorProb_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsUnnormalizedShares m) (h : G.IsGrowShares s m mg) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀) :
    ∀ {R : V} (τ : G.Derivation R) (k : ℕ), G.ReachesIn s k R →
      Tendsto (fun j => G.factorProb (G.shareLevelFactor s γ m
          (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀) (mg (K₀ + j) _)) τ k) atTop
        (𝓝 (τ.prob (G.chart γ m))) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro k hR
    rw [Derivation.prob_node]
    exact (tendsto_shareLevelFactor s hadm hm h h₀ hR p).mul (tendsto_finsetProd _ fun y _ =>
      ih y.1 y.2 (k + 1) (hR.step p (Nat.pos_iff_ne_zero.1
        (Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.2))))

/-- **The probability of a grow derivation is its node-factor probability**: on an admissible
grammar, at shares for the grow skeletons that read `m` and at a bound `K` where the grow skeleton
is not refused, the probability the grow skeleton gives a derivation from a surviving copy `(R, k)`,
at the copied charge, is the node-factor probability of its image in `G` started at `k`, when the
image has height at most `K - dpt - k`, with `dpt` the largest productive depth of `G`. -/
theorem prob_growGrammar_eq_factorProb_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (h : G.IsGrowShares s m mg) (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) :
    ∀ {x : G.GrowRule s K hr} (τ' : (G.growGrammar s K hr).Derivation x),
      height ((G.growForget s K hr).forget x τ') +
          (x.1.2 : ℕ) + Finset.univ.sup G.depth ≤ K →
        τ'.prob ((G.growGrammar s K hr).chart (G.growCharge s γ K hr) (mg K hr)) =
          G.factorProb (G.shareLevelFactor s γ m hr (mg K hr))
            ((G.growForget s K hr).forget x τ') (x.1.2 : ℕ) := by
  have hprod := hadm.productive
  intro x τ'
  induction τ' with
  | @node x q ch' ih =>
    intro hH
    erw [Coarsening.forget_node] at hH ⊢
    rw [Derivation.prob_node]
    have h1 := DerivationLaw.height_node
      ((G.growForget s K hr).emap x q)
      fun S i => relabel ((G.growForget s K hr).ref_fst x q ⟨S, i⟩)
        ((G.growForget s K hr).forget _ (ch' _ ((G.growForget s K hr).ref x q ⟨S, i⟩).2))
    have hd : Finset.univ.sup G.depth + (x.1.2 : ℕ) < K := by omega
    have hq : (G.growGrammar s K hr).chart (G.growCharge s γ K hr)
        (mg K hr) x q =
        G.shareLevelFactor s γ m hr (mg K hr) (x.1.2 : ℕ) x.1.1 (G.depthForgetProduction q.1) :=
      chart_growGrammar_eq_of_row s hr hprod (fun _ _ => rfl) x hd
        (h.eq_of_sup_depth K hr x hd) q
    rw [hq]
    change _ = G.shareLevelFactor s γ m hr (mg K hr) (x.1.2 : ℕ) x.1.1
      (G.depthForgetProduction q.1) * _
    congr 1
    symm
    refine Fintype.prod_equiv ((G.growForget s K hr).ref x q) _ _ fun z => ?_
    obtain ⟨z1, z2⟩ := z
    rw [factorProb_relabel]
    have hz := growGrammar_child_depth x q ((G.growForget s K hr).ref x q ⟨z1, z2⟩)
    have hlt := Annotation.height_child_lt G _ (fun S i =>
      relabel ((G.growForget s K hr).ref_fst x q ⟨S, i⟩)
        ((G.growForget s K hr).forget _
          (ch' _ ((G.growForget s K hr).ref x q ⟨S, i⟩).2))) z1 z2
    rw [Annotation.height_relabel] at hlt
    rw [ih _ _ (by rw [hz]; omega), hz]

open scoped Classical in
/-- **Above the largest productive depth a copy survives exactly when it is reached**: on a
productive grammar, when `dpt < K - d` (with `dpt` the largest productive depth of `G`), a copy
`(R, d)` is a rule of the grow skeleton exactly when it is reached from the start at depth `0` along
productions of the depth kept set. Here the grow skeleton from the start `s` is not refused at the
bound `K ≥ 1`. -/
theorem mem_growReachSet_iff_reach (G : Skeleton V) (s : V)
    (hprod : G.Productive) (K : ℕ) [NeZero K] (d : Fin K)
    (hd : Finset.univ.sup G.depth < K - (d : ℕ)) (hr : ¬ G.IsGrowRefused s K) (R : V) :
    (⟨R, d⟩ : Σ _ : V, Fin K) ∈
        G.growReachSet s K hr ↔
      CountFlow.UsedReaches (G.depthReplicate K) (fun T q => q ∈ G.depthMask K T)
        (Skeleton.depthStart s K) ⟨R, d⟩ := by
  have hd' : Finset.univ.sup G.depth + (d : ℕ) < K := by have := d.isLt; omega
  exact ⟨fun h => (reach_depthUnrolled_iff s d.isLt).2 (reachesIn_of_mem_reachSet s hr h),
    fun h => mem_reachSet_of_reachesIn hprod s ((reach_depthUnrolled_iff s d.isLt).1 h)
      d.isLt hd'.le⟩

/-- **Above the largest productive depth a surviving copy keeps the production count** of its rule:
on a productive grammar, when `dpt < K - d` for the largest productive depth `dpt`, a surviving copy
`(R, d)` has as many productions as `R`. Here the grow skeleton from the start `s` is not refused at
the bound `K ≥ 1`. -/
theorem growGrammar_n_of_lt (G : Skeleton V) (s : V)
    (hprod : G.Productive) (K : ℕ) [NeZero K] (d : Fin K)
    (hd : Finset.univ.sup G.depth < K - (d : ℕ)) (hr : ¬ G.IsGrowRefused s K) (R : V)
    (hR : (⟨R, d⟩ : Σ _ : V, Fin K) ∈
      G.growReachSet s K hr) :
    (G.growGrammar s K hr).n ⟨⟨R, d⟩, hR⟩ = G.n R := by
  have hd' : Finset.univ.sup G.depth + (d : ℕ) < K := by have := d.isLt; omega
  exact growGrammar_n_of_sup_depth s hr hprod ⟨⟨R, d⟩, hR⟩ hd'

/-- **Above the largest productive depth the solved charges recurse one level down**: on an
admissible grammar at the copied charge and positive shares `μ` of the grow skeleton, when
`dpt < K - d` for the largest productive depth `dpt`, the solved charge at a surviving copy `(R, d)`
whose row of `μ` is the row at `R` of a function `m` on the productions of `G` is the charged
operator of `G` at `m` applied to the solved charges one level down, a copy that does not survive
read as `0`. Here the grow skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem growGrammar_chargedLfp_eq_chargedPhiAtShares_of_row (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (K : ℕ) [NeZero K] (d e : Fin K)
    (he : (e : ℕ) = (d : ℕ) + 1) (hd : Finset.univ.sup G.depth < K - (d : ℕ))
    (hr : ¬ G.IsGrowRefused s K) (R : V)
    (hR : (⟨R, d⟩ : Σ _ : V, Fin K) ∈ G.growReachSet s K hr)
    {μ : (G.growGrammar s K hr).ProdFun} (hμ : (G.growGrammar s K hr).IsUnnormalizedShares μ)
    (hrow : ∀ q, μ ⟨⟨R, d⟩, hR⟩ q = m R (G.depthForgetProduction q.1)) :
    (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
        μ ⟨⟨R, d⟩, hR⟩ =
      G.chargedPhiAtShares γ m
        (fun S => if hS : (⟨S, e⟩ : Σ _ : V, Fin K) ∈
            G.growReachSet s K hr
          then (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
            μ ⟨⟨S, e⟩, hS⟩
          else 0) R := by
  obtain ⟨e, hek⟩ := e
  change e = (d : ℕ) + 1 at he
  subst he
  have hd' : Finset.univ.sup G.depth + (d : ℕ) < K := by have := d.isLt; omega
  rw [eq_chargedPhiAtShares_levelRead_of_row s hr hadm.productive (fun _ _ => rfl)
    (isNonnegFixedPoint_chargedLfp_growGrammar s hadm hr hμ) ⟨⟨R, d⟩, hR⟩ hd' hrow]
  congr 1
  funext S
  unfold levelRead
  rw [dif_pos hek]

/-- **Above the largest productive depth the solved charges recurse one level down**: on an
admissible grammar at the copied charge and equal shares, when `dpt < K - d` for the largest
productive depth `dpt`, the solved charge at a surviving copy `(R, d)` is the charged operator of
`G` at equal shares applied to the solved charges one level down, a copy that does not survive read
as `0`. Here the grow skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem growGrammar_chargedLfp_eq_chargedPhiAtShares (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (K : ℕ) [NeZero K] (d e : Fin K)
    (he : (e : ℕ) = (d : ℕ) + 1) (hd : Finset.univ.sup G.depth < K - (d : ℕ))
    (hr : ¬ G.IsGrowRefused s K) (R : V)
    (hR : (⟨R, d⟩ : Σ _ : V, Fin K) ∈
      G.growReachSet s K hr) :
    (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
        (G.growGrammar s K hr).equalShares ⟨⟨R, d⟩, hR⟩ =
      G.chargedPhiAtShares γ G.equalShares
        (fun S => if hS : (⟨S, e⟩ : Σ _ : V, Fin K) ∈
            G.growReachSet s K hr
          then (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
            (G.growGrammar s K hr).equalShares ⟨⟨S, e⟩, hS⟩
          else 0) R :=
  growGrammar_chargedLfp_eq_chargedPhiAtShares_of_row G s γ G.equalShares hadm K d e he hd hr R hR
    isShareVector_equalShares.1 fun _ => rfl

open scoped Classical in
/-- **The solved charge at a copy tends to the solved charge of its rule**: on an admissible
grammar at the copied charge, at positive shares `m` of `G` and shares for the grow skeletons that
read `m`, from a bound `K₀` above `d` at which the grow skeleton is not refused, at a copy `(R, d)`
that survives for every large bound `K₀ + j`, the solved charge at the copy tends to the solved
charge of `R` in `G` at `m` as `j → ∞`. -/
theorem tendsto_chargedLfp_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsUnnormalizedShares m) (h : G.IsGrowShares s m mg) (R : V) (d : ℕ) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀) (hd : d < K₀)
    (hev : ∀ᶠ j in Filter.atTop,
      (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
          Σ _ : V, Fin (K₀ + j)) ∈
        G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)) :
    Filter.Tendsto
      (fun j : ℕ =>
        if h : (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
              Σ _ : V, Fin (K₀ + j)) ∈
            G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)
          then (G.growGrammar s (K₀ + j)
                (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chargedLfp
              (G.growCharge s γ (K₀ + j)
                (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
              (mg (K₀ + j)
                (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)) ⟨_, h⟩
          else 0)
      Filter.atTop (nhds (G.chargedLfp γ m R)) := by
  obtain ⟨j, hj⟩ := hev.exists
  have hRd : G.ReachesIn s d R := reachesIn_of_mem_reachSet s
    (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀) hj
  refine (tendsto_levelRead_of_isGrowShares s hadm hm h h₀ hRd).congr fun j => ?_
  unfold levelRead
  rw [dif_pos (Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j))]

open scoped Classical in
/-- **The solved charge at a copy tends to the solved charge of its rule**: on an admissible
grammar at the copied charge and equal shares, from a bound `K₀` above `d` at which the grow
skeleton is not refused, at a copy `(R, d)` that survives for every large bound `K₀ + j`, the solved
charge at the copy tends to the solved charge of `R` in `G` as `j → ∞`. -/
theorem tendsto_growGrammar_chargedLfp (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (R : V) (d : ℕ) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀) (hd : d < K₀)
    (hev : ∀ᶠ j in Filter.atTop,
      (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
          Σ _ : V, Fin (K₀ + j)) ∈
        G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)) :
    Filter.Tendsto
      (fun j : ℕ =>
        if h : (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
              Σ _ : V, Fin (K₀ + j)) ∈
            G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)
          then (G.growGrammar s (K₀ + j)
                (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chargedLfp
              (G.growCharge s γ (K₀ + j)
                (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
              (G.growGrammar s (K₀ + j)
                (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).equalShares ⟨_, h⟩
          else 0)
      Filter.atTop (nhds (G.chargedLfp γ G.equalShares R)) :=
  tendsto_chargedLfp_of_isGrowShares s hadm isShareVector_equalShares.1
    (isGrowShares_equalShares s) R d h₀ hd hev

open scoped Classical in
/-- **The probability of the copies of a production tends to its probability**: on an admissible
grammar at the copied charge, at positive shares `m` of `G` and shares for the grow skeletons that
read `m`, from a bound `K₀` above `d` at which the grow skeleton is not refused, at a copy `(R, d)`
that survives for every large bound `K₀ + j`, the probability of the copies of a production `p`
tends to the probability of `p` at `R` in `G` at `m` as `j → ∞`. -/
theorem tendsto_chart_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsUnnormalizedShares m) (h : G.IsGrowShares s m mg)
    (R : V) (p : G.Production R) (d : ℕ) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀) (hd : d < K₀)
    (hev : ∀ᶠ j in Filter.atTop,
      (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
          Σ _ : V, Fin (K₀ + j)) ∈
        G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)) :
    Filter.Tendsto
      (fun j : ℕ =>
        if h : (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
              Σ _ : V, Fin (K₀ + j)) ∈
            G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)
          then ∑ q : (G.growGrammar s (K₀ + j)
                (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).Production ⟨_, h⟩,
              (if G.depthForgetProduction q.1 = p then
                (G.growGrammar s (K₀ + j)
                  (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chart
                  (G.growCharge s γ (K₀ + j)
                    (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
                  (mg (K₀ + j)
                    (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)) ⟨_, h⟩ q
              else 0)
          else 0)
      Filter.atTop (nhds (G.chart γ m R p)) := by
  have hprod := hadm.productive
  obtain ⟨j, hj⟩ := hev.exists
  have hRd : G.ReachesIn s d R := reachesIn_of_mem_reachSet s
    (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀) hj
  refine (tendsto_shareLevelFactor s hadm hm h h₀ hRd p).congr' ?_
  filter_upwards [hev, eventually_ge_atTop (Finset.univ.sup G.depth)] with j hj hjs
  rw [dif_pos hj]
  have hdj : Finset.univ.sup G.depth + ((⟨_, hj⟩ : G.GrowRule s (K₀ + j)
      (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).1.2 : ℕ) < K₀ + j := by
    dsimp only
    omega
  set E := growProductionEquivOfSupDepth s _ hprod ⟨_, hj⟩ hdj
  have hEp : G.depthForgetProduction (E.symm p).1 = p := E.apply_symm_apply p
  rw [Fintype.sum_eq_single (E.symm p) (fun q hq => if_neg fun h => hq (E.injective (by
    rw [E.apply_symm_apply]; exact h))), if_pos hEp,
    chart_growGrammar_eq_of_row s _ hprod (γ := γ) (m := m)
      (γg := G.growCharge s γ (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
      (fun _ _ => rfl) ⟨_, hj⟩ hdj (h.eq_of_sup_depth _ _ _ hdj), hEp]
  rfl

open scoped Classical in
/-- **The probability of the copies of a production tends to its probability**: on an admissible
grammar at the copied charge and equal shares, from a bound `K₀` above `d` at which the grow
skeleton is not refused, at a copy `(R, d)` that survives for every large bound `K₀ + j`, the
probability of the copies of a production `p` tends to the probability of `p` at `R` as `j → ∞`. -/
theorem tendsto_growGrammar_chart (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (R : V) (p : G.Production R) (d : ℕ) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀) (hd : d < K₀)
    (hev : ∀ᶠ j in Filter.atTop,
      (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
          Σ _ : V, Fin (K₀ + j)) ∈
        G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)) :
    Filter.Tendsto
      (fun j : ℕ =>
        if h : (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
              Σ _ : V, Fin (K₀ + j)) ∈
            G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)
          then ∑ q : (G.growGrammar s (K₀ + j)
                (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).Production ⟨_, h⟩,
              (if G.depthForgetProduction q.1 = p then
                (G.growGrammar s (K₀ + j)
                  (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chart
                  (G.growCharge s γ (K₀ + j)
                    (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
                  (G.growGrammar s (K₀ + j)
                    (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).equalShares ⟨_, h⟩ q
              else 0)
          else 0)
      Filter.atTop (nhds (G.chart γ G.equalShares R p)) :=
  tendsto_chart_of_isGrowShares s hadm isShareVector_equalShares.1
    (isGrowShares_equalShares s) R p d h₀ hd hev

/-- **The probability of a grow derivation tends to that of its base derivation**: on an
admissible grammar at the copied charge, at positive shares `m` of `G` and shares for the grow
skeletons that read `m`, from a bound `K₀` at which the grow skeleton is not refused, the
probability of the grow derivation at the bound `K₀ + j` lying over a base derivation, along
forgetting the depth, tends to the probability of the base derivation in `G` at `m` as
`j → ∞`. -/
theorem tendsto_prob_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsUnnormalizedShares m) (h : G.IsGrowShares s m mg)
    (τ : G.Derivation s) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀)
    (τ' : ∀ j : ℕ, (G.growGrammar s (K₀ + j)
      (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).Derivation
      (G.growStart s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)))
    (hτ : ∀ j : ℕ, GrammarCoarsening.relabel rfl
      ((G.growForget s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).forget
        (G.growStart s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
        (τ' j)) = τ) :
    Filter.Tendsto
      (fun j : ℕ => (τ' j).prob ((G.growGrammar s (K₀ + j)
          (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chart
        (G.growCharge s γ (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
        (mg (K₀ + j)
          (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))))
      Filter.atTop (nhds (τ.prob (G.chart γ m))) := by
  refine (tendsto_factorProb_of_isGrowShares s hadm hm h h₀ τ 0 .zero).congr' ?_
  filter_upwards [eventually_ge_atTop (height τ + Finset.univ.sup G.depth)] with j hj
  have hrj := not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀
  have hf := hτ j
  rw [relabel_rfl] at hf
  have h0 : ((G.growStart s (K₀ + j) hrj).1.2 : ℕ) = 0 := Fin.val_zero _
  rw [prob_growGrammar_eq_factorProb_of_isGrowShares s hadm h (K₀ + j) hrj (τ' j)
    (by rw [hf, h0]; change height τ + 0 + Finset.univ.sup G.depth ≤ K₀ + j; omega), hf, h0]
  rfl

/-- **The probability of a grow derivation tends to that of its base derivation**: on an
admissible grammar at the copied charge and equal shares, from a bound `K₀` at which the grow
skeleton is not refused, the probability of the grow derivation at the bound `K₀ + j` lying over a
base derivation, along forgetting the depth, tends to the probability of the base derivation as
`j → ∞`. -/
theorem tendsto_growGrammar_prob (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (τ : G.Derivation s) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀)
    (τ' : ∀ j : ℕ, (G.growGrammar s (K₀ + j)
      (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).Derivation
      (G.growStart s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)))
    (hτ : ∀ j : ℕ, GrammarCoarsening.relabel rfl
      ((G.growForget s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).forget
        (G.growStart s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
        (τ' j)) = τ) :
    Filter.Tendsto
      (fun j : ℕ => (τ' j).prob ((G.growGrammar s (K₀ + j)
          (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chart
        (G.growCharge s γ (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
        (G.growGrammar s (K₀ + j)
          (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).equalShares))
      Filter.atTop (nhds (τ.prob (G.chart γ G.equalShares))) :=
  tendsto_prob_of_isGrowShares s hadm isShareVector_equalShares.1
    (isGrowShares_equalShares s) τ h₀ τ' hτ

/-- **A copy deriving within the depth kept set has its rule in the matching productive stage**:
a copy `(R, d)` of the depth replication at the bound `K` that derives within the depth kept set
has `R` in the productive stage `K − d`. -/
theorem mem_prodStage_of_isMaskProductive_depthUnrolled {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {K : ℕ} [NeZero K] {y : (_ : V) × Fin K}
    (h : (G.depthReplicate K).IsMaskProductive (G.depthMask K) y) :
    y.fst ∈ G.prodStage (K - (↑y.snd : ℕ)) := by
  induction h with
  | @step y e he _ ih =>
    obtain ⟨R, d⟩ := y
    have hdK := d.isLt
    have hK : K - (d : ℕ) = K - (d : ℕ) - 1 + 1 := by omega
    change R ∈ G.prodStage (K - (d : ℕ))
    rw [hK]
    refine (DepthEnvelope.mem_prodStage_succ_iff _ _).2
      (Or.inr ⟨G.depthForgetProduction e, fun S hS => ?_⟩)
    by_cases hlt : (d : ℕ) + 1 < K
    · have hm := depthReplicate_mult_succ hlt he S
      have h' := ih ⟨S, ⟨(d : ℕ) + 1, hlt⟩⟩ (by rw [hm]; exact hS)
      have he : K - ((d : ℕ) + 1) = K - (d : ℕ) - 1 := by omega
      change S ∈ G.prodStage (K - ((d : ℕ) + 1)) at h'
      rwa [he] at h'
    · have hlast : (d : ℕ) + 1 = K := by omega
      exact absurd ((G.mem_depthMask_of_last (x := ⟨R, d⟩) hlast e).1 he S) hS

end Limits

end Skeleton

end PricedGrammars

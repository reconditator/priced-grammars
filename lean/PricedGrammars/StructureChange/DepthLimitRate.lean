/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DepthLimitConvergence
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedRate
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Depth-limited skeletons: the geometric rate of exactness

The grow skeleton at a bound `K` copies every rule of `G` once per depth `d < K` and keeps the
productive part reached from the start at depth `0`; it is formed only at a bound that is not
refused (the start at depth `0` derives within the depth kept set of the depth replication), and
it is priced at the copied charge and at shares that read a share vector `m` of `G`
(`Skeleton.IsGrowShares`). The limits of its solved charges and production probabilities, as the
bound grows, are proved in `DepthLimitConvergence`. This file proves that they are reached at the
geometric rate of the solver: with `Γ̄` the solved charges of `G` at `m`, `υ_min` the floor modulus
of the charged operator of `G` at `m` and `Γ̄`, and `dpt` the largest productive depth of `G`, the
solved charge at a kept copy `(R, d)` lies within `(1 − υ_min)^(K − d − dpt)` times `Γ̄(R)` below
`Γ̄(R)` and `(a − 1)·Γ̄(R)` above it for one constant `a ≥ 1`, and the probability of a production
at `(R, d)` lies within `C·(1 − υ_min)^(K − d − 1 − dpt)` of its probability in `G` at `m` for one
constant `C ≥ 0`. The equal shares of the grow skeletons are the case stated separately.

## Main results

* `Skeleton.exists_bound_chargedLfp_of_isGrowShares` — on an admissible grammar, one bound for the
  solved charges of every grow skeleton at every kept copy.
* `Skeleton.exists_envelope_chargedLfp_of_isGrowShares` — on an admissible grammar and a share
  vector `m`, the two-sided geometric envelope of the solved charges, at every unrefused bound and
  every kept copy; `Skeleton.exists_envelope_chargedLfp_growGrammar` is the envelope at equal
  shares.
* `Skeleton.exists_rowRate_of_isGrowShares` — on an admissible grammar and a share vector `m`, the
  geometric rate of the production probabilities, at every unrefused bound and every kept copy;
  `Skeleton.exists_rowRate_growGrammar` is the rate at equal shares.
* `Skeleton.growGrammar_chargedLfp_envelope`, `Skeleton.growGrammar_rowRate` — on an admissible
  grammar, the two rates at equal shares, indexed by the depth `d` and the bound `d + j + 1`, at
  every bound above the largest productive depth, which with the limits of `DepthLimitConvergence`
  give the exactness with rates.

## Modeling decisions

* **The modulus of `G`'s own pricing.** The rate is the floor modulus of the charged operator of
  `G` at `m` and at its solved charges (`ChargedRate`); nothing about the grow skeleton
  enters the modulus. The iterates of that operator are compared through the level
  recursion `levelRead_eq_iterate_of_isGrowShares` and the envelopes
  `ChargedRate.iterate_envelopes`.
* **Every kept copy, every unrefused bound.** Each claim takes the proof that the bound is not
  refused, since the grow skeleton exists only there; no value is read at a refused bound. The
  envelopes are claimed at every kept copy, including those within `dpt` levels of the bottom,
  where the exponent is `0` and the claims reduce to the uniform bound. The placement of a
  productive copy `(R, d)` in the productive stage `K − d` is another module's lemma
  (`Skeleton.mem_prodStage_of_isMaskProductive_depthUnrolled` of `DepthLimitConvergence`).
* **Constants, not formulas.** The constants `a` and `C` are produced by the proofs (from the stage
  bound, the least solved charge of `G` and its production charges); no closed
  form is claimed for them.

## Scope

Proved at every admissible grammar, every charge positive on the active productions, every share
vector `m` of `G` and all shares for the grow skeletons that read `m`. The rate is the linear rate
of the floor modulus; no sharpness is claimed. The full skeletons are not treated.

## Tags

depth limit, grow skeleton, geometric rate, floor modulus, harmonic fixed point
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening

/-! ### The envelopes -/

section Envelope

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (s : V) {γ m : G.ProdFun}
  {mg : ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K), (G.growGrammar s K hr).ProdFun}

/-- **One bound for all the grow skeletons**: on an admissible grammar, at shares for the grow
skeletons that read a function `m` of `G`, the solved charges of the grow skeletons at the copied
charge are bounded by one constant, at every unrefused bound and every kept copy. -/
theorem exists_bound_chargedLfp_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (h : G.IsGrowShares s m mg) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr),
      (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
        (mg K hr) x ≤ B := by
  obtain ⟨c, hc, hcle⟩ := h.exists_pos_le
  obtain ⟨b, hb0, hb⟩ := exists_stage_bound_growGrammar_of_le s hadm.charge_pos hc
  set dpt := Finset.univ.sup G.depth with hdpt
  have hB0 : 0 ≤ ∑ n ∈ Finset.range (dpt + 1), b n := Finset.sum_nonneg fun n _ => hb0 n
  refine ⟨∑ n ∈ Finset.range (dpt + 1), b n, hB0, fun K _ hr x => ?_⟩
  have hB : ∀ n ≤ dpt, b n ≤ ∑ n ∈ Finset.range (dpt + 1), b n := fun n hn =>
    Finset.single_le_sum (f := b) (fun n _ => hb0 n) (Finset.mem_range.2 (by omega))
  have hfix := isNonnegFixedPoint_chargedLfp_growGrammar s hadm hr (h.isUnnormalizedShares s K hr)
  have hgen : (G.depthReplicate K).IsMaskProductive (G.depthMask K) x.1 :=
    (G.depthReplicate K).isMaskProductive_of_mem_keptReachSet _ _ x.2
  have hst := mem_prodStage_of_isMaskProductive_depthUnrolled hgen
  have hx := x.1.2.isLt
  by_cases hle : K - (x.1.2 : ℕ) ≤ dpt
  · exact (hb K hr _ _ (fun _ _ => rfl) (hcle K hr) _ hfix _ x hst (by omega)).trans (hB _ hle)
  · have hst' : x.1.1 ∈ G.prodStage dpt := G.prodStage_mono
      (Finset.le_sup (Finset.mem_univ _)) (G.mem_prodStage_depth (hadm.productive _))
    exact (hb K hr _ _ (fun _ _ => rfl) (hcle K hr) _ hfix _ x hst' (by omega)).trans
      (hB _ le_rfl)

/-- **The two-sided geometric envelope of the solved charges**: on an admissible grammar, at a
share vector `m` of `G` and shares for the grow skeletons that read `m`, there is `a ≥ 1` such that,
at every unrefused bound `K` and every kept copy `(R, d)` of the grow skeleton, the solved charge at
the copied charge lies within `(1 − υ_min)^(K − d − dpt)·Γ̄(R)` below `Γ̄(R)` and
`(1 − υ_min)^(K − d − dpt)·(a − 1)·Γ̄(R)` above it, with `Γ̄` the solved charges of `G` at `m`,
`υ_min` the floor modulus of `G`'s charged operator at `m` and `Γ̄`, and `dpt` the largest
productive depth of `G`. -/
theorem exists_envelope_chargedLfp_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (h : G.IsGrowShares s m mg) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr),
      -((1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
            (K - (x.1.2 : ℕ) - Finset.univ.sup G.depth) * G.chargedLfp γ m x.1.1) ≤
          (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
              (mg K hr) x - G.chargedLfp γ m x.1.1 ∧
        (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
              (mg K hr) x - G.chargedLfp γ m x.1.1 ≤
          (1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
            (K - (x.1.2 : ℕ) - Finset.univ.sup G.depth) * (a - 1) *
              G.chargedLfp γ m x.1.1 := by
  have hprod := hadm.productive
  have hγ := hadm.charge_pos
  set Γ := G.chargedLfp γ m with hΓdef
  have hΓ :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hprod
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hΓ
  obtain ⟨B, hB0, hB⟩ := exists_bound_chargedLfp_of_isGrowShares s hadm h
  set a : ℝ := 1 + ∑ R, B / Γ R with hadef
  have hsum0 : 0 ≤ ∑ R, B / Γ R := Finset.sum_nonneg fun R _ => div_nonneg hB0 (hΓpos R).le
  have ha1 : 1 ≤ a := by rw [hadef]; linarith
  have haΓ : ∀ R, B ≤ a * Γ R := by
    intro R
    have h1 : B / Γ R ≤ ∑ R, B / Γ R :=
      Finset.single_le_sum (f := fun R => B / Γ R) (fun R _ => div_nonneg hB0 (hΓpos R).le)
        (Finset.mem_univ R)
    have h2 : B = B / Γ R * Γ R := (div_mul_cancel₀ B (hΓpos R).ne').symm
    calc B = B / Γ R * Γ R := h2
      _ ≤ a * Γ R := mul_le_mul_of_nonneg_right (by rw [hadef]; linarith) (hΓpos R).le
  obtain ⟨env0, envA⟩ := ChargedRate.iterate_envelopes G γ m hγ hm Γ hΓ
  refine ⟨a, ha1, fun K _ hr x => ?_⟩
  set dpt := Finset.univ.sup G.depth with hdpt
  set Γg := (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
    (mg K hr) with hΓg
  have hΓg0 : ∀ y, 0 ≤ Γg y := ChargedLfp.chargedLfp_nonneg
    (fun _ _ => (hγ _ _).le) fun _ _ => (h.isUnnormalizedShares s K hr _ _).le
  set i := K - (x.1.2 : ℕ) - dpt with hi
  have hx := x.1.2.isLt
  have key : Γg x = (G.chargedPhiAtShares γ m)^[i]
      (G.levelRead s hr Γg ((x.1.2 : ℕ) + i)) x.1.1 := by
    by_cases hi0 : i = 0
    · rw [hi0, Function.iterate_zero_apply, Nat.add_zero, levelRead_self]
    · rw [← levelRead_self s hr Γg x]
      exact levelRead_eq_iterate_of_isGrowShares s hadm h K hr i _
        (reachesIn_of_mem_reachSet s hr x.2) (by omega) hx
  have hy0 : ∀ S, 0 ≤ G.levelRead s hr Γg ((x.1.2 : ℕ) + i) S := levelRead_nonneg s hr hΓg0 _
  have hya : ∀ S, G.levelRead s hr Γg ((x.1.2 : ℕ) + i) S ≤ a * Γ S := by
    intro S
    unfold levelRead
    split_ifs
    · exact (hB K hr _).trans (haΓ S)
    · exact mul_nonneg (by linarith) (hΓpos S).le
    · exact mul_nonneg (by linarith) (hΓpos S).le
  have hlow := iterate_chargedPhiAtShares_mono (x := (0 : V → ℝ)) hγ hm.1 (fun _ =>
      le_rfl) hy0 i x.1.1
  have hup := iterate_chargedPhiAtShares_mono hγ hm.1 hy0 hya i x.1.1
  have e0 := env0 i x.1.1
  have eA := envA a ha1 i x.1.1
  rw [key]
  exact ⟨by linarith, by linarith⟩

/-- **The two-sided geometric envelope of the solved charges**: on an admissible grammar there is
`a ≥ 1` such that, at every unrefused bound `K` and every kept copy `(R, d)` of the grow skeleton,
the solved charge at the copied charge and equal shares lies within
`(1 − υ_min)^(K − d − dpt)·Γ̄(R)` below `Γ̄(R)` and `(1 − υ_min)^(K − d − dpt)·(a − 1)·Γ̄(R)` above
it, with `Γ̄` the solved charges of `G` at equal shares, `υ_min` the floor modulus of `G`'s charged
operator at equal shares and `Γ̄`, and `dpt` the largest productive depth of `G`. -/
theorem exists_envelope_chargedLfp_growGrammar (hadm : G.IsAdmissibleGrammar s γ) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr),
      -((1 - G.chargedFloorModulus γ G.equalShares (G.chargedLfp γ G.equalShares)) ^
            (K - (x.1.2 : ℕ) - Finset.univ.sup G.depth)
                * G.chargedLfp γ G.equalShares x.1.1) ≤
          (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
              (G.growGrammar s K hr).equalShares x - G.chargedLfp γ G.equalShares x.1.1 ∧
        (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
              (G.growGrammar s K hr).equalShares x - G.chargedLfp γ G.equalShares x.1.1 ≤
          (1 - G.chargedFloorModulus γ G.equalShares (G.chargedLfp γ G.equalShares)) ^
            (K - (x.1.2 : ℕ) - Finset.univ.sup G.depth) * (a - 1) *
              G.chargedLfp γ G.equalShares x.1.1 :=
  exists_envelope_chargedLfp_of_isGrowShares s hadm isShareVector_equalShares
    (isGrowShares_equalShares s)

omit [DecidableEq V] in
/-- **A quotient with denominators bounded below**: at a numerator within `e₁` of `w ≥ 0` and a
denominator factor within `e₂` of `c`, with `n ≥ 1` and both denominator factors at least `g > 0`,
the quotients `x/(n·c')` and `w/(n·c)` differ by at most `e₁/g + w·(e₂/(g·g))`. -/
theorem abs_div_mul_sub_div_mul_le {x w c c' n g e₁ e₂ : ℝ} (hn : 1 ≤ n) (hg : 0 < g)
    (hc : g ≤ c) (hc' : g ≤ c') (hw : 0 ≤ w) (h₁ : |x - w| ≤ e₁) (h₂ : |c' - c| ≤ e₂) :
    |x / (n * c') - w / (n * c)| ≤ e₁ / g + w * (e₂ / (g * g)) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have hc0 : 0 < c := lt_of_lt_of_le hg hc
  have hc'0 : 0 < c' := lt_of_lt_of_le hg hc'
  have hsplit : x / (n * c') - w / (n * c) =
      (x - w) / (n * c') + w / n * ((c - c') / (c' * c)) := by
    field_simp
    ring
  have hA : g ≤ n * c' := by nlinarith
  have hwn : w / n ≤ w := div_le_self hw hn
  have hwn0 : 0 ≤ w / n := div_nonneg hw hn0.le
  have hgg : g * g ≤ c' * c := mul_le_mul hc' hc hg.le hc'0.le
  have he₂ : 0 ≤ e₂ := (abs_nonneg _).trans h₂
  have t1 : |(x - w) / (n * c')| ≤ e₁ / g := by
    rw [abs_div, abs_of_pos (mul_pos hn0 hc'0)]
    exact div_le_div₀ ((abs_nonneg _).trans h₁) h₁ hg hA
  have t2 : |w / n * ((c - c') / (c' * c))| ≤ w * (e₂ / (g * g)) := by
    rw [abs_mul, abs_of_nonneg hwn0, abs_div, abs_of_pos (mul_pos hc'0 hc0), abs_sub_comm]
    exact mul_le_mul hwn (div_le_div₀ he₂ h₂ (mul_pos hg hg) hgg)
      (div_nonneg (abs_nonneg _) (mul_pos hc'0 hc0).le) hw
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

open scoped Classical in
/-- **Above the largest productive depth the row of a copy is read off two depth levels.** Take a
productive skeleton `G`, an unrefused bound `K`, a kept copy `x = (R, d)` with `dpt + d < K` for
`dpt` the largest productive depth, a charge `γ`, a production function `m` of `G` and one `mg` of
the grow skeleton with `mg_e = m_p` on the productions `e` of `x`, `p` the production that `e`
copies. Then the probabilities that the grow skeleton, at the copied charge and at `mg`, gives the
copies of `p` at `x` sum to `m_p·Γg(R, d)/(n_R·w(p))`, where `Γg` is its solved charges, `Γg(R, d)`
their reading at level `d`, and `w(p)` the production charge of `p` in `G` at their reading at level
`d + 1`. -/
private theorem sum_depthForgetProduction_chart_eq_of_sup_depth {K : ℕ} [NeZero K]
    (hr : ¬ G.IsGrowRefused s K) (hprod : G.Productive)
    {mg : (G.growGrammar s K hr).ProdFun} (x : G.GrowRule s K hr)
    (hd : Finset.univ.sup G.depth + (x.1.2 : ℕ) < K)
    (hmg : ∀ e, mg x e = m x.1.1 (G.depthForgetProduction e.1)) (p : G.Production x.1.1) :
    (∑ q : (G.growGrammar s K hr).Production x,
        (if G.depthForgetProduction q.1 = p then
          (G.growGrammar s K hr).chart (G.growCharge s γ K hr) mg x q
        else 0)) =
      m x.1.1 p *
          G.levelRead s hr ((G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr) mg)
            (x.1.2 : ℕ) x.1.1 /
        ((G.n x.1.1 : ℝ) * G.prodCharge γ
          (G.levelRead s hr ((G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr) mg)
            ((x.1.2 : ℕ) + 1)) p) := by
  set Γg := (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr) mg with hΓg
  set u := G.levelRead s hr Γg ((x.1.2 : ℕ) + 1) with hu
  have hc := chart_growGrammar_eq_of_row s hr hprod (γ := γ) (m := m)
    (γg := G.growCharge s γ K hr) (fun _ _ => rfl) x hd hmg
  calc (∑ q : (G.growGrammar s K hr).Production x,
        (if G.depthForgetProduction q.1 = p then
          (G.growGrammar s K hr).chart (G.growCharge s γ K hr) mg x q
        else 0))
      = ∑ q : (G.growGrammar s K hr).Production x,
        (if growProductionEquivOfSupDepth s hr hprod x hd q = p then
          m x.1.1 (growProductionEquivOfSupDepth s hr hprod x hd q) *
            G.levelRead s hr Γg (x.1.2 : ℕ) x.1.1 /
            ((G.n x.1.1 : ℝ) * G.prodCharge γ u
              (growProductionEquivOfSupDepth s hr hprod x hd q))
        else 0) := Finset.sum_congr rfl fun q _ => by rw [hc q]; rfl
    _ = ∑ p' : G.Production x.1.1, (if p' = p then
          m x.1.1 p' * G.levelRead s hr Γg (x.1.2 : ℕ) x.1.1 /
            ((G.n x.1.1 : ℝ) * G.prodCharge γ u p')
        else 0) := Equiv.sum_comp (growProductionEquivOfSupDepth s hr hprod x hd)
          (fun p' => if p' = p then
            m x.1.1 p' * G.levelRead s hr Γg (x.1.2 : ℕ) x.1.1 /
              ((G.n x.1.1 : ℝ) * G.prodCharge γ u p')
          else 0)
    _ = _ := by simp

open scoped Classical in
/-- **The geometric rate of the production probabilities**: on an admissible grammar, at a share
vector `m` of `G` and shares for the grow skeletons that read `m`, there is `C ≥ 0` such that, at
every unrefused bound `K`, every kept copy `(R, d)` of the grow skeleton and every production `p` of
`R`, the probability the grow skeleton at the copied charge gives the copies of `p` at `(R, d)` lies
within `C·(1 − υ_min)^(K − d − 1 − dpt)` of the probability of `p` at `R` in `G` at `m`, with
`υ_min` the floor modulus of `G`'s charged operator at `m` and its solved charges and `dpt` the
largest productive depth of `G`. -/
theorem exists_rowRate_of_isGrowShares (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (h : G.IsGrowShares s m mg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
      (p : G.Production x.1.1),
      |(∑ q : (G.growGrammar s K hr).Production x,
          (if G.depthForgetProduction q.1 = p then
            (G.growGrammar s K hr).chart (G.growCharge s γ K hr)
              (mg K hr) x q
          else 0)) - G.chart γ m x.1.1 p| ≤
        C * (1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
          (K - (x.1.2 : ℕ) - 1 - Finset.univ.sup G.depth) := by
  have hprod := hadm.productive
  have hγ := hadm.charge_pos
  set Γ := G.chargedLfp γ m with hΓdef
  have hΓ :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hprod
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hΓ
  set δ := G.chargedFloorModulus γ m Γ with hδdef
  have hδ0 : 0 ≤ δ := ChargedRate.chargedFloorModulus_nonneg (fun R p => (hγ R p).le)
    (fun R p => (hm.1 R p).le) hΓ.1
  have hδ1 : δ ≤ 1 := ChargedRate.chargedFloorModulus_le_one hγ hm.1 hΓ
  have h1δ : 0 ≤ 1 - δ := by linarith
  have h1δ' : 1 - δ ≤ 1 := by linarith
  obtain ⟨a, ha1, henv⟩ := exists_envelope_chargedLfp_of_isGrowShares s hadm hm h
  set Cp : ∀ R, G.Production R → ℝ := fun R p => m R p * (a * Γ R) / γ R p +
    m R p * Γ R * (a * (∑ S, (G.mult R p S : ℝ) * Γ S) / (γ R p * γ R p)) with hCp
  have hM0 : ∀ R (p : G.Production R), 0 ≤ ∑ S, (G.mult R p S : ℝ) * Γ S := fun R p =>
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓpos S).le
  have hCp0 : ∀ R p, 0 ≤ Cp R p := fun R p => add_nonneg
    (div_nonneg (mul_nonneg (hm.1 R p).le (mul_nonneg (by linarith) (hΓpos R).le)) (hγ R p).le)
    (mul_nonneg (mul_nonneg (hm.1 R p).le (hΓpos R).le)
      (div_nonneg (mul_nonneg (by linarith) (hM0 R p)) (mul_pos (hγ R p) (hγ R p)).le))
  set C : ℝ := 1 + ∑ R, ∑ p : G.Production R, Cp R p with hCdef
  have hsum0 : 0 ≤ ∑ R, ∑ p : G.Production R, Cp R p :=
    Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => hCp0 R p
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  have hCC : ∀ R p, Cp R p ≤ C := by
    intro R p
    have h1 : Cp R p ≤ ∑ p : G.Production R, Cp R p :=
      Finset.single_le_sum (f := fun p => Cp R p) (fun p _ => hCp0 R p) (Finset.mem_univ p)
    have h2 : ∑ p : G.Production R, Cp R p ≤ ∑ R, ∑ p : G.Production R, Cp R p :=
      Finset.single_le_sum (f := fun R => ∑ p : G.Production R, Cp R p)
        (fun R _ => Finset.sum_nonneg fun p _ => hCp0 R p) (Finset.mem_univ R)
    rw [hCdef]
    linarith
  have hL := ChargedChartBijection.chart_mem hprod hγ hm
  have hP0 : ∀ R (p : G.Production R), 0 ≤ G.chart γ m R p := hL.1.1
  have hP1 : ∀ R (p : G.Production R), G.chart γ m R p ≤ 1 := fun R p =>
    (Finset.single_le_sum (f := fun p => G.chart γ m R p) (fun p _ => hP0 R p)
      (Finset.mem_univ p)).trans_eq (hL.1.2 R)
  refine ⟨C, by linarith, fun K _ hr x p => ?_⟩
  set dpt := Finset.univ.sup G.depth with hdpt
  set Γg := (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
    (mg K hr) with hΓg
  have habs : ∀ y : G.GrowRule s K hr, |Γg y - Γ y.1.1| ≤
      (1 - δ) ^ (K - (y.1.2 : ℕ) - dpt) * (a * Γ y.1.1) := by
    intro y
    obtain ⟨h1, h2⟩ := henv K hr y
    have ht := pow_nonneg h1δ (K - (y.1.2 : ℕ) - dpt)
    have hΓy := (hΓpos y.1.1).le
    have P1 : (1 - δ) ^ (K - (y.1.2 : ℕ) - dpt) * Γ y.1.1 ≤
        (1 - δ) ^ (K - (y.1.2 : ℕ) - dpt) * (a * Γ y.1.1) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΓy ha1) ht
    have P2 : (1 - δ) ^ (K - (y.1.2 : ℕ) - dpt) * (a - 1) * Γ y.1.1 ≤
        (1 - δ) ^ (K - (y.1.2 : ℕ) - dpt) * (a * Γ y.1.1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hΓy) ht
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hx := x.1.2.isLt
  by_cases hd : dpt + (x.1.2 : ℕ) < K
  · set ε := (1 - δ) ^ (K - (x.1.2 : ℕ) - 1 - dpt) with hε
    have hε0 : 0 ≤ ε := pow_nonneg h1δ _
    have hlt : (x.1.2 : ℕ) + 1 < K := succ_lt_of_sup_depth_add_lt s hprod hd
    set u := G.levelRead s hr Γg ((x.1.2 : ℕ) + 1) with hu
    have hu0 : ∀ S, 0 ≤ u S := levelRead_nonneg s hr
      (ChargedLfp.chargedLfp_nonneg (fun _ _ => (hγ _ _).le)
        fun _ _ => (h.isUnnormalizedShares s K hr _ _).le) _
    have hrow := sum_depthForgetProduction_chart_eq_of_sup_depth s hr hprod (γ := γ) x hd
      (h.eq_of_sup_depth K hr x hd) p
    have hPR : G.chart γ m x.1.1 p =
        m x.1.1 p * Γ x.1.1 / ((G.n x.1.1 : ℝ) * G.prodCharge γ Γ p) := by
      rw [chart_eq, pricingOutput_apply]
    have hn1 : (1 : ℝ) ≤ G.n x.1.1 := Nat.one_le_cast.2 (G.n_pos _)
    have hcΓ : γ x.1.1 p ≤ G.prodCharge γ Γ p :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (hΓpos S).le)
    have hcu : γ x.1.1 p ≤ G.prodCharge γ u p :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hu0 S))
    have hmp := hm.1 x.1.1 p
    have h₁ : |m x.1.1 p * G.levelRead s hr Γg (x.1.2 : ℕ) x.1.1 - m x.1.1 p * Γ x.1.1| ≤
        ε * (m x.1.1 p * (a * Γ x.1.1)) := by
      rw [← mul_sub, abs_mul, abs_of_pos hmp, levelRead_self, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((habs x).trans (mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (by linarith) (hΓpos _).le))) hmp.le
      exact pow_le_pow_of_le_one h1δ h1δ' (by omega)
    have hS : ∀ S, G.mult x.1.1 p S ≠ 0 → |u S - Γ S| ≤ ε * (a * Γ S) := by
      intro S hS
      have hmem := mem_reachSet_of_reachesIn hprod s
        ((reachesIn_of_mem_reachSet s hr x.2).step p hS) hlt (by omega)
      rw [hu, levelRead_of_mem s hr Γg hlt hmem]
      have h := habs ⟨_, hmem⟩
      have he : K - ((x.1.2 : ℕ) + 1) - dpt = K - (x.1.2 : ℕ) - 1 - dpt := by omega
      change |Γg ⟨_, hmem⟩ - Γ S| ≤ (1 - δ) ^ (K - ((x.1.2 : ℕ) + 1) - dpt) * (a * Γ S) at h
      rwa [he] at h
    have h₂ : |G.prodCharge γ u p - G.prodCharge γ Γ p| ≤
        ε * (a * ∑ S, (G.mult x.1.1 p S : ℝ) * Γ S) := by
      refine (abs_prodCharge_sub_prodCharge_le (e := fun S => ε * (a * Γ S)) p hS).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hrow, hPR]
    refine (abs_div_mul_sub_div_mul_le hn1 (hγ _ p) hcΓ hcu
      (mul_nonneg hmp.le (hΓpos _).le) h₁ h₂).trans ?_
    calc ε * (m x.1.1 p * (a * Γ x.1.1)) / γ x.1.1 p +
          m x.1.1 p * Γ x.1.1 *
            (ε * (a * ∑ S, (G.mult x.1.1 p S : ℝ) * Γ S) / (γ x.1.1 p * γ x.1.1 p))
        = ε * Cp x.1.1 p := by rw [hCp]; ring
      _ ≤ ε * C := mul_le_mul_of_nonneg_left (hCC _ p) hε0
      _ = C * ε := mul_comm _ _
  · have he : K - (x.1.2 : ℕ) - 1 - dpt = 0 := by omega
    rw [he, pow_zero, mul_one]
    have hrow : 0 ≤ (∑ q : (G.growGrammar s K hr).Production x,
        (if G.depthForgetProduction q.1 = p then
          (G.growGrammar s K hr).chart (G.growCharge s γ K hr) (mg K hr) x q
        else 0)) ∧ (∑ q : (G.growGrammar s K hr).Production x,
        (if G.depthForgetProduction q.1 = p then
          (G.growGrammar s K hr).chart (G.growCharge s γ K hr) (mg K hr) x q
        else 0)) ≤ 1 := by
      have hμ := h.isUnnormalizedShares s K hr
      have hA := growGrammar_isAdmissibleGrammar s hadm.activeCharge hr
      have hLg := UnnormalizedSharePricing.isProperLaw_pricingOutput hA.charge_pos hμ
        (isNonnegFixedPoint_chargedLfp_growGrammar s hadm hr hμ)
      have hq0 : ∀ q, 0 ≤ (G.growGrammar s K hr).chart (G.growCharge s γ K hr)
          (mg K hr) x q := hLg.1 x
      refine ⟨Finset.sum_nonneg fun q _ => ?_, ?_⟩
      · split_ifs
        · exact hq0 q
        · exact le_rfl
      · refine (Finset.sum_le_sum fun q _ => ?_).trans_eq (hLg.2 x)
        split_ifs
        · exact le_rfl
        · exact hq0 q
    have h0 := hP0 x.1.1 p
    have h1 := hP1 x.1.1 p
    rw [abs_le]
    exact ⟨by linarith [hrow.1, hrow.2], by linarith [hrow.1, hrow.2]⟩

open scoped Classical in
/-- **The geometric rate of the production probabilities**: on an admissible grammar there is
`C ≥ 0` such that, at every unrefused bound `K`, every kept copy `(R, d)` of the grow skeleton and
every production `p` of `R`, the probability the grow skeleton (at the copied charge and equal
shares) gives the copies of `p` at `(R, d)` lies within `C·(1 − υ_min)^(K − d − 1 − dpt)` of the
probability of `p` at `R` in `G` at equal shares, with `υ_min` the floor modulus of `G`'s charged
operator at its solved charges and `dpt` the largest productive depth of `G`. -/
theorem exists_rowRate_growGrammar (hadm : G.IsAdmissibleGrammar s γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
        (p : G.Production x.1.1),
      |(∑ q : (G.growGrammar s K hr).Production x,
          (if G.depthForgetProduction q.1 = p then
            (G.growGrammar s K hr).chart (G.growCharge s γ K hr)
              (G.growGrammar s K hr).equalShares x q
          else 0)) - G.chart γ G.equalShares x.1.1 p| ≤
        C * (1 - G.chargedFloorModulus γ G.equalShares (G.chargedLfp γ G.equalShares)) ^
          (K - (x.1.2 : ℕ) - 1 - Finset.univ.sup G.depth) :=
  exists_rowRate_of_isGrowShares s hadm isShareVector_equalShares (isGrowShares_equalShares s)

/-- **The envelope of the solved charges, indexed by depth and bound**: on an admissible grammar
there is `a ≥ 1` such that, at every bound `d + j + 1` above the largest productive depth `dpt`
(where the grow skeleton is not refused, `not_isGrowRefused_of_lt`) and every kept copy `(R, d)` of
the grow skeleton, the solved charge at the copied charge and equal shares lies within
`(1 − υ_min)^(j + 1 − dpt)·Γ̄(R)` below `Γ̄(R)` and `(1 − υ_min)^(j + 1 − dpt)·(a − 1)·Γ̄(R)` above
it, with `Γ̄` the solved charges of `G` at equal shares and `υ_min` the floor modulus of `G`'s
charged operator at equal shares and `Γ̄`. -/
theorem growGrammar_chargedLfp_envelope (hadm : G.IsAdmissibleGrammar s γ) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (R : V) (d j : ℕ),
     letI : NeZero (d + j + 1) := ⟨Nat.succ_ne_zero _⟩;
     ∀ (hK : Finset.univ.sup G.depth < d + j + 1)
     (h : (⟨R, (⟨d, Nat.lt_succ_of_le (Nat.le_add_right d j)⟩ : Fin (d + j + 1))⟩ :
           Σ _ : V, Fin (d + j + 1)) ∈
         G.growReachSet s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)),
     -((1 - G.chargedFloorModulus γ G.equalShares (G.chargedLfp γ G.equalShares)) ^
           (j + 1 - Finset.univ.sup G.depth) * G.chargedLfp γ G.equalShares R) ≤
         (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)).chargedLfp
             (G.growCharge s γ (d + j + 1) (not_isGrowRefused_of_lt s hadm hK))
             (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)).equalShares ⟨_, h⟩ -
               G.chargedLfp γ G.equalShares R ∧
       (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)).chargedLfp
             (G.growCharge s γ (d + j + 1) (not_isGrowRefused_of_lt s hadm hK))
             (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)).equalShares ⟨_, h⟩ -
               G.chargedLfp γ G.equalShares R ≤
         (1 - G.chargedFloorModulus γ G.equalShares (G.chargedLfp γ G.equalShares)) ^
           (j + 1 - Finset.univ.sup G.depth) * (a - 1)
               * G.chargedLfp γ G.equalShares R := by
  obtain ⟨a, ha1, henv⟩ := exists_envelope_chargedLfp_growGrammar s hadm
  refine ⟨a, ha1, fun R d j hK h => ?_⟩
  simpa only [show d + j + 1 - d = j + 1 by omega] using
    henv (d + j + 1) (not_isGrowRefused_of_lt s hadm hK) ⟨_, h⟩

open scoped Classical in
/-- **The rate of the production probabilities, indexed by depth and bound**: on an admissible
grammar there is `C ≥ 0` such that, at every bound `d + j + 1` above the largest productive depth
`dpt` (where the grow skeleton is not refused), every kept copy `(R, d)` of the grow skeleton and
every production `p` of `R`, the probability the grow skeleton at the copied charge and equal shares
gives the copies of `p` at `(R, d)` lies within `C·(1 − υ_min)^(j − dpt)` of the probability of `p`
at `R` in `G` at equal shares, with `υ_min` the floor modulus of `G`'s charged operator at equal
shares and its solved charges. -/
theorem growGrammar_rowRate (hadm : G.IsAdmissibleGrammar s γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : V) (p : G.Production R) (d j : ℕ),
     letI : NeZero (d + j + 1) := ⟨Nat.succ_ne_zero _⟩;
     ∀ (hK : Finset.univ.sup G.depth < d + j + 1)
     (h : (⟨R, (⟨d, Nat.lt_succ_of_le (Nat.le_add_right d j)⟩ : Fin (d + j + 1))⟩ :
           Σ _ : V, Fin (d + j + 1)) ∈
         G.growReachSet s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)),
     |(∑ q : (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)).Production
           ⟨_, h⟩,
         (if G.depthForgetProduction q.1 = p then
           (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)).chart
             (G.growCharge s γ (d + j + 1) (not_isGrowRefused_of_lt s hadm hK))
             (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_lt s hadm hK)).equalShares ⟨_, h⟩ q
         else 0)) - G.chart γ G.equalShares R p| ≤
       C * (1 - G.chargedFloorModulus γ G.equalShares (G.chargedLfp γ G.equalShares)) ^
         (j - Finset.univ.sup G.depth) := by
  obtain ⟨C, hC0, hrate⟩ := exists_rowRate_growGrammar s hadm
  refine ⟨C, hC0, fun R p d j hK h => ?_⟩
  simpa only [show d + j + 1 - d - 1 = j by omega] using
    hrate (d + j + 1) (not_isGrowRefused_of_lt s hadm hK) ⟨_, h⟩ p

end Envelope

end Skeleton

end PricedGrammars

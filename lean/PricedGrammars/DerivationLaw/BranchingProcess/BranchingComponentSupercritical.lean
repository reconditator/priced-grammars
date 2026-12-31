/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Skeleton.LinearCycleChoice

/-!
# A branching component carries a law whose component block is supercritical

Let `C` be a cyclic component of a skeleton with a branching rule: some production `z_b`
of some rule `S_b ∈ C` keeps two or more reference occurrences inside `C`. Then there is a
proper law, equal to any given proper law outside `C`, whose mean matrix has a component block on
`C` of spectral radius strictly above one.

The law puts the whole probability of a rule of `C` on one production: at `S_b` on `z_b`; at every
other rule of `C` on a stay whose in-component reference is strictly closer to `S_b` in the layers
toward `S_b` (`DiversityDivergence.reachLayer`). With `d` the layer index, `D` its largest value on
`C`, and `λ > 1` with `λ^(D+1) ≤ 2`, the vector `u = λ^(−d)` satisfies `λ·u ≤ M u` on `C`: one
step toward `S_b` gains a factor `λ`, and the two in-component occurrences at `S_b` gain
`2·λ^(−D) ≥ λ`.

## Main results

* `DiversityDivergence.exists_isProperLaw_one_lt_componentRadius` — on a cyclic component with a
  branching rule, for every proper law some proper law equal to it off the component has
  `1 < componentRadius (G.meanMatrix Q) C`.

## Modeling decisions

* **A law named by its rows, used as a direction only.** The law is concentrated (its rows on
  `C` are point masses), so it is neither strictly positive nor subcritical; it is a witness of
  supercriticality, not the output of a pricing, and nothing here reads shares off it.
* **The radius of the component block** is `Matrix.componentRadius`, the real spectral radius of the
  block
  of the mean matrix on `C`, zero-padded to the whole rule type.
* **Outside `C`** the law is the given one, so the statement composes with any law fixed there.

## Scope

Only existence and a strict lower bound `1 <` on the block radius; no value or rate is given.
The branching hypothesis is used once, at `S_b`: the two in-component occurrences of `z_b` are what
lifts the bound above one. No claim is made about the radius of the whole mean matrix.

## Tags

cyclic component, branching, supercritical, spectral radius, component block
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace DiversityDivergence

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **A branching cyclic component carries, under some proper law, a supercritical component
block.** If the cyclic component `C` of a skeleton has a rule whose component is branching, then for
every proper law `Q₀` some proper law `Q` agrees with `Q₀` at every rule outside `C` and its mean
matrix has a block on `C` of spectral radius greater than one. -/
theorem exists_isProperLaw_one_lt_componentRadius {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hbr : ∃ T ∈ C, Condensation.IsBranchingComponent G T)
    {Q₀ : G.ProdFun} (hQ₀ : G.IsProperLaw Q₀) :
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ (∀ S ∉ C, ∀ q : G.Production S, Q S q = Q₀ S q) ∧
      1 < Matrix.componentRadius (G.meanMatrix Q) C := by
  classical
  have hcomp : ∀ S ∈ C, Condensation.component G S = C := fun S hS =>
    CensusShape.component_eq_of_mem_cycComponents hC hS
  -- the branching rule and its branching production
  obtain ⟨T, hT, Sb, hSb, zb, hzb⟩ := hbr
  rw [hcomp T hT] at hSb
  have hzb2 : 2 ≤ ∑ U ∈ C, G.mult Sb zb U := by
    rw [Condensation.stayMult, hcomp Sb hSb] at hzb
    exact hzb
  have hex : ∀ S ∈ C, ∃ n, S ∈ reachLayer G C Sb n := fun S hS =>
    exists_mem_reachLayer G hC hSb hS
  set dist : V → ℕ := fun S => if h : S ∈ C then Nat.find (hex S h) else 0 with hdist
  -- a production at every rule: at `S_b` the branching one, elsewhere in `C` a step toward `S_b`
  have hchoice : ∀ S, ∃ p : G.Production S, S ∈ C → S ≠ Sb → ∃ S' ∈ C, G.mult S p S' ≠ 0 ∧
      dist S' < dist S := by
    intro S
    by_cases hS : S ∈ C
    · by_cases hSQ : S = Sb
      · subst hSQ
        exact ⟨zb, fun _ h => absurd rfl h⟩
      · have hspec := Nat.find_spec (hex S hS)
        obtain ⟨n, hn⟩ : ∃ n, Nat.find (hex S hS) = n + 1 := by
          rcases h : Nat.find (hex S hS) with _ | n
          · rw [h] at hspec
            change S ∈ ({Sb} : Finset V) at hspec
            exact absurd (Finset.mem_singleton.mp hspec) hSQ
          · exact ⟨n, rfl⟩
        rw [hn] at hspec
        have hmin : S ∉ reachLayer G C Sb n :=
          Nat.find_min (hex S hS) (by rw [hn]; exact Nat.lt_succ_self n)
        rcases (mem_reachLayer_succ G C Sb n S).mp hspec with h | ⟨-, S', hS', p, hp⟩
        · exact absurd h hmin
        · have hS'C : S' ∈ C := reachLayer_subset G hSb n hS'
          refine ⟨p, fun _ _ => ⟨S', hS'C, hp, ?_⟩⟩
          have : dist S' ≤ n := by
            simp only [hdist, hS'C, dite_true]
            exact Nat.find_le hS'
          have hdS : dist S = n + 1 := by simp only [hdist, hS, dite_true]; exact hn
          omega
    · have : Nonempty (G.Production S) := Fintype.card_pos_iff.mp (G.n_pos S)
      exact ⟨Classical.arbitrary _, fun h => absurd h hS⟩
  choose z hz using hchoice
  set w : ∀ S : V, G.Production S := fun S => if h : S = Sb then h ▸ zb else z S with hw
  have hwSb : w Sb = zb := by simp [hw]
  have hwne : ∀ S, S ≠ Sb → w S = z S := fun S h => by simp [hw, h]
  -- the concentrated law
  set Q : G.ProdFun := fun S q => if S ∈ C then (if q = w S then 1 else 0) else Q₀ S q
    with hQdef
  have hQprop : G.IsProperLaw Q := by
    refine ⟨fun S q => ?_, fun S => ?_⟩
    · simp only [hQdef]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact hQ₀.1 S q
    · by_cases hSC : S ∈ C
      · simp [hQdef, hSC]
      · simp only [hQdef, hSC, if_false]
        exact hQ₀.2 S
  have hM : ∀ R ∈ C, ∀ S, G.meanMatrix Q R S = G.mult R (w R) S := by
    intro R hR S
    simp [Skeleton.meanMatrix_apply, hQdef, hR, ite_mul]
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix Q i j :=
    G.meanMatrix_nonneg hQprop.1
  -- the depth bound and the gain per step
  set D := C.sup dist with hD
  have hdD : ∀ S ∈ C, dist S ≤ D := fun S hS => Finset.le_sup (f := dist) hS
  obtain ⟨l, hl2, hl1⟩ : ∃ l : ℝ, l ^ (D + 1) < 2 ∧ 1 < l := by
    have h1 : Tendsto (fun x : ℝ => x ^ (D + 1)) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_pow (D + 1)).tendsto (1 : ℝ)
    have h2 : ∀ᶠ x in 𝓝[>] (1 : ℝ), x ^ (D + 1) < 2 :=
      (h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).filter_mono
        nhdsWithin_le_nhds
    exact (h2.and self_mem_nhdsWithin).exists
  have hl0 : 0 < l := by linarith
  have hli0 : 0 < l⁻¹ := inv_pos.mpr hl0
  have hli1 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1.le
  set u : V → ℝ := fun S => l⁻¹ ^ dist S with hu
  have hupos : ∀ S, 0 < u S := fun S => pow_pos hli0 _
  have hule : ∀ S, u S ≤ 1 := fun S => pow_le_one₀ hli0.le hli1
  have hrow : ∀ R ∈ C, l * u R ≤ ∑ S ∈ C, G.meanMatrix Q R S * u S := by
    intro R hR
    have hsum : ∑ S ∈ C, G.meanMatrix Q R S * u S = ∑ S ∈ C, (G.mult R (w R) S : ℝ) * u S :=
      Finset.sum_congr rfl fun S _ => by rw [hM R hR S]
    rw [hsum]
    by_cases hRb : R = Sb
    · subst hRb
      rw [hwSb]
      have hlow : ∑ S ∈ C, (G.mult R zb S : ℝ) * l⁻¹ ^ D ≤ ∑ S ∈ C, (G.mult R zb S : ℝ) * u S :=
        Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hli0.le hli1 (hdD S hS)) (Nat.cast_nonneg _)
      rw [← Finset.sum_mul] at hlow
      have h2 : (2 : ℝ) ≤ ∑ S ∈ C, (G.mult R zb S : ℝ) := by exact_mod_cast hzb2
      have hlD : l ≤ 2 * l⁻¹ ^ D := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hl0 D), ← pow_succ']
        exact hl2.le
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hli0.le D)
      nlinarith [hule R, hupos R]
    · obtain ⟨S', hS', hm, hlt⟩ := hz R hR hRb
      rw [hwne R hRb]
      have hm1 : (1 : ℝ) ≤ G.mult R (z R) S' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hsingle : (G.mult R (z R) S' : ℝ) * u S' ≤ ∑ S ∈ C, (G.mult R (z R) S : ℝ) * u S :=
        Finset.single_le_sum (f := fun S => (G.mult R (z R) S : ℝ) * u S)
          (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hupos S).le) hS'
      obtain ⟨k, hk⟩ : ∃ k, dist R = k + 1 := ⟨dist R - 1, by omega⟩
      have hstep : l * u R ≤ u S' := by
        have e : l * u R = l⁻¹ ^ k := by
          simp only [hu, hk, pow_succ]
          field_simp
        rw [e]
        exact pow_le_pow_of_le_one hli0.le hli1 (by omega)
      nlinarith [hupos S']
  obtain ⟨c₀, hc₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC
  refine ⟨Q, hQprop, fun S hS q => by simp [hQdef, hS], ?_⟩
  exact hl1.trans_le (Matrix.le_componentRadius_of_le_sum_comp hMnn ⟨c₀, hc₀⟩
    (fun T _ => hupos T) hl0.le hrow)

end DiversityDivergence

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.TailVectorFamily

/-!
# The constants of the depth tail, by recursion on the critical height

Let `Q` be a proper law whose derivations all finish. At a rule `R` of critical height `k + 1` the
mass of the derivations with a node at depth `n` is asymptotic to `κ^(k)_R n ^ (-2 ^ (-k))`, `κ^(k)`
the tail vector at critical height `k + 1` (`IsTailVector`). This module computes these vectors from
the grammar. For a critical class `C` let `u^C`, `v^C` be the Perron vectors of its block and
`B_C = ½ ⟨u^C, 𝔉_Q″(𝟙)[v^C, v^C]⟩` its constant. Then

* on a critical class `C` of height one, `κ^(0) = v^C / B_C`;
* on a critical class `C` of height `k + 2`, `κ^(k+1) = √(⟨u^C, M_Q κ^(k)⟩ / B_C) v^C`, where
  `M_Q κ^(k)` reads, at the rules of `C`, only the references that leave `C`;
* at a rule of critical height `k + 1` in no critical class, `κ^(k) = M_Q κ^(k)`;
* `κ^(k)` vanishes at every rule whose critical height is not `k + 1`.

These equations have one solution, the family of the tail vectors.

## Main results

* `IsClassPerronPair.isBranchingPerronPair` — the Perron vectors of a critical class with a
  production that has two references into it.
* `DepthTail.forall_isTailVector_iff_recursion` — for a probabilistic system of spectral radius at
  most one whose critical classes all have such a production: a family of vectors is the family of
  the tail vectors exactly when it satisfies the four equations.
* `forall_isTailVector_iff_recursion` — the same on a grammar, at a proper law whose derivations
  all finish.
* `existsUnique_tailVector_recursion` — on a grammar, the four equations have exactly one solution.
* `mulVec_tailVector_eq_sum_notMem` — on a critical class whose height is not `k + 1` the sum
  `(M_Q κ^(k))_R` runs over the references that leave the class.
* `isTailVector_zero_iff_isDepthTailVector` — at a proper law whose mean matrix has spectral radius
  one, with a production with two references of positive probability into the class on every
  critical class, where no critical class reaches another, the tail vector at critical height one is
  the depth-tail vector `DepthTail.IsDepthTailVector`.

## Modeling decisions

* The Perron vectors are given as a family `u`, `v` indexed by the sets of rules, used at the
  critical classes only (`DepthTail.IsClassPerronPair`); they exist
  (`exists_isPerronFamily`). The products `u^C ⬝ᵥ _` and the constant `B_C` are read in the
  normalisation `u^C ⬝ᵥ v^C = 1`; the right-hand sides do not change when `u^C` is multiplied and
  `v^C` divided by one number, since they equal the tail vectors for every choice.
* The critical height is `DepthTail.ruleHeight` of the mean matrix; it is constant on a critical
  class.

## Scope

* Finite skeletons and proper laws whose derivations all finish. The equation at the rules in no
  critical class is a linear system; its solution is not written in closed form here.

## Tags

critical branching, depth tail, tail vector, critical height, Perron vectors, recursion
-/

@[expose] public section

open Filter PricedGrammars.DepthTail
open scoped Topology Matrix

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

open scoped Classical in
/-- The Perron vectors of a critical class that has a production with two references into the class
make up the Perron data of a branching class (`IsBranchingPerronPair`). -/
theorem IsClassPerronPair.isBranchingPerronPair {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hbr : ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {u v : V → ℝ} (huv : IsClassPerronPair F.meanMatrix C u v) : IsBranchingPerronPair F C u v := by
  refine ⟨?_, huv, hbr⟩
  have := isIrreducible_restrict F C hC.1
  rwa [restrictSystem_meanMatrix] at this

/-- **Two vectors harmonic off the critical classes and equal elsewhere are equal**: `N` is a set of
rules that meets no critical class, both vectors are fixed by the mean matrix at the rules of `N`,
and they agree off `N`. Here the spectral radius of the mean matrix is at most one. -/
theorem eq_of_mulVec_apply_eq (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    {N : Set V} (hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) {b b' : V → ℝ}
    (hb : ∀ R ∈ N, (F.meanMatrix *ᵥ b) R = b R) (hb' : ∀ R ∈ N, (F.meanMatrix *ᵥ b') R = b' R)
    (hout : ∀ S, S ∉ N → b S = b' S) : b = b' := by
  have key : ∀ a a' : V → ℝ, (∀ R ∈ N, (F.meanMatrix *ᵥ a) R = a R) →
      (∀ R ∈ N, (F.meanMatrix *ᵥ a') R = a' R) → (∀ S, S ∉ N → a S = a' S) →
      ∀ S, a S ≤ a' S := fun a a' h h' ho S => by
    have := nonpos_of_le_mulVec_off_critical hrad hN (d := a - a') (fun R hR => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, h R hR, h' R hR])
      (fun T hT => by rw [Pi.sub_apply, ho T hT, sub_self]) S
    rwa [Pi.sub_apply, sub_nonpos] at this
  exact funext fun S => le_antisymm (key b b' hb hb' hout S)
    (key b' b hb' hb (fun T hT => (hout T hT).symm) S)

open scoped Classical in
/-- **The tail vector at critical height one on a critical class of height one**: `κ = v / B` with
`B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩`. Here the system is probabilistic, of spectral radius at most one, and `u`,
`v` are the Perron pair of the class, which has a production with two references into it. -/
theorem IsTailVector.zero_eq_div_classConstant (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) {κ : V → ℝ}
    (hκ : IsTailVector F 0 κ) {C : Set V} {u v : V → ℝ} (hC : IsCriticalClass F.meanMatrix C)
    (hCC : IsBranchingPerronPair F C u v) (htop : ∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) {R : V}
    (hR : R ∈ C) : κ R = v R / classConstant F u v := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨K, r, hK, hr0, hr1, hgeo⟩ := exists_one_sub_iterate_le_geometric hF hrad
  obtain ⟨hirr, hum, hvm, huv, hB⟩ := hCC.restrictSystem
  have h := tendsto_class_of_below F C hF hirr (fun R => hCC.left_pos R R.2)
    (fun R => hCC.right_pos R R.2) hum hvm huv (exists_two_le_restrict F _ hCC.exists_two_le)
    hK hr0 hr1 (fun n R S hS hM => hgeo n S (by
      have := ruleHeight_lt_of_exit hMnn hC R.2 hS
        (Matrix.reachable_of_apply_pos (lt_of_le_of_ne (hMnn _ _) (Ne.symm hM)))
      have := htop R R.2
      omega))
  rw [dot_hessianOne_restrict F _ hCC.left_eq_zero hCC.right_eq_zero] at h
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F.evalReal^[n] 0 R)) atTop
      (𝓝 ((u ⬝ᵥ F.hessianOne v / 2)⁻¹ * v R)) := tendsto_pi_nhds.1 h ⟨R, hR⟩
  have h2 := hκ.tendsto_rpow_mul (R := R) (by simpa using htop R hR)
  simp only [pow_zero, Real.rpow_one] at h2
  exact (tendsto_nhds_unique h2 h1).trans (div_eq_inv_mul _ _).symm

/-- The critical height of a nonnegative matrix is constant on a critical class. -/
theorem ruleHeight_eq_of_mem {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (hC : IsCriticalClass M C) {c c' : V} (hc : c ∈ C) (hc' : c' ∈ C) :
    ruleHeight M c = ruleHeight M c' :=
  le_antisymm (ruleHeight_le_of_reachable hM (hC.1.connected c' hc' c hc))
    (ruleHeight_le_of_reachable hM (hC.1.connected c hc c' hc'))

open scoped Classical in
/-- **The tail vectors by recursion on the critical height.** Let the system be probabilistic, of
spectral radius at most one, with a production with two references into the class on every critical
class, and let `u C`, `v C` be the Perron vectors of the critical classes and
`B_C = ½ ⟨u^C, 𝔉″(𝟙)[v^C, v^C]⟩`. A family of vectors `T` is the family of the tail vectors exactly
when
* `T k` vanishes at every rule whose critical height is not `k + 1`;
* `T 0 = v^C / B_C` on every critical class `C` of height one;
* `T (k + 1) = √(⟨u^C, M T_k⟩ / B_C) v^C` on every critical class `C` of height `k + 2`;
* `T k = M T_k` at every rule of critical height `k + 1` that lies in no critical class. -/
theorem forall_isTailVector_iff_recursion (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    (T : ℕ → V → ℝ) :
    (∀ k, IsTailVector F k (T k)) ↔
      (∀ k R, ruleHeight F.meanMatrix R ≠ k + 1 → T k R = 0) ∧
      (∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
        ∀ R ∈ C, T 0 R = v C R / classConstant F (u C) (v C)) ∧
      (∀ k C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = k + 2) →
        ∀ R ∈ C, T (k + 1) R =
          Real.sqrt (u C ⬝ᵥ (F.meanMatrix *ᵥ T k) / classConstant F (u C) (v C)) * v C R) ∧
      (∀ k R, ruleHeight F.meanMatrix R = k + 1 →
        (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ T k) R = T k R) := by
  have hcc := fun C hC => IsClassPerronPair.isBranchingPerronPair hC (hBR C hC) (huv C hC)
  -- the tail vectors satisfy the equations
  have hmp : ∀ T : ℕ → V → ℝ, (∀ k, IsTailVector F k (T k)) →
      (∀ k R, ruleHeight F.meanMatrix R ≠ k + 1 → T k R = 0) ∧
      (∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
        ∀ R ∈ C, T 0 R = v C R / classConstant F (u C) (v C)) ∧
      (∀ k C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = k + 2) →
        ∀ R ∈ C, T (k + 1) R =
          Real.sqrt (u C ⬝ᵥ (F.meanMatrix *ᵥ T k) / classConstant F (u C) (v C)) * v C R) ∧
      (∀ k R, ruleHeight F.meanMatrix R = k + 1 →
        (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) →
          (F.meanMatrix *ᵥ T k) R = T k R) := by
    intro T hT
    obtain ⟨T', hT'⟩ := exists_isTailVectorFamily hF hrad hBR
    obtain rfl : T = T' := funext fun k => (hT k).unique (hT'.isTailVector k)
    exact ⟨fun k R hR => le_antisymm (not_lt.1 fun h => hR (((hT k).pos_iff_ruleHeight_eq R).1 h))
        ((hT k).nonneg R),
      fun C hC hh R hR => IsTailVector.zero_eq_div_classConstant hF hrad (hT 0) hC (hcc C hC)
        (fun c hc => (hh c hc).le) hR,
      fun k C hC hh R hR => hT'.crit k C _ _ hC (hcc C hC)
        (fun c hc => ⟨(hh c hc).ge, (hh c hc).le⟩) R hR,
      fun k R hR _ => (hT k).mulVec_apply hF hR.le⟩
  refine ⟨hmp T, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  -- one solution: compare with the tail vectors, level by level
  obtain ⟨T', hT'⟩ := exists_isTailVectorFamily hF hrad hBR
  obtain ⟨h1', h2', h3', h4'⟩ := hmp T' hT'.isTailVector
  have hstep : ∀ k, (∀ C, IsCriticalClass F.meanMatrix C →
      (∀ c ∈ C, ruleHeight F.meanMatrix c = k + 1) → ∀ R ∈ C, T k R = T' k R) → T k = T' k := by
    intro k hclass
    refine eq_of_mulVec_apply_eq hrad (N := {R | ruleHeight F.meanMatrix R = k + 1 ∧
      ∀ C, IsCriticalClass F.meanMatrix C → R ∉ C}) (fun C hC c hc hcN => hcN.2 C hC hc)
      (fun R hR => h4 k R hR.1 hR.2) (fun R hR => h4' k R hR.1 hR.2) fun S hS => ?_
    by_cases hSk : ruleHeight F.meanMatrix S = k + 1
    · obtain ⟨C, hC, hSC⟩ : ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
        by_contra hcon
        exact hS ⟨hSk, fun C hC hSC => hcon ⟨C, hC, hSC⟩⟩
      exact hclass C hC (fun c hc =>
        (ruleHeight_eq_of_mem F.meanMatrix_nonneg hC hc hSC).trans hSk) S hSC
    · rw [h1 k S hSk, h1' k S hSk]
  have hall : ∀ k, T k = T' k := by
    intro k
    induction k with
    | zero => exact hstep 0 fun C hC hh R hR => by rw [h2 C hC hh R hR, h2' C hC hh R hR]
    | succ k ih =>
      exact hstep (k + 1) fun C hC hh R hR => by rw [h3 k C hC hh R hR, h3' k C hC hh R hR, ih]
  exact fun k => hall k ▸ hT'.isTailVector k

end

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The constants of the depth tail, by recursion on the grammar.** `Q` is a proper law whose
derivations all finish; `u C`, `v C` are the Perron vectors of the block of a critical class `C` of
`M_Q` and `B_C` its constant. A family of vectors `κ^(k)` is the family of the tail vectors
(`κ^(k)_R` the limit of `n ^ (2 ^ (-k)) Q_R(a node at depth n)` at critical height at most `k + 1`,
zero above) exactly when
* `κ^(k)` vanishes at every rule whose critical height is not `k + 1`;
* `κ^(0) = v^C / B_C` on every critical class `C` of height one;
* `κ^(k+1) = √(⟨u^C, M_Q κ^(k)⟩ / B_C) v^C` on every critical class `C` of height `k + 2`;
* `κ^(k) = M_Q κ^(k)` at every rule of critical height `k + 1` that lies in no critical class. -/
theorem forall_isTailVector_iff_recursion {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) (κ : ℕ → V → ℝ) :
    (∀ k, IsTailVector (G.offspringSystem Q hQ.1) k (κ k)) ↔
      (∀ k R, ruleHeight (G.meanMatrix Q) R ≠ k + 1 → κ k R = 0) ∧
      (∀ C, IsCriticalClass (G.meanMatrix Q) C → (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
        ∀ R ∈ C, κ 0 R = v C R / classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) ∧
      (∀ k C, IsCriticalClass (G.meanMatrix Q) C →
        (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = k + 2) → ∀ R ∈ C, κ (k + 1) R =
          Real.sqrt (u C ⬝ᵥ (G.meanMatrix Q *ᵥ κ k) /
            classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) * v C R) ∧
      (∀ k R, ruleHeight (G.meanMatrix Q) R = k + 1 →
        (∀ C, IsCriticalClass (G.meanMatrix Q) C → R ∉ C) → (G.meanMatrix Q *ᵥ κ k) R = κ k R) :=
  DepthTail.forall_isTailVector_iff_recursion (isProbabilistic_offspringSystem hQ)
    (radius_le_one_and_branching_of_finish Q hQ hcons).1
      (radius_le_one_and_branching_of_finish Q hQ hcons).2 huv κ

/-- **The recursion has exactly one solution**: at a proper law whose derivations all finish there
is one family of vectors that satisfies the four equations of `forall_isTailVector_iff_recursion`,
and it is the family of the tail vectors. -/
theorem existsUnique_tailVector_recursion {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) :
    ∃! κ : ℕ → V → ℝ,
      (∀ k R, ruleHeight (G.meanMatrix Q) R ≠ k + 1 → κ k R = 0) ∧
      (∀ C, IsCriticalClass (G.meanMatrix Q) C → (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
        ∀ R ∈ C, κ 0 R = v C R / classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) ∧
      (∀ k C, IsCriticalClass (G.meanMatrix Q) C →
        (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = k + 2) → ∀ R ∈ C, κ (k + 1) R =
          Real.sqrt (u C ⬝ᵥ (G.meanMatrix Q *ᵥ κ k) /
            classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) * v C R) ∧
      (∀ k R, ruleHeight (G.meanMatrix Q) R = k + 1 →
        (∀ C, IsCriticalClass (G.meanMatrix Q) C → R ∉ C) →
          (G.meanMatrix Q *ᵥ κ k) R = κ k R) := by
  choose κ hκ _ _ using exists_isTailVector_of_finish Q hQ hcons
  exact ⟨κ, (forall_isTailVector_iff_recursion hQ hcons huv κ).1 hκ, fun κ' h' =>
    funext fun k => ((forall_isTailVector_iff_recursion hQ hcons huv κ').2 h' k).unique (hκ k)⟩

open scoped Classical in
/-- **The sum of the recursion reads the references that leave the class.** On a set `C` of rules
none of whose rules has critical height `k + 1`, the tail vector at critical height `k + 1`
vanishes, so `(M_Q κ)_R = Σ_{S ∉ C} M_Q(R, S) κ_S`: the sum runs over the references that leave `C`.
Here `Q` is a proper law.
-/
theorem mulVec_tailVector_eq_sum_notMem {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {C : Set V}
    (hh : ∀ c ∈ C, ruleHeight (G.meanMatrix Q) c ≠ k + 1) (R : V) :
    (G.meanMatrix Q *ᵥ κ) R = ∑ S, if S ∈ C then 0 else G.meanMatrix Q R S * κ S := by
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · have h0 : κ S = 0 := le_antisymm
      (not_lt.1 fun h => hh S hS ((hκ.pos_iff_ruleHeight_eq S).1 h)) (hκ.nonneg S)
    rw [h0, mul_zero]
  · rfl

open scoped Classical in
/-- **At critical height one the recursion gives the depth-tail vector.** `Q` is a proper law whose
mean matrix has spectral radius one, no critical class reaches another, every critical class has a
production of positive probability with two references into the class, and `u C`, `v C` are the
Perron vectors of a critical class `C` and `B_C` its constant. Then the tail vectors at critical
height one are exactly the depth-tail vectors: `κ = M_Q κ`, `κ = v^C / B_C` on every critical class
and `κ = 0` at the rules that reach none. -/
theorem isTailVector_zero_iff_isDepthTailVector {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    (hBR : ∀ C, IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C,
      ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) (κ : V → ℝ) :
    IsTailVector (G.offspringSystem Q hQ.1) 0 κ ↔
      IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ := by
  have hF : ReducibleCritical (G.offspringSystem Q hQ.1) :=
    ⟨isProbabilistic_offspringSystem hQ, hrad, hNC, hBR⟩
  obtain ⟨κ₀, hκ₀⟩ := exists_isTailVector hF.probabilistic hF.radius.le hF.branching 0
  have key : ∀ κ', IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ' → κ' = κ₀ := fun κ' h' =>
    funext fun R => by
      have h1 := tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_reducible hF huv h') R
      have h2 := hκ₀.tendsto_rpow_mul (R := R)
        (ruleHeight_le_one_of_forall_not_reachable (G.offspringSystem Q hQ.1).meanMatrix_nonneg hNC
            R)
      simp only [pow_zero, Real.rpow_one] at h2
      exact tendsto_nhds_unique h1 h2
  obtain ⟨-, κ₁, hκ₁, -⟩ := exists_isDepthTailVector hF huv
  refine ⟨fun h => ?_, fun h => key κ h ▸ hκ₀⟩
  rw [h.unique hκ₀, ← key κ₁ hκ₁]
  exact hκ₁

end PricedGrammars.Skeleton

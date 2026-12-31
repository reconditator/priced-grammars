/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalChainDepthMass
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationMixture
import PricedGrammars.DerivationLaw.DepthTail.CriticalHeightChains
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.TailVectorFamily
import PricedGrammars.DerivationLaw.DepthTail.TailVectorRecursion
import PricedGrammars.DerivationLaw.DepthTail.TransformRecursionAnyLaw

/-!
# The tail vectors read on the grammar

The tail vector at critical height `k + 1` carries the constants of the depth tail. This module
reads it on the productions of a grammar: which limit each of its entries is, at a law whose
derivations all finish; at every proper law, two equations of its recursion that are usually
read at a law whose derivations finish; and its value at a one-rule class above another.

## Main results

* `PricedGrammars.Skeleton.radius_le_one_and_two_references_of_finish` — a law whose derivations
  all finish has a mean matrix of radius at most one, and every critical class has a production of
  positive probability with two references into it.
* `PricedGrammars.Skeleton.depthMass_of_isTailVector` — at a law whose derivations all finish the
  entry of a tail vector at a rule of its critical height is positive and the limit of the scaled
  depth tail; at every other rule it is zero.
* `PricedGrammars.Skeleton.mulVec_eq_sum_notMem_of_criticalHeight` — at every proper law where no
  rule of a set `C` has critical height `k + 1`, the sum in the recursion at that height runs over
  the references that leave `C`.
* `PricedGrammars.Skeleton.isTailVector_zero_iff_isDepthTailVector_of_finish` and
  `PricedGrammars.Skeleton.isTailVector_finishingSystem_zero_iff_isDepthTailVector` — where no
  critical class reaches another, the tail vector at critical height one is the depth-tail vector,
  at a law whose derivations all finish and at every proper law.
* `PricedGrammars.Skeleton.criticalHeight_eq_two_of_chain_two` — a one-rule critical class above
  another has critical height two, and the constant of the depth tail there is the square root of
  the ratio that the chain of two rules gives.
* `PricedGrammars.Skeleton.ruleHeight_eq_two_of_chain_two` — the same where every derivation
  finishes, on the mean matrix and the system of the law itself.

## Modeling decisions

* The index of a tail vector is its critical height less one.
* At a law some of whose derivations do not finish the tail vectors are those of the law of the
  finite derivations, `finishingSystem`, and the classes are those that finish surely,
  `IsFinishingCriticalClass`.

## Scope

* Finite skeletons. The last two results are about classes of one rule.

## Tags

depth tail, critical height, critical class, recursion
-/

@[expose] public section

open Filter Topology Matrix PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

open scoped Classical in
/-- **A proper law whose derivations all finish** has a mean matrix of spectral radius at most one,
and every critical class has a production of positive probability with two references into the
class. -/
theorem radius_le_one_and_two_references_of_finish (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) :
    (G.meanMatrix Q).realRadius ≤ 1 ∧
      ∀ C, IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C, ∃ p : G.Production R,
        0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0 :=
  ⟨(Matrix.realRadius_le_one_iff _).2 (radius_le_one_and_branching_of_finish Q hQ hcons).1,
    (radius_le_one_and_branching_of_finish Q hQ hcons).2⟩

/-- **The entries of a tail vector**, at a proper law whose derivations all finish: at a rule of
critical height `k + 1` the entry is positive, and it is the limit of `n ^ (2 ^ (-k))` times the
probability of a node at depth `n`; at every other rule it is zero. -/
theorem depthMass_of_isTailVector (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) (R : V) :
    (ruleHeight (G.meanMatrix Q) R = k + 1 → 0 < κ R ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop (𝓝 (κ R))) ∧
    (ruleHeight (G.meanMatrix Q) R ≠ k + 1 → κ R = 0) := by
  obtain ⟨κ', hκ', -, hlim⟩ := exists_isTailVector_of_finish Q hQ hcons k
  obtain rfl := hκ.unique hκ'
  exact ⟨fun h => ⟨(hκ.pos_iff_ruleHeight_eq R).2 h, hlim R h.le⟩, fun h =>
    le_antisymm (not_lt.1 fun h0 => h ((hκ.pos_iff_ruleHeight_eq R).1 h0)) (hκ.nonneg R)⟩

open scoped Classical in
/-- **The sum of the recursion reads the references that leave the class, at every proper law.** On
a set `C` none of whose rules has critical height `k + 1`, the tail vector at critical height `k +
1` of the law of the finite derivations vanishes, so `(M_Q κ)_R` is the sum over the references that
leave `C`. -/
theorem mulVec_eq_sum_notMem_of_criticalHeight (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {C : Set V}
    (hh : ∀ c ∈ C, G.criticalHeight Q c ≠ k + 1) (R : V) :
    (G.meanMatrix Q *ᵥ κ) R = ∑ S, if S ∈ C then 0 else G.meanMatrix Q R S * κ S := by
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · have h0 : κ S = 0 := le_antisymm (not_lt.1 fun h =>
      hh S hS ((pos_iff_criticalHeight_of_isTailVector hQ hκ S).1 h)) (hκ.nonneg S)
    rw [h0, mul_zero]
  · rfl

/-- **The tail vector at critical height one is the depth-tail vector**, at a proper law whose
derivations all finish and under which no critical class reaches another. Where there is no critical
class both are zero. Here the depth-tail vector is read with the Perron vectors of the critical
classes. -/
theorem isTailVector_zero_iff_isDepthTailVector_of_finish (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    (hNC : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) (κ : V → ℝ) :
    IsTailVector (G.offspringSystem Q hQ.1) 0 κ ↔
      IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ := by
  by_cases hex : ∃ C, IsCriticalClass (G.meanMatrix Q) C
  · exact isTailVector_zero_iff_isDepthTailVector hQ
      (reducibleCritical_of_finish hQ hcons hNC hex).radius hNC
      (radius_le_one_and_two_references_of_finish hQ hcons).2 huv κ
  · have hM : (G.offspringSystem Q hQ.1).meanMatrix = G.meanMatrix Q :=
      meanMatrix_offspringSystem Q hQ.1
    have h0 : ∀ R, ruleHeight (G.meanMatrix Q) R = 0 := fun R =>
      ruleHeight_eq_zero_of_forall_not_reachesClass fun C hC => absurd ⟨C, hC⟩ hex
    have key : IsTailVector (G.offspringSystem Q hQ.1) 0 κ ↔ κ = 0 := by
      obtain ⟨κ', hκ', hpos, -⟩ := exists_isTailVector_of_finish Q hQ hcons 0
      have h1 : κ' = 0 := funext fun R => le_antisymm (not_lt.1 fun h => by
        have h2 := (hpos R).1 h
        rw [h0 R] at h2
        omega) (hκ'.nonneg R)
      exact ⟨fun h => (h.unique hκ').trans h1, fun h => by rw [h, ← h1]; exact hκ'⟩
    rw [key]
    refine ⟨fun h => ?_, fun h => funext fun R => h.zero_off R fun C hC => ?_⟩
    · subst h
      exact ⟨Matrix.mulVec_zero _, fun _ => le_rfl, fun _ _ => rfl,
        fun C hC => absurd ⟨C, hM ▸ hC⟩ hex⟩
    · exact absurd ⟨C, hM ▸ hC⟩ hex

/-- **At critical height one the tail vector is the depth-tail vector at every proper law** under
which none of the critical classes that finish surely reaches another. Both vectors are read on the
law of the finite derivations, with the Perron vectors of the classes of `Q`. -/
theorem isTailVector_finishingSystem_zero_iff_isDepthTailVector (hQ : G.IsProperLaw Q)
    (hNC : ∀ C C', G.IsFinishingCriticalClass Q C → G.IsFinishingCriticalClass Q C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (κ : V → ℝ) :
    IsTailVector (G.finishingSystem Q hQ) 0 κ ↔
      IsDepthTailVector (G.finishingSystem Q hQ) u v κ := by
  have hM : G.withStop.meanMatrix (G.finishingLaw Q) = G.meanMatrix (G.extinctionDualRows Q) :=
    meanMatrix_finishingLaw Q
  have hcl : ∀ C, IsCriticalClass (G.withStop.meanMatrix (G.finishingLaw Q)) C ↔
      G.IsFinishingCriticalClass Q C := fun C => by rw [hM, isCriticalClass_extinctionDualRows_iff
          hQ]
  refine isTailVector_zero_iff_isDepthTailVector_of_finish (G := G.withStop)
    (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
    (fun C C' hC hC' hne c hc c' hc' => ?_) (fun C hC => ?_) κ
  · have h1 := (hcl C).1 hC
    rw [hM, reachable_extinctionDualRows_iff_of_eq_one hQ (h1.2 c hc)]
    exact hNC C C' h1 ((hcl C').1 hC') hne c hc c' hc'
  · rw [hM]
    exact isClassPerronPair_extinctionDualRows hQ ((hcl C).1 hC) (huv C ((hcl C).1 hC))

/-- **The order of a sequence fixes the critical height.** Let `√n m_n → c > 0`. If `m_n ≤ K r ^ n`
with `r < 1` when `h = 0`, and `n ^ (2 ^ (-k)) m_n → L > 0` when `h = k + 1`, then `h = 2` and `L =
c`. -/
theorem height_eq_two_of_tendsto_sqrt_mul {m : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {h : ℕ}
    (hd : Tendsto (fun n : ℕ => Real.sqrt n * m n) atTop (𝓝 c))
    (h0 : h = 0 → ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧ ∀ n, m n ≤ K * r ^ n)
    {L : ℝ} (hL : 0 < L)
    (hk : ∀ k, h = k + 1 → Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) * m n) atTop (𝓝 L)) :
    h = 2 ∧ L = c := by
  have hsq : ∀ n : ℕ, Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := fun n => Real.sqrt_eq_rpow _
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases h with _ | k
  · obtain ⟨K, r, hK, hr, hr1, hb⟩ := h0 rfl
    exfalso
    have h1 : Tendsto (fun n : ℕ => K * ((n : ℝ) ^ 1 * r ^ n)) atTop (𝓝 (K * 0)) :=
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le hr1).const_mul K
    have h2 : c ≤ K * 0 := le_of_tendsto_of_tendsto hd h1 (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : Real.sqrt n ≤ n := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
      calc Real.sqrt n * m n ≤ Real.sqrt n * (K * r ^ n) :=
            mul_le_mul_of_nonneg_left (hb n) (Real.sqrt_nonneg _)
        _ ≤ n * (K * r ^ n) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = K * ((n : ℝ) ^ 1 * r ^ n) := by ring)
    linarith
  · have hk' := hk k rfl
    rcases lt_trichotomy k 1 with h1 | h1 | h1
    · obtain rfl : k = 0 := by omega
      exfalso
      have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((n : ℝ) ^ ((1 / 2 : ℝ) ^ 0) * m n)) atTop (𝓝 (0 * L)) :=
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hcast).mul hk'
      have h4 := tendsto_nhds_unique (hd.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [hsq, ← mul_assoc, ← Real.rpow_add hn']
        norm_num)) h3
      linarith
    · subst h1
      refine ⟨rfl, tendsto_nhds_unique hk' (hd.congr fun n => ?_)⟩
      rw [hsq, pow_one]
    · exfalso
      have he : (1 / 2 : ℝ) ^ k < 1 / 2 := by
        simpa using pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h1
      have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 - (1 / 2 : ℝ) ^ k)) *
          (Real.sqrt n * m n)) atTop (𝓝 (0 * c)) :=
        ((tendsto_rpow_neg_atTop
          (by linarith : (0 : ℝ) < 1 / 2 - (1 / 2 : ℝ) ^ k)).comp hcast).mul hd
      have h4 := tendsto_nhds_unique (hk'.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [hsq, ← mul_assoc, ← Real.rpow_add hn']
        congr 2
        ring)) h3
      linarith

/-- **A rule above another critical rule has critical height two.** At a proper law let the
productions of positive probability of `C` reference only `C` and those of `A` only `A` and `C`,
`M_Q(A, A) = M_Q(C, C) = 1`, `β = M_Q(A, C) > 0` and `B_A`, `B_C > 0`, where
`B_A = ½ 𝔉_Q″(𝟙)[e_A, e_A]_A` and `B_C` likewise, as in `chain_two_critical_depthMass`. Then `A` has
critical height two, and the constant of the depth tail there, `q_A κ_A` with `κ` the tail vector at
critical height two of the system of the finite derivations and `q_A` the finishing probability of
`A`, is `√(β / (B_A B_C))`. Nothing is asked of the other rules. -/
theorem criticalHeight_eq_two_of_chain_two (hQ : G.IsProperLaw Q) {A C : V} (hAC : A ≠ C)
    (hA : ∀ k, 0 < (G.offspringSystem Q hQ.1).coeff A k → ∀ S, S ≠ A → S ≠ C →
      (G.offspringSystem Q hQ.1).exponent A k S = 0)
    (hC : ∀ k, 0 < (G.offspringSystem Q hQ.1).coeff C k → ∀ S, S ≠ C →
      (G.offspringSystem Q hQ.1).exponent C k S = 0)
    (hAA : (G.offspringSystem Q hQ.1).meanMatrix A A = 1)
    (hCC : (G.offspringSystem Q hQ.1).meanMatrix C C = 1)
    (hBA : 0 < (G.offspringSystem Q hQ.1).hessianOne (Pi.single A 1) A / 2)
    (hBC : 0 < (G.offspringSystem Q hQ.1).hessianOne (Pi.single C 1) C / 2)
    (hβ : 0 < (G.offspringSystem Q hQ.1).meanMatrix A C) :
    G.criticalHeight Q A = 2 ∧ ∀ κ : ℕ → V → ℝ, (∀ k, IsTailVector (G.finishingSystem Q hQ) k (κ k))
        →
      G.extinctionVector Q A * κ 1 A = Real.sqrt ((G.offspringSystem Q hQ.1).meanMatrix A C /
        (((G.offspringSystem Q hQ.1).hessianOne (Pi.single A 1) A / 2) *
          ((G.offspringSystem Q hQ.1).hessianOne (Pi.single C 1) C / 2))) := by
  have hd := (Skeleton.chain_two_critical_depthMass hQ hAC hA hC hAA hCC hBA hBC hβ).1
  have hpos := Real.sqrt_pos.2 (div_pos hβ (mul_pos hBA hBC))
  obtain ⟨u, v, -, huv, -⟩ := Skeleton.exists_transformRecursion_data_finishingSystem hQ
  obtain ⟨h0, κ, hκ, hlim⟩ := Skeleton.depthMass_of_recursion hQ huv
  have h2 : G.criticalHeight Q A = 2 := by
    rcases hh : G.criticalHeight Q A with _ | k
    · exact absurd (height_eq_two_of_tendsto_sqrt_mul hpos hd (h := 0) (fun _ => h0 A hh) one_pos
        (fun k hk => absurd hk (by omega))).1 (by omega)
    · exact (height_eq_two_of_tendsto_sqrt_mul hpos hd (h := k + 1) (fun h => absurd h (by omega))
        (hlim k A hh).1 (fun j hj => by
          obtain rfl : k = j := by omega
          exact (hlim k A hh).2)).1
  refine ⟨h2, fun κ' hκ' => ?_⟩
  obtain rfl : κ' = κ := (hκ κ').2 ((isTailVector_finishingSystem_iff_recursion hQ huv κ').1 hκ')
  refine tendsto_nhds_unique (hlim 1 A h2).2 (hd.congr fun n => ?_)
  rw [Real.sqrt_eq_rpow, pow_one]

/-- **A rule above another critical rule has critical height two, where every derivation finishes.**
At a proper law `Q` whose derivations all finish, let the productions of positive probability of `C`
reference only `C` and those of `A` only `A` and `C`, with `A ≠ C`, `M_Q(A, A) = M_Q(C, C) = 1`,
`β = M_Q(A, C) > 0` and `B_A`, `B_C > 0`, where `B_A = ½ 𝔉_Q″(𝟙)[e_A, e_A]_A` and `B_C` likewise.
Then `A` has critical height two in the mean matrix of `Q`, and the constant of its depth tail, the
entry at `A` of the tail vector of the system of `Q` at critical height two, is `√(β / (B_A B_C))`.
-/
theorem ruleHeight_eq_two_of_chain_two (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {A C : V} (hAC : A ≠ C)
    (hA : ∀ k, 0 < (G.offspringSystem Q hQ.1).coeff A k → ∀ S, S ≠ A → S ≠ C →
      (G.offspringSystem Q hQ.1).exponent A k S = 0)
    (hC : ∀ k, 0 < (G.offspringSystem Q hQ.1).coeff C k → ∀ S, S ≠ C →
      (G.offspringSystem Q hQ.1).exponent C k S = 0)
    (hAA : (G.offspringSystem Q hQ.1).meanMatrix A A = 1)
    (hCC : (G.offspringSystem Q hQ.1).meanMatrix C C = 1)
    (hBA : 0 < (G.offspringSystem Q hQ.1).hessianOne (Pi.single A 1) A / 2)
    (hBC : 0 < (G.offspringSystem Q hQ.1).hessianOne (Pi.single C 1) C / 2)
    (hβ : 0 < (G.offspringSystem Q hQ.1).meanMatrix A C) :
    ruleHeight (G.meanMatrix Q) A = 2 ∧ ∀ κ : V → ℝ,
      IsTailVector (G.offspringSystem Q hQ.1) 1 κ →
      κ A = Real.sqrt ((G.offspringSystem Q hQ.1).meanMatrix A C /
        (((G.offspringSystem Q hQ.1).hessianOne (Pi.single A 1) A / 2) *
          ((G.offspringSystem Q hQ.1).hessianOne (Pi.single C 1) C / 2))) := by
  have h2 : ruleHeight (G.meanMatrix Q) A = 2 := by
    rw [← criticalHeight_eq_ruleHeight_of_finish hQ hcons A]
    exact (criticalHeight_eq_two_of_chain_two hQ hAC hA hC hAA hCC hBA hBC hβ).1
  refine ⟨h2, fun κ hκ => ?_⟩
  have hl := ((depthMass_of_isTailVector hQ hcons hκ A).1 h2).2
  refine tendsto_nhds_unique hl
    ((Skeleton.chain_two_critical_depthMass hQ hAC hA hC hAA hCC hBA hBC hβ).1.congr fun n => ?_)
  rw [Real.sqrt_eq_rpow, pow_one]

end PricedGrammars.Skeleton

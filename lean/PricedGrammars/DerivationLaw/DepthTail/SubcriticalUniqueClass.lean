/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.Classical.NonnegMatrix.LeadingClassVectors
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalSurvivalRates

/-!
# The depth tail when one class alone carries the radius

The exact survival rate of a subcritical proper law on a grammar whose mean matrix has one class of
radius `ρ`, aperiodic: the mass of the derivations of height above `n`, divided by `ρ ^ n`, has a
limit proportional to the right eigenvector.

## Main results

* `tendsto_depthTail_div_pow_of_unique_class`: the depth tail when one class alone carries the
  radius, on a grammar.

## Modeling decisions

* The eigenvectors `u`, `v ≥ 0` are normalised by `u ⬝ v = 1`.

## Scope

* One class of radius `ρ`, with a positive power; ties and periods are not treated here.

## Tags

subcritical branching, depth tail, Perron vector
-/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The depth tail when one class alone carries the radius.** `Q` is a proper law with `0 <
ρ(M_Q) < 1`, exactly one class `C` of `M_Q` has a block of radius `ρ(M_Q)`, and `C` has a
positive power. Then there are `u`, `v ≥ 0` with `u M_Q = ρ u`, `M_Q v = ρ v` and `u ⬝ v = 1`;
for any such pair `v` is positive on `C`, and there is `c > 0` with `Q_R(height > n) / ρ ^ n → c
v R` at every rule `R`. -/
theorem tendsto_depthTail_div_pow_of_unique_class {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hρ0 : 0 < (G.meanMatrix Q).realRadius)
    (hρ1 : (G.meanMatrix Q).realRadius < 1) {C : Set V} (hC : (G.meanMatrix Q).IsClass C)
    (honly : ∀ D, (G.meanMatrix Q).IsClass D →
      ((G.meanMatrix Q).blockOn D).realRadius = (G.meanMatrix Q).realRadius → D = C)
    (hap : ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < ((G.meanMatrix Q) ^ k) a b) :
    let ρ := (G.meanMatrix Q).realRadius
    let IsPair : (V → ℝ) → (V → ℝ) → Prop := fun u v => (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      u ᵥ* G.meanMatrix Q = ρ • u ∧ G.meanMatrix Q *ᵥ v = ρ • v ∧ u ⬝ᵥ v = 1
    (∃ u v, IsPair u v) ∧ ∀ u v, IsPair u v → (∀ i ∈ C, 0 < v i) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ R, Tendsto (fun n : ℕ => (∑' τ : G.Derivation R,
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / ρ ^ n) atTop
        (𝓝 (c * v R)) := by
  classical
  intro ρ IsPair
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg hQ.1
  have hoff := realRadius_blockOn_compl_lt_of_unique hM hρ0 honly
  refine ⟨exists_vecMul_mulVec_eq_of_unique hM hρ0 hC honly, ?_⟩
  rintro u v ⟨hu, hv, hum, hvm, huv⟩
  obtain ⟨hvC, hdn⟩ := pos_and_eq_zero_of_mulVec_eq hM hC hρ0 hoff hv
    (fun h0 => by rw [h0, dotProduct_zero] at huv; exact zero_ne_one huv) hvm
  have : Nonempty C := hC.nonempty.to_subtype
  have : Fintype C := Fintype.ofFinite C
  refine ⟨hvC, tendsto_depthTail_div_pow_of_leading_class Q hQ (C := C) hρ0 hρ1
    ⟨fun _ _ => hM _ _, ?_⟩ ?_ hoff hu hvC hdn hum hvm huv⟩
  · obtain ⟨k, hk, h⟩ := hap
    exact ⟨k, hk, fun a b => (IsClass.pow_submatrix_pos_iff hM hC k a b).2 (h a a.2 b b.2)⟩
  · exact fun c hc i hi hci c' hc' hic' => hi (hC.maximal i ⟨c', hc', hic'⟩ ⟨c, hc, hci⟩)

end PricedGrammars.Skeleton

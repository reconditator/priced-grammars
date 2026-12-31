/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.Analysis.ENNRealCoordinateSums
import PricedGrammars.Classical.Analysis.ENNRealUnionBound
import PricedGrammars.Classical.NonnegKernel.SubharmonicVanishing
import PricedGrammars.Classical.Topology.PiTsum

/-!
# Expected node sums over finite derivations, and finite expected size gives finishing

For a law `Q` on a countable skeleton and a charge `γ`, the expected charge `Γ̄^γ_Q` is the
potential `Σ_k M_Q^k d^γ_Q` of the charge per node under the mean matrix: it counts the charge of
every node of the derivation tree, finished or not. This module compares it with the sum over FINITE
derivations of mass times accumulated charge, `F(R) = Σ_τ mass(τ)·Σ_{u∈τ} γ(p_u)`, which needs no
measure. In general `F ≤ Γ̄`; where the law finishes from `R` (`q(R) = 1`) they agree. At the unit
charge this compares the expected number of nodes over finite derivations with the expected size.
Finally, a finite expected size from `R` forces `q(R) = 1`.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_le` — for any row function whose
  tree total is at most one (every law), `F(R) ≤ Γ̄^γ_Q(R)` at every rule and every charge.
* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_eq` — for a law and a rule `R` with
  `q(R) = 1`, `F(R) = Γ̄^γ_Q(R)`.
* `CountableSkeleton.tsum_derivMass_mul_nodeCount_le`,
  `CountableSkeleton.tsum_derivMass_mul_nodeCount_eq` — the same at the unit charge: the expected
  number of nodes over finite derivations is at most the expected size, with equality where
  `q(R) = 1`.
* `CountableSkeleton.one_sub_extinctionVector_le_meanMatrix_smul` — for a law,
  `1 - q ≤ M_Q (1 - q)` (the tangent bound of the tree system at its finishing probabilities).
* `CountableSkeleton.extinctionVector_eq_one_of_expectedSize_ne_top` — for a law, a finite
  expected size at `R` gives `q(R) = 1`; `CountableSkeleton.isFinishing_of_hasFiniteExpectedSize`
  is the global form.
* `CountableSkeleton.tsum_ite_height_le_succ_mul_accumulatedCharge_le` — for any row function,
  one step of the charged sum over the finite derivations of height at most `n + 1`: at most the
  row against the charge of the root production times the finishing masses of its references, plus
  the same sum at height `n` at each reference times the finishing masses of the others.
* `CountableSkeleton.expectedCharge_eq_tsum_rows_mul_prodCharge` — `Γ̄^γ_Q(R)` is the mean, over
  the row of `R`, of the production charge at `Γ̄^γ_Q`.

## Modeling decisions

* **No measure on derivations.** `F(R)` is a series over the countable type of finite derivations,
  in `[0, ∞]`, and needs no hypothesis to be defined. Where `q(R) = 1` it is the expectation under
  `CountableSkeleton.derivPMF`, whose values are the masses.
* **What the potential counts.** `Γ̄^γ_Q(R) = Σ_k (M_Q^k d^γ_Q)(R)` is the expected charge of
  generation `k` summed over `k`, over every derivation tree including the unfinished ones; `F(R)`
  counts only the finite ones. The inequality is proved by truncating the derivations at height
  `n`; the equality at `q(R) = 1` by exhibiting a supersolution of `y = d + M y` equal to `F` on the
  rules from which the law finishes.
* **The tangent bound** is the union bound `1 ≤ Π_S q(S)^{c_p(S)} + Σ_S c_p(S)·(1 - q(S))`
  (`Finsupp.one_le_prod_pow_add_tsum`) averaged over the row; the vanishing of `1 - q` at `R`
  then follows from the decay of `M_Q^n 𝟙` at `R`, which a finite expected size gives.

## Scope

* Where `q(R) < 1` the gap `Γ̄^γ_Q(R) - F(R)` is the charge carried by unfinished derivation
  trees; it is not computed here (no law on infinite derivations is built), and `F(R) < Γ̄^γ_Q(R)`
  is not claimed: it depends on the charge (for instance a charge summable along an infinite
  spine).
* The converse of the finishing criterion is false in general: a law can finish with an infinite
  expected size (`CountableSkeleton.TwoChainOscillationWitness.isFinishing_law`,
  `CountableSkeleton.TwoChainOscillationWitness.expectedSize_law`).
* The equality is stated for laws; for a row function that is not a law only the inequality is
  stated.

## Tags

countable skeleton, derivation, expected charge, potential, expected size, finishing,
extinction, union bound
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The charge per node and the mean matrix at a node -/

/-- The mean matrix acting on a vector, as a series over the productions of a finite sum over the
references. -/
theorem meanMatrix_smul_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (y : V → ℝ≥0∞) (R : V) :
    (G.meanMatrix Q • y) R =
      ∑' p, Q R p * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S := by
  rw [NonnegKernel.smul_apply]
  simp only [meanMatrix_apply]
  rw [ENNReal.tsum_tsum_mul_assoc]
  refine tsum_congr fun p => congrArg _ (tsum_eq_sum fun S hS => ?_)
  rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero, zero_mul]

/-- The charge per node plus the mean matrix acting on `y` is the row average of the production
charge at `y`: `(d + M y)(R) = Σ_p Q(p|R)·γ_y(p)`. -/
theorem chargePerNode_add_meanMatrix_smul_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (y : V → ℝ≥0∞) (R : V) :
    (G.chargePerNode γ Q + G.meanMatrix Q • y) R = ∑' p, Q R p * G.prodCharge γ y p := by
  rw [Pi.add_apply, chargePerNode_apply, meanMatrix_smul_apply, ← ENNReal.tsum_add]
  simp only [prodCharge, mul_add]

/-- The accumulated charge at a node, written over the references. -/
theorem Derivation.accumulatedCharge_node_eq_sum_ref (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).accumulatedCharge γ =
      γ R p + ∑ x, (G.childrenEquiv p ch x).accumulatedCharge γ := by
  rw [Derivation.accumulatedCharge_node, Fintype.sum_sigma, ← Finset.sum_coe_sort]
  rfl

/-- At the unit charge the accumulated charge of a derivation is its number of nodes. -/
theorem Derivation.accumulatedCharge_unitCharge {R : V} (τ : G.Derivation R) :
    τ.accumulatedCharge G.unitCharge = τ.nodeCount := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.accumulatedCharge_node, Derivation.nodeCount_node]
    push_cast
    simp only [unitCharge, ENNReal.coe_one, ih]

/-! ### The expected node sums -/

/-- The expected charge of a law at a rule is the mean, over the productions of the rule's row, of
the production charge at the expected charge. -/
theorem expectedCharge_eq_tsum_rows_mul_prodCharge {W : Type*}
    {G : CountableSkeleton W}
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (u : W) :
    G.expectedCharge γ Q u = ∑' p, Q u p * G.prodCharge γ (G.expectedCharge γ Q) p := by
  rw [congrFun (expectedCharge_eq γ Q) u, chargePerNode_add_meanMatrix_smul_apply]

/-- **The sum over finite derivations of mass times accumulated charge is at most the expected
charge**, for every row function whose tree total is at most one (every law), every charge
and every rule. -/
theorem tsum_derivMass_mul_accumulatedCharge_le (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hq : G.extinctionVector Q ≤ 1) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q τ * τ.accumulatedCharge γ ≤
      G.expectedCharge γ Q R := by
  have key : ∀ (n : ℕ) (R : V), ∑' τ : G.Derivation R,
      (if τ.height ≤ n then G.derivMass Q τ * τ.accumulatedCharge γ else 0) ≤
        G.expectedCharge γ Q R := by
    intro n
    induction n with
    | zero =>
      intro R
      rw [ENNReal.tsum_eq_zero.mpr fun τ => if_neg (Nat.not_le.mpr τ.one_le_height)]
      exact zero_le
    | succ n ih =>
      intro R
      set w : ∀ S, G.Derivation S → ℝ≥0∞ :=
        fun S τ => if τ.height ≤ n then G.derivMass Q τ else 0 with hw
      have hw1 : ∀ S, ∑' τ, w S τ ≤ 1 := fun S => by
        rw [hw, tsum_ite_height_le_derivMass]
        exact (iterate_generatingMap_zero_le Q n S).trans (hq S)
      rw [tsum_derivation_eq, expectedCharge_eq_tsum_rows_mul_prodCharge]
      refine ENNReal.tsum_le_tsum fun p => ?_
      have hterm : ∀ c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
          G.Derivation x.1.1),
          (if (Derivation.node p ((G.childrenEquiv p).symm c)).height ≤ n + 1 then
            G.derivMass Q (.node p ((G.childrenEquiv p).symm c)) *
              (Derivation.node p ((G.childrenEquiv p).symm c)).accumulatedCharge γ else 0) =
          Q R p * ((∏ x, w x.1.1 (c x)) * γ R p +
            (∏ x, w x.1.1 (c x)) * ∑ x, (c x).accumulatedCharge γ) := by
        intro c
        rw [derivMass_node_eq_prod_ref, Derivation.accumulatedCharge_node_eq_sum_ref,
          Equiv.apply_symm_apply, ← mul_add, add_comm (γ R p : ℝ≥0∞)]
        by_cases h : ∀ x, (c x).height ≤ n
        · rw [if_pos ((height_node_le_succ_iff p _ n).mpr (by simpa using h)), mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm
        · obtain ⟨x, hx⟩ := not_forall.mp h
          rw [if_neg fun hle => hx (by simpa using (height_node_le_succ_iff p _ n).mp hle x),
            Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), zero_mul, mul_zero]
      simp only [hterm]
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul' le_rfl ?_
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prod_ref p w, prodCharge,
        ← sum_ref p]
      refine add_le_add ?_ ?_
      · rw [Finsupp.prod]
        exact mul_le_of_le_one_left' (Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (hw1 S))
      · refine (ENNReal.tsum_pi_prod_mul_sum_le
          (β := fun x : Σ S : (G.mult R p).support, Fin (G.mult R p S) => G.Derivation x.1.1)
          (fun x τ => w x.1.1 τ) (fun _ τ => τ.accumulatedCharge γ)
          fun x => hw1 x.1.1).trans (Finset.sum_le_sum fun x _ => le_trans (le_of_eq
            (tsum_congr fun τ => ?_)) (ih x.1.1))
        rw [hw]
        dsimp only
        split_ifs <;> simp
  rw [tsum_eq_iSup_tsum_ite_height_le]
  exact iSup_le fun n => key n R

/-- **Where a law finishes, it finishes from every rule its row can reach in one step**: if
`q(S) = 1` and `Q(p|S) > 0`, then `q(T) = 1` for every rule `T` referenced by `p`. -/
theorem extinctionVector_eq_one_of_mem_support (Q : G.ProperLaw) {S : V}
    (hS : G.extinctionVector Q.rows S = 1) {p : G.Production S} (hp : Q.rows S p ≠ 0) {T : V}
    (hT : T ∈ (G.mult S p).support) : G.extinctionVector Q.rows T = 1 := by
  classical
  set q := G.extinctionVector Q.rows with hqdef
  have hq1 : ∀ U, q U ≤ 1 := extinctionVector_le_one Q
  have hπ1 : ∀ p' : G.Production S, ((G.mult S p').prod fun U k => q U ^ k) ≤ 1 := fun p' =>
    Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (hq1 U)
  have hfix : ∑' p', Q.rows S p' * (G.mult S p').prod (fun U k => q U ^ k) = 1 := by
    have h := congrFun (generatingMap_extinctionVector Q.rows) S
    rw [generatingMap_apply] at h
    exact h.trans hS
  have hπ : (G.mult S p).prod (fun U k => q U ^ k) = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hπ1 p) hne
    have hQtop : Q.rows S p ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw S).coe_le_one p)
    have : ∑' p', Q.rows S p' * (G.mult S p').prod (fun U k => q U ^ k) < ∑' p', Q.rows S p' :=
      ENNReal.tsum_lt_tsum (i := p) (by rw [hfix]; exact ENNReal.one_ne_top)
        (fun p' => mul_le_of_le_one_right' (hπ1 p'))
        (by simpa using ENNReal.mul_lt_mul_right hp hQtop hlt)
    rw [hfix, Q.tsum_rows] at this
    exact lt_irrefl _ this
  have hpow : 1 ≤ q T ^ G.mult S p T := by
    rw [← hπ, Finsupp.prod, ← Finset.mul_prod_erase _ _ hT]
    exact mul_le_of_le_one_right' (Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (hq1 U))
  refine le_antisymm (hq1 T) (not_lt.mp fun hlt => ?_)
  exact absurd hpow (not_le.mpr (pow_lt_one₀ zero_le hlt (Finsupp.mem_support_iff.mp hT)))

/-- **Where the law finishes, the sum over finite derivations of mass times accumulated charge is
the expected charge**: for a law, a rule `R` with `q(R) = 1` and every charge,
`Σ_τ mass(τ)·Σ_{u∈τ} γ(p_u) = Γ̄^γ_Q(R)`. -/
theorem tsum_derivMass_mul_accumulatedCharge_eq (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {R : V} (hR : G.extinctionVector Q.rows R = 1) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ =
      G.expectedCharge γ Q.rows R := by
  set q := G.extinctionVector Q.rows with hqdef
  set F : V → ℝ≥0∞ := fun S => ∑' τ : G.Derivation S, G.derivMass Q.rows τ *
    τ.accumulatedCharge γ with hF
  set Γ := G.expectedCharge γ Q.rows with hΓ
  have hFΓ : F ≤ Γ := fun S =>
    tsum_derivMass_mul_accumulatedCharge_le γ (extinctionVector_le_one Q) S
  have hnode : ∀ S, q S = 1 → (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • F) S ≤ F S := by
    intro S hS
    rw [chargePerNode_add_meanMatrix_smul_apply, hF]
    dsimp only
    rw [tsum_derivation_eq]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : Q.rows S p = 0
    · rw [hp, zero_mul]
      exact zero_le
    have hone : ∀ x : Σ U : (G.mult S p).support, Fin (G.mult S p U),
        ∑' τ : G.Derivation x.1.1, G.derivMass Q.rows τ = 1 := fun x => by
      rw [tsum_derivMass]
      exact extinctionVector_eq_one_of_mem_support Q hS hp x.1.2
    refine le_of_eq ?_
    simp only [derivMass_node_eq_prod_ref, Derivation.accumulatedCharge_node_eq_sum_ref,
      Equiv.apply_symm_apply, mul_assoc]
    rw [ENNReal.tsum_mul_left]
    simp only [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right,
      tsum_prod_ref p fun U τ => G.derivMass Q.rows τ,
      ENNReal.tsum_pi_prod_mul_sum (fun x τ => G.derivMass Q.rows τ)
        (fun _ τ => τ.accumulatedCharge γ) hone, prodCharge, ← sum_ref p]
    congr 1
    rw [Finsupp.prod, Finset.prod_eq_one fun U hU => ?_, one_mul]
    rw [tsum_derivMass, extinctionVector_eq_one_of_mem_support Q hS hp hU, one_pow]
  set y : V → ℝ≥0∞ := fun S => if q S = 1 then F S else Γ S with hy
  have hyΓ : y ≤ Γ := fun S => by
    rw [hy]
    dsimp only
    split_ifs
    · exact hFΓ S
    · exact le_rfl
  have hsup : G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y ≤ y := by
    intro S
    by_cases hS : q S = 1
    · have hyS : y S = F S := if_pos hS
      rw [hyS]
      refine le_trans (le_of_eq ?_) (hnode S hS)
      rw [chargePerNode_add_meanMatrix_smul_apply, chargePerNode_add_meanMatrix_smul_apply]
      refine tsum_congr fun p => ?_
      by_cases hp : Q.rows S p = 0
      · rw [hp, zero_mul, zero_mul]
      · simp only [prodCharge]
        congr 2
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [hy]
        dsimp only
        rw [if_pos (extinctionVector_eq_one_of_mem_support Q hS hp hT)]
    · have hyS : y S = Γ S := if_neg hS
      rw [hyS]
      calc (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y) S
          ≤ (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • Γ) S :=
            add_le_add le_rfl (NonnegKernel.smul_mono_right _ hyΓ S)
        _ = Γ S := (congrFun (expectedCharge_eq γ Q.rows) S).symm
  refine le_antisymm (hFΓ R) ?_
  have h : Γ R ≤ y R := NonnegKernel.potential_le_of_le _ hsup R
  rw [hy] at h
  dsimp only at h
  rwa [if_pos hR] at h

/-- **The expected number of nodes over finite derivations is at most the expected size**, for a
law and every rule. -/
theorem tsum_derivMass_mul_nodeCount_le (Q : G.ProperLaw) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ * (τ.nodeCount : ℝ≥0∞) ≤
      G.expectedSize Q.rows R := by
  simpa only [Derivation.accumulatedCharge_unitCharge, expectedCharge_unitCharge] using
    tsum_derivMass_mul_accumulatedCharge_le G.unitCharge (extinctionVector_le_one Q) R

/-- **Where the law finishes, the expected number of nodes over finite derivations is the expected
size**: for a law and a rule `R` with `q(R) = 1`. -/
theorem tsum_derivMass_mul_nodeCount_eq (Q : G.ProperLaw) {R : V}
    (hR : G.extinctionVector Q.rows R = 1) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ * (τ.nodeCount : ℝ≥0∞) =
      G.expectedSize Q.rows R := by
  simpa only [Derivation.accumulatedCharge_unitCharge, expectedCharge_unitCharge] using
    tsum_derivMass_mul_accumulatedCharge_eq G.unitCharge Q hR

/-! ### Finite expected size gives finishing -/

/-- **The tangent bound at the finishing probabilities**: for a law, `1 - q ≤ M_Q (1 - q)` at every
rule. -/
theorem one_sub_extinctionVector_le_meanMatrix_smul (Q : G.ProperLaw) :
    1 - G.extinctionVector Q.rows ≤ G.meanMatrix Q.rows • (1 - G.extinctionVector Q.rows) := by
  intro S
  set q := G.extinctionVector Q.rows with hqdef
  have hq1 : ∀ U, q U ≤ 1 := extinctionVector_le_one Q
  have hπ1 : ∀ p : G.Production S, ((G.mult S p).prod fun U k => q U ^ k) ≤ 1 := fun p =>
    Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (hq1 U)
  have hfix : q S = ∑' p, Q.rows S p * (G.mult S p).prod (fun U k => q U ^ k) := by
    have h := congrFun (generatingMap_extinctionVector Q.rows) S
    rw [generatingMap_apply] at h
    exact h.symm
  have hsplit : ∑' p, Q.rows S p * (G.mult S p).prod (fun U k => q U ^ k) +
      ∑' p, Q.rows S p * (1 - (G.mult S p).prod (fun U k => q U ^ k)) = 1 := by
    rw [← ENNReal.tsum_add]
    simp_rw [← mul_add, add_tsub_cancel_of_le (hπ1 _), mul_one]
    exact Q.tsum_rows S
  rw [meanMatrix_smul_apply, Pi.sub_apply, Pi.one_apply]
  calc 1 - q S ≤ ∑' p, Q.rows S p * (1 - (G.mult S p).prod (fun U k => q U ^ k)) := by
        rw [tsub_le_iff_left, hfix, hsplit]
    _ ≤ ∑' p, Q.rows S p *
          ∑ U ∈ (G.mult S p).support, (G.mult S p U : ℝ≥0∞) * (1 - q) U := by
        refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (tsub_le_iff_left.mpr ?_)
        refine (Finsupp.one_le_prod_pow_add_tsum _ hq1).trans_eq (congrArg _ ?_)
        exact tsum_eq_sum fun U hU => by
          rw [Finsupp.notMem_support_iff.mp hU, Nat.cast_zero, zero_mul]

/-- **Finite expected size gives finishing**: for a law, if the expected size from `R` is finite
then `q(R) = 1`. -/
theorem extinctionVector_eq_one_of_expectedSize_ne_top (Q : G.ProperLaw) {R : V}
    (h : G.expectedSize Q.rows R ≠ ⊤) : G.extinctionVector Q.rows R = 1 := by
  rw [expectedSize_apply] at h
  have hz := NonnegKernel.eq_zero_of_le_smul (one_sub_extinctionVector_le_meanMatrix_smul Q)
    (g := 1) (fun _ => tsub_le_self) (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h)
  rw [Pi.sub_apply, Pi.one_apply, tsub_eq_zero_iff_le] at hz
  exact le_antisymm (extinctionVector_le_one Q R) hz

/-- **A law of finite expected size finishes** from every rule. -/
theorem isFinishing_of_hasFiniteExpectedSize (Q : G.ProperLaw)
    (h : G.HasFiniteExpectedSize Q.rows) : G.IsFinishing Q.rows :=
  funext fun R => extinctionVector_eq_one_of_expectedSize_ne_top Q (h R)

/-! ### One step of the charged sum over finite derivations -/

/-- **One step of the charged sum over finite derivations.** The sum of mass times accumulated
charge over the derivations from `R` of height at most `n + 1` is at most the sum over the
productions `p` of `ω(p|R)` times `γ(p)·Π_S q(S)^{c_p(S)}` plus, for every reference `S` of `p`,
`c_p(S)` times the same sum at height `n` from `S` times the product of `q` over the other
references, `q` the tree total of `ω`. -/
theorem tsum_ite_height_le_succ_mul_accumulatedCharge_le [DecidableEq V]
    (ω : ∀ R, G.Production R → ℝ≥0∞)
    (γ : ∀ R, G.Production R → ℝ≥0) (n : ℕ) (R : V) :
    ∑' τ : G.Derivation R,
        (if τ.height ≤ n + 1 then G.derivMass ω τ * τ.accumulatedCharge γ else 0) ≤
      ∑' p, ω R p * ((γ R p : ℝ≥0∞) * (G.mult R p).prod (fun S k => G.extinctionVector ω S ^ k) +
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) *
          (∑' τ : G.Derivation S,
            if τ.height ≤ n then G.derivMass ω τ * τ.accumulatedCharge γ else 0) *
          ∏ T ∈ (G.mult R p).support, G.extinctionVector ω T ^
            (if T = S then G.mult R p T - 1 else G.mult R p T)) := by
  set w : ∀ S, G.Derivation S → ℝ≥0∞ :=
    fun S τ => if τ.height ≤ n then G.derivMass ω τ else 0 with hw
  have hwZ : ∀ S, ∑' τ, w S τ ≤ G.extinctionVector ω S := fun S => by
    rw [hw, tsum_ite_height_le_derivMass]
    exact iterate_generatingMap_zero_le ω n S
  rw [tsum_derivation_eq]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have hterm : ∀ c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
      G.Derivation x.1.1),
      (if (Derivation.node p ((G.childrenEquiv p).symm c)).height ≤ n + 1 then
        G.derivMass ω (.node p ((G.childrenEquiv p).symm c)) *
          (Derivation.node p ((G.childrenEquiv p).symm c)).accumulatedCharge γ else 0) =
      ω R p * ((∏ x, w x.1.1 (c x)) * γ R p +
        (∏ x, w x.1.1 (c x)) * ∑ x, (c x).accumulatedCharge γ) := by
    intro c
    rw [derivMass_node_eq_prod_ref, Derivation.accumulatedCharge_node_eq_sum_ref,
      Equiv.apply_symm_apply, ← mul_add, add_comm (γ R p : ℝ≥0∞)]
    by_cases h : ∀ x, (c x).height ≤ n
    · rw [if_pos ((height_node_le_succ_iff p _ n).mpr (by simpa using h)), mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm
    · obtain ⟨x, hx⟩ := not_forall.mp h
      rw [if_neg fun hle => hx (by simpa using (height_node_le_succ_iff p _ n).mp hle x),
        Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), zero_mul, mul_zero]
  simp only [hterm]
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prod_ref p w, mul_comm,
    ENNReal.tsum_pi_prod_mul_sum_eq
      (β := fun x : Σ S : (G.mult R p).support, Fin (G.mult R p S) => G.Derivation x.1.1)
      (fun x τ => w x.1.1 τ) (fun _ τ => τ.accumulatedCharge γ)]
  refine add_le_add ?_ ?_
  · gcongr
    simp only [Finsupp.prod]
    gcongr with S _
    exact hwZ S
  · rw [← Finsupp.sum_slot_mul_prod_erase]
    refine Finset.sum_le_sum fun x _ => mul_le_mul' (le_of_eq (tsum_congr fun τ => ?_))
      (Finset.prod_le_prod' fun j _ => hwZ j.1.1)
    rw [hw]
    dsimp only
    split_ifs <;> simp

end CountableSkeleton

end PricedGrammars

end

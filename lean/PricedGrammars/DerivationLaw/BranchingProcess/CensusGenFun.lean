/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.ChargedOperator.SubcriticalCertificate
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.Visitation.LawVisits

/-!
# The depth-census generating function of a derivation

Let `G` be a skeleton and `L` an offspring law (`DerivationLaw.ProperLaw`: a probability on the
productions of every rule that has one). The depth census `DerivationLaw.derivCensus τ n : V → ℕ`
of a complete derivation `τ` counts the nodes of each rule at depth `n`, the root at depth `0`.
Weighted by the law (`DerivationLaw.derivMass`, the product of the production probabilities at the
nodes), it is the `n`-th generation `Z n` of the multitype branching process the law defines; for
proper rows `Q` the offspring system `Skeleton.offspringSystem` is that process's offspring
generating function. This module proves the identities of sums of masses through which the
limit theorems of the offspring system are read on derivations: the generating function of `Z n`
is the `n`-th iterate of the system; the subtrees rooted at depth `k` behave as independent copies
(the branching property on a census event, in generating-function form); survival to depth `n`
is `Z_n ≠ 0`; the mean of `Z k` is the `k`-th power of the mean matrix; and the depth-one census
is the reference multiset of the root production.

## Main results

For every offspring law `L` on every skeleton, `q = DerivationLaw.mass L` the vector of total
masses and `T = TreeSystem.treeStep (fun R p => L.productionLaw R p)`
the tree operator at the production weights:

* `DerivationLaw.tsum_derivMass_mul_prod_pow_derivCensus` — the census generating function:
  `Σ_τ w(τ) Π_S t_S ^ Z_n τ (S) = T^n(t ⊙ q)_R` for every `t ∈ [0, ∞]^V`.
* `DerivationLaw.tsum_ite_derivCensus_mul_prod_pow` — the branching property at depth `k`:
  `(Σ_τ [Z_k τ = j] w(τ) Π_S t_S ^ Z_{k+m} τ (S)) · Π_S q_S ^ j_S =
  (Σ_τ [Z_k τ = j] w(τ)) · Π_S (T^m(t ⊙ q)_S) ^ j_S`.
* `DerivationLaw.tsum_root_mul_prod_pow_derivCensus_succ`, `DerivationLaw.tsum_root_derivCensus_one`
  — the same on the event that the root production is `p`; the mass of
  "root production `p`, depth-one census `j`" is `w(p) Π_S q_S ^ c_p(S)` if `j = c_p` and `0`
  otherwise (`DerivationLaw.derivCensus_node_one`: the depth-one census of a node is `S ↦ c_p(S)`).
* `DerivationLaw.derivCensus_ne_zero_iff_lt_height`,
  `DerivationLaw.derivCensus_eq_zero_iff_height_le` — on a skeleton,
  `Z_n τ ≠ 0 ↔ n < height τ`.

At proper rows `Q` on a skeleton, read through the rows law
`Skeleton.rowsLaw Q hQ` and the offspring system `𝔉_Q`, when the derivations from every rule carry
total mass one (`hcons`; supplied at a subcritical law by `DerivationLaw.mass_eq_one`, and at an
irreducible law of radius at most one with a branching production by
`Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible`):

* `Skeleton.tsum_derivMass_rowsLaw_mul_prod_pow_derivCensus` — for `s ≥ 0`,
  `Σ_τ Q(τ) Π_S s_S ^ Z_n τ (S) = 𝔉_Q^n(s)_R`.
* `Skeleton.tsum_ite_derivCensus_rowsLaw_mul_prod_pow` — for `k ≤ n`, `s ≥ 0`:
  `Σ_τ Q(τ) [Z_k τ = j] Π_S s_S ^ Z_n τ (S) = Q(Z_k = j) Π_S (𝔉_Q^{n-k}(s)_S) ^ j_S`.
* `Skeleton.tsum_lt_height_derivCensus_rowsLaw` — for `k ≤ n`:
  `Q(n < height, Z_k = j) = Q(Z_k = j) (1 - Π_S (𝔉_Q^{n-k}(0)_S) ^ j_S)`.
* `Skeleton.tsum_root_lt_height_rowsLaw` —
  `Q(root production p, n + 1 < height) = Q(p|R) (1 - Π_S (𝔉_Q^n(0)_S) ^ c_p(S))`.

At proper rows `Q` whose derivations from `R` carry total mass one, on any skeleton:

* `Skeleton.tsum_derivMass_rowsLaw_mul_derivCensus` — `E_R[Z_k(S)] = (M_Q^k)(R, S)`.
* `Skeleton.tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct`,
  `Skeleton.tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct_of_mulVec_eq` — for `v ≥ 0`,
  `E_R⟨Z_k, v⟩ = (M_Q^k v)_R`, which is `v R` when `M_Q v = v`.

## Modeling decisions

* **Sums over finite derivations.** Every sum runs over the complete derivations from `R`, which
  are finite trees, with their weights, in `ℝ≥0∞`; the masses are read, nothing forms or installs
  a law. When the derivations from some rule carry total mass below one (a supercritical
  component), these sums are the masses of the derivations that finish, and the exact identities
  carry the mass vector `q`: the generating function is evaluated at `t ⊙ q`, and the branching
  property carries the factor `Π_S q_S ^ j_S`, the mass of the event that the `j` subtrees rooted
  at depth `k` all finish. These general forms hold for every offspring law. At total mass one
  `q = 𝟙` and they become the classical identities, which the `rowsLaw` forms state.
* **The tree operator and the offspring system.** The general forms use the tree operator
  `TreeSystem.treeStep` and hold on every skeleton. The forms through `𝔉_Q`
  (`Skeleton.iterate_treeStep_rowsLaw_eq_ofReal`) are stated at proper rows.
* **Height and survival.** `DerivationLaw.height` counts the production nodes on a longest
  root-to-leaf path, so a derivation has a node at depth `n` exactly when `n < height`. With
  `0 ^ 0 = 1`, the census generating function at `t = 0` is the mass of the derivations of
  height at most `n`, so it recovers `Skeleton.truncMass_rowsLaw_eq_ofReal` (an example below
  derives the general-law form).
* **The root production** is the event `∃ ch, τ = .node p ch`, decided classically.
* **The mean.** `LawVisitation.derivMoment_eq_of_mass_eq_one` is the `ℝ≥0∞` mean identity for
  every offspring law at a rule of total mass one; the `rowsLaw` forms read it through the real
  mean matrix `Skeleton.meanMatrix Q`, with no subcriticality assumed.

## Scope

* No limit theorem is stated here: these are identities at fixed depths.
* The forms through `𝔉_Q`, the survival forms and the mean forms assume total mass one (at every
  rule, or at `R` for the mean). Off total mass one the general forms with the mass vector are the
  statements; the mean census over the finishing derivations is not stated here.
* The objects are derivations; nothing is said about strings or ambiguity.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, Chapter II.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.1.

## Tags

multitype branching process, generation census, generating function, branching property,
derivation height
-/
@[expose] public section

open scoped ENNReal Matrix

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- A product of powers indexed by the census of one individual of type `R` is the `R`-th
factor. -/
theorem prod_pow_single {M : Type*} [CommMonoid M] (x : V → M) (R : V) :
    ∏ S, x S ^ single R S = x R := by
  rw [Finset.prod_eq_single R (fun S _ hS => by simp [single, hS]) (by simp)]
  simp [single]

/-- The census at depth `k + 1` of a node is the sum, over the reference occurrences of its
production, of the depth-`k` censuses of the children. -/
theorem derivCensus_node_succ_eq_sum {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : ℕ) :
    derivCensus (.node p ch) (k + 1) =
      ∑ c : Σ U : V, Fin (G.mult R p U), derivCensus (ch c.1 c.2) k := by
  rw [derivCensus_node_succ, Fintype.sum_sigma]

/-- A product of powers of the depth-`k + 1` census of a node splits over the children. -/
theorem prod_pow_derivCensus_node_succ (t : V → ℝ≥0∞) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : ℕ) :
    ∏ S, t S ^ derivCensus (.node p ch) (k + 1) S =
      ∏ c : Σ U : V, Fin (G.mult R p U), ∏ S, t S ^ derivCensus (ch c.1 c.2) k S := by
  simp_rw [derivCensus_node_succ_eq_sum, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

/-- The weight of a node times a product of powers of its depth-`k + 1` census factors over the
reference occurrences: the production's weight times, for every child, its weight times the
product of powers of its depth-`k` census. -/
theorem derivMass_node_mul_prod_pow_derivCensus (L : ProperLaw G) (t : V → ℝ≥0∞) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : ℕ) :
    derivMass L (.node p ch) * ∏ S, t S ^ derivCensus (.node p ch) (k + 1) S =
      L.productionLaw R p * ∏ c : Σ U : V, Fin (G.mult R p U),
        (derivMass L (ch c.1 c.2) * ∏ S, t S ^ derivCensus (ch c.1 c.2) k S) := by
  rw [prod_pow_derivCensus_node_succ]
  simp only [derivMass]
  rw [mul_assoc, ← Finset.prod_mul_distrib]

/-- **The depth-census generating function, for every offspring law.** Summed over the complete
(finite) derivations from `R` with their weights, `Π_S t_S ^ (census at depth n)(S)` is the
`n`-th iterate of the tree operator at the production weights started from `t ⊙ q`, `q` the
vector of total masses `mass L`. -/
theorem tsum_derivMass_mul_prod_pow_derivCensus (L : ProperLaw G) (t : V → ℝ≥0∞) (n : ℕ)
    (R : V) :
    ∑' τ : G.Derivation R, derivMass L τ * ∏ S, t S ^ derivCensus τ n S =
      (TreeSystem.treeStep (fun R p => L.productionLaw R p))^[n] (t * mass L) R := by
  induction n generalizing R with
  | zero =>
    simp_rw [derivCensus_zero, prod_pow_single, ENNReal.tsum_mul_right]
    rw [Function.iterate_zero_apply, Pi.mul_apply, mul_comm]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [TreeSystem.treeStep_apply _ _, tsum_derivation _
      (fun S τ => derivMass L τ * ∏ U, t U ^ derivCensus τ n U) (fun p => L.productionLaw R p)]
    · simp_rw [ih]
    · exact fun p ch => derivMass_node_mul_prod_pow_derivCensus L t p ch n

/-- **Splitting a depth-`k + 1` census event over the root's children.** For a summand that
factors over the children of the root, the sum over the derivations whose depth-`k + 1` census
is `j` is the sum over productions and over the splittings `z` of `j` among the reference
occurrences (`Σ_c z_c = j`) of the product over the children of the sums over derivations whose
depth-`k` census is `z c`. -/
theorem tsum_ite_derivCensus_succ_eq {R : V} (k : ℕ) (j : Census V)
    (f : G.Derivation R → ℝ≥0∞) (g : ∀ S : V, G.Derivation S → ℝ≥0∞)
    (a : G.Production R → ℝ≥0∞)
    (hf : ∀ (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S),
      f (.node p ch) = a p * ∏ c : Σ S : V, Fin (G.mult R p S), g c.1 (ch c.1 c.2)) :
    ∑' τ : G.Derivation R, (if derivCensus τ (k + 1) = j then f τ else 0) =
      ∑ p : G.Production R, a p * ∑' z : (Σ S : V, Fin (G.mult R p S)) → Census V,
        if ∑ c, z c = j then ∏ c, ∑' τ : G.Derivation c.1,
          (if derivCensus τ k = z c then g c.1 τ else 0) else 0 := by
  rw [tsum_derivation_offspring _
    (fun p ch => if ∑ c, derivCensus (ch c) k = j then a p * ∏ c, g c.1 (ch c) else 0)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have hz : ∀ z : (Σ S : V, Fin (G.mult R p S)) → Census V,
        (if ∑ c, z c = j then ∏ c, ∑' τ : G.Derivation c.1,
          (if derivCensus τ k = z c then g c.1 τ else 0) else 0) =
        ∑' ch : (∀ c : (Σ S : V, Fin (G.mult R p S)), G.Derivation c.1),
          if ∑ c, z c = j then
            ∏ c, (if derivCensus (ch c) k = z c then g c.1 (ch c) else 0) else 0 := by
      intro z
      split_ifs
      · exact (ENNReal.tsum_pi_prod
          (fun c τ => if derivCensus τ k = z c then g c.1 τ else 0)).symm
      · simp
    simp_rw [hz]
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ch => ?_
    rw [tsum_eq_single (fun c => derivCensus (ch c) k)]
    · simp only [if_true, mul_ite, mul_zero]
    · intro z hz
      obtain ⟨c, hc⟩ := Function.ne_iff.1 hz
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg (Ne.symm hc))
      · rfl
  · intro p ch
    rw [derivCensus_node_succ_eq_sum, hf]

/-- **The branching property at depth `k`, for every offspring law.** On the event that the
depth-`k` census is `j`, the census `m` generations later has generating function
`Π_S y_S ^ j_S` with `y` the `m`-th iterate of the tree operator from `t ⊙ q`: the masses of
the finite derivations satisfy
`(Σ_τ [Z_k = j] w(τ) Π_S t_S ^ Z_{k+m}(S)) · Π_S q_S ^ j_S = (Σ_τ [Z_k = j] w(τ)) · Π_S y_S ^ j_S`,
`q` the vector of total masses. The factor `Π_S q_S ^ j_S` is the mass of the event that the `j`
subtrees rooted at depth `k` all finish; it is `1` at a law of total mass one. -/
theorem tsum_ite_derivCensus_mul_prod_pow (L : ProperLaw G) (t : V → ℝ≥0∞) (k m : ℕ) (R : V)
    (j : Census V) :
    (∑' τ : G.Derivation R, if derivCensus τ k = j then
        derivMass L τ * ∏ S, t S ^ derivCensus τ (k + m) S else 0) * ∏ S, mass L S ^ j S =
      (∑' τ : G.Derivation R, if derivCensus τ k = j then derivMass L τ else 0) *
        ∏ S, (TreeSystem.treeStep (fun R p => L.productionLaw R p))^[m] (t * mass L) S ^ j S := by
  induction k generalizing R j with
  | zero =>
    simp only [derivCensus_zero, zero_add]
    by_cases hj : single R = j
    · subst hj
      simp only [if_true, prod_pow_single]
      rw [tsum_derivMass_mul_prod_pow_derivCensus, ← mass, mul_comm]
    · simp [hj]
  | succ k ih =>
    rw [show k + 1 + m = k + m + 1 by omega,
      tsum_ite_derivCensus_succ_eq k j _
        (fun S τ => derivMass L τ * ∏ U, t U ^ derivCensus τ (k + m) U)
        (fun p => L.productionLaw R p)
        (fun p ch => derivMass_node_mul_prod_pow_derivCensus L t p ch (k + m)),
      tsum_ite_derivCensus_succ_eq k j _ (fun S τ => derivMass L τ) (fun p => L.productionLaw R p)
        (fun p ch => rfl), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_assoc, mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1
    refine tsum_congr fun z => ?_
    split_ifs with hz
    · subst hz
      have hsplit : ∀ x : V → ℝ≥0∞,
          ∏ S, x S ^ (∑ c, z c) S = ∏ c, ∏ S, x S ^ z c S := by
        intro x
        simp_rw [Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_comm
      rw [hsplit, hsplit, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun c _ => ih c.1 (z c)
    · simp

/-- On a skeleton, a derivation has no node at depth `n` exactly when its height
is at most `n`. -/
theorem derivCensus_eq_zero_iff_height_le {R : V} (τ : G.Derivation R)
    (n : ℕ) : derivCensus τ n = 0 ↔ height τ ≤ n := by
  induction τ generalizing n with
  | @node R p ch ih =>
    cases n with
    | zero =>
      refine iff_of_false (fun h0 => ?_) (height_node_ne_zero p ch)
      have := congrFun (derivCensus_zero (Skeleton.Derivation.node p ch) ▸ h0) R
      simp [single] at this
    | succ n =>
      rw [derivCensus_node_succ_eq_sum, height_node_le_succ, Finset.sum_eq_zero_iff]
      simp [ih]

/-- **Survival to depth `n`.** On a skeleton, the depth-`n` census of a derivation
is nonzero exactly when its height exceeds `n`. -/
theorem derivCensus_ne_zero_iff_lt_height {R : V} (τ : G.Derivation R)
    (n : ℕ) : derivCensus τ n ≠ 0 ↔ n < height τ := by
  rw [Ne, derivCensus_eq_zero_iff_height_le, not_le]

/-- **The depth-one census of a derivation is the reference multiset of its root production.** -/
theorem derivCensus_node_one {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    derivCensus (.node p ch) 1 = fun S => G.mult R p S := by
  funext S
  rw [derivCensus_node_succ, Finset.sum_apply]
  simp [single]

open scoped Classical in
/-- **The generating function of the depth-`n + 1` census on the event that the root production is
`p`**, for every offspring law: `w(p) · Π_S y_S ^ c_p(S)`, with `w(p)` the probability of `p`, `y`
the `n`-th iterate of the tree operator from `t ⊙ q`, `q` the vector of total masses, and `c_p(S)`
the number of references of `p` to `S`. -/
theorem tsum_root_mul_prod_pow_derivCensus_succ (L : ProperLaw G) (t : V → ℝ≥0∞) {R : V}
    (p : G.Production R) (n : ℕ) :
    ∑' τ : G.Derivation R, (if ∃ ch, τ = .node p ch then
        derivMass L τ * ∏ S, t S ^ derivCensus τ (n + 1) S else 0) =
      L.productionLaw R p *
        ∏ S, (TreeSystem.treeStep (fun R p => L.productionLaw R p))^[n]
          (t * mass L) S ^ G.mult R p S := by
  rw [tsum_derivation _
    (fun S τ => derivMass L τ * ∏ U, t U ^ derivCensus τ n U)
    (fun q => if q = p then L.productionLaw R p else 0)]
  · simp_rw [tsum_derivMass_mul_prod_pow_derivCensus, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ p, if_pos (Finset.mem_univ p)]
  · intro q ch
    by_cases hq : q = p
    · subst hq
      rw [if_pos ⟨ch, rfl⟩, if_pos rfl]
      exact derivMass_node_mul_prod_pow_derivCensus L t q ch n
    · rw [if_neg (fun ⟨ch', h⟩ => hq (Skeleton.Derivation.node.inj h).1), if_neg hq, zero_mul]

open scoped Classical in
/-- **The root-production split.** For every offspring law, the mass of the derivations from `R`
with root production `p` and depth-one census `j` is `w(p) · Π_S q_S ^ c_p(S)`, `w(p)` the
probability of `p`, when `j` is the reference multiset `S ↦ c_p(S)` of `p`, and `0` otherwise (`q`
the vector of total masses). -/
theorem tsum_root_derivCensus_one (L : ProperLaw G) {R : V} (p : G.Production R)
    (j : Census V) :
    ∑' τ : G.Derivation R, (if (∃ ch, τ = .node p ch) ∧ derivCensus τ 1 = j then
        derivMass L τ else 0) =
      if j = (fun S => G.mult R p S) then L.productionLaw R p * ∏ S, mass L S ^ G.mult R p S
      else 0 := by
  have hroot : ∀ τ : G.Derivation R, (∃ ch, τ = .node p ch) →
      derivCensus τ 1 = fun S => G.mult R p S := by
    rintro τ ⟨ch, rfl⟩
    exact derivCensus_node_one p ch
  split_ifs with hj
  · subst hj
    have h := tsum_root_mul_prod_pow_derivCensus_succ L 1 p 0
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, one_mul,
      Function.iterate_zero_apply] at h
    rw [← h]
    refine tsum_congr fun τ => ?_
    by_cases hτ : ∃ ch, τ = .node p ch
    · rw [if_pos ⟨hτ, hroot τ hτ⟩, if_pos hτ]
    · rw [if_neg (fun h' => hτ h'.1), if_neg hτ]
  · refine ENNReal.tsum_eq_zero.2 fun τ => if_neg fun h' => hj ?_
    rw [← h'.2, hroot τ h'.1]

/-- With `0 ^ 0 = 1`, the product `Π_S 0 ^ (census at depth n)(S)` is the indicator that the
derivation has height at most `n` (on a skeleton). -/
theorem prod_zero_pow_derivCensus {R : V} (τ : G.Derivation R) (n : ℕ) :
    ∏ S, (0 : ℝ≥0∞) ^ derivCensus τ n S = if height τ ≤ n then 1 else 0 := by
  split_ifs with h
  · rw [(derivCensus_eq_zero_iff_height_le τ n).2 h]
    simp
  · obtain ⟨S, hS⟩ := Function.ne_iff.1 ((derivCensus_ne_zero_iff_lt_height τ n).2
      (not_le.1 h))
    exact Finset.prod_eq_zero (Finset.mem_univ S) (zero_pow hS)

/-- At `t = 0` the census generating function is the mass of the derivations of height at most
`n`: the depth iteration from zero. -/
example (L : ProperLaw G) (n : ℕ) (R : V) :
    massAt L n R = (TreeSystem.treeStep (fun R p => L.productionLaw R p))^[n] 0 R := by
  have h := tsum_derivMass_mul_prod_pow_derivCensus L 0 n R
  rw [zero_mul] at h
  rw [← h, massAt]
  refine tsum_congr fun τ => ?_
  rw [Pi.zero_def, prod_zero_pow_derivCensus, mul_ite, mul_one, mul_zero]

end PricedGrammars.DerivationLaw

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

open DerivationLaw

omit [DecidableEq V] in
/-- On a skeleton, at proper rows `Q`, the iterates of the tree operator at the
rows law's production weights from a nonnegative real vector `y` are the real iterates
`𝔉_Q^n(y)` of the offspring system. -/
theorem iterate_treeStep_rowsLaw_eq_ofReal {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (n : ℕ) :
    (TreeSystem.treeStep (fun R p => (G.rowsLaw Q hQ).productionLaw R p))^[n]
      (fun S => ENNReal.ofReal (y S)) =
      fun R => ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n] y R) := by
  set F := G.offspringSystem Q hQ.1
  have hT : TreeSystem.treeStep (fun R p => (G.rowsLaw Q hQ).productionLaw R p) = F.eval := by
    rw [eval_offspringSystem Q hQ.1]
    congr 1
  have hnn : ∀ m S, 0 ≤ F.evalReal^[m] y S := by
    intro m
    induction m with
    | zero => exact hy
    | succ m ih =>
      intro S
      rw [Function.iterate_succ_apply']
      exact F.evalReal_nonneg ih S
  rw [hT]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, F.eval_ofReal (hnn n), Function.iterate_succ_apply']

/-- **The depth-census generating function.** On a skeleton, at proper rows `Q` whose derivations
from every rule carry total mass one, for `s ≥ 0`,
`Σ_τ Q(τ) Π_S s_S ^ (census of τ at depth n)(S) = 𝔉_Q^n(s)_R`, with `𝔉_Q` the offspring system of
`Q`. -/
theorem tsum_derivMass_rowsLaw_mul_prod_pow_derivCensus {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, mass (G.rowsLaw Q hQ) T = 1) {s : V → ℝ}
    (hs : ∀ S, 0 ≤ s S) (n : ℕ) (R : V) :
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ *
        ∏ S, ENNReal.ofReal (s S) ^ derivCensus τ n S =
      ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n] s R) := by
  have hm : (fun S => ENNReal.ofReal (s S)) * mass (G.rowsLaw Q hQ) =
      fun S => ENNReal.ofReal (s S) := by
    funext S
    rw [Pi.mul_apply, hcons, mul_one]
  rw [tsum_derivMass_mul_prod_pow_derivCensus, hm, iterate_treeStep_rowsLaw_eq_ofReal hQ hs]

/-- **The branching property on a census event.** On a skeleton, at proper rows `Q` whose
derivations from every rule carry total mass one, for `k ≤ n`, `j : V → ℕ` and `s ≥ 0`:
`Σ_τ Q(τ) [Z_k τ = j] Π_S s_S ^ Z_n τ (S) = Q(Z_k = j) · Π_S 𝔉_Q^{n-k}(s)_S ^ j_S`. Here `Z_k τ` is
the census of `τ` at depth `k` and `𝔉_Q` is the offspring system of `Q`. -/
theorem tsum_ite_derivCensus_rowsLaw_mul_prod_pow {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, mass (G.rowsLaw Q hQ) T = 1) {s : V → ℝ}
    (hs : ∀ S, 0 ≤ s S) {k n : ℕ} (hkn : k ≤ n) (R : V) (j : Census V) :
    (∑' τ : G.Derivation R, if derivCensus τ k = j then
        derivMass (G.rowsLaw Q hQ) τ * ∏ S, ENNReal.ofReal (s S) ^ derivCensus τ n S else 0) =
      (∑' τ : G.Derivation R, if derivCensus τ k = j then derivMass (G.rowsLaw Q hQ) τ else 0) *
        ∏ S, ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n - k] s S) ^ j S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hm : (fun S => ENNReal.ofReal (s S)) * mass (G.rowsLaw Q hQ) =
      fun S => ENNReal.ofReal (s S) := by
    funext S
    rw [Pi.mul_apply, hcons, mul_one]
  have h := tsum_ite_derivCensus_mul_prod_pow (G.rowsLaw Q hQ)
    (fun S => ENNReal.ofReal (s S)) k m R j
  rw [hm, iterate_treeStep_rowsLaw_eq_ofReal hQ hs] at h
  simp only [hcons, one_pow, Finset.prod_const_one, mul_one] at h
  rw [h, Nat.add_sub_cancel_left]

/-- **Survival to depth `n` on a census event.** On a skeleton, at proper rows `Q` whose derivations
from every rule carry total mass one, for `k ≤ n`, with `Z_k` the census at depth `k` and `𝔉_Q` the
offspring system of `Q`: `Q(n < height ∧ Z_k = j) = Q(Z_k = j) · (1 - Π_S 𝔉_Q^{n-k}(0)_S ^ j_S)`. -/
theorem tsum_lt_height_derivCensus_rowsLaw {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, mass (G.rowsLaw Q hQ) T = 1) {k n : ℕ}
    (hkn : k ≤ n) (R : V) (j : Census V) :
    (∑' τ : G.Derivation R, if n < height τ ∧ derivCensus τ k = j then
        derivMass (G.rowsLaw Q hQ) τ else 0) =
      (∑' τ : G.Derivation R, if derivCensus τ k = j then derivMass (G.rowsLaw Q hQ) τ else 0) *
        (1 - ∏ S, ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n - k] 0 S) ^ j S) := by
  set B := ∑' τ : G.Derivation R, if derivCensus τ k = j then derivMass (G.rowsLaw Q hQ) τ else 0
  set P := ∏ S, ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n - k] 0 S) ^ j S
  have h0 := tsum_ite_derivCensus_rowsLaw_mul_prod_pow hQ hcons (s := 0)
    (fun _ => le_refl 0) hkn R j
  simp only [Pi.zero_apply, ENNReal.ofReal_zero, prod_zero_pow_derivCensus] at h0
  have hsplit : B = (∑' τ : G.Derivation R, if n < height τ ∧ derivCensus τ k = j then
      derivMass (G.rowsLaw Q hQ) τ else 0) + B * P := by
    rw [← h0, ← ENNReal.tsum_add]
    refine tsum_congr fun τ => ?_
    by_cases hj : derivCensus τ k = j
    · by_cases hn : n < height τ
      · simp [hj, hn, not_le.2 hn]
      · simp [hj, hn, not_lt.1 hn]
    · simp [hj]
  have hB : B ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun τ => ?_).trans
      (mass_le_one (G.rowsLaw Q hQ) R))
    split_ifs
    · exact le_rfl
    · exact zero_le
  have hBP : B * P ≠ ⊤ := ENNReal.mul_ne_top hB (by
    refine ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [ENNReal.mul_sub fun _ _ => hB, mul_one]
  exact (ENNReal.sub_eq_of_eq_add hBP hsplit).symm

omit [DecidableEq V] in
open scoped Classical in
/-- **Survival to depth `n + 1` with root production `p`.** On a skeleton, at proper rows `Q` whose
derivations from every rule carry total mass one:
`Q(root production p ∧ n + 1 < height) = Q(p|R) · (1 - Π_S 𝔉_Q^n(0)_S ^ c_p(S))`, with `𝔉_Q` the
offspring system of `Q` and `c_p(S)` the number of references of `p` to `S`. -/
theorem tsum_root_lt_height_rowsLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, mass (G.rowsLaw Q hQ) T = 1) {R : V} (p : G.Production R) (n : ℕ) :
    ∑' τ : G.Derivation R, (if (∃ ch, τ = .node p ch) ∧ n + 1 < height τ then
        derivMass (G.rowsLaw Q hQ) τ else 0) =
      ENNReal.ofReal (Q R p) * (1 - ∏ S,
        ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n] 0 S) ^ G.mult R p S) := by
  classical
  set P := ∏ S, ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n] 0 S) ^ G.mult R p S
  have h0 := tsum_root_mul_prod_pow_derivCensus_succ (G.rowsLaw Q hQ) 0 p n
  have hz : (0 : V → ℝ≥0∞) * mass (G.rowsLaw Q hQ) = fun S => ENNReal.ofReal ((0 : V → ℝ) S) := by
    funext S
    simp
  rw [hz,
    iterate_treeStep_rowsLaw_eq_ofReal hQ (y := 0) (fun _ => le_refl 0),
    rowsLaw_productionLaw_apply]
    at h0
  simp only [Pi.zero_apply, prod_zero_pow_derivCensus] at h0
  have h1 := tsum_root_mul_prod_pow_derivCensus_succ (G.rowsLaw Q hQ) 1 p 0
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, one_mul,
    Function.iterate_zero_apply, hcons, rowsLaw_productionLaw_apply] at h1
  have hsplit : ENNReal.ofReal (Q R p) = (∑' τ : G.Derivation R,
      (if (∃ ch, τ = .node p ch) ∧ n + 1 < height τ then derivMass (G.rowsLaw Q hQ) τ else 0)) +
        ENNReal.ofReal (Q R p) * P := by
    rw [← h0, ← h1, ← ENNReal.tsum_add]
    refine tsum_congr fun τ => ?_
    by_cases hτ : ∃ ch, τ = .node p ch
    · by_cases hn : n + 1 < height τ
      · simp [hτ, hn, not_le.2 hn]
      · simp [hτ, hn, not_lt.1 hn]
    · simp [hτ]
  have hP : ENNReal.ofReal (Q R p) * P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, mul_one]
  exact (ENNReal.sub_eq_of_eq_add hP hsplit).symm

/-- **The mean depth census.** At proper rows `Q` whose derivations from `R` carry total mass one,
the expected number of nodes of rule `S` at depth `k` of a derivation from `R` is `(M_Q^k)(R, S)`,
with `M_Q` the mean matrix. -/
theorem tsum_derivMass_rowsLaw_mul_derivCensus {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hR : mass (G.rowsLaw Q hQ) R = 1) (k : ℕ) (S : V) :
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ * (derivCensus τ k S : ℝ≥0∞) =
      ENNReal.ofReal ((G.meanMatrix Q ^ k) R S) := by
  rw [← derivMoment, LawVisitation.derivMoment_eq_of_mass_eq_one _ k hR,
    SubcriticalCertificate.lawMeanMatrix_pow_apply, ← meanMatrix_prodProb_rowsLaw hQ,
    SubcriticalCertificate.meanMatrix_pow_apply, ENNReal.ofReal_coe_nnreal]

/-- **The mean projected census.** At proper rows `Q` whose derivations from `R` carry total mass
one, for `v ≥ 0`, the expectation of `⟨Z_k, v⟩`, `Z_k` the census at depth `k`, is `(M_Q^k v)_R`,
with `M_Q` the mean matrix. -/
theorem tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} (hR : mass (G.rowsLaw Q hQ) R = 1) (k : ℕ) {v : V → ℝ}
    (hv : ∀ S, 0 ≤ v S) :
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ *
        ENNReal.ofReal ((fun S => (derivCensus τ k S : ℝ)) ⬝ᵥ v) =
      ENNReal.ofReal ((G.meanMatrix Q ^ k *ᵥ v) R) := by
  have hM : ∀ S, 0 ≤ (G.meanMatrix Q ^ k) R S := fun S => by
    rw [← meanMatrix_prodProb_rowsLaw hQ, SubcriticalCertificate.meanMatrix_pow_apply]
    exact NNReal.coe_nonneg _
  have hτ : ∀ τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ *
      ENNReal.ofReal ((fun S => (derivCensus τ k S : ℝ)) ⬝ᵥ v) =
        ∑ S, derivMass (G.rowsLaw Q hQ) τ * (derivCensus τ k S : ℝ≥0∞) *
          ENNReal.ofReal (v S) := by
    intro τ
    rw [dotProduct, ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv S),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  rw [tsum_congr hτ, Summable.tsum_finsetSum fun S _ => ENNReal.summable, Matrix.mulVec,
    dotProduct, ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (hM S) (hv S)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ENNReal.tsum_mul_right, tsum_derivMass_rowsLaw_mul_derivCensus hQ hR,
    ENNReal.ofReal_mul (hM S)]

/-- **A right fixed vector is preserved in mean.** If moreover `M_Q v = v`, the expectation of
`⟨Z_k, v⟩` is `v R` at every depth `k`. Here `Q` is proper, the derivations from `R` carry total
mass one and `v` is nonnegative. -/
theorem tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct_of_mulVec_eq {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} (hR : mass (G.rowsLaw Q hQ) R = 1) (k : ℕ) {v : V → ℝ}
    (hv : ∀ S, 0 ≤ v S) (hvm : G.meanMatrix Q *ᵥ v = v) :
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ *
        ENNReal.ofReal ((fun S => (derivCensus τ k S : ℝ)) ⬝ᵥ v) = ENNReal.ofReal (v R) := by
  have hk : G.meanMatrix Q ^ k *ᵥ v = v := by
    induction k with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hvm, ih]
  rw [tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct hQ hR k hv, hk]

end PricedGrammars.Skeleton

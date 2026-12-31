/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.Law
import PricedGrammars.Countable.Finishing

/-!
# Count vectors and the count system on a countable skeleton

A *count vector* is a function `N ≥ 0` on productions, valued in `[0, ∞]`: the counts of a corpus,
the expected uses of a law, or any target. This module defines, on a countable skeleton, its rule
mass, flow conservation with a root mass and anchoring, the count frequencies `N(p)/N(R)`, the count
kernel, the count system `N(R)·x(R) = Σ_p N(p)·γ_x(p)` with its least solution, and the share map at
counts. It proves that the count system is the expected-charge equation read at the count
frequencies, that its least solution lies below every solution, that under flow conservation,
anchoring and finite rule masses a finite solution of finite pairing with the rule masses is the
least one, and that at the counts `v(R)·Q(p|R)` of a law `Q` (any positive finite `v`), where the
expected charge of `Q` is finite, the finite solutions are exactly that expected charge plus a
finite harmonic function of the mean matrix.

## Main definitions

* `CountableSkeleton.ruleMass`, `CountableSkeleton.countInflow` — `N(R) = Σ_p N(p)` and the
  counted inflow `Σ_T Σ_q N(q)·c_q(R)`.
* `CountableSkeleton.ConservesFlow`, `CountableSkeleton.UsedRefs`, `CountableSkeleton.IsAnchored`
  — flow conservation with a root mass, the references through productions of nonzero count,
  anchoring.
* `CountableSkeleton.countFreq`, `CountableSkeleton.countKernel` — the count frequencies and the
  count kernel (the mean matrix of the count frequencies).
* `CountableSkeleton.IsCountSystemSolution`, `CountableSkeleton.countSystemSolution` — the count
  system and its least solution, the expected charge of the count frequencies.
* `CountableSkeleton.shareAtCounts`, `CountableSkeleton.countSystemShares` — the share map at
  counts, and its value at the least solution.

## Main results

* `CountableSkeleton.isCountSystemSolution_iff` — where the rule mass is positive and finite, the
  count system is `x = d + K x` for the charge per node `d` and kernel `K` of the count frequencies.
* `CountableSkeleton.isCountSystemSolution_countSystemSolution`,
  `CountableSkeleton.countSystemSolution_le` — the least solution solves the count system and lies
  below every solution at every rule of positive finite mass; no hypothesis.
* `CountableSkeleton.eq_zero_of_isHarmonic_countKernel` — under flow conservation, anchoring and
  finite rule masses, a finite harmonic function of the count kernel of finite pairing with the
  rule masses vanishes at every rule of positive mass.
* `CountableSkeleton.eq_countSystemSolution_of_isCountSystemSolution` — under the same hypotheses
  a finite count-system solution of finite pairing with the rule masses is the least solution at
  every rule of positive mass.
* `CountableSkeleton.countSystem_expectedUses_eq_image` — at the counts `v(R)·Q(p|R)` of a law, `v`
  positive and finite at every rule and the expected charge `y` of `Q` finite, the finite
  solutions of the count system are exactly `y + 𝔥` with `𝔥` a finite harmonic function of `M_Q`;
  `CountableSkeleton.countSystemSolution_expectedUses` — the least is `y`;
  `CountableSkeleton.countSystem_expectedUses_unique_iff` — the solution is unique iff the only
  finite harmonic function is zero; `CountableSkeleton.countSystem_expectedUses` packages the
  three.

## Modeling decisions

* **Counts in `[0, ∞]`.** Count vectors are `[0, ∞]`-valued, as the countable library's rows are; a
  corpus has finite counts, expected uses may be infinite. The count system is imposed only at rules
  whose rule mass is positive and finite; elsewhere the count frequencies are zero (the junk value
  of `N(p)/N(R)` at `N(R) ∈ {0, ∞}`), so the least solution is `0` there.
* **The rule mass is the share scale.** `ruleMass` is defined as
  `CountableSkeleton.shareScale`: the row total is one
  object, called the rule mass on a count vector and the share scale on shares.
* **The least solution is an expected charge.** Dividing the count system by `N(R)` gives
  `x(R) = Σ_p (N(p)/N(R))·γ_x(p)`, the expected-charge equation read at the count frequencies; its
  least solution is `expectedCharge` of the count frequencies, the potential of their charge per
  node, i.e. the Neumann series of the count kernel. The count frequencies are a statistic of the
  count vector and the coefficients of the count system, never a law of the grammar and never
  installed: they are read only inside the count system and the share map at counts.
* **Shares in profile form.** The share map at counts is `N(p)·γ_x(p)/Σ_q N(q)·γ_x(q)` at a rule of
  positive mass, a row that sums to one where that denominator is positive and finite, and the base
  shares elsewhere (the finite library's map carries the factor `n_R`, absent on countable skeletons
  where a row may be infinite).
* **Uniqueness by pairing.** Instead of a spectral radius (unavailable on infinitely many rules)
  uniqueness pairs a harmonic function with the rule masses: flow conservation makes the pairing
  equal to itself plus the root-mass pairing, so a finite pairing kills the harmonic function at
  the roots, and anchoring carries the zero along productions of nonzero count.

## Scope

* The uniqueness theorem needs flow conservation, anchoring, finite rule masses and a finite pairing
  `Σ_R N(R)·x(R)`; a corpus meets all four. Without the pairing it fails: the counts of expected
  uses of a law with a finite expected charge and a nonzero finite harmonic function conserve flow,
  are anchored, and have more than one finite solution (`countSystem_expectedUses_eq_image`).
* The expected-uses theorems take `v` positive and finite at every rule; whether `v` is the
  tree-law visitation of the law is not used. Rules of zero or infinite `v` are not covered.
* No statement here reads derivations or a probability space; corpora are in another module.

## Tags

count vector, flow conservation, anchoring, count system, Neumann series, harmonic function,
share map at counts
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### Definitions -/

/-- **The rule mass** `N(R) = Σ_{p ∈ out(R)} N(p)` of a count vector: the same row total as the
share scale `CountableSkeleton.shareScale`, read on a count vector. -/
abbrev ruleMass (N : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ := G.shareScale N R

/-- **The counted inflow** `Σ_T Σ_{q ∈ out(T)} N(q)·c_q(R)` of a count vector at `R`: the counted
references to `R`. -/
def countInflow (N : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ := ∑' T, G.meanMatrix N T R

/-- A count vector **conserves flow** with root mass `a`: at every rule the rule mass is the root
mass plus the counted inflow, `N(R) = a(R) + Σ_T Σ_q N(q)·c_q(R)`. -/
def ConservesFlow (N : ∀ R, G.Production R → ℝ≥0∞) (a : V → ℝ≥0∞) : Prop :=
  ∀ R, G.ruleMass N R = a R + G.countInflow N R

/-- `T` **references `S` through a counted production**: some production `q` of `T` with
`N(q) ≠ 0` references `S`. -/
def UsedRefs (N : ∀ R, G.Production R → ℝ≥0∞) (T S : V) : Prop :=
  ∃ q : G.Production T, N T q ≠ 0 ∧ G.mult T q S ≠ 0

/-- A count vector is **anchored** at a root mass `a`: every rule of nonzero mass is reached from a
rule with `a ≠ 0` along references through productions of nonzero count. -/
def IsAnchored (N : ∀ R, G.Production R → ℝ≥0∞) (a : V → ℝ≥0∞) : Prop :=
  ∀ R, G.ruleMass N R ≠ 0 → ∃ T, a T ≠ 0 ∧ Relation.ReflTransGen (G.UsedRefs N) T R

/-- **The count frequencies** `N(p)/N(R)`, the relative frequency of each production at its rule:
a statistic of the count vector and the coefficient of the count system, never a law and never
installed. JUNK VALUE: `0` at a rule whose rule mass is `0` or `∞`. -/
def countFreq (N : ∀ R, G.Production R → ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => N R p / G.ruleMass N R

/-- **The count kernel** `M_N(R,S) = Σ_p (N(p)/N(R))·c_p(S)`: the mean matrix of the count
frequencies. -/
def countKernel (N : ∀ R, G.Production R → ℝ≥0∞) : NonnegKernel V :=
  G.meanMatrix (G.countFreq N)

/-- `x` **solves the count system** of `N` at the charge `γ`: at every rule of positive finite
mass, `N(R)·x(R) = Σ_p N(p)·γ_x(p)`. -/
def IsCountSystemSolution (γ : ∀ R, G.Production R → ℝ≥0) (N : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : Prop :=
  ∀ R, G.ruleMass N R ≠ 0 → G.ruleMass N R ≠ ⊤ →
    G.ruleMass N R * x R = ∑' p, N R p * G.prodCharge γ x p

/-- **The least solution of the count system**: the expected charge of the count frequencies, the
Neumann series `Σ_k M_N^k d_N` of the count kernel at the charge per node of the count
frequencies. -/
def countSystemSolution (γ : ∀ R, G.Production R → ℝ≥0) (N : ∀ R, G.Production R → ℝ≥0∞) :
    V → ℝ≥0∞ :=
  G.expectedCharge γ (G.countFreq N)

/-- **The share map at counts** `𝔪_x[N]` at a charge `γ`, base shares `m⁰` and a state `x`: at a
rule of nonzero mass the row `N(p)·γ_x(p)/Σ_q N(q)·γ_x(q)`; at a rule of zero mass `m⁰`. The
division is that of `[0, ∞]`: at a rule of nonzero mass the share is `0` where the series is `0` or
`∞`. -/
def shareAtCounts (γ : ∀ R, G.Production R → ℝ≥0) (m0 : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (N : ∀ R, G.Production R → ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => if G.ruleMass N R = 0 then m0 R p else
    N R p * G.prodCharge γ x p / ∑' q, N R q * G.prodCharge γ x q

/-- **The shares of a count vector**: the share map at counts read at the least solution of the
count system. -/
def countSystemShares (γ : ∀ R, G.Production R → ℝ≥0) (m0 : ∀ R, G.Production R → ℝ≥0∞)
    (N : ∀ R, G.Production R → ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  G.shareAtCounts γ m0 (G.countSystemSolution γ N) N

variable {G}

/-! ### The count frequencies -/

theorem ruleMass_apply (N : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.ruleMass N R = ∑' p, N R p := G.shareScale_apply N R

theorem countFreq_apply (N : ∀ R, G.Production R → ℝ≥0∞) (R : V) (p : G.Production R) :
    G.countFreq N R p = N R p / G.ruleMass N R := rfl

/-- A production of a rule of zero mass has zero count. -/
theorem eq_zero_of_ruleMass_eq_zero {N : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (h : G.ruleMass N R = 0) (p : G.Production R) : N R p = 0 :=
  ENNReal.tsum_eq_zero.mp h p

/-- The rule mass times a count frequency is the count, at a rule of finite mass. -/
theorem ruleMass_mul_countFreq {N : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (hR : G.ruleMass N R ≠ ⊤) (p : G.Production R) :
    G.ruleMass N R * G.countFreq N R p = N R p := by
  by_cases h0 : G.ruleMass N R = 0
  · rw [h0, zero_mul, eq_zero_of_ruleMass_eq_zero h0 p]
  · exact ENNReal.mul_div_cancel h0 hR

/-- The rule mass times the count kernel is the mean matrix of the counts, at a rule of finite
mass. -/
theorem ruleMass_mul_countKernel {N : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (hR : G.ruleMass N R ≠ ⊤) (S : V) :
    G.ruleMass N R * G.countKernel N R S = G.meanMatrix N R S := by
  rw [countKernel, meanMatrix_apply, meanMatrix_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun p => by rw [← mul_assoc, ruleMass_mul_countFreq hR]

/-- The count frequencies sum to one at a rule of positive finite mass. -/
theorem tsum_countFreq {N : ∀ R, G.Production R → ℝ≥0∞} {R : V} (h0 : G.ruleMass N R ≠ 0)
    (hR : G.ruleMass N R ≠ ⊤) : ∑' p, G.countFreq N R p = 1 := by
  simp only [countFreq_apply, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← ruleMass_apply, ENNReal.mul_inv_cancel h0 hR]

/-- The count frequencies vanish at a rule of zero or infinite mass. -/
theorem countFreq_eq_zero_of_ruleMass {N : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (h : G.ruleMass N R = 0 ∨ G.ruleMass N R = ⊤) (p : G.Production R) :
    G.countFreq N R p = 0 := by
  rcases h with h | h
  · rw [countFreq_apply, eq_zero_of_ruleMass_eq_zero h p, ENNReal.zero_div]
  · rw [countFreq_apply, h, ENNReal.div_top]

/-- The rule mass times a count frequency is at most the count, at every rule. -/
theorem ruleMass_mul_countFreq_le (N : ∀ R, G.Production R → ℝ≥0∞) (R : V) (p : G.Production R) :
    G.ruleMass N R * G.countFreq N R p ≤ N R p := by
  by_cases hR : G.ruleMass N R = ⊤
  · rw [countFreq_eq_zero_of_ruleMass (Or.inr hR), mul_zero]
    exact zero_le
  · exact (ruleMass_mul_countFreq hR p).le

/-- The rule mass times the count kernel is at most the mean matrix of the counts, at every
rule. -/
theorem ruleMass_mul_countKernel_le (N : ∀ R, G.Production R → ℝ≥0∞) (R S : V) :
    G.ruleMass N R * G.countKernel N R S ≤ G.meanMatrix N R S := by
  rw [countKernel, meanMatrix_apply, meanMatrix_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun p => by
    rw [← mul_assoc]
    exact mul_le_mul_left (ruleMass_mul_countFreq_le N R p) _

/-! ### The count system -/

/-- **The count system is the expected-charge equation read at the count frequencies**: at a rule of
positive finite mass, `N(R)·x(R) = Σ_p N(p)·γ_x(p)` iff `x(R) = d(R) + (K x)(R)`. -/
theorem isCountSystemSolution_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (N : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) :
    G.IsCountSystemSolution γ N x ↔ ∀ R, G.ruleMass N R ≠ 0 → G.ruleMass N R ≠ ⊤ →
      x R = (G.chargePerNode γ (G.countFreq N) + G.countKernel N • x) R := by
  refine forall_congr' fun R => imp_congr_right fun h0 => imp_congr_right fun hR => ?_
  rw [countKernel, chargePerNode_add_meanMatrix_smul_apply]
  have hsum : ∑' p, N R p * G.prodCharge γ x p =
      G.ruleMass N R * ∑' p, G.countFreq N R p * G.prodCharge γ x p := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by rw [← mul_assoc, ruleMass_mul_countFreq hR]
  rw [hsum]
  exact ENNReal.mul_right_inj h0 hR

/-- **The least solution solves the count system**. -/
theorem isCountSystemSolution_countSystemSolution (γ : ∀ R, G.Production R → ℝ≥0)
    (N : ∀ R, G.Production R → ℝ≥0∞) :
    G.IsCountSystemSolution γ N (G.countSystemSolution γ N) := by
  rw [isCountSystemSolution_iff]
  intro R _ _
  exact congrFun (expectedCharge_eq γ (G.countFreq N)) R

/-- The least solution vanishes at a rule of zero mass. -/
theorem countSystemSolution_eq_zero {γ : ∀ R, G.Production R → ℝ≥0}
    {N : ∀ R, G.Production R → ℝ≥0∞} {R : V} (h : G.ruleMass N R = 0) :
    G.countSystemSolution γ N R = 0 := by
  rw [countSystemSolution, expectedCharge_eq_tsum_rows_mul_prodCharge]
  refine ENNReal.tsum_eq_zero.mpr fun p => ?_
  rw [countFreq_apply, eq_zero_of_ruleMass_eq_zero h p, ENNReal.zero_div, zero_mul]

/-- **The least solution lies below every solution** of the count system, at every rule of
positive finite mass. -/
theorem countSystemSolution_le {γ : ∀ R, G.Production R → ℝ≥0}
    {N : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsCountSystemSolution γ N x)
    {R : V} (h0 : G.ruleMass N R ≠ 0) (hR : G.ruleMass N R ≠ ⊤) :
    G.countSystemSolution γ N R ≤ x R := by
  classical
  rw [isCountSystemSolution_iff] at hx
  set x' : V → ℝ≥0∞ := fun S => if G.ruleMass N S ≠ 0 ∧ G.ruleMass N S ≠ ⊤ then x S else 0
    with hx'
  have hle : x' ≤ x := fun S => by
    simp only [hx']
    split_ifs <;> simp
  have hsup : G.chargePerNode γ (G.countFreq N) + G.countKernel N • x' ≤ x' := by
    intro S
    by_cases hS : G.ruleMass N S ≠ 0 ∧ G.ruleMass N S ≠ ⊤
    · calc (G.chargePerNode γ (G.countFreq N) + G.countKernel N • x') S
            ≤ (G.chargePerNode γ (G.countFreq N) + G.countKernel N • x) S :=
              add_le_add le_rfl (NonnegKernel.smul_mono_right _ hle S)
          _ = x S := (hx S hS.1 hS.2).symm
          _ = x' S := by simp only [hx', if_pos hS]
    · rw [countKernel, chargePerNode_add_meanMatrix_smul_apply]
      have hz : ∀ p, G.countFreq N S p = 0 := fun p =>
        countFreq_eq_zero_of_ruleMass (by tauto) p
      simp [hz]
  calc G.countSystemSolution γ N R ≤ x' R := expectedCharge_le_of_le hsup R
    _ = x R := by simp only [hx', if_pos (And.intro h0 hR)]

/-! ### Uniqueness by pairing -/

/-- **The pairing identity**: for a count vector of finite rule masses, the pairing of the rule
masses with the count kernel applied to `h` is the pairing of the counted inflow with `h`. -/
theorem tsum_ruleMass_mul_countKernel_smul {N : ∀ R, G.Production R → ℝ≥0∞}
    (hfin : ∀ R, G.ruleMass N R ≠ ⊤) (h : V → ℝ≥0∞) :
    ∑' R, G.ruleMass N R * (G.countKernel N • h) R = ∑' S, G.countInflow N S * h S := by
  calc ∑' R, G.ruleMass N R * (G.countKernel N • h) R
        = ∑' R, ∑' S, G.meanMatrix N R S * h S := tsum_congr fun R => by
          rw [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun S => by rw [← mul_assoc, ruleMass_mul_countKernel (hfin R)]
    _ = ∑' S, ∑' R, G.meanMatrix N R S * h S := ENNReal.tsum_comm
    _ = ∑' S, G.countInflow N S * h S := tsum_congr fun S => by
          rw [countInflow, ENNReal.tsum_mul_right]

/-- A count kernel entry is nonzero where the row rule references the column rule through a
production of nonzero count, at a row of finite mass. -/
theorem countKernel_ne_zero {N : ∀ R, G.Production R → ℝ≥0∞} {T S : V}
    (hT : G.ruleMass N T ≠ ⊤) (h : G.UsedRefs N T S) : G.countKernel N T S ≠ 0 := by
  obtain ⟨q, hq, hb⟩ := h
  rw [countKernel, meanMatrix_apply]
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum q))
  refine ENNReal.mul_pos ?_ (by exact_mod_cast hb)
  rw [countFreq_apply, ne_eq, ENNReal.div_eq_zero_iff, not_or]
  exact ⟨hq, hT⟩

/-- **A harmonic function of the count kernel vanishes on the counted rules**: for a count vector
that conserves flow with root mass `a`, is anchored at `a` and has finite rule masses, a harmonic
function `h` of its count kernel with `Σ_R N(R)·h(R) < ∞` vanishes at every rule of nonzero mass. -/
theorem eq_zero_of_isHarmonic_countKernel {N : ∀ R, G.Production R → ℝ≥0∞} {a : V → ℝ≥0∞}
    (hc : G.ConservesFlow N a) (ha : G.IsAnchored N a) (hfin : ∀ R, G.ruleMass N R ≠ ⊤)
    {h : V → ℝ≥0∞} (hh : (G.countKernel N).IsHarmonic h)
    (hpair : ∑' R, G.ruleMass N R * h R ≠ ⊤) {R : V} (hR : G.ruleMass N R ≠ 0) : h R = 0 := by
  have key : ∑' R, G.ruleMass N R * h R = ∑' R, G.countInflow N R * h R := by
    conv_lhs => rw [← hh]
    exact tsum_ruleMass_mul_countKernel_smul hfin h
  have hsplit : ∑' R, G.ruleMass N R * h R =
      ∑' R, a R * h R + ∑' R, G.ruleMass N R * h R := by
    calc ∑' R, G.ruleMass N R * h R = ∑' R, (a R * h R + G.countInflow N R * h R) :=
          tsum_congr fun R => by rw [hc R, add_mul]
      _ = _ := by rw [ENNReal.tsum_add, ← key]
  have haz : ∑' R, a R * h R = 0 := by
    have h2 : 0 + ∑' R, G.ruleMass N R * h R = ∑' R, a R * h R + ∑' R, G.ruleMass N R * h R := by
      rw [zero_add]; exact hsplit
    exact ((ENNReal.add_left_inj hpair).mp h2).symm
  obtain ⟨T, hT, hTR⟩ := ha R hR
  have hT0 : h T = 0 := by
    have := ENNReal.tsum_eq_zero.mp haz T
    exact (mul_eq_zero.mp this).resolve_left hT
  induction hTR with
  | refl => exact hT0
  | @tail U S _ hUS ih =>
    have hU := ih (by
      obtain ⟨q, hq, -⟩ := hUS
      exact fun h0 => hq (eq_zero_of_ruleMass_eq_zero h0 q))
    have hK := countKernel_ne_zero (hfin U) hUS
    have hle : G.countKernel N U S * h S ≤ h U := by
      conv_rhs => rw [← hh]
      rw [NonnegKernel.smul_apply]
      exact ENNReal.le_tsum (f := fun S => G.countKernel N U S * h S) S
    rw [hU, nonpos_iff_eq_zero] at hle
    exact (mul_eq_zero.mp hle).resolve_left hK

/-- **A finite solution of finite pairing is the least solution**: for a count vector that conserves
flow with root mass `a`, is anchored at `a` and has finite rule masses, every solution `x` of the
count system finite at the rules of nonzero mass with `Σ_R N(R)·x(R) < ∞` equals the least
solution at every rule of nonzero mass. -/
theorem eq_countSystemSolution_of_isCountSystemSolution {γ : ∀ R, G.Production R → ℝ≥0}
    {N : ∀ R, G.Production R → ℝ≥0∞} {a : V → ℝ≥0∞} (hc : G.ConservesFlow N a)
    (ha : G.IsAnchored N a) (hfin : ∀ R, G.ruleMass N R ≠ ⊤) {x : V → ℝ≥0∞}
    (hx : G.IsCountSystemSolution γ N x) (hxfin : ∀ R, G.ruleMass N R ≠ 0 → x R ≠ ⊤)
    (hpair : ∑' R, G.ruleMass N R * x R ≠ ⊤) {R : V} (hR : G.ruleMass N R ≠ 0) :
    x R = G.countSystemSolution γ N R := by
  classical
  rw [isCountSystemSolution_iff] at hx
  set x' : V → ℝ≥0∞ := fun S => if G.ruleMass N S = 0 then 0 else x S with hx'
  have hrow0 : ∀ S, G.ruleMass N S = 0 →
      (G.chargePerNode γ (G.countFreq N) + G.countKernel N • x') S = 0 := fun S hS => by
    rw [countKernel, chargePerNode_add_meanMatrix_smul_apply]
    refine ENNReal.tsum_eq_zero.mpr fun p => ?_
    rw [countFreq_eq_zero_of_ruleMass (Or.inl hS) p, zero_mul]
  have hsupp : ∀ S T, G.countKernel N S T ≠ 0 → G.ruleMass N T ≠ 0 := by
    intro S T hST hT
    rw [countKernel, meanMatrix_apply] at hST
    obtain ⟨p, hp⟩ : ∃ p, G.countFreq N S p * G.mult S p T ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hST (ENNReal.tsum_eq_zero.mpr hcon)
    have hpN : N S p ≠ 0 := fun h0 => hp (by rw [countFreq_apply, h0, ENNReal.zero_div, zero_mul])
    have hb : G.mult S p T ≠ 0 := fun h0 => hp (by rw [h0, Nat.cast_zero, mul_zero])
    have hin : G.countInflow N T ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum S))
      refine lt_of_lt_of_le ?_ (ENNReal.le_tsum p)
      exact ENNReal.mul_pos hpN (by exact_mod_cast hb)
    have hcT := hc T
    rw [hT] at hcT
    exact hin (add_eq_zero.mp hcT.symm).2
  have hKx : ∀ S, (G.countKernel N • x') S = (G.countKernel N • x) S := fun S => by
    rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
    refine tsum_congr fun T => ?_
    by_cases hST : G.countKernel N S T = 0
    · rw [hST, zero_mul, zero_mul]
    · simp only [hx', if_neg (hsupp S T hST)]
  have hfix : x' = G.chargePerNode γ (G.countFreq N) + G.countKernel N • x' := by
    funext S
    by_cases hS : G.ruleMass N S = 0
    · rw [hrow0 S hS]; simp only [hx', if_pos hS]
    · rw [Pi.add_apply, hKx S]
      simp only [hx', if_neg hS]
      exact hx S hS (hfin S)
  have hx'fin : ∀ S, x' S ≠ ⊤ := fun S => by
    simp only [hx']
    split_ifs with hS
    · exact ENNReal.zero_ne_top
    · exact hxfin S hS
  obtain ⟨hH, -, hdec⟩ := NonnegKernel.riesz_decomposition hfix hx'fin
  have hpair' : ∑' S, G.ruleMass N S * (G.countKernel N).harmonicPart x' S ≠ ⊤ := by
    refine ne_top_of_le_ne_top hpair (ENNReal.tsum_le_tsum fun S => mul_le_mul_right ?_ _)
    refine ((G.countKernel N).harmonicPart_le x' S).trans ?_
    simp only [hx']
    split_ifs <;> simp
  have hH0 := eq_zero_of_isHarmonic_countKernel hc ha hfin hH hpair' hR
  have := congrFun hdec R
  rw [Pi.add_apply, hH0, add_zero] at this
  simp only [hx', if_neg hR] at this
  exact this.symm

/-! ### The count system at the expected uses of a law -/

section ExpectedUses

variable {γ : ∀ R, G.Production R → ℝ≥0} (Q : G.ProperLaw) {v : V → ℝ≥0∞}

/-- The rule mass of the counts `v(R)·Q(p|R)` of a law `Q` is `v(R)`. -/
theorem ruleMass_expectedUses (v : V → ℝ≥0∞) (R : V) :
    G.ruleMass (fun R p => v R * Q.rows R p) R = v R := by
  rw [ruleMass_apply, ENNReal.tsum_mul_left, Q.tsum_rows, mul_one]

/-- The count frequencies of the counts `v(R)·Q(p|R)` of a law `Q` are the rows of `Q`, for `v`
positive and finite at every rule. -/
theorem countFreq_expectedUses (hv0 : ∀ R, v R ≠ 0) (hvt : ∀ R, v R ≠ ⊤) :
    G.countFreq (fun R p => v R * Q.rows R p) = Q.rows := by
  funext R p
  rw [countFreq_apply, ruleMass_expectedUses]
  rw [mul_comm]
  exact ENNReal.mul_div_cancel_right (hv0 R) (hvt R)

/-- **At expected uses the least solution is the law's expected charge**: at the counts
`v(R)·Q(p|R)`, for any `v` positive and finite at every rule. -/
theorem countSystemSolution_expectedUses (hv0 : ∀ R, v R ≠ 0) (hvt : ∀ R, v R ≠ ⊤) :
    G.countSystemSolution γ (fun R p => v R * Q.rows R p) = G.expectedCharge γ Q.rows := by
  rw [countSystemSolution, countFreq_expectedUses Q hv0 hvt]

/-- **At expected uses the count system is the law's expected-charge equation**: at the counts
`v(R)·Q(p|R)` of a law `Q`, `v` positive and finite at every rule, `x` solves the count system iff
`x = d_Q + M_Q x`. -/
theorem isCountSystemSolution_expectedUses_iff (hv0 : ∀ R, v R ≠ 0) (hvt : ∀ R, v R ≠ ⊤)
    (x : V → ℝ≥0∞) :
    G.IsCountSystemSolution γ (fun R p => v R * Q.rows R p) x ↔
      x = G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • x := by
  rw [isCountSystemSolution_iff, countKernel, countFreq_expectedUses Q hv0 hvt]
  simp only [ruleMass_expectedUses]
  exact ⟨fun h => funext fun R => h R (hv0 R) (hvt R), fun h R _ _ => congrFun h R⟩

/-- **The count system at expected uses has the fibre as its solution set**: at the counts
`v(R)·Q(p|R)` of a law `Q`, `v` positive and finite at every rule, and where the expected charge `y`
of `Q` is finite, the solutions finite at every rule are exactly `y + 𝔥` with `𝔥` a harmonic
function of the mean matrix `M_Q` finite at every rule. -/
theorem countSystem_expectedUses_eq_image (hv0 : ∀ R, v R ≠ 0) (hvt : ∀ R, v R ≠ ⊤)
    (hy : ∀ R, G.expectedCharge γ Q.rows R ≠ ⊤) :
    {x | G.IsCountSystemSolution γ (fun R p => v R * Q.rows R p) x ∧ ∀ R, x R ≠ ⊤} =
      (G.expectedCharge γ Q.rows + ·) ''
        {h | (G.meanMatrix Q.rows).IsHarmonic h ∧ ∀ R, h R ≠ ⊤} := by
  rw [expectedCharge, NonnegKernel.image_potential_add_eq hy]
  ext x
  simp only [Set.mem_ofPred_eq, isCountSystemSolution_expectedUses_iff Q hv0 hvt]

/-- **Uniqueness at expected uses holds iff the harmonic cone is zero**: at the counts `v(R)·Q(p|R)`
of a law `Q`, `v` positive and finite, the expected charge `y` of `Q` finite, the count system has
`y` as its only solution finite at every rule iff the only harmonic function of `M_Q` finite at
every rule is `0`. -/
theorem countSystem_expectedUses_unique_iff (hv0 : ∀ R, v R ≠ 0) (hvt : ∀ R, v R ≠ ⊤)
    (hy : ∀ R, G.expectedCharge γ Q.rows R ≠ ⊤) :
    (∀ x, G.IsCountSystemSolution γ (fun R p => v R * Q.rows R p) x → (∀ R, x R ≠ ⊤) →
        x = G.expectedCharge γ Q.rows) ↔
      ∀ h, (G.meanMatrix Q.rows).IsHarmonic h → (∀ R, h R ≠ ⊤) → h = 0 := by
  have himg := countSystem_expectedUses_eq_image (γ := γ) Q hv0 hvt hy
  constructor
  · intro H h hh hfin
    have hmem : G.expectedCharge γ Q.rows + h ∈
        {x | G.IsCountSystemSolution γ (fun R p => v R * Q.rows R p) x ∧ ∀ R, x R ≠ ⊤} := by
      rw [himg]; exact ⟨h, ⟨hh, hfin⟩, rfl⟩
    have := H _ hmem.1 hmem.2
    exact NonnegKernel.injective_potential_add (K := G.meanMatrix Q.rows) hy
      (this.trans (add_zero _).symm)
  · intro H x hx hfin
    have hmem : x ∈ {x | G.IsCountSystemSolution γ (fun R p => v R * Q.rows R p) x ∧
        ∀ R, x R ≠ ⊤} := ⟨hx, hfin⟩
    rw [himg] at hmem
    obtain ⟨h, ⟨hh, hhfin⟩, rfl⟩ := hmem
    rw [H h hh hhfin]
    exact add_zero _

/-- **The count system at expected uses** (packaged): at the counts `v(R)·Q(p|R)` of a law `Q`, `v`
positive and finite, the expected charge `y` of `Q` finite, the finite solutions are `y + 𝔥` over
the finite harmonic functions `𝔥` of `M_Q`, the least solution is `y`, and the solution is unique
iff `0` is the only finite harmonic function. -/
theorem countSystem_expectedUses (hv0 : ∀ R, v R ≠ 0) (hvt : ∀ R, v R ≠ ⊤)
    (hy : ∀ R, G.expectedCharge γ Q.rows R ≠ ⊤) :
    {x | G.IsCountSystemSolution γ (fun R p => v R * Q.rows R p) x ∧ ∀ R, x R ≠ ⊤} =
        (G.expectedCharge γ Q.rows + ·) ''
          {h | (G.meanMatrix Q.rows).IsHarmonic h ∧ ∀ R, h R ≠ ⊤} ∧
      G.countSystemSolution γ (fun R p => v R * Q.rows R p) = G.expectedCharge γ Q.rows ∧
      ((∀ x, G.IsCountSystemSolution γ (fun R p => v R * Q.rows R p) x → (∀ R, x R ≠ ⊤) →
          x = G.expectedCharge γ Q.rows) ↔
        ∀ h, (G.meanMatrix Q.rows).IsHarmonic h → (∀ R, h R ≠ ⊤) → h = 0) :=
  ⟨countSystem_expectedUses_eq_image Q hv0 hvt hy, countSystemSolution_expectedUses Q hv0 hvt,
    countSystem_expectedUses_unique_iff Q hv0 hvt hy⟩

end ExpectedUses

end CountableSkeleton

end PricedGrammars

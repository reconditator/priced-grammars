/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Pricing.ShareScaleChart
import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.Probability.GaltonWatson.KolmogorovSurvival
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingGenerations
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# A witness: the deep root and the dial's limit above two critical components

On `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩⟨B⟩ | b`, read at the law `(1/2, 1/2)` at `s`
and at `A` and `(1/3, 2/3)` at `B`, the two components `{A}` and `{B}` are both critical (mean
one) and neither reaches the other. Two readings of the critical law at `s` are computed:

* the deep root — among the derivations from `s` with a node at depth `n`, the share whose root
  applies `s → ⟨A⟩` — tends to `2/3`, whatever the charge;
* the read-off `m′(𝔰)` at `s` along the dial, as the share scale `𝔰` falls to `ρ = 1`, tends at
  `s → ⟨A⟩` to `2·d_A/(d_A + d_B)` when `d_A + d_B ≠ 0`, where `d_R = Σ_p Q(p|R)·γ(p)` is the charge
  per node: it depends on the charge. At the unit charge it is `(1, 1)` at every share scale, so
  divided by `n_s = 2` it gives the root law `(1/2, 1/2)`; at a positive charge with `d_A = 2`,
  `d_B = 1` its limit is `(4/3, ·)`, which divided by `n_s` gives the deep root's `2/3`.

At an irreducible mean matrix with a positive fixed vector `v` the two readings are one law,
`Q(p|R)·Σ_S c_p(S)·v_S/v_R`, the first by `Skeleton.tendsto_root_cond_lt_height` and the second
(times `n_R`) by `Skeleton.tendsto_shareScaleReadOff_of_isIrreducible`. Here the mean matrix is
reducible: above two critical components that cannot reach each other the wall at a rule is a
segment, not a point (the hull theorems `Skeleton.mapClusterPt_chartInv_mem_convexHull_of_maximal`
and `Skeleton.exists_tendsto_chartInv_of_mem_convexHull`, with two maximal components), and the
limits computed here are points of it — at `s`, whose two productions make every closed share
vector a point `(x, 2 − x)` with `0 ≤ x ≤ 2`, the deep root's `n_s·(2/3, 1/3) = (4/3, 2/3)` and
the unit charge's `(1, 1)` are two different points.

## Main definitions

* `ReducibleDeepRootWitness.twoCritical` — the skeleton.
* `ReducibleDeepRootWitness.twoCriticalLaw` — the critical law read on it.

## Main results

* `ReducibleDeepRootWitness.tendsto_root_cond_lt_height_twoCriticalLaw` — the deep root tends to
  `2/3` at `s → ⟨A⟩`.
* `ReducibleDeepRootWitness.rootFormula_depends_on_rightVector` — `𝟙` and `(3/2, 2, 1)` are both
  positive right fixed vectors, and the root formula `Q(p|s)·Σ_S c_p(S)·v_S/v_s` at `s → ⟨A⟩` is
  `1/2` at the first and `2/3` at the second.
* `ReducibleDeepRootWitness.shareScaleReadOff_unit_twoCriticalLaw` — at the unit charge the
  read-off at `s` is `(1, 1)` at every share scale `𝔰 > 1`.
* `ReducibleDeepRootWitness.readOffLimit_depends_on_charge` — at every charge whose charges per node
  at `A` and `B` have a nonzero sum, the read-off at `s → ⟨A⟩` tends to `2·d_A/(d_A + d_B)` as `𝔰 ↓
  1`.
* `ReducibleDeepRootWitness.deepRoot_ne_readOffLimit` — the assembled witness: the law is proper
  and strictly positive on a productive skeleton reachable from `s`, `ρ(M_Q) = 1`,
  `M_Q` is reducible with no positive left fixed vector and the positive right fixed vector `𝟙`;
  the deep root tends to `2/3` while the root law at `v = 𝟙` is `1/2`; the read-off at the unit
  charge is `(1, 1)` along the dial and in its limit; at one positive charge the limit at
  `s → ⟨A⟩` is `4/3`.

## Modeling decisions

* "A node at depth `n`" is `n < DerivationLaw.height τ`, and "the root applies `s → ⟨A⟩`" is
  `∃ ch, τ = .node 0 ch`, decided classically — the family of
  `Skeleton.tendsto_root_cond_lt_height`; the deep root is the limit along `n → ∞` of the ratio of
  the two masses under the law's derivation law `Skeleton.rowsLaw`.
* The read-off is `Skeleton.shareScaleReadOff`, which carries the factor `n_s`; "the dial falls to
  `ρ`" is the limit from above, `𝓝[>]` at `ρ(M_Q)`, which is `1` here.
* The law is a law that is read, not the output of a pricing: it is critical, and the statements
  are about what the deep root and the dial read from it.
* The deep root goes through the coordinates `A` and `B` of the offspring system's orbit, which
  are the orbits of the one-type generating functions `t ↦ 1/2 + t²/2` and `t ↦ 2/3 + t³/3`; their
  rates are `GaltonWatson.tendsto_mul_one_sub_iterate_twoPoint` at `j = 2` and `j = 3`.

## Scope

* One grammar and one law; the module does not instantiate the hull theorems on it, and it does
  not determine which point of the segment a given approach reaches beyond the two computed here.
* The limit at a general charge is stated at `s → ⟨A⟩` only; at the unit charge both productions
  are covered.
* The irreducibility of the mean matrix is not the only hypothesis of
  `Skeleton.tendsto_root_cond_lt_height` that fails here: no positive left fixed vector exists
  either. The positive right fixed vectors are not unique, and the root formula of that statement
  depends on which is taken: `1/2` at `v = 𝟙`, and `2/3`, the deep root's limit, at
  `v = (3/2, 2, 1)` (`ReducibleDeepRootWitness.rootFormula_depends_on_rightVector`).
* Every hypothesis of `Skeleton.tendsto_shareScaleReadOff_of_isIrreducible` other than
  irreducibility holds, at every positive charge.

## Tags

witness, deep root, critical component, wall, dial, reducible
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix

namespace PricedGrammars

namespace ReducibleDeepRootWitness

open Skeleton

/-- The witness skeleton `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩⟨B⟩ | b` (rules
`0 = s`, `1 = A`, `2 = B`; production `0` of each rule is its first listed production; tokens are
not part of a skeleton). -/
@[reducible] def twoCritical : Skeleton (Fin 3) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 ∧ p.val = 0 ∧ S = 1 then 1
    else if R = 0 ∧ p.val = 1 ∧ S = 2 then 1
    else if R = 1 ∧ p.val = 0 ∧ S = 1 then 2
    else if R = 2 ∧ p.val = 0 ∧ S = 2 then 3
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The witness law: `(1/2, 1/2)` at `s` and at `A`, `(1/3, 2/3)` at `B`. Both components
`{A}` and `{B}` have mean one. -/
@[reducible] def twoCriticalLaw : twoCritical.ProdFun :=
  fun R p => if R = 2 then (if p.val = 0 then 1 / 3 else 2 / 3) else 1 / 2

/-- A mean-matrix entry of the witness skeleton is the sum over its two productions. -/
theorem meanMatrix_twoCritical_apply (Q : twoCritical.ProdFun) (R S : Fin 3) :
    twoCritical.meanMatrix Q R S =
      Q R 0 * (twoCritical.mult R 0 S : ℝ) + Q R 1 * (twoCritical.mult R 1 S : ℝ) :=
  Fin.sum_univ_two (fun p : Fin 2 => Q R p * (twoCritical.mult R p S : ℝ))

/-- The mean matrix of the witness law: `s` refers to `A` and to `B` with mean `1/2` each, and
`A`, `B` refer only to themselves, with mean one. -/
theorem meanMatrix_twoCriticalLaw :
    twoCritical.meanMatrix twoCriticalLaw = !![0, 1 / 2, 1 / 2; 0, 1, 0; 0, 0, 1] := by
  ext i j
  rw [meanMatrix_twoCritical_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff]

/-- Every rule of the witness skeleton derives, and every rule is reachable from `s`. -/
theorem twoCritical_admissible :
    twoCritical.Productive ∧ twoCritical.IsPreconditioned 0 := by
  have hA : twoCritical.IsProductive 1 := IsProductive.step (1 : Fin 2) fun S h => by
    fin_cases S <;> exact absurd rfl h
  have hB : twoCritical.IsProductive 2 := IsProductive.step (1 : Fin 2) fun S h => by
    fin_cases S <;> exact absurd rfl h
  refine ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · exact IsProductive.step (0 : Fin 2) fun S h => by
        fin_cases S
        · exact absurd rfl h
        · exact hA
        · exact absurd rfl h
    · exact hA
    · exact hB
  · fin_cases R
    · exact (reach_iff_eq_or_reach twoCritical).2 (Or.inl rfl)
    · exact (reach_iff_eq_or_reach twoCritical).2
        (Or.inr (Relation.TransGen.single ⟨(0 : Fin 2), by decide⟩))
    · exact (reach_iff_eq_or_reach twoCritical).2
        (Or.inr (Relation.TransGen.single ⟨(1 : Fin 2), by decide⟩))

/-- The witness law is a proper law. -/
theorem isProperLaw_twoCriticalLaw : twoCritical.IsProperLaw twoCriticalLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> fin_cases p <;> norm_num [twoCriticalLaw, Fin.ext_iff]
  · rw [Fin.sum_univ_two (fun p : Fin 2 => twoCriticalLaw R p)]
    fin_cases R <;> norm_num [twoCriticalLaw, Fin.ext_iff]

/-- The witness law is strictly positive on every production. -/
theorem isPositiveLaw_twoCriticalLaw : twoCritical.IsPositiveLaw twoCriticalLaw := by
  intro R p
  fin_cases R <;> fin_cases p <;> norm_num [twoCriticalLaw, Fin.ext_iff]

/-- **The constant vector is a fixed vector of the mean matrix of the witness law**: every row sums
to one. That the matrix has spectral radius one is a theorem of its own
(`ReducibleDeepRootWitness.realRadius_twoCriticalLaw`). -/
theorem meanMatrix_twoCriticalLaw_mulVec_one :
    twoCritical.meanMatrix twoCriticalLaw *ᵥ 1 = 1 := by
  rw [meanMatrix_twoCriticalLaw]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

/-- **The spectral radius of the witness law is one.** -/
theorem realRadius_twoCriticalLaw : (twoCritical.meanMatrix twoCriticalLaw).realRadius = 1 := by
  refine Matrix.realRadius_eq_of_mulVec_eq (v := 1) (fun i j => ?_) (fun _ => one_pos)
    zero_le_one fun i => ?_
  · rw [meanMatrix_twoCriticalLaw]
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [meanMatrix_twoCriticalLaw_mulVec_one, one_mul]

/-- **The mean matrix of the witness law is reducible**: neither `A` nor `B` refers to `s`, so no
power of the mean matrix has a positive `(A, s)` entry. -/
theorem not_isIrreducible_twoCriticalLaw :
    ¬ (twoCritical.meanMatrix twoCriticalLaw).IsIrreducible := by
  intro h
  have hpow : ∀ k : ℕ, (twoCritical.meanMatrix twoCriticalLaw ^ k) 1 0 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, meanMatrix_twoCriticalLaw]
      simp
  obtain ⟨k, -, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos h.nonneg).1 h 1 0
  rw [hpow k] at hk
  exact lt_irrefl 0 hk

/-- **No positive left fixed vector**: the column of `s` in the mean matrix of the witness law is
zero, so every left fixed vector vanishes at `s`. -/
theorem not_exists_pos_vecMul_twoCriticalLaw :
    ¬ ∃ u : Fin 3 → ℝ, (∀ R, 0 < u R) ∧ u ᵥ* twoCritical.meanMatrix twoCriticalLaw = u := by
  rintro ⟨u, hu, hum⟩
  have h0 := congrFun hum 0
  rw [meanMatrix_twoCriticalLaw] at h0
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h0
  exact (hu 0).ne' h0.symm

/-- **The positive right fixed vectors are not unique, and the root formula depends on the one
taken.** The vector `v = (3/2, 2, 1)`, with twice the weight on `A` as on `B`, is positive and fixed
by the mean matrix, and at it, with `Q` the witness law and `c_p` the multiplicities of a production
`p`, the root formula `Q(p|s)·Σ_S c_p(S)·v_S/v_s` at `s → ⟨A⟩` is `2/3`; at `𝟙`, fixed by
`meanMatrix_twoCriticalLaw_mulVec_one`, it is `1/2`. -/
theorem rootFormula_depends_on_rightVector :
    twoCritical.meanMatrix twoCriticalLaw *ᵥ (![3 / 2, 2, 1] : Fin 3 → ℝ) = ![3 / 2, 2, 1] ∧
    (∀ R, 0 < (![3 / 2, 2, 1] : Fin 3 → ℝ) R) ∧
    twoCriticalLaw 0 0 * (∑ S, (twoCritical.mult 0 0 S : ℝ) * (![3 / 2, 2, 1] : Fin 3 → ℝ) S) /
        (![3 / 2, 2, 1] : Fin 3 → ℝ) 0 = 2 / 3 ∧
    twoCriticalLaw 0 0 * (∑ S, (twoCritical.mult 0 0 S : ℝ) * (1 : Fin 3 → ℝ) S) /
        (1 : Fin 3 → ℝ) 0 = 1 / 2 := by
  refine ⟨?_, fun R => ?_, ?_, ?_⟩
  · rw [meanMatrix_twoCriticalLaw]
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  · fin_cases R <;> norm_num
  · rw [Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
  · rw [Fin.sum_univ_three]
    norm_num [Fin.ext_iff]

/-! ### The deep root -/

/-- The offspring system of the witness law, coordinate by coordinate: `y ↦ (y_A/2 + y_B/2,
1/2 + y_A²/2, 2/3 + y_B³/3)`. -/
theorem evalReal_offspringSystem_twoCriticalLaw (y : Fin 3 → ℝ) :
    (twoCritical.offspringSystem twoCriticalLaw isProperLaw_twoCriticalLaw.1).evalReal y 0 =
        y 1 / 2 + y 2 / 2 ∧
      (twoCritical.offspringSystem twoCriticalLaw isProperLaw_twoCriticalLaw.1).evalReal y 1 =
        (1 - 1 / (2 : ℕ)) + y 1 ^ 2 / (2 : ℕ) ∧
      (twoCritical.offspringSystem twoCriticalLaw isProperLaw_twoCriticalLaw.1).evalReal y 2 =
        (1 - 1 / (3 : ℕ)) + y 2 ^ 3 / (3 : ℕ) := by
  have h : ∀ R, (twoCritical.offspringSystem twoCriticalLaw
      isProperLaw_twoCriticalLaw.1).evalReal y R =
        twoCriticalLaw R 0 * ∏ S, y S ^ twoCritical.mult R 0 S +
          twoCriticalLaw R 1 * ∏ S, y S ^ twoCritical.mult R 1 S := fun R =>
    Fin.sum_univ_two (fun k : Fin 2 => twoCriticalLaw R k * ∏ S, y S ^ twoCritical.mult R k S)
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> norm_num [Fin.prod_univ_three, Fin.ext_iff, twoCriticalLaw] <;>
    ring

/-- The orbit of `0` under the offspring system of the witness law, read at `A` and at `B`, is
the orbit of the one-type generating function of that component. -/
theorem iterate_evalReal_offspringSystem_twoCriticalLaw (n : ℕ) :
    (twoCritical.offspringSystem twoCriticalLaw isProperLaw_twoCriticalLaw.1).evalReal^[n] 0 1 =
        (fun t : ℝ => (1 - 1 / (2 : ℕ)) + t ^ 2 / (2 : ℕ))^[n] 0 ∧
      (twoCritical.offspringSystem twoCriticalLaw isProperLaw_twoCriticalLaw.1).evalReal^[n] 0 2 =
        (fun t : ℝ => (1 - 1 / (3 : ℕ)) + t ^ 3 / (3 : ℕ))^[n] 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      (evalReal_offspringSystem_twoCriticalLaw _).2.1,
      (evalReal_offspringSystem_twoCriticalLaw _).2.2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Every derivation of the witness law finishes: its total mass from every rule is one. -/
theorem mass_rowsLaw_twoCriticalLaw (hQ : twoCritical.IsProperLaw twoCriticalLaw) (T : Fin 3) :
    DerivationLaw.mass (twoCritical.rowsLaw twoCriticalLaw hQ) T = 1 :=
  mass_rowsLaw_eq_one_of_realRadius_le_one twoCritical_admissible.1 hQ
    isPositiveLaw_twoCriticalLaw realRadius_twoCriticalLaw.le T

open Classical in
/-- **The deep root of the witness law.** Among the derivations from `s` with a node at depth
`n`, the share whose root applies `s → ⟨A⟩` tends to `2/3`: by Kolmogorov's estimate the
probability that `A` reaches depth `n` is about `2/n` and that `B` does is about `1/n`. -/
theorem tendsto_root_cond_lt_height_twoCriticalLaw (hQ : twoCritical.IsProperLaw twoCriticalLaw) :
    Tendsto (fun n : ℕ =>
        (∑' τ : twoCritical.Derivation 0,
          if (∃ ch, τ = .node (0 : Fin 2) ch) ∧ n < DerivationLaw.height τ then
            DerivationLaw.derivMass (twoCritical.rowsLaw twoCriticalLaw hQ) τ else 0).toReal /
        (∑' τ : twoCritical.Derivation 0, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (twoCritical.rowsLaw twoCriticalLaw hQ) τ else 0).toReal) atTop
      (𝓝 (2 / 3)) := by
  have hcons := mass_rowsLaw_twoCriticalLaw hQ
  set F := twoCritical.offspringSystem twoCriticalLaw hQ.1 with hFdef
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have h0 : ∀ m S, 0 ≤ F.evalReal^[m] 0 S := fun m S => F.iterate_evalReal_nonneg m S
  have h1 : ∀ m S, F.evalReal^[m] 0 S ≤ 1 := fun m S => F.iterate_evalReal_le_one hF m S
  have hA := GaltonWatson.tendsto_mul_one_sub_iterate_twoPoint (j := 2) le_rfl
  have hB := GaltonWatson.tendsto_mul_one_sub_iterate_twoPoint (j := 3) (by norm_num)
  simp only [← fun n => (iterate_evalReal_offspringSystem_twoCriticalLaw n).1,
    ← fun n => (iterate_evalReal_offspringSystem_twoCriticalLaw n).2] at hA hB
  have hlim := hA.div (hA.add hB) (by norm_num)
  norm_num at hlim
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [tsum_root_lt_height_rowsLaw hQ hcons (0 : Fin 2) m,
    toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ hcons, Function.iterate_succ_apply',
    (evalReal_offspringSystem_twoCriticalLaw _).1]
  have hz0 := h0 m 1
  have hz1 := h1 m 1
  simp only [Fin.prod_univ_three]
  norm_num [Fin.ext_iff, twoCriticalLaw]
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hz1) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hz0]
  generalize F.evalReal^[m] 0 1 = a
  generalize F.evalReal^[m] 0 2 = b
  rw [show (m : ℝ) * (1 - a) / (m * (1 - a) + m * (1 - b)) =
      (2 * m) * (1 / 2 * (1 - a)) / ((2 * m) * (1 - (a / 2 + b / 2))) by congr 1 <;> ring,
    mul_div_mul_left _ _ (by positivity)]

/-! ### The read-off along the dial -/

/-- **The discounted expected charges of the witness law `Q`** at a charge `γ` and a share scale
`𝔰 > 1`: `Γ̄(A) = d_A/(𝔰 − 1)`, `Γ̄(B) = d_B/(𝔰 − 1)` and `𝔰·Γ̄(s) = d_s + (Γ̄(A) + Γ̄(B))/2`, where
`d_R` is the charge per node `Σ_p Q(p|R)·γ(p)`. -/
theorem discountedExpectedCharge_twoCriticalLaw (γ : twoCritical.ProdFun) {s : ℝ} (hs : 1 < s) :
    twoCritical.discountedExpectedCharge γ twoCriticalLaw s 1 =
        twoCritical.chargePerNode γ twoCriticalLaw 1 / (s - 1) ∧
      twoCritical.discountedExpectedCharge γ twoCriticalLaw s 2 =
        twoCritical.chargePerNode γ twoCriticalLaw 2 / (s - 1) ∧
      s * twoCritical.discountedExpectedCharge γ twoCriticalLaw s 0 =
        twoCritical.chargePerNode γ twoCriticalLaw 0 +
          (twoCritical.discountedExpectedCharge γ twoCriticalLaw s 1 +
            twoCritical.discountedExpectedCharge γ twoCriticalLaw s 2) / 2 := by
  have h := smul_discountedExpectedCharge γ isProperLaw_twoCriticalLaw.1
    (s := s) (by rw [realRadius_twoCriticalLaw]; exact hs)
  rw [meanMatrix_twoCriticalLaw] at h
  generalize twoCritical.chargePerNode γ twoCriticalLaw = d at h ⊢
  generalize twoCritical.discountedExpectedCharge γ twoCriticalLaw s = x at h ⊢
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hs1]
    linarith
  · rw [eq_div_iff hs1]
    linarith
  · linarith

/-- The read-off at `s` of the witness law at a charge `γ` and a share scale `𝔰`, at the production
`s → ⟨A⟩`: `m′(𝔰) = (γ(s → ⟨A⟩) + Γ̄(A)) / (𝔰·Γ̄(s))`. Here `Γ̄` is the discounted expected charge.
-/
theorem shareScaleReadOff_twoCriticalLaw_zero (γ : twoCritical.ProdFun) (s : ℝ) :
    twoCritical.shareScaleReadOff γ s twoCriticalLaw 0 0 =
      (γ 0 0 + twoCritical.discountedExpectedCharge γ twoCriticalLaw s 1) /
        (s * twoCritical.discountedExpectedCharge γ twoCriticalLaw s 0) := by
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply, Fin.sum_univ_three]
  simp [Skeleton.n]

/-- The read-off at `s` of the witness law at a charge `γ` and a share scale `𝔰`, at the production
`s → ⟨B⟩`: `m′(𝔰) = (γ(s → ⟨B⟩) + Γ̄(B)) / (𝔰·Γ̄(s))`. Here `Γ̄` is the discounted expected charge.
-/
theorem shareScaleReadOff_twoCriticalLaw_one (γ : twoCritical.ProdFun) (s : ℝ) :
    twoCritical.shareScaleReadOff γ s twoCriticalLaw 0 1 =
      (γ 0 1 + twoCritical.discountedExpectedCharge γ twoCriticalLaw s 2) /
        (s * twoCritical.discountedExpectedCharge γ twoCriticalLaw s 0) := by
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply, Fin.sum_univ_three]
  simp [Skeleton.n]

/-- At the unit charge every charge per node of the witness law is one. -/
theorem chargePerNode_unit_twoCriticalLaw (R : Fin 3) :
    twoCritical.chargePerNode (fun _ _ => 1) twoCriticalLaw R = 1 := by
  simp only [Skeleton.chargePerNode, mul_one]
  exact isProperLaw_twoCriticalLaw.2 R

/-- **At the unit charge the read-off of the witness law at `s` is `(1, 1)` at every share scale
`𝔰 > 1`.** -/
theorem shareScaleReadOff_unit_twoCriticalLaw {s : ℝ} (hs : 1 < s) (p : Fin 2) :
    twoCritical.shareScaleReadOff (fun _ _ => 1) s twoCriticalLaw 0 p = 1 := by
  obtain ⟨h1, h2, h0⟩ := discountedExpectedCharge_twoCriticalLaw (fun _ _ => 1) hs
  simp only [chargePerNode_unit_twoCriticalLaw] at h1 h2 h0
  have hx : 0 < twoCritical.discountedExpectedCharge (fun _ _ => 1) twoCriticalLaw s 1 := by
    rw [h1]
    exact div_pos one_pos (sub_pos.2 hs)
  rw [h2, ← h1] at h0
  match p with
  | 0 =>
    rw [shareScaleReadOff_twoCriticalLaw_zero, h0, div_eq_one_iff_eq (by positivity)]
    ring
  | 1 =>
    rw [shareScaleReadOff_twoCriticalLaw_one, h0, h2, ← h1, div_eq_one_iff_eq (by positivity)]
    ring

/-- **The read-off's limit at `s → ⟨A⟩` depends on the charge.** As the share scale falls to
`ρ = 1`, the read-off of the witness law `Q` at `s → ⟨A⟩` tends to `2·d_A/(d_A + d_B)`, where `d_R`
is the charge per node `Σ_p Q(p|R)·γ(p)`, at every charge whose charges per node at `A` and `B` have
a nonzero sum. -/
theorem readOffLimit_depends_on_charge (γ : twoCritical.ProdFun)
    (hd : twoCritical.chargePerNode γ twoCriticalLaw 1 +
      twoCritical.chargePerNode γ twoCriticalLaw 2 ≠ 0) :
    Tendsto (fun s => twoCritical.shareScaleReadOff γ s twoCriticalLaw 0 (0 : Fin 2)) (𝓝[>] 1)
      (𝓝 (2 * twoCritical.chargePerNode γ twoCriticalLaw 1 /
        (twoCritical.chargePerNode γ twoCriticalLaw 1 +
          twoCritical.chargePerNode γ twoCriticalLaw 2))) := by
  set d := twoCritical.chargePerNode γ twoCriticalLaw with hd_def
  set f : ℝ → ℝ := fun s => (γ 0 0 * (s - 1) + d 1) / (d 0 * (s - 1) + (d 1 + d 2) / 2) with hf
  have hcont : ContinuousAt f 1 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [sub_self, mul_zero, zero_add]
    exact div_ne_zero hd two_ne_zero
  have hf1 : f 1 = 2 * d 1 / (d 1 + d 2) := by
    simp only [hf, sub_self, mul_zero, zero_add]
    field_simp
  rw [← hf1]
  refine (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  obtain ⟨h1, h2, h0⟩ := discountedExpectedCharge_twoCriticalLaw γ hs
  have ht : s - 1 ≠ 0 := sub_ne_zero.2 hs.ne'
  rw [shareScaleReadOff_twoCriticalLaw_zero, h0, h1, h2]
  simp only [hf]
  rw [show γ 0 0 + d 1 / (s - 1) = (γ 0 0 * (s - 1) + d 1) / (s - 1) by field_simp,
    show d 0 + (d 1 / (s - 1) + d 2 / (s - 1)) / 2 =
      (d 0 * (s - 1) + (d 1 + d 2) / 2) / (s - 1) by field_simp,
    div_div_div_cancel_right₀ ht]

/-! ### The assembled witness -/

open Classical in
/-- **The deep root and the read-off's limit disagree above two critical components.** The witness
law `Q` is proper and strictly positive on a skeleton, productive and reachable from `s`, with
`ρ(M_Q) = 1`, a reducible mean matrix with no positive left fixed vector, and the positive right
fixed vector `𝟙`. Among the derivations from `s` with a node at depth `n`, the share whose root
applies `s → ⟨A⟩` tends to `2/3`; the root law `Q(p|s)·Σ_S c_p(S)·v_S/v_s` at `v = 𝟙`, with `c_p`
the multiplicities of the production `p`, is `1/2` at both productions; at the unit charge the
read-off at `s` is `(1, 1)` at every share scale `𝔰 > 1`, hence also in the limit `𝔰 ↓ ρ`. -/
theorem deepRoot_ne_readOffLimit :
    twoCritical.Productive ∧ twoCritical.IsPreconditioned 0 ∧
    twoCritical.IsProperLaw twoCriticalLaw ∧ twoCritical.IsPositiveLaw twoCriticalLaw ∧
    (twoCritical.meanMatrix twoCriticalLaw).realRadius = 1 ∧
    ¬ (twoCritical.meanMatrix twoCriticalLaw).IsIrreducible ∧
    (¬ ∃ u : Fin 3 → ℝ, (∀ R, 0 < u R) ∧ u ᵥ* twoCritical.meanMatrix twoCriticalLaw = u) ∧
    twoCritical.meanMatrix twoCriticalLaw *ᵥ 1 = 1 ∧
    (∀ hQ : twoCritical.IsProperLaw twoCriticalLaw, Tendsto (fun n : ℕ =>
        (∑' τ : twoCritical.Derivation 0,
          if (∃ ch, τ = .node (0 : Fin 2) ch) ∧ n < DerivationLaw.height τ then
            DerivationLaw.derivMass (twoCritical.rowsLaw twoCriticalLaw hQ) τ else 0).toReal /
        (∑' τ : twoCritical.Derivation 0, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (twoCritical.rowsLaw twoCriticalLaw hQ) τ else 0).toReal) atTop
      (𝓝 (2 / 3))) ∧
    (∀ p : twoCritical.Production 0,
      twoCriticalLaw 0 p * (∑ S, (twoCritical.mult 0 p S : ℝ) * (1 : Fin 3 → ℝ) S) /
        (1 : Fin 3 → ℝ) 0 = 1 / 2) ∧
    (∀ 𝔰 : ℝ, 1 < 𝔰 → ∀ p : twoCritical.Production 0,
      twoCritical.shareScaleReadOff (fun _ _ => 1) 𝔰 twoCriticalLaw 0 p = 1) ∧
    (∀ p : twoCritical.Production 0, Tendsto (fun 𝔰 => twoCritical.shareScaleReadOff
      (fun _ _ => 1) 𝔰 twoCriticalLaw 0 p)
        (𝓝[>] (twoCritical.meanMatrix twoCriticalLaw).realRadius) (𝓝 1)) ∧
    ∃ γ : twoCritical.ProdFun, twoCritical.IsPositiveCharge γ ∧
      Tendsto (fun 𝔰 => twoCritical.shareScaleReadOff γ 𝔰 twoCriticalLaw 0 (0 : Fin 2))
        (𝓝[>] (twoCritical.meanMatrix twoCriticalLaw).realRadius) (𝓝 (4 / 3)) := by
  refine ⟨twoCritical_admissible.1, twoCritical_admissible.2,
    isProperLaw_twoCriticalLaw, isPositiveLaw_twoCriticalLaw, realRadius_twoCriticalLaw,
    not_isIrreducible_twoCriticalLaw, not_exists_pos_vecMul_twoCriticalLaw,
    meanMatrix_twoCriticalLaw_mulVec_one, tendsto_root_cond_lt_height_twoCriticalLaw,
    fun p => ?_, fun _ h𝔰 p => shareScaleReadOff_unit_twoCriticalLaw h𝔰 p, fun p => ?_,
    fun R p => if R = 1 ∧ p.val = 0 then 3 else 1, fun R p => by positivity, ?_⟩
  · rw [Fin.sum_univ_three]
    fin_cases p <;> norm_num [Fin.ext_iff]
  · rw [realRadius_twoCriticalLaw]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with 𝔰 (h𝔰 : 1 < 𝔰)
    exact (shareScaleReadOff_unit_twoCriticalLaw h𝔰 p).symm
  · have hd : ∀ R, twoCritical.chargePerNode (fun R p => if R = 1 ∧ p.val = 0 then 3 else 1)
        twoCriticalLaw R = twoCriticalLaw R 0 * (if R = 1 then 3 else 1) + twoCriticalLaw R 1 :=
      fun R => by
        rw [Skeleton.chargePerNode, Fin.sum_univ_two (fun p : Fin 2 =>
          twoCriticalLaw R p * (if R = 1 ∧ p.val = 0 then 3 else 1))]
        simp
    have hd1 : twoCritical.chargePerNode (fun R p => if R = 1 ∧ p.val = 0 then 3 else 1)
        twoCriticalLaw 1 = 2 := by
      rw [hd]
      norm_num [Fin.ext_iff, twoCriticalLaw]
    have hd2 : twoCritical.chargePerNode (fun R p => if R = 1 ∧ p.val = 0 then 3 else 1)
        twoCriticalLaw 2 = 1 := by
      rw [hd]
      norm_num [Fin.ext_iff, twoCriticalLaw]
    have h := readOffLimit_depends_on_charge
      (fun R p => if R = 1 ∧ p.val = 0 then 3 else 1) (by rw [hd1, hd2]; norm_num)
    rw [hd1, hd2, show (2 : ℝ) * 2 / (2 + 1) = 4 / 3 by norm_num] at h
    rw [realRadius_twoCriticalLaw]
    exact h

end ReducibleDeepRootWitness

end PricedGrammars

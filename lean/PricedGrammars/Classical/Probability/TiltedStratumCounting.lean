/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Quasi-power counting: the finite-stratum core

Formalizes steps of the combinatorial core of a tilted-strata counting bound — *under the
quasi-power property, the number of stratum atoms above the probability threshold
`e^{−(ℓ₀+δ)n}` is at least of order `e^{β*(ℓ₀−δ)n}`* — in an *abstract graded-family* form: the
moment identity of the tilted mass, the two Chernoff tails, the largest-atom counting bound, and
the band-mass bound. The assembly of these steps into the counting bound is not made here.

The classical instance works over the strata `T_n = {τ : |τ| = n}` of trees of size `n` under a
probability law `P` on trees. Here `T_n` is replaced by an abstract finite
index type `T` (nonempty where a result says so) with a strictly positive mass table `p : T → ℝ`
(the atom mass; `p τ ≤ 1` is not assumed), and the stratum size `n` enters no
statement.

The **quasi-power property (QP)** is the shape `ln S_n(β) = n·ψ(β) + O(ln n)` of the graded
sum; it is the setting the steps are designed for, and no statement here assumes it.

## Main definitions

* `gradedSum p β = Σ_τ (p τ) ^ β` — the **graded sum** (written `S_n(β)`
  below).
* `tiltMass p γ τ = (p τ) ^ γ / gradedSum p γ` — the **tilted mass**
  (written `Q_n(τ)`).
* `logStat p τ = −ln (p τ)` — the **information statistic** (written
  `X_n(τ)`).

## Main results

Each named lemma is one step of the counting argument:

* `gradedSum_rpow_mul`, `tiltExpectation` — **step 1**, the exact identity
  `𝔼_{Q}[(p τ)^s] = S(γ+s)/S(γ)` as pure `Finset.sum`/`rpow` algebra, for `p > 0`.
* `upperTail_chernoff`, `lowerTail_chernoff` — **step 2**, the two-sided Chernoff/
  Markov bounds on the finite tilted vector, at exponents `t > 0` and `u > 0`.
* `card_ge_of_mass` — **step 3**, the largest-atom counting bound, for `γ ≥ 0`.
* `bandMass_ge_half` — **step 4**, the band mass: with `p > 0`, a positive graded sum at `γ`,
  `a < b`, and each Chernoff tail of tilted mass at most `1/4`, the central band
  `{τ : a ≤ X(τ) ≤ b}` carries tilted mass at least `1/2`.

## Modeling decisions

* Everything is stated for one finite stratum at a time: the family is a single finite index
  type, so a statement is applied separately at each size. No analyticity is used.
* `tiltMass` is a counting device on an abstract finite family: it is computed from `p` by
  raising to the power `γ` and normalising.

## Scope

* The quasi-power property is neither assumed nor proved here, and the steps are not assembled
  into the counting bound; the classical singularity analysis that supplies the property
  (Hwang's quasi-power framework) is not formalized here.
* No concrete graded family is constructed here; the statements apply to any finite stratum.
* The largest-atom count bound is one-sided (a lower bound); no matching upper bound on the
  number of atoms is proved.

## References

* H.-K. Hwang, *On convergence rates in the central limit theorems for combinatorial
  structures*, European J. Combin. 19 (1998)
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009

## Tags

quasi-power, graded family, Chernoff bound, exponential tilting, counting bound
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory.QuasiPower

variable {T : Type*} [Fintype T]

/-! ### Definitions: graded sum, tilted mass, information statistic -/

/-- **The graded sum** `S_n(β) = Σ_{τ} (p τ)^β` (abstract stratum form). -/
noncomputable def gradedSum (p : T → ℝ) (β : ℝ) : ℝ := ∑ τ, (p τ) ^ β

/-- **The tilted mass** `Q_n(τ) = (p τ)^{γ}/S_n(γ)` (the tilted probability
measure of the counting argument): computed from `p` by a power and normalisation. JUNK VALUES: `0`
where `S_n(γ) = 0`; a zero mass `p τ` enters as `0` at `γ < 0`. -/
noncomputable def tiltMass (p : T → ℝ) (γ : ℝ) (τ : T) : ℝ :=
  (p τ) ^ γ / gradedSum p γ

/-- **The information statistic** `X_n(τ) = −ln (p τ)`. JUNK VALUE: `0` where `p τ = 0`. -/
noncomputable def logStat (p : T → ℝ) (τ : T) : ℝ := -Real.log (p τ)

/-! ### Positivity and the total mass -/

/-- The graded sum is nonnegative for a nonnegative mass table. -/
lemma gradedSum_nonneg {p : T → ℝ} (hp0 : ∀ τ, 0 ≤ p τ) (β : ℝ) :
    0 ≤ gradedSum p β :=
  Finset.sum_nonneg fun τ _ => Real.rpow_nonneg (hp0 τ) β

/-- The graded sum is strictly positive for a strictly positive mass table over a
nonempty family. -/
lemma gradedSum_pos [Nonempty T] {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) (β : ℝ) :
    0 < gradedSum p β :=
  Finset.sum_pos (fun τ _ => Real.rpow_pos_of_pos (hp0 τ) β) Finset.univ_nonempty

/-- Each tilted mass is nonnegative (for `p > 0`). -/
lemma tiltMass_nonneg {p : T → ℝ} {γ : ℝ} (hp0 : ∀ τ, 0 < p τ) (τ : T) :
    0 ≤ tiltMass p γ τ :=
  div_nonneg (Real.rpow_nonneg (hp0 τ).le γ)
    (gradedSum_nonneg (fun σ => (hp0 σ).le) γ)

/-- **The tilted masses sum to one** where `S_n(γ) > 0`: `Σ_τ Q_n(τ) = 1` (the graded sum divided by
`S_n(γ)`); their nonnegativity is `tiltMass_nonneg`, which needs `p > 0`. -/
lemma tiltMass_sum_eq_one {p : T → ℝ} {γ : ℝ} (hSγ : 0 < gradedSum p γ) :
    (∑ τ, tiltMass p γ τ) = 1 := by
  unfold tiltMass
  rw [← Finset.sum_div]
  change gradedSum p γ / gradedSum p γ = 1
  exact div_self hSγ.ne'

/-! ### Step 1 — the exact moment generating function identity -/

/-- **Step 1 (unnormalized mgf identity).** The graded sum is multiplicative in the exponent against
the mass table `p > 0`: `Σ_τ (p τ)^γ · (p τ)^s = S_n(γ + s)`. -/
lemma gradedSum_rpow_mul {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) (γ s : ℝ) :
    (∑ τ, (p τ) ^ γ * (p τ) ^ s) = gradedSum p (γ + s) := by
  unfold gradedSum
  exact Finset.sum_congr rfl fun τ _ => (Real.rpow_add (hp0 τ) γ s).symm

/-- **Step 1 (tilted expectation).** The exact graded-sum ratio identity
`𝔼_{Q_n}[(p τ)^s] = S_n(γ + s)/S_n(γ)`, for `p > 0`. At `s = −t` and `γ = β*` this reads
`𝔼_{Q_n}[e^{t·X_n}] = S_n(β*−t)/S_n(β*)`. -/
lemma tiltExpectation {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) (γ s : ℝ) :
    (∑ τ, tiltMass p γ τ * (p τ) ^ s) = gradedSum p (γ + s) / gradedSum p γ := by
  have hpt : ∀ τ, tiltMass p γ τ * (p τ) ^ s
      = (p τ) ^ γ * (p τ) ^ s / gradedSum p γ := by
    intro τ; unfold tiltMass; ring
  simp_rw [hpt]
  rw [← Finset.sum_div, gradedSum_rpow_mul hp0]

/-! ### Step 2 — the two-sided Chernoff bounds -/

/-- **Step 2 (upper tail).** Chernoff/Markov at exponent `t > 0`, for `p > 0`:
`Q_n(X_n ≥ a) ≤ e^{−t·a} · S_n(γ−t)/S_n(γ)`. -/
lemma upperTail_chernoff {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) (γ a t : ℝ) (ht : 0 < t) :
    (Finset.univ.filter (fun τ => a ≤ logStat p τ)).sum (tiltMass p γ)
      ≤ Real.exp (-(t * a)) * (gradedSum p (γ - t) / gradedSum p γ) := by
  have hpt : ∀ τ, (p τ) ^ (-t) = Real.exp (t * logStat p τ) := by
    intro τ; rw [Real.rpow_def_of_pos (hp0 τ), logStat]; congr 1; ring
  have hterm : ∀ τ ∈ Finset.univ.filter (fun τ => a ≤ logStat p τ),
      tiltMass p γ τ ≤ Real.exp (-(t * a)) * (tiltMass p γ τ * (p τ) ^ (-t)) := by
    intro τ hτ
    have haX : a ≤ logStat p τ := (Finset.mem_filter.mp hτ).2
    have h1 : 1 ≤ Real.exp (-(t * a)) * (p τ) ^ (-t) := by
      rw [hpt τ, ← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have heq : -(t * a) + t * logStat p τ = t * (logStat p τ - a) := by ring
      rw [heq]
      exact mul_nonneg ht.le (by linarith)
    calc tiltMass p γ τ = tiltMass p γ τ * 1 := (mul_one _).symm
      _ ≤ tiltMass p γ τ * (Real.exp (-(t * a)) * (p τ) ^ (-t)) :=
          mul_le_mul_of_nonneg_left h1 (tiltMass_nonneg hp0 τ)
      _ = Real.exp (-(t * a)) * (tiltMass p γ τ * (p τ) ^ (-t)) := by ring
  calc (Finset.univ.filter (fun τ => a ≤ logStat p τ)).sum (tiltMass p γ)
      ≤ (Finset.univ.filter (fun τ => a ≤ logStat p τ)).sum
          (fun τ => Real.exp (-(t * a)) * (tiltMass p γ τ * (p τ) ^ (-t))) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-(t * a)) * (Finset.univ.filter (fun τ => a ≤ logStat p τ)).sum
          (fun τ => tiltMass p γ τ * (p τ) ^ (-t)) := by rw [← Finset.mul_sum]
    _ ≤ Real.exp (-(t * a)) * (∑ τ, tiltMass p γ τ * (p τ) ^ (-t)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        exact fun τ _ _ => mul_nonneg (tiltMass_nonneg hp0 τ)
          (Real.rpow_nonneg (hp0 τ).le _)
    _ = Real.exp (-(t * a)) * (gradedSum p (γ - t) / gradedSum p γ) := by
        rw [tiltExpectation hp0 γ (-t), sub_eq_add_neg]

/-- **Step 2 (lower tail).** The symmetric bound at exponent `u > 0`, for `p > 0`:
`Q_n(X_n ≤ a) ≤ e^{u·a} · S_n(γ+u)/S_n(γ)`. -/
lemma lowerTail_chernoff {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) (γ a u : ℝ) (hu : 0 < u) :
    (Finset.univ.filter (fun τ => logStat p τ ≤ a)).sum (tiltMass p γ)
      ≤ Real.exp (u * a) * (gradedSum p (γ + u) / gradedSum p γ) := by
  have hpu : ∀ τ, (p τ) ^ u = Real.exp (-(u * logStat p τ)) := by
    intro τ; rw [Real.rpow_def_of_pos (hp0 τ), logStat]; congr 1; ring
  have hterm : ∀ τ ∈ Finset.univ.filter (fun τ => logStat p τ ≤ a),
      tiltMass p γ τ ≤ Real.exp (u * a) * (tiltMass p γ τ * (p τ) ^ u) := by
    intro τ hτ
    have haX : logStat p τ ≤ a := (Finset.mem_filter.mp hτ).2
    have h1 : 1 ≤ Real.exp (u * a) * (p τ) ^ u := by
      rw [hpu τ, ← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have heq : u * a + -(u * logStat p τ) = u * (a - logStat p τ) := by ring
      rw [heq]
      exact mul_nonneg hu.le (by linarith)
    calc tiltMass p γ τ = tiltMass p γ τ * 1 := (mul_one _).symm
      _ ≤ tiltMass p γ τ * (Real.exp (u * a) * (p τ) ^ u) :=
          mul_le_mul_of_nonneg_left h1 (tiltMass_nonneg hp0 τ)
      _ = Real.exp (u * a) * (tiltMass p γ τ * (p τ) ^ u) := by ring
  calc (Finset.univ.filter (fun τ => logStat p τ ≤ a)).sum (tiltMass p γ)
      ≤ (Finset.univ.filter (fun τ => logStat p τ ≤ a)).sum
          (fun τ => Real.exp (u * a) * (tiltMass p γ τ * (p τ) ^ u)) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (u * a) * (Finset.univ.filter (fun τ => logStat p τ ≤ a)).sum
          (fun τ => tiltMass p γ τ * (p τ) ^ u) := by rw [← Finset.mul_sum]
    _ ≤ Real.exp (u * a) * (∑ τ, tiltMass p γ τ * (p τ) ^ u) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        exact fun τ _ _ => mul_nonneg (tiltMass_nonneg hp0 τ)
          (Real.rpow_nonneg (hp0 τ).le _)
    _ = Real.exp (u * a) * (gradedSum p (γ + u) / gradedSum p γ) := by
        rw [tiltExpectation hp0 γ u]

/-! ### Step 3 — the largest-atom counting bound -/

/-- **Step 3 (largest-atom counting).** For `p > 0`, `γ ≥ 0` and `S_n(γ) > 0`: if a subset `B`
carries tilted mass at least `q` and each of its atoms has `X_n(τ) = −ln (p τ) ≥ m`, then
`#B ≥ q · S_n(γ) · e^{γ·m}` — bounding the count below by the mass over the largest atom. -/
lemma card_ge_of_mass {p : T → ℝ} {γ : ℝ} (hp0 : ∀ τ, 0 < p τ) (hγ : 0 ≤ γ)
    (hSγ : 0 < gradedSum p γ) {B : Finset T} {q m : ℝ}
    (hq : q ≤ B.sum (tiltMass p γ)) (hm : ∀ τ ∈ B, m ≤ logStat p τ) :
    q * gradedSum p γ * Real.exp (γ * m) ≤ (B.card : ℝ) := by
  set c0 := Real.exp (-(γ * m)) / gradedSum p γ with hc0def
  have hbound : ∀ τ ∈ B, tiltMass p γ τ ≤ c0 := by
    intro τ hτ
    have hrp : (p τ) ^ γ ≤ Real.exp (-(γ * m)) := by
      rw [Real.rpow_def_of_pos (hp0 τ)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (p τ) ≤ -m := by
        have h := hm τ hτ
        unfold logStat at h
        linarith
      calc Real.log (p τ) * γ ≤ (-m) * γ := mul_le_mul_of_nonneg_right hlog hγ
        _ = -(γ * m) := by ring
    unfold tiltMass
    rw [hc0def, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hrp (inv_nonneg.mpr hSγ.le)
  have hsum : B.sum (tiltMass p γ) ≤ (B.card : ℝ) * c0 := by
    calc B.sum (tiltMass p γ) ≤ ∑ _τ ∈ B, c0 := Finset.sum_le_sum hbound
      _ = (B.card : ℝ) * c0 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hq2 : q ≤ (B.card : ℝ) * c0 := le_trans hq hsum
  have hSexp : (0 : ℝ) < gradedSum p γ * Real.exp (γ * m) := mul_pos hSγ (Real.exp_pos _)
  have hcancel : c0 * (gradedSum p γ * Real.exp (γ * m)) = 1 := by
    rw [hc0def, div_mul_eq_mul_div, mul_comm (gradedSum p γ) (Real.exp (γ * m)),
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      div_self hSγ.ne']
  have h3 : q * (gradedSum p γ * Real.exp (γ * m)) ≤ (B.card : ℝ) := by
    calc q * (gradedSum p γ * Real.exp (γ * m))
        ≤ (B.card : ℝ) * c0 * (gradedSum p γ * Real.exp (γ * m)) :=
          mul_le_mul_of_nonneg_right hq2 hSexp.le
      _ = (B.card : ℝ) * (c0 * (gradedSum p γ * Real.exp (γ * m))) := by rw [mul_assoc]
      _ = (B.card : ℝ) := by rw [hcancel, mul_one]
  rw [mul_assoc]
  exact h3

/-! ### Step 4 — the band mass -/

/-- **Step 4 (band mass).** For `p > 0`, `S_n(γ) > 0` and `a < b`, with the two Chernoff tails each
at most `1/4`, the central band `B_n = {τ : a ≤ X_n(τ) ≤ b}` carries tilted mass at least `1/2` (the
tails are disjoint since `a < b`). -/
lemma bandMass_ge_half {T : Type*} [Fintype T] {p : T → ℝ} {γ : ℝ}
    (hp0 : ∀ τ, 0 < p τ) (hSγ : 0 < gradedSum p γ) {a b : ℝ} (hab : a < b)
    (hU : (Finset.univ.filter (fun τ => b ≤ logStat p τ)).sum (tiltMass p γ) ≤ 1 / 4)
    (hL : (Finset.univ.filter (fun τ => logStat p τ ≤ a)).sum (tiltMass p γ) ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ (Finset.univ.filter
      (fun τ => a ≤ logStat p τ ∧ logStat p τ ≤ b)).sum (tiltMass p γ) := by
  classical
  set U := Finset.univ.filter (fun τ => b ≤ logStat p τ) with hUdef
  set L := Finset.univ.filter (fun τ => logStat p τ ≤ a) with hLdef
  set B := Finset.univ.filter (fun τ => a ≤ logStat p τ ∧ logStat p τ ≤ b) with hBdef
  have hnn : ∀ τ, 0 ≤ tiltMass p γ τ := fun τ => tiltMass_nonneg hp0 τ
  have htotal : (∑ τ, tiltMass p γ τ) = 1 := tiltMass_sum_eq_one hSγ
  -- the complement of the band is covered by the two (disjoint) tails
  have hsub : Bᶜ ⊆ U ∪ L := by
    intro τ hτ
    have hnotB : ¬ (a ≤ logStat p τ ∧ logStat p τ ≤ b) := by
      have h := Finset.mem_compl.mp hτ
      rw [hBdef, Finset.mem_filter] at h
      exact fun hp => h ⟨Finset.mem_univ _, hp⟩
    rw [Finset.mem_union, hUdef, hLdef, Finset.mem_filter, Finset.mem_filter]
    rcases not_and_or.mp hnotB with h | h
    · exact Or.inr ⟨Finset.mem_univ _, (not_le.mp h).le⟩
    · exact Or.inl ⟨Finset.mem_univ _, (not_le.mp h).le⟩
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro τ hτU hτL
    rw [hUdef, Finset.mem_filter] at hτU
    rw [hLdef, Finset.mem_filter] at hτL
    exact absurd (le_trans hτU.2 hτL.2) (not_le.mpr hab)
  have hBc : Bᶜ.sum (tiltMass p γ) ≤ 1 / 2 := by
    have h1 : Bᶜ.sum (tiltMass p γ) ≤ (U ∪ L).sum (tiltMass p γ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ _ _ => hnn τ)
    rw [Finset.sum_union hdisj] at h1
    linarith [h1, hU, hL]
  have hsplit : B.sum (tiltMass p γ) + Bᶜ.sum (tiltMass p γ) = 1 := by
    rw [Finset.sum_add_sum_compl]; exact htotal
  linarith [hsplit, hBc]

end ProbabilityTheory.QuasiPower

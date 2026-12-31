/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.NonnegMatrix.SupersolutionDefect
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.TangentCalculus

/-!
# Subcriticality of the tangent map at a supersolution: the quantitative margin, the spectral bound
  from an affine certificate, the comparison with the mean matrix, and the Neumann inverse

At a supersolution `x` of the charged operator at shares `Φ_{γ,m}` the tangent matrix `D_x` is
subcritical, and this module quantifies how far, compares it with the mean matrix of the pricing
output, and reads off the Neumann inverse of `1 − D_x`.

* **The affine certificate.** For an entrywise-nonnegative matrix `M`, a certificate
  `d + M·Γ̄ ≤ Γ̄` bounds the **spectral radius itself** by the explicit ratio `1 − 1/Γ̄_max`, in
  place of the qualitative `ρ(M) < 1`.
* **The margin.** The qualitative statement holds at arbitrary positive unnormalised shares: the
  tangent identity `D_x·x = Φ_{γ,m}(x) − k_x` with a strictly positive tangent constant makes `x`
  itself a strict Collatz–Wielandt witness, so `ρ(D_x) < 1`. The quantitative one holds at a share
  vector, where the tangent constant is bounded below by the least charge `c` uniformly: dividing
  the supersolution inequality by `c` gives the affine certificate `𝟙 + D_x·(x/c) ≤ x/c` with
  ceiling `max_R x(R)/c`, and the certificate above turns it into `ρ(D_x) ≤ 1 − c/max_R x(R)`.
* **The comparison with the mean matrix.** At a nonnegative fixed point `Γ̄` the tangent matrix
  `D_{Γ̄}` and the mean matrix `M` of the pricing output at `(γ, m, Γ̄)` are built from the same
  productions: entry `(R,S)` of `D_{Γ̄}` weights a production `p` by `m_p·c_p(S)/γ_{Γ̄}(p)²` while
  entry `(R,S)` of `Γ̄(R)·M` weights it by `m_p·c_p(S)/γ_{Γ̄}(p)`, both scaled by `Γ̄(R)²/n_R`. A
  production that contributes to `(R,S)` at all references `S`, so its production charge
  `γ_{Γ̄}(p) = γ(p) + Σ_T c_p(T)·Γ̄(T)` is at least `γ_min + Γ̄(S)`, where `γ_min` is the least
  charge. That gives an entrywise comparison, and the diagonal similarity by `S ↦ γ_min + Γ̄(S)`
  turns it into a comparison of Perron roots with the explicit factor `Γ̄_max/(γ_min + Γ̄_max)`.
* **The Neumann inverse.** Where `ρ(D_x) < 1`, the matrix `1 − D_x` is invertible and its inverse
  is the sum of the powers of `D_x` (the matrix-level sum
  `Matrix.hasSum_pow_inv_one_sub` of `NeumannInverse`, the invertibility
  `Matrix.isUnit_det_one_sub_of_realRadius_lt_one` of `RealRadius`), the form an
  inverse-based step needs in order to know that no junk value fires. At a supersolution, applying
  the inverse to the all-ones vector is bounded by the supersolution divided by the least charge,
  the quantitative form of "the inverse does not blow up".

## Main results

### The affine certificate

* `SolverSpectral.spectralRadius_le_ratio_of_affine_le` — entrywise-nonnegative `M` with
  `d + M·Γ̄ ≤ Γ̄`, `Γ̄ ≥ 0`, the gap `d ∈ {0} ∪ [1,∞)`, vanishing rows where `d` vanishes, and a
  ceiling `Γ̄ ≤ Γ̄_max`, `Γ̄_max ≥ 1`, has `ρ(M) ≤ 1 − 1/Γ̄_max`, over a nonempty finite index
  type.

### The comparison with the mean matrix

* `Skeleton.tangentMap_mul_leastCharge_add_le` — the entrywise comparison
  `D_{Γ̄}[R,S]·(γ_min + Γ̄(S)) ≤ Γ̄(R)·M[R,S]` at a positive charge, nonnegative shares and a
  nonnegative fixed point.
* `Skeleton.realRadius_tangentMap_le_ratio_mul_meanMat` — the spectral comparison
  `ρ(D_{Γ̄}) ≤ (Γ̄_max/(γ_min + Γ̄_max))·ρ(M)`, under the same hypotheses.
* `Skeleton.tangentMap_meanMat_comparison` — the two statements bundled at a positive charge, a
  share vector and a nonnegative fixed point.

### The margin at a supersolution

* `Skeleton.tangentConst_pos` — the tangent constant is strictly positive at every rule, at a
  positive charge, positive unnormalised shares and a nonnegative state.
* `Skeleton.tangentConst_le_chargedPhiAtShares` — the tangent constant is at most the operator, at
  positive unnormalised shares and a nonnegative state.
* `Skeleton.pos_of_isSupersolution` — a supersolution is strictly positive, at a positive charge and
  positive unnormalised shares.
* `Skeleton.realRadius_tangentMap_lt_one_of_isSupersolution` — `ρ(D_x) < 1` at every supersolution,
  at a positive charge and positive unnormalised shares.
* `Skeleton.leastCharge_le_of_isSupersolution` — at a positive charge and a share vector, a
  supersolution is at least the least charge.
* `Skeleton.one_add_tangentMap_mulVec_div_le` — the rescaled affine certificate
  `𝟙 + D_x·(x/c) ≤ x/c` at a supersolution `x`, for every positive lower bound `c` of the tangent
  constant.
* `Skeleton.realRadius_tangentMap_le_one_sub_leastCharge_div` and
  `Skeleton.one_sub_leastCharge_div_vectorMax_lt_one` — the quantitative margin at a supersolution,
  at a positive charge and a share vector, and that it is strictly below `1`.

### The Neumann inverse

* `Skeleton.isUnit_det_one_sub_tangentMap`, `Skeleton.hasSum_pow_tangentMap`,
  `Skeleton.inv_one_sub_tangentMap_nonneg`,
  `Skeleton.inv_one_sub_tangentMap_mulVec_eq_neumannSolve` — on the tangent map `D_x` under
  `ρ(D_x) < 1`: the determinant of `1 − D_x` is a unit, `Σ_k D_x^k = (1 − D_x)⁻¹` as a `HasSum`
  in the entrywise topology, at positive unnormalised shares the inverse is entrywise nonnegative,
  and applying it to a vector is the Neumann solve.
* `Skeleton.newtonStep_nonneg` — at a nonnegative function in place of the charge and
  nonnegative shares, under `ρ(D_x) < 1`, the Newton step is nonnegative.
* `Skeleton.inv_one_sub_tangentMap_mulVec_one_le` — the resolvent cap `(1 − D_x)⁻¹·𝟙 ≤ x/c` at a
  supersolution `x`, at a positive charge and a share vector, with `c` the least charge.

## Modeling decisions

* **The state is any supersolution**, not a fixed point: the hypotheses are `Φ_{γ,m}(x) ≤ x` and
  `0 ≤ x`, and a fixed point is the special case. The comparison with the mean matrix is the
  exception: it is stated at a fixed point.
* **Two hypothesis strengths.** Strict subcriticality needs only positive unnormalised shares; the
  explicit margin names the least charge and therefore asks for a share vector and carries the
  instance `[Nonempty ((R : V) × G.Production R)]`, as every statement mentioning the least charge
  does.
* **The constant is the least charge, not `1`.** `γ_min = G.leastCharge γ` is the minimum of the
  charge over all productions, so the comparison is stated for an arbitrary positive charge; the
  step charge at equal shares (every share `1`) is a special case, with least charge at least `1`
  (`Skeleton.one_le_leastCharge_stepCharge`). In the two individual comparison statements the
  unnormalised shares are only asked to be nonnegative (the entrywise comparison compares two sums
  with the same share factors); the bundled statement carries the share-vector hypothesis.
* **Shares, not probabilities.** The lower bound on the tangent constant is the share-vector
  bound; no row of numbers is normalised or edited here.
* **Radii.** A real matrix's spectral radius is that of `M.map Complex.ofReal`, valued in `ℝ≥0∞`,
  for the affine certificate; the tangent statements use the real spectral radius
  `Matrix.realRadius`,
  read through the bridge to the extended-real engine, and the spectral comparison runs entirely
  through it (the diagonal similarity by `S ↦ γ_min + Γ̄(S)`, strictly positive because the charge
  is, and the real-form Perron lemmas). The empty rule type is carried, not excluded: there the
  complexified matrix lives in a trivial ring, its spectrum is empty and the radius is `0`.
* **The certificate is matrix-level.** `SolverSpectral.spectralRadius_le_ratio_of_affine_le` is
  stated for an arbitrary entrywise-nonnegative matrix with a vector `Γ̄ ≥ 0`; the tangent margin
  is its instance at `d = 𝟙` and the vector `x/c`.
* **The Neumann sum.** The hypothesis is `realRadius A < 1`, converted to entrywise summability
  through the bridge; `Matrix V V ℝ` carries the entrywise (product) topology, so a matrix `HasSum`
  is exactly the family of entry `HasSum`s, and no norm on matrices is chosen. The inverse is
  Mathlib's `Matrix.inv`, with its junk value at a singular matrix; the point of the unit
  statements is precisely that the junk value does not fire. Nonnegativity is entrywise and the
  cap is stated pointwise in the rule.

## Scope

* Only upper bounds on spectral radii are proved. There is no matching lower bound, no claim that a
  margin or the comparison is attained or sharp (that the comparison is an equality on a witness
  grammar is proved in another module, `HubWitness.hub_realRadius_tangentMap_eq`), no continuity of
  the radius in the state, and no statement at a subsolution or at a general trial state — at the
  start state `0` of a from-below run the radius can exceed `1`
  (`AbstentionWitness.realRadius_tangentMap_abstention_zero`, where it is `3/2`).
* The affine certificate needs a finite ceiling `Γ̄_max ≥ 1` and degrades as the ceiling grows.
* The comparison with the mean matrix computes neither spectral radius, does not assert
  `Γ̄_max/(γ_min + Γ̄_max) < 1`, does not identify the tangent matrix as a derivative, and exhibits
  no Perron eigenvector. It is stated at a fixed point of the operator only: at a general trial
  state the factor `Φ_{γ,m}(x)(R)²` of the tangent matrix is not `x(R)²` and the two sides are
  unrelated.
* The Neumann statements take their convergence input from the entrywise Neumann series and the
  summability criterion. There is no operator-norm estimate, no rate of convergence for the
  partial sums, no perturbation statement in the matrix, and the resolvent cap is proved only at
  a supersolution, where the affine certificate is available.

## Implementation notes

* The certificate's vector `y` may vanish, so it is not a strictly positive
  Collatz–Wielandt test vector and `diag(y)` need not be invertible. The proof runs the
  Collatz–Wielandt test at `y + ε·𝟙`, which is strictly positive, adding an extra
  `ε·C` to the ratio (with `C` the total mass of `M`); this is legitimate because `y ≥ 1`
  wherever the gap is nontrivial, and the bound survives `ε ↓ 0`.

## Tags

spectral radius, tangent map, supersolution, least charge, subcriticality, Collatz–Wielandt,
affine certificate, mean matrix, Perron root, diagonal similarity, Neumann series, resolvent,
matrix inverse
-/

@[expose] public section
section AffineCertificate

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace PricedGrammars

namespace SolverSpectral

open PricedGrammars PricedGrammars.Skeleton

section AbstractMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The quantitative subcriticality certificate.** An entrywise-nonnegative matrix `M` admitting
an affine inequality `d + M·y ≤ y` with `y ≥ 0`, every entry of `d` zero or at least one and the row
of `M` zero wherever the entry of `d` is, and a ceiling `vmax ≥ 1` for `y`, has spectral radius at
most `1 − 1/vmax`: an explicit rate in place of the qualitative `ρ(M) < 1`. -/
theorem spectralRadius_le_ratio_of_affine_le [Nonempty V] {M : Matrix V V ℝ}
    {d y : V → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hy : ∀ i, 0 ≤ y i)
    (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0)
    (hMW : ∀ i, (d + M *ᵥ y) i ≤ y i)
    {vmax : ℝ} (hmax : 1 ≤ vmax) (hbd : ∀ i, y i ≤ vmax) :
    spectralRadius ℂ (M.map Complex.ofReal) ≤ ENNReal.ofReal (1 - 1 / vmax) := by
  obtain ⟨hθ0, _⟩ := ratio_mem hmax
  have hsub : ∀ i, (M *ᵥ y) i ≤ (1 - 1 / vmax) * y i :=
    fun i => mulVec_le_ratio_mul_of_affine_le hy hgap hMd hMW hmax hbd i
  -- the total mass of `M` dominates every row sum
  have hC0 : (0 : ℝ) ≤ ∑ a, ∑ b, M a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hM a b
  have hCrow : ∀ i, ∑ j, M i j ≤ ∑ a, ∑ b, M a b := fun i =>
    Finset.single_le_sum (f := fun a => ∑ b, M a b)
      (fun a _ => Finset.sum_nonneg fun b _ => hM a b) (Finset.mem_univ i)
  -- `Γ̄ ≥ 1` wherever the gap is nontrivial
  have hy1 : ∀ i, d i = 0 ∨ 1 ≤ y i := by
    intro i
    rcases hgap i with h0 | h1
    · exact Or.inl h0
    · refine Or.inr ?_
      have h := hMW i
      rw [Pi.add_apply] at h
      have h2 := Matrix.mulVec_nonneg hM hy i
      linarith
  -- the `ε`-perturbed Collatz–Wielandt test
  have key : ∀ ε : ℝ, 0 < ε →
      spectralRadius ℂ (M.map Complex.ofReal)
        ≤ ENNReal.ofReal ((1 - 1 / vmax) + ε * ∑ a, ∑ b, M a b) := by
    intro ε hε
    refine spectralRadius_le_of_mulVec_le (v := fun i => y i + ε) hM
      (fun i => by have := hy i; linarith)
      (add_nonneg hθ0 (mul_nonneg hε.le hC0)) ?_
    intro i
    have hmv : (M *ᵥ fun j => y j + ε) i = (M *ᵥ y) i + ε * ∑ j, M i j := by
      simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hmv]
    rcases hy1 i with h0 | h1
    · have hrow : ∀ j, M i j = 0 := hMd i h0
      have hz1 : (M *ᵥ y) i = 0 := by
        simp only [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [hrow j, zero_mul]
      have hz2 : ∑ j, M i j = 0 := Finset.sum_eq_zero fun j _ => hrow j
      rw [hz1, hz2]
      have hv0 : (0 : ℝ) ≤ y i + ε := by have := hy i; linarith
      have hcnn : (0 : ℝ) ≤ (1 - 1 / vmax) + ε * ∑ a, ∑ b, M a b :=
        add_nonneg hθ0 (mul_nonneg hε.le hC0)
      nlinarith
    · have e1 : ε * ∑ j, M i j ≤ ε * ∑ a, ∑ b, M a b :=
        mul_le_mul_of_nonneg_left (hCrow i) hε.le
      have e2 : ε * (∑ a, ∑ b, M a b) * 1 ≤ ε * (∑ a, ∑ b, M a b) * y i :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hε.le hC0)
      have e3 : (0 : ℝ) ≤ (1 - 1 / vmax) * ε := mul_nonneg hθ0 hε.le
      have e4 : (0 : ℝ) ≤ ε * (∑ a, ∑ b, M a b) * ε :=
        mul_nonneg (mul_nonneg hε.le hC0) hε.le
      nlinarith [hsub i]
  -- let `ε ↓ 0`
  have hreal : Tendsto
      (fun n : ℕ => (1 - 1 / vmax) + (1 / ((n : ℝ) + 1)) * ∑ a, ∑ b, M a b) atTop
      (𝓝 ((1 - 1 / vmax) + 0 * ∑ a, ∑ b, M a b)) :=
    tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _)
  have hlim : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal ((1 - 1 / vmax) + (1 / ((n : ℝ) + 1)) * ∑ a, ∑ b, M a b))
      atTop (𝓝 (ENNReal.ofReal (1 - 1 / vmax))) := by
    simpa using ENNReal.tendsto_ofReal (by simpa using hreal)
  refine ge_of_tendsto hlim ?_
  filter_upwards with n
  exact key _ (by positivity)

end AbstractMatrix

end SolverSpectral

end PricedGrammars

end AffineCertificate

section MeanMatrixComparison

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The entrywise comparison** `D_Γ[R,S]·(γ_min + Γ(S)) ≤ Γ(R)·M[R,S]` at a nonnegative fixed
point of the charged operator at shares: a production contributing to the entry `(R,S)` references
`S`, so its production charge is at least the least charge plus `Γ(S)`. Here `γ` is a positive
charge and `m` is nonnegative. -/
theorem tangentMap_mul_leastCharge_add_le [Nonempty ((R : V) × G.Production R)] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R (p : G.Production R), 0 ≤ m R p) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R S : V) :
    G.tangentMap γ m Γ R S * (G.leastCharge γ + Γ S) ≤ Γ R * G.meanMat γ m Γ R S := by
  have hR : 0 < G.n R := G.n_pos R
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 hR
  have hw : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hkey : ∀ p : G.Production R,
      m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p ^ 2 * (G.leastCharge γ + Γ S)
        ≤ m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p := by
    intro p
    have ht : 0 ≤ m R p * (G.mult R p S : ℝ) := mul_nonneg (hm R p) (Nat.cast_nonneg _)
    have hq : 0 ≤ m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p ^ 2 :=
      div_nonneg ht (sq_nonneg _)
    rcases eq_or_ne (G.mult R p S) 0 with h0 | h0
    · simp [h0]
    · have hmult1 : (1 : ℝ) ≤ (G.mult R p S : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have hle : G.leastCharge γ + Γ S ≤ G.prodCharge γ Γ p := by
        have hsum : (G.mult R p S : ℝ) * Γ S ≤ ∑ T, (G.mult R p T : ℝ) * Γ T :=
          Finset.single_le_sum (f := fun T => (G.mult R p T : ℝ) * Γ T)
            (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hΓ.1 T)) (Finset.mem_univ S)
        have hΓS : Γ S ≤ (G.mult R p S : ℝ) * Γ S := by nlinarith [hΓ.1 S]
        have hγle : G.leastCharge γ ≤ γ R p := G.leastCharge_le γ R p
        simp only [prodCharge]
        linarith
      calc m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p ^ 2 * (G.leastCharge γ + Γ S)
          ≤ m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p ^ 2 * G.prodCharge γ Γ p :=
            mul_le_mul_of_nonneg_left hle hq
        _ = m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p := by
            rw [sq]
            field_simp
  have hLHS : G.tangentMap γ m Γ R S * (G.leastCharge γ + Γ S)
      = Γ R ^ 2 / (G.n R : ℝ) * ∑ p : G.Production R,
          m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p ^ 2 * (G.leastCharge γ + Γ S) := by
    rw [tangentMap_apply, hΓ.2 R, mul_assoc, Finset.sum_mul]
  have hRHS : Γ R * G.meanMat γ m Γ R S
      = Γ R ^ 2 / (G.n R : ℝ) *
          ∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p := by
    rw [meanMat_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pricingOutput_apply]
    have := (hw p).ne'
    field_simp
  rw [hLHS, hRHS]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hkey p)
    (div_nonneg (sq_nonneg _) hn.le)

/-- **The spectral comparison** `ρ(D_Γ) ≤ (Γ̄_max/(γ_min + Γ̄_max))·ρ(M)`: after the diagonal
similarity by `S ↦ γ_min + Γ(S)` the entrywise comparison dominates the tangent matrix by the mean
matrix scaled by `Γ̄_max/(γ_min + Γ̄_max)`, and the Perron root is monotone under entrywise
domination. Here `Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a
positive charge and `m` is nonnegative. -/
theorem realRadius_tangentMap_le_ratio_mul_meanMat [DecidableEq V]
    [Nonempty ((R : V) × G.Production R)] {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
        :
    Matrix.realRadius (G.tangentMap γ m Γ) ≤
      Real.vectorMax Γ / (G.leastCharge γ + Real.vectorMax Γ) * Matrix.realRadius
          (G.meanMat γ m Γ)
          := by
  have hV : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  obtain ⟨R₀, p₀, h₀⟩ := G.exists_leastCharge_eq γ
  have hc : 0 < G.leastCharge γ := h₀ ▸ hγ R₀ p₀
  have hd : ∀ T : V, 0 < G.leastCharge γ + Γ T := fun T => by have := hΓ.1 T; linarith
  have hle : ∀ T : V, Γ T ≤ Real.vectorMax Γ := fun T => by
    rw [Real.vectorMax_eq]
    exact le_ciSup (Set.finite_range _).bddAbove T
  have hmaxnn : (0 : ℝ) ≤ Real.vectorMax Γ := le_trans (hΓ.1 (Classical.arbitrary V)) (hle
      _)
  have hsum : (0 : ℝ) < G.leastCharge γ + Real.vectorMax Γ := by linarith
  have hratio : (0 : ℝ) ≤ Real.vectorMax Γ / (G.leastCharge γ + Real.vectorMax Γ)
      := div_nonneg hmaxnn hsum.le
  have hJ : ∀ T S : V, 0 ≤ G.tangentMap γ m Γ T S := fun T S =>
    ChargedSolveAnalytic.tangentMap_nonneg hm Γ T S
  have hM : ∀ T S : V, 0 ≤ G.meanMat γ m Γ T S := fun T S =>
    G.meanMatrix_nonneg (fun T' p => div_nonneg (mul_nonneg (hm T' p) (hΓ.1 T'))
      (mul_nonneg (Nat.cast_nonneg _)
        (prodCharge_nonneg (fun _ q => (hγ _ q).le) hΓ.1 p))) T S
  rw [← Matrix.realRadius_diagConj (G.tangentMap γ m Γ) (d := fun T => G.leastCharge γ + Γ T) hd]
  refine Matrix.realRadius_le_mul_of_entrywise_le (Matrix.diagConj_nonneg hJ hd) hM ?_
  intro T S
  rw [Matrix.diagConj_apply, div_le_iff₀ (hd T)]
  have hstep : Γ T ≤ Real.vectorMax Γ / (G.leastCharge γ + Real.vectorMax Γ)
      * (G.leastCharge
      γ + Γ T) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsum]
    nlinarith [hle T, hc, hΓ.1 T]
  calc G.tangentMap γ m Γ T S * (G.leastCharge γ + Γ S)
      ≤ Γ T * G.meanMat γ m Γ T S := tangentMap_mul_leastCharge_add_le hγ hm hΓ T S
    _ ≤ Real.vectorMax Γ / (G.leastCharge γ + Real.vectorMax Γ) * (G.leastCharge γ
        + Γ T)
        * G.meanMat γ m Γ T S :=
        mul_le_mul_of_nonneg_right hstep (hM T S)
    _ = Real.vectorMax Γ / (G.leastCharge γ + Real.vectorMax Γ) * G.meanMat γ m Γ T
        S *
          (G.leastCharge γ + Γ T) := by ring

/-- **The comparison, bundled** at a positive charge, a share vector and a nonnegative fixed point
`Γ` of the charged operator: the entrywise inequality `D_Γ[R,S]·(γ_min + Γ(S)) ≤ Γ(R)·M[R,S]`
between the tangent matrix `D_Γ` and the mean matrix `M`, with `γ_min` the least charge, and the
resulting comparison of their Perron roots. -/
theorem tangentMap_meanMat_comparison [DecidableEq V] [Nonempty ((R : V) × G.Production R)]
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (∀ R S, G.tangentMap γ m Γ R S * (G.leastCharge γ + Γ S) ≤ Γ R * G.meanMat γ m Γ R S) ∧
      Matrix.realRadius (G.tangentMap γ m Γ) ≤
        Real.vectorMax Γ / (G.leastCharge γ + Real.vectorMax Γ) * Matrix.realRadius
            (G.meanMat γ m Γ)
            :=
  ⟨fun R S => tangentMap_mul_leastCharge_add_le hγ (fun T p => (hm.1 T p).le) hΓ R S,
    realRadius_tangentMap_le_ratio_mul_meanMat hγ (fun T p => (hm.1 T p).le) hΓ⟩

end Skeleton

end PricedGrammars

end MeanMatrixComparison

section SupersolutionMargin

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The tangent constant is strictly positive at every rule**, at a positive charge, positive
unnormalised shares and a nonnegative state. -/
theorem tangentConst_pos {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares
    m)
    {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V} :
    0 < G.tangentConst γ m x R := by
  have hne : Nonempty (G.Production R) := G.nonempty _
  have hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    G.prodCharge_pos_of_pos_charge hγ hx p
  have hPhi : 0 < G.chargedPhiAtShares γ m x R := chargedPhiAtShares_pos hm hw
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hsum : 0 < ∑ p : G.Production R, m R p * γ R p / (G.prodCharge γ x p) ^ 2 :=
    Finset.sum_pos (fun p _ => div_pos (mul_pos (hm R p) (hγ R p)) (pow_pos (hw p) 2))
      Finset.univ_nonempty
  rw [tangentConst_apply]
  exact mul_pos (div_pos (pow_pos hPhi 2) hn) hsum

/-- **The tangent constant is below the operator**, since the tangent map is nonnegative and `k_x +
D_x·x = Φ_{γ,m}(x)`. Here `m` is unnormalised shares and `x` is nonnegative. -/
theorem tangentConst_le_chargedPhiAtShares {γ m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    G.tangentConst γ m x R ≤ G.chargedPhiAtShares γ m x R := by
  have hM : 0 ≤ (G.tangentMap γ m x).mulVec x R :=
    Matrix.mulVec_nonneg
      (fun i j => ChargedSolveAnalytic.tangentMap_nonneg (fun T q => (hm T q).le) x i j) hx R
  have hself : G.tangentConst γ m x R + (G.tangentMap γ m x).mulVec x R
      = G.chargedPhiAtShares γ m x R := congrFun (tangentAffine_self γ m x) R
  linarith

/-- **A supersolution is strictly positive**. Here `γ` is a positive charge and `m` unnormalised
shares. -/
theorem pos_of_isSupersolution {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V) : 0 < x R :=
  lt_of_lt_of_le (tangentConst_pos hγ hm hx.1)
    ((tangentConst_le_chargedPhiAtShares hm hx.1 R).trans (hx.2 R))

/-- **A supersolution is bounded below by the least charge** at a positive charge and a share
vector. -/
theorem leastCharge_le_of_isSupersolution [Nonempty ((R : V) × G.Production R)] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) (R : V) : G.leastCharge γ ≤ x R :=
  (leastCharge_le_tangentConst hγ hm hx.1 R).trans
    ((tangentConst_le_chargedPhiAtShares hm.1 hx.1 R).trans (hx.2 R))

/-- **The rescaled affine certificate at a supersolution**: for any positive uniform lower bound `c`
of the tangent constant, dividing `k_x + D_x·x ≤ x` by `c` gives `𝟙 + D_x·(x/c) ≤ x/c`. -/
theorem one_add_tangentMap_mulVec_div_le {γ m : G.ProdFun}
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) {c : ℝ} (hc : 0 < c)
    (hk : ∀ R, c ≤ G.tangentConst γ m x R) (i : V) :
    1 + (G.tangentMap γ m x).mulVec (fun j => x j / c) i ≤ x i / c := by
  have hmul : (G.tangentMap γ m x).mulVec (fun j => x j / c) i
      = (G.tangentMap γ m x).mulVec x i / c := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  have hMi : (G.tangentMap γ m x).mulVec x i
      = G.chargedPhiAtShares γ m x i - G.tangentConst γ m x i :=
    congrFun (tangentMap_mulVec_eq_sub γ m x) i
  have hgap : 1 ≤ G.tangentConst γ m x i / c := (one_le_div hc).2 (hk i)
  have hstep : G.chargedPhiAtShares γ m x i / c ≤ x i / c := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hx.2 i) (inv_nonneg.2 hc.le)
  have hsplit : (G.chargedPhiAtShares γ m x i - G.tangentConst γ m x i) / c
      = G.chargedPhiAtShares γ m x i / c - G.tangentConst γ m x i / c := sub_div _ _ _
  rw [hmul, hMi, hsplit]
  linarith

/-- **The quantitative margin is strictly below `1`** at a supersolution. Here `γ` is a positive
charge and `m` a share vector. -/
theorem one_sub_leastCharge_div_vectorMax_lt_one [Nonempty ((R : V) × G.Production R)] {γ m
    : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) : 1 - G.leastCharge γ / Real.vectorMax x < 1 := by
  have hV : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hcmax : G.leastCharge γ ≤ Real.vectorMax x :=
    (leastCharge_le_of_isSupersolution hγ hm hx (Classical.arbitrary V)).trans
      (le_ciSup (Finite.bddAbove_range x) (Classical.arbitrary V))
  have : 0 < G.leastCharge γ / Real.vectorMax x := div_pos hc (lt_of_lt_of_le hc hcmax)
  linarith

section Radius

variable [DecidableEq V]

/-- **The tangent map at a supersolution is strictly subcritical**: `ρ(D_x) < 1`
at a positive charge and positive unnormalised shares. -/
theorem realRadius_tangentMap_lt_one_of_isSupersolution {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) : Matrix.realRadius (G.tangentMap γ m x) < 1 := by
  refine ENNReal.toReal_lt_of_lt_ofReal ?_
  rw [ENNReal.ofReal_one]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectralRadius, spectrum.of_subsingleton]
    simp
  · refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (d := x) (K := 1)
      (ChargedSolveAnalytic.tangentMap_nonneg (fun T q => (hm T q).le) x)
      (pos_of_isSupersolution hγ hm hx) one_pos fun R => ?_
    rw [pow_one]
    have hMi : (G.tangentMap γ m x).mulVec x R
        = G.chargedPhiAtShares γ m x R - G.tangentConst γ m x R :=
      congrFun (tangentMap_mulVec_eq_sub γ m x) R
    have hk : 0 < G.tangentConst γ m x R := tangentConst_pos hγ hm hx.1
    have hsup := hx.2 R
    rw [hMi]
    linarith

/-- **The quantitative spectral margin at a supersolution**: at a share vector, `ρ(D_x) ≤ 1 −
c/max_R x(R)` with `c` the least charge. Here `γ` is a positive charge. -/
theorem realRadius_tangentMap_le_one_sub_leastCharge_div [Nonempty ((R : V) × G.Production R)]
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) :
    Matrix.realRadius (G.tangentMap γ m x) ≤ 1 - G.leastCharge γ / Real.vectorMax x := by
  have hV : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hDnn : ∀ i j, 0 ≤ G.tangentMap γ m x i j := fun i j =>
    ChargedSolveAnalytic.tangentMap_nonneg (fun T q => (hm.1 T q).le) x i j
  have hxmax : ∀ R, x R ≤ Real.vectorMax x := fun R => le_ciSup (Finite.bddAbove_range x) R
  have hcmax : G.leastCharge γ ≤ Real.vectorMax x :=
    (leastCharge_le_of_isSupersolution hγ hm hx (Classical.arbitrary V)).trans
      (hxmax (Classical.arbitrary V))
  have hmaxpos : 0 < Real.vectorMax x := lt_of_lt_of_le hc hcmax
  have hsp := SolverSpectral.spectralRadius_le_ratio_of_affine_le (d := fun _ => 1) hDnn
    (fun i => div_nonneg (hx.1 i) hc.le) (fun _ => Or.inr le_rfl)
    (fun _ h _ => absurd h one_ne_zero)
    (fun i => one_add_tangentMap_mulVec_div_le hx hc
      (leastCharge_le_tangentConst hγ hm hx.1) i)
    ((one_le_div hc).2 hcmax)
    (fun i => by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hxmax i) (inv_nonneg.2 hc.le))
  rw [one_div_div] at hsp
  refine (Matrix.realRadius_le_iff_spectralRadius_le _ ?_).2 hsp
  have : G.leastCharge γ / Real.vectorMax x ≤ 1 := (div_le_one hmaxpos).2 hcmax
  linarith

end Radius

end Skeleton

end PricedGrammars

end SupersolutionMargin

section NeumannInverse

open scoped BigOperators Matrix

namespace PricedGrammars

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Skeleton

variable {G : Skeleton V}

/-- **The determinant of `1 − D_x` is a unit** wherever the tangent map `D_x` at the state `x` is
subcritical. -/
theorem isUnit_det_one_sub_tangentMap {γ m : G.ProdFun} {x : V → ℝ}
    (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) : IsUnit (1 - G.tangentMap γ m x).det :=
  Matrix.isUnit_det_one_sub_of_realRadius_lt_one hρ

/-- **The Neumann series of a subcritical tangent map `D_x` sums to `(1 − D_x)⁻¹`.** -/
theorem hasSum_pow_tangentMap {γ m : G.ProdFun} {x : V → ℝ}
    (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) :
    HasSum (fun k : ℕ => G.tangentMap γ m x ^ k) (1 - G.tangentMap γ m x)⁻¹ :=
  Matrix.hasSum_pow_inv_one_sub fun i j => Matrix.summable_pow_apply_of_realRadius_lt_one hρ i j

/-- **The resolvent of a subcritical tangent map is entrywise nonnegative**, at positive
unnormalised shares. -/
theorem inv_one_sub_tangentMap_nonneg {γ m : G.ProdFun} (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) (R S : V) :
    0 ≤ (1 - G.tangentMap γ m x)⁻¹ R S :=
  Matrix.inv_one_sub_nonneg
    (fun i j => ChargedSolveAnalytic.tangentMap_nonneg (fun T q => (hm T q).le) x i j)
    (fun i j => Matrix.summable_pow_apply_of_realRadius_lt_one hρ i j) R S

/-- **The resolvent of a subcritical tangent map acts as the Neumann solve.** -/
theorem inv_one_sub_tangentMap_mulVec_eq_neumannSolve {γ m : G.ProdFun} {x : V → ℝ}
    (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) (d : V → ℝ) :
    (1 - G.tangentMap γ m x)⁻¹ *ᵥ d = (G.tangentMap γ m x).neumannSolve d :=
  Matrix.inv_one_sub_mulVec_eq_neumannSolve
    (fun i j => Matrix.summable_pow_apply_of_realRadius_lt_one hρ i j) d

omit [DecidableEq V] in
/-- The finite Newton step is nonnegative where the tangent map has real radius below one. Here the
charge and the shares are nonnegative. -/
theorem newtonStep_nonneg [DecidableEq V] {γ m : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    (hm : ∀ R p, 0 ≤ m R p) {x : V → ℝ} (hρ : (G.tangentMap γ m x).realRadius < 1) (R : V) :
    0 ≤ G.newtonStep γ m x R := by
  rw [newtonStep_eq, inv_one_sub_tangentMap_mulVec_eq_neumannSolve hρ]
  exact Matrix.neumannSolve_nonneg (ChargedSolveAnalytic.tangentMap_nonneg hm x)
    (tangentConst_nonneg hγ hm x) R

/-- **The resolvent cap at a supersolution**: `(1 − D_x)⁻¹·𝟙 ≤ x/c` entrywise, with `c` the least
charge. Here `γ` is a positive charge and `m` a share vector. -/
theorem inv_one_sub_tangentMap_mulVec_one_le [Nonempty ((R : V) × G.Production R)] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) (R : V) :
    ((1 - G.tangentMap γ m x)⁻¹ *ᵥ fun _ => 1) R ≤ x R / G.leastCharge γ := by
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hx
  have hsum : ∀ i j, Summable fun k => (G.tangentMap γ m x ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_realRadius_lt_one hρ i j
  have hnn : ∀ i j, 0 ≤ G.tangentMap γ m x i j := fun i j =>
    ChargedSolveAnalytic.tangentMap_nonneg (fun T q => (hm.1 T q).le) x i j
  rw [inv_one_sub_tangentMap_mulVec_eq_neumannSolve hρ]
  exact Matrix.neumannSolve_le_of_residual_nonneg hsum hnn
    (fun i => one_add_tangentMap_mulVec_div_le hx ((leastCharge_pos_iff γ).2 hγ)
      (leastCharge_le_tangentConst hγ hm hx.1) i) R

end Skeleton

end PricedGrammars

end NeumannInverse

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Period
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.RealAction
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.DoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinPeriod
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.BoundedRefsExhaustion
import PricedGrammars.Countable.DialClassT

/-!
# Classes T and D on a countable skeleton: the expected size and the structure of class D

Let `Q` be a row function on a countable skeleton whose mean matrix `M_Q` has a bounded Perron
vector `M_Q v = ρ v`, `0 < inf v ≤ sup v < ∞` (T1). Then:
* (class T, finite expected size) `ρ < 1` iff the expected size from a rule `R` is finite, and then
  it is at most `v R / ((1 - ρ) inf v)`; no other hypothesis of class T is used;
* (class D, structure) for a law with boundedly many references per production and a Doeblin
  condition `(Dn)` on `M_Q`, Kesten's kernel `diag(v)⁻¹ M_Q diag(v) / ρ` is uniformly ergodic with a
  unique invariant law `𝔦`, `u := 𝔦 / v` is the unique summable left eigenvector of `M_Q` at `ρ`
  with `Σ u v = 1`, the normalised powers `M_Q^j / ρ^j` converge to `v ⟨u, ·⟩` geometrically and
  uniformly, and on an irreducible `M_Q` the local and global rates both equal `ρ`, `M_Q` is
  R-positive and Kesten's kernel is aperiodic at every rule.

## Main results

* `PricedGrammars.CountableSkeleton.expectedSize_le_of_boundedPerronVector` — the expected size
  from `R` is at most `v R / ((1 - ρ) inf v)`, for any row function with T1 (the bound is `∞` when
  `ρ ≥ 1`).
* `PricedGrammars.CountableSkeleton.radius_lt_one_iff_expectedSize_ne_top`,
  `PricedGrammars.CountableSkeleton.radius_lt_one_iff_hasFiniteExpectedSize` — `ρ < 1` iff the
  expected size is finite at `R` (iff at every rule, on a nonempty rule set); T1 only.
* `PricedGrammars.CountableSkeleton.radius_ne_top_of_hasBoundedRefs` — for a law with boundedly
  many references per production the eigenvalue of a bounded Perron vector is finite (nonempty rule
  set).
* `PricedGrammars.CountableSkeleton.exists_invariantLaw_kestenKernel` — Kesten's kernel has an
  invariant law, unique among laws, and its rows converge to it in ℓ¹ at a geometric rate, uniformly
  in the rule; for a law with boundedly many references per production, T1 and `(Dn)`.
* `PricedGrammars.CountableSkeleton.exists_leftEigenvector_meanMatrix` — the summable left
  eigenvector `u` with `Σ u v = 1`, `u v` invariant under Kesten's kernel, unique under that
  normalisation; same hypotheses.
* `PricedGrammars.CountableSkeleton.exists_abs_realAction_meanMatrix_pow_sub_le` —
  `|(M_Q^j y)(R) - ρ^j v R ⟨u, y⟩| ≤ ρ^j C g^j B` for real `|y| ≤ B`, with `C`, `g < 1` independent
  of `y`, `j`, `R` and `u`; same hypotheses.
* `PricedGrammars.CountableSkeleton.localRate_eq_and_globalRate_eq_of_isDoeblin`,
  `PricedGrammars.CountableSkeleton.isRPositive_meanMatrix_of_isDoeblin`,
  `PricedGrammars.CountableSkeleton.isAperiodicAt_kestenKernel_meanMatrix` — on an irreducible
  `M_Q`: `ρ_loc = ρ_glob = ρ` at every rule, R-positivity and aperiodicity of Kesten's kernel at
  every rule; same hypotheses plus irreducibility.

## Modeling decisions

* **The hypotheses used.** The class-D statements carry exactly what their proofs use: a law
  (`CountableSkeleton.ProperLaw`), boundedly many references per production, a bounded Perron vector
  `P` and `(Dn)`, plus irreducibility where it is used. Boundedly many references per production
  enter only to make `ρ` finite; the finishing floor of class D is never used. The
  finite-expected-size statements use T1 alone, on any row function.
* **Kesten's kernel** is `NonnegKernel.kestenKernel (G.meanMatrix Q.rows) P.radius P.vec`; the
  left eigenvector is quantified (`transpose (G.meanMatrix Q.rows) • u = P.radius • u` with
  `Σ u v = 1`) and shown unique, not defined.
* **The convergence of the powers** is stated on real vectors through `NonnegKernel.realAction`;
  the form for bounded `y ≥ 0` in `[0, ∞]` is
  `NonnegKernel.BoundedPerronVector.exists_pow_smul_le_add` at the mean matrix.

## Scope

The laws of the derivations themselves (finishing at `ρ = 1`, the limit `W`, the phases of a
class-D law) are not stated here: they are events of the random derivation. Without
irreducibility the local rate is claimed only through the general
`NonnegKernel.BoundedPerronVector.convergenceNorm_eq_radius` (at rules where `u` is positive).

## Tags

class T, class D, bounded Perron vector, Doeblin condition, Kesten's kernel, expected size,
R-positivity
-/

@[expose] public section

noncomputable section

open Filter

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Class T: the expected size under a bounded Perron vector -/

/-- **The expected size under a bounded Perron vector**: from every rule `R` it is at most
`v R / ((1 - ρ) inf v)`, for any row function whose mean matrix has a bounded Perron vector (the
bound is `∞` when `ρ ≥ 1`). -/
theorem expectedSize_le_of_boundedPerronVector {Q : ∀ R, G.Production R → ℝ≥0∞}
    (P : (G.meanMatrix Q).BoundedPerronVector) (R : V) :
    G.expectedSize Q R ≤ P.vec R / ((1 - P.radius) * ⨅ S, P.vec S) := by
  have hinf0 := P.iInf_vec_ne_zero
  have hinft : (⨅ S, P.vec S) ≠ ⊤ := ne_top_of_le_ne_top (P.vec_ne_top R) (iInf_le _ R)
  calc G.expectedSize Q R = ∑' n, (G.meanMatrix Q ^ n • fun _ : V => (1 : ℝ≥0∞)) R := rfl
    _ ≤ ∑' n : ℕ, (⨅ S, P.vec S)⁻¹ * (P.radius ^ n * P.vec R) :=
        ENNReal.tsum_le_tsum fun n => (generationMeans_bounds_of_boundedPerronVector P n R).2
    _ = P.vec R * (1 - P.radius)⁻¹ * (⨅ S, P.vec S)⁻¹ := by
        simp only [← mul_assoc, mul_comm _ (P.radius ^ _)]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
        ring
    _ = P.vec R / ((1 - P.radius) * ⨅ S, P.vec S) := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hinft) (Or.inr hinf0), mul_assoc]

/-- **`ρ_pf < 1` iff the expected size from `R` is finite**, for any row function whose mean
matrix has a bounded Perron vector. -/
theorem radius_lt_one_iff_expectedSize_ne_top {Q : ∀ R, G.Production R → ℝ≥0∞}
    (P : (G.meanMatrix Q).BoundedPerronVector) (R : V) :
    P.radius < 1 ↔ G.expectedSize Q R ≠ ⊤ := by
  have hinf0 := P.iInf_vec_ne_zero
  have hsup : (⨆ S, P.vec S) ≠ ⊤ := P.iSup_vec_ne_top
  constructor
  · intro h
    refine ne_top_of_le_ne_top ?_ (expectedSize_le_of_boundedPerronVector P R)
    refine ENNReal.div_ne_top (P.vec_ne_top R) (mul_ne_zero ?_ hinf0)
    exact (tsub_pos_of_lt h).ne'
  · intro h
    by_contra h1
    push Not at h1
    refine h (top_le_iff.1 ?_)
    have hc : (⨆ S, P.vec S)⁻¹ * P.vec R ≠ 0 :=
      mul_ne_zero (ENNReal.inv_ne_zero.2 hsup) (P.vec_pos R).ne'
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (⨆ S, P.vec S)⁻¹ * P.vec R :=
          (ENNReal.tsum_const_eq_top_of_ne_zero hc).symm
      _ ≤ ∑' n : ℕ, (⨆ S, P.vec S)⁻¹ * (P.radius ^ n * P.vec R) :=
          ENNReal.tsum_le_tsum fun n => by
            gcongr
            exact le_mul_of_one_le_left' (one_le_pow₀ h1)
      _ ≤ ∑' n, (G.meanMatrix Q ^ n • fun _ : V => (1 : ℝ≥0∞)) R :=
          ENNReal.tsum_le_tsum fun n => (generationMeans_bounds_of_boundedPerronVector P n R).1
      _ = G.expectedSize Q R := rfl

/-- **`ρ_pf < 1` iff the expected size is finite at every rule**, for any row function whose mean
matrix has a bounded Perron vector, on a nonempty set of rules. -/
theorem radius_lt_one_iff_hasFiniteExpectedSize [Nonempty V] {Q : ∀ R, G.Production R → ℝ≥0∞}
    (P : (G.meanMatrix Q).BoundedPerronVector) :
    P.radius < 1 ↔ G.HasFiniteExpectedSize Q := by
  refine ⟨fun h R => (radius_lt_one_iff_expectedSize_ne_top P R).1 h, fun h => ?_⟩
  obtain ⟨R⟩ := ‹Nonempty V›
  exact (radius_lt_one_iff_expectedSize_ne_top P R).2 (h R)

/-! ### Class D: the structure -/

/-- **With boundedly many references per production the Perron value is finite**: for a law on a
skeleton with boundedly many references per production, the eigenvalue of a bounded Perron vector of
the mean matrix is finite (nonempty rule set). -/
theorem radius_ne_top_of_hasBoundedRefs [Nonempty V] (hbd : G.HasBoundedRefs)
    (Q : G.ProperLaw) (P : (G.meanMatrix Q.rows).BoundedPerronVector) : P.radius ≠ ⊤ := by
  obtain ⟨bd, hbd⟩ := hbd
  obtain ⟨R⟩ := ‹Nonempty V›
  intro htop
  have h := (G.meanMatrix Q.rows).smul_apply_le_linftyNorm_mul P.vec R
  rw [P.eq, Pi.smul_apply, smul_eq_mul, htop, ENNReal.top_mul (P.vec_pos R).ne'] at h
  have hfin : (G.meanMatrix Q.rows).linftyNorm * ⨆ S, P.vec S ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top (ENNReal.natCast_ne_top bd)
      (linftyNorm_meanMatrix_le_of_refsBoundedBy hbd Q)) P.iSup_vec_ne_top
  exact hfin (top_le_iff.1 h)

variable {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF V}

/-- **Kesten's kernel is uniformly ergodic**: for a law with boundedly many references per
production whose mean matrix has a bounded Perron vector and a Doeblin condition, Kesten's kernel
has an invariant law `𝔦`, unique among laws, and `Σ_S |Kes^m(R, S) - 𝔦 S| ≤ C g^m` with `C < ∞`, `g
< 1`, uniformly in `R`. -/
theorem exists_invariantLaw_kestenKernel (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) :
    ∃ 𝔦 : PMF V,
      NonnegKernel.transpose (NonnegKernel.kestenKernel (G.meanMatrix Q.rows) P.radius P.vec) •
          (𝔦 : V → ℝ≥0∞) = 𝔦 ∧
      (∀ μ : V → ℝ≥0∞, NonnegKernel.transpose
          (NonnegKernel.kestenKernel (G.meanMatrix Q.rows) P.radius P.vec) • μ = μ →
          ∑' S, μ S = 1 → μ = 𝔦) ∧
      ∃ C g : ℝ≥0∞, C ≠ ⊤ ∧ g < 1 ∧ ∀ (m : ℕ) (R : V),
        ∑' S, (((NonnegKernel.kestenKernel (G.meanMatrix Q.rows) P.radius P.vec ^ m) R S -
            𝔦 S) + (𝔦 S -
            (NonnegKernel.kestenKernel (G.meanMatrix Q.rows) P.radius P.vec ^ m) R S)) ≤
          C * g ^ m := by
  have := 𝔡.support_nonempty.to_type
  have hρ := radius_ne_top_of_hasBoundedRefs hbd Q P
  have hKes := P.tsum_kestenKernel_of_isDoeblin hρ hD
  obtain ⟨c', hD'⟩ := P.isDoeblin_kestenKernel hρ hD
  obtain ⟨𝔦, h𝔦⟩ := hD'.exists_transpose_smul_eq hKes
  have hθ : 1 - c' < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hD'.2.1.ne'
  obtain ⟨C, g, hC, hg, hle⟩ := ENNReal.exists_pow_div_le_mul_pow hθ hD'.1
  refine ⟨𝔦, h𝔦, fun μ hμ hμ1 => ?_, 2 * C, g, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC, hg,
    fun m R => ?_⟩
  · exact hD'.eq_of_transpose_smul_eq hKes hμ h𝔦 (by rw [hμ1, PMF.tsum_coe])
      (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  · refine (hD'.tsum_abs_pow_apply_le hKes h𝔦 (PMF.tsum_coe 𝔦) m R).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (hle m) _

/-- **The summable left eigenvector of class D**: for a law with boundedly many references per
production whose mean matrix has a bounded Perron vector and a Doeblin condition, there is `u` with
`u M_Q = ρ u`, `Σ u v = 1`, `Σ u < ∞`, `u v` invariant under Kesten's kernel, and every `w` with `w
M_Q = ρ w` and `Σ w v = 1` equals `u`. -/
theorem exists_leftEigenvector_meanMatrix (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) :
    ∃ u : V → ℝ≥0∞, NonnegKernel.transpose (G.meanMatrix Q.rows) • u = P.radius • u ∧
      ∑' R, u R * P.vec R = 1 ∧ ∑' R, u R ≠ ⊤ ∧
      NonnegKernel.transpose (NonnegKernel.kestenKernel (G.meanMatrix Q.rows) P.radius P.vec) •
          (fun R => u R * P.vec R) = (fun R => u R * P.vec R) ∧
      ∀ w : V → ℝ≥0∞, NonnegKernel.transpose (G.meanMatrix Q.rows) • w = P.radius • w →
        ∑' R, w R * P.vec R = 1 → w = u := by
  have := 𝔡.support_nonempty.to_type
  have hρ := radius_ne_top_of_hasBoundedRefs hbd Q P
  obtain ⟨u, hu, hu1, husum, -⟩ := P.exists_transpose_smul_eq hρ hD
  exact ⟨u, hu, hu1, husum,
    (P.transpose_kestenKernel_smul_mul_eq_iff (P.radius_ne_zero hD) hρ u).2 hu,
    fun w hw hw1 => P.eq_of_transpose_smul_eq hρ hD hw hu hw1 hu1⟩

/-- **Uniform geometric convergence of the normalised generation means**: for a law with boundedly
many references per production whose mean matrix has a bounded Perron vector and a Doeblin
condition, there are real `C ≥ 0` and `0 ≤ g < 1` such that for every normalised left eigenvector
`u` and every real `y` with `|y| ≤ B`, `|(M_Q^j y)(R) - ρ^j v R ⟨u, y⟩| ≤ ρ^j C g^j B` at every `j`
and `R`. -/
theorem exists_abs_realAction_meanMatrix_pow_sub_le (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) :
    ∃ C g : ℝ, 0 ≤ C ∧ 0 ≤ g ∧ g < 1 ∧ ∀ u : V → ℝ≥0∞,
      NonnegKernel.transpose (G.meanMatrix Q.rows) • u = P.radius • u →
      ∑' R, u R * P.vec R = 1 → ∀ (y : V → ℝ) (B : ℝ), (∀ S, |y S| ≤ B) → ∀ j : ℕ,
        (G.meanMatrix Q.rows ^ j).RealSummable y ∧ ∀ R,
          |(G.meanMatrix Q.rows ^ j).realAction y R -
              (P.radius ^ j * P.vec R).toReal * ∑' S, (u S).toReal * y S| ≤
            (P.radius ^ j).toReal * (C * g ^ j * B) := by
  have := 𝔡.support_nonempty.to_type
  exact P.exists_abs_realAction_pow_sub_le (radius_ne_top_of_hasBoundedRefs hbd Q P) hD

/-- **The local and global rates equal the Perron value at every rule**: for a law with boundedly
many references per production whose mean matrix is irreducible, with a bounded Perron vector and a
Doeblin condition, `ρ_loc(R) = ρ_glob(R) = ρ_pf` at every rule. -/
theorem localRate_eq_and_globalRate_eq_of_isDoeblin (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) (R : V) :
    G.localRate Q.rows R = P.radius ∧ G.globalRate Q.rows R = P.radius := by
  have := 𝔡.support_nonempty.to_type
  exact ⟨P.convergenceNorm_eq_radius_of_isIrreducible hK
    (radius_ne_top_of_hasBoundedRefs hbd Q P) hD R,
    globalRate_eq_radius_of_boundedPerronVector P R⟩

/-- **The mean matrix of class D is R-positive at every rule**: for a law with boundedly many
references per production whose mean matrix is irreducible, with a bounded Perron vector and a
Doeblin condition. -/
theorem isRPositive_meanMatrix_of_isDoeblin (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) (R : V) :
    (G.meanMatrix Q.rows).IsRPositive R := by
  have := 𝔡.support_nonempty.to_type
  exact P.isRPositive hK (radius_ne_top_of_hasBoundedRefs hbd Q P) hD R

/-- **Kesten's kernel of class D is aperiodic at every rule** (one `n` in `(Dn)` leaves no cyclic
classes): for a law with boundedly many references per production whose mean matrix is irreducible,
with a bounded Perron vector and a Doeblin condition. The mean matrix is aperiodic at every rule as
well (`NonnegKernel.BoundedPerronVector.isAperiodicAt_of_isIrreducible`). -/
theorem isAperiodicAt_kestenKernel_meanMatrix (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) (R : V) :
    (NonnegKernel.kestenKernel (G.meanMatrix Q.rows) P.radius P.vec).IsAperiodicAt R := by
  have := 𝔡.support_nonempty.to_type
  exact P.isAperiodicAt_kestenKernel_of_isIrreducible hK
    (radius_ne_top_of_hasBoundedRefs hbd Q P) hD R

end CountableSkeleton

end PricedGrammars

end

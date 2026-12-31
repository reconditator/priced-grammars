/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.CondensationSpectralRadius
public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import PricedGrammars.Classical.Analysis.DepthTailLinearRecursion
import PricedGrammars.Classical.NonnegMatrix.AcyclicCoordinateClass
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock

/-!
# The depth tail of a critical law with a reducible mean matrix

For a probabilistic system `𝔉` whose mean matrix `M` has spectral radius one and no critical class
reaching another, and every critical class branching inside itself (`ReducibleCritical`: (NC),
(BR)), `n (𝟙 − 𝔉^n(0))` converges to the depth-tail vector `κ`, built from the Perron vectors of
the critical classes and the entrance vectors above them.

## Main results

* `DepthTail.IsDepthTailVector` — the depth-tail vector `κ`: `M κ = κ`, zero on the rules reaching
  no critical class, `v^C / B_C` on a critical class `C`, `v^C` its right Perron vector and `B_C`
  its class constant.
* `DepthTail.exists_isDepthTailVector` — under `ReducibleCritical F`, with a Perron pair of every
  critical class, such a `κ` exists and is positive exactly where a critical class is reached, and
  the least solution is `𝟙`.
* `DepthTail.tendsto_mul_one_sub_iterate_reducible` — under `ReducibleCritical F`, with a Perron
  pair of every critical class, the depth tail `n (𝟙 − 𝔉^n(0)) → κ`.

## Modeling decisions

* The statement is on the polynomial system, as in the other depth-tail modules of the folder
  DerivationLaw/BranchingProcess, where `1 − 𝔉^n(0)_R` is the mass of derivations from `R` of
  height above `n`.
* The depth-tail vector is characterised by its defining equations, not by inverse blocks.

## Scope

The depth tail of a reducible critical system, proved from the perturbed estimate of
`CriticalDepthTailPerturbedOrbit`, the class block of `CriticalDepthTailClassBlock` and the linear
recursion of `DepthTailLinearRecursion`. Only systems with `ReducibleCritical` are treated: a
critical class reaching another critical class, or one without a branching monomial, is not treated
here.

## Tags

critical branching, reducible mean matrix, depth tail, Kolmogorov estimate
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace PricedGrammars.DepthTail

open _root_.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A **critical class** of a nonnegative matrix: a class whose principal block has radius one. -/
def IsCriticalClass (M : Matrix V V ℝ) (C : Set V) : Prop :=
  Matrix.IsClass M C ∧ spectralRadius ℂ ((Matrix.blockOn M C).map Complex.ofReal) = 1

/-- `(u, v)` are the left and right Perron vectors of the class block of `C` at eigenvalue one,
positive on `C`, zero off `C`, with `u ⬝ v = 1`. -/
def IsClassPerronPair (M : Matrix V V ℝ) (C : Set V) (u v : V → ℝ) : Prop :=
  (∀ i ∈ C, 0 < u i ∧ 0 < v i) ∧ (∀ i, i ∉ C → u i = 0 ∧ v i = 0) ∧
    u ᵥ* Matrix.blockOn M C = u ∧ Matrix.blockOn M C *ᵥ v = v ∧ u ⬝ᵥ v = 1

omit [DecidableEq V] in
/-- The left Perron vector of a class is nonnegative. -/
theorem IsClassPerronPair.left_nonneg {M : Matrix V V ℝ} {C : Set V} {u v : V → ℝ}
    (h : IsClassPerronPair M C u v) (T : V) : 0 ≤ u T := by
  by_cases hT : T ∈ C
  exacts [(h.1 T hT).1.le, (h.2.1 T hT).1.ge]

/-- The class constant `B_C = ½ u ⬝ 𝔉″(𝟙)[v, v]`; for `v` supported on the class the second
derivative is in the class variables only. -/
def classConstant (F : MonotonePolySystem V) (u v : V → ℝ) : ℝ := (u ⬝ᵥ F.hessianOne v) / 2

open scoped Classical in
/-- The hypotheses of the depth tail on a polynomial system: it is probabilistic, its mean matrix
`M` has spectral radius `ρ(M) = 1`, **(NC)** no critical class reaches another critical class,
**(BR)** every critical class has a production of positive coefficient at a rule of the class with
at least two references into the class. -/
structure ReducibleCritical (F : MonotonePolySystem V) : Prop where
  probabilistic : F.IsProbabilistic
  radius : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) = 1
  noCriticalReach : ∀ C C', IsCriticalClass F.meanMatrix C → IsCriticalClass F.meanMatrix C' →
    C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable F.meanMatrix c c'
  branching : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
    2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0

/-- **The depth-tail vector** `κ` of a polynomial system with mean matrix `M`: fixed by `M`,
nonnegative, zero on the rules that reach no critical class, and `v^C / B_C` on each critical class
`C`, `B_C` the class constant at `u^C`, `v^C` (the quotient is `0` where `B_C = 0`). The vectors
`u^C`, `v^C` are given for every class; that they are its Perron pair is not asked here. -/
structure IsDepthTailVector (F : MonotonePolySystem V) (u v : Set V → V → ℝ) (κ : V → ℝ) :
    Prop where
  fixed : F.meanMatrix *ᵥ κ = κ
  nonneg : ∀ R, 0 ≤ κ R
  zero_off : ∀ R, (∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C,
    ¬ Matrix.Reachable F.meanMatrix R c) → κ R = 0
  on_class : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C,
    κ R = v C R / classConstant F (u C) (v C)

/-- In a nonnegative matrix with a cycle through `x`, a rule belongs to the class of `x` exactly
when it is reached from `x` and reaches `x`. -/
theorem mem_sccClass_iff_of_reachable {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {x : V}
    (hx : Matrix.Reachable A x x) (j : V) :
    j ∈ Matrix.sccClass A x ↔ Matrix.Reachable A j x ∧ Matrix.Reachable A x j := by
  rw [Matrix.mem_sccClass, Matrix.reachFinset_eq_iff hA]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.elim (fun h => h ▸ hx) id, h2.elim (fun h => h ▸ hx) id⟩
  · exact fun ⟨h1, h2⟩ => ⟨Or.inr h1, Or.inr h2⟩

/-- **The block off the critical classes is subcritical.** For a nonnegative matrix of spectral
radius at most one, the principal block on any set of rules meeting no critical class has spectral
radius below one: each of its strongly connected classes lies in a class of the matrix which, were
its radius one, would be a critical class reached from one of its own rules. -/
theorem spectralRadius_blockOn_notReach_lt_one [Nonempty V] {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hρ : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) {N : Set V}
    (hN : ∀ C, IsCriticalClass M C → ∀ c ∈ C, c ∉ N) :
    spectralRadius ℂ ((Matrix.blockOn M N).map Complex.ofReal) < 1 := by
  have hB := Matrix.blockOn_nonneg hM N
  rw [Matrix.spectralRadius_lt_one_iff_forall_condensationClass hB]
  intro x
  by_cases hx : Matrix.Reachable (Matrix.blockOn M N) x x
  · have hxM : Matrix.Reachable M x x := Matrix.reachable_of_reachable_blockOn hM _ hx
    have hxN : x ∈ N := by
      by_contra hxn
      obtain ⟨k, hk, hp⟩ := hx
      have := Matrix.pow_apply_eq_zero_of_row_eq_zero
        (A := Matrix.blockOn M N) (x := x)
        (fun y => Matrix.blockOn_of_notMem_left hxn) k hk.ne' x
      exact hp.ne' this
    have hsub : N ∩ Matrix.condensationClass (Matrix.blockOn M N) x ⊆
        Matrix.sccClass M x := by
      rintro j ⟨-, hj⟩
      have hj' := (mem_sccClass_iff_of_reachable hB hx j).1 hj
      exact (mem_sccClass_iff_of_reachable hM hxM j).2
        ⟨Matrix.reachable_of_reachable_blockOn hM _ hj'.1,
          Matrix.reachable_of_reachable_blockOn hM _ hj'.2⟩
    have hcrit : spectralRadius ℂ ((Matrix.blockOn M (Matrix.sccClass M x)).map
        Complex.ofReal) < 1 := by
      refine lt_of_le_of_ne ((Matrix.spectralRadius_blockOn_le hM _).trans hρ) ?_
      intro h1
      have hmem := mem_sccClass_iff_of_reachable hM hxM
      have hcl : IsCriticalClass M (Matrix.sccClass M x) := by
        refine ⟨⟨⟨x, Matrix.self_mem_sccClass M x⟩, fun a ha b hb =>
          Matrix.reachable_of_mem_sccClass hM hxM ha hb, ?_⟩, h1⟩
        rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
        exact (hmem v).2 ⟨hvc.trans hM ((hmem c).1 hc).1, ((hmem c').1 hc').2.trans hM hcv⟩
      exact hN _ hcl x (Matrix.self_mem_sccClass M x) hxN
    rw [Matrix.condensationClass, Matrix.blockOn_blockOn]
    exact lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le_of_subset hM hsub) hcrit
  · rw [Matrix.condensationClass, Matrix.sccClass_eq_singleton_of_not_reaches hB hx,
      Matrix.blockOn_singleton_eq_zero hB hx, Matrix.spectralRadius_zero_map_ofReal]
    exact zero_lt_one

/-- **The rules below the critical classes.** The rules that reach no critical class have
geometrically small depth tail `x_n = 𝟙 − 𝔉^n(0)`: `x_n ≤ K r^n` there with `r < 1`, since the block
`M_NN` of those rules has radius below one (`spectralRadius_blockOn_notReach_lt_one`). Here the
system is probabilistic with critical mean matrix, no critical class reaches another, and every
critical class branches. -/
theorem depthTail_below_geometric {F : MonotonePolySystem V} (hF : ReducibleCritical F) :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧ ∀ (n : ℕ) (R : V),
      (∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, ¬ Matrix.Reachable F.meanMatrix R c) →
      1 - (F.evalReal)^[n] 0 R ≤ K * r ^ n := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, fun n R => (hV.false R).elim⟩
  set M := F.meanMatrix with hMdef
  have hMnn : ∀ i j, 0 ≤ M i j := F.meanMatrix_nonneg
  set N : Set V := {R | ∀ C, IsCriticalClass M C → ∀ c ∈ C, ¬ Matrix.Reachable M R c} with hN
  set B := Matrix.blockOn M N with hBdef
  have hBnn : ∀ i j, 0 ≤ B i j := Matrix.blockOn_nonneg hMnn N
  have hlt : spectralRadius ℂ (B.map Complex.ofReal) < ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    refine spectralRadius_blockOn_notReach_lt_one hMnn hF.radius.le fun C hCc c hc hcN => ?_
    exact hcN C hCc c hc (hCc.1.connected c hc c hc)
  obtain ⟨C, r, hC, hr0, hr1, hpow⟩ := Matrix.exists_geometric_of_spectralRadius_lt one_pos hlt
  -- a row sum of `B^k` is at most the operator norm
  have hrow : ∀ (k : ℕ) (R : V), (B ^ k *ᵥ 1) R ≤ ‖B ^ k‖ := by
    intro k R
    rw [Matrix.linfty_opNorm_def]
    have h := Finset.le_sup (f := fun i => ∑ j, ‖(B ^ k) i j‖₊) (Finset.mem_univ R)
    have h' : ((∑ j, ‖(B ^ k) R j‖₊ : NNReal) : ℝ) ≤
        ((Finset.univ.sup fun i => ∑ j, ‖(B ^ k) i j‖₊ : NNReal) : ℝ) := by exact_mod_cast h
    refine le_trans (le_of_eq ?_) h'
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, NNReal.coe_sum, coe_nnnorm]
    exact Finset.sum_congr rfl fun j _ => (Real.norm_of_nonneg
      (Matrix.pow_apply_nonneg hBnn k R j)).symm
  -- the tail vector stays below `B^n 1` on `N`
  have hstep : ∀ (n : ℕ) (R : V), R ∈ N → 1 - (F.evalReal)^[n] 0 R ≤ (B ^ n *ᵥ 1) R := by
    intro n
    induction n with
    | zero =>
        intro R _
        simp [Matrix.one_mulVec]
    | succ n ih =>
        intro R hR
        have h1 := F.one_sub_evalReal_le hF.probabilistic (y := (F.evalReal)^[n] 0)
          (F.iterate_evalReal_nonneg n) (F.iterate_evalReal_le_one hF.probabilistic n) R
        rw [Function.iterate_succ_apply']
        refine h1.trans ?_
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.one_apply]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S ∈ N
        · have hRS : F.meanMatrix R S = B R S := (Matrix.blockOn_of_mem hR hS).symm
          rw [hRS]
          exact mul_le_mul_of_nonneg_left (ih S hS) (hBnn R S)
        · have hz : F.meanMatrix R S = 0 := by
            by_contra hne
            refine hS fun C hCc c hc hSc => hR C hCc c hc ?_
            exact (Matrix.reachable_of_apply_pos
              (lt_of_le_of_ne (hMnn R S) (Ne.symm hne))).trans hMnn hSc
          have hz' : B R S = 0 := by
            rw [hBdef, Matrix.blockOn_of_notMem_right hS]
          rw [hz, hz']
          simp
  set r' : ℝ := max r (1 / 2) with hr'
  have hr'0 : 0 < r' := lt_max_of_lt_right (by norm_num)
  have hr'1 : r' < 1 := max_lt hr1 (by norm_num)
  refine ⟨C, r', hC.le, hr'0, hr'1, fun n R hR => ?_⟩
  refine (hstep n R hR).trans ((hrow n R).trans ((hpow n).trans ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 (le_max_left _ _) n) hC.le

/-- The rules referenced from a critical class `C`, outside `C`, reach no critical class: no
critical class reaches another (NC), and the class is maximal. Here the system is probabilistic with
critical mean matrix and every critical class branches. -/
theorem notReach_of_reference {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {R S : V} (hR : R ∈ C) (hS : S ∉ C)
    (hM : F.meanMatrix R S ≠ 0) :
    ∀ C', IsCriticalClass F.meanMatrix C' → ∀ c ∈ C', ¬ Matrix.Reachable F.meanMatrix S c := by
  intro C' hC' c' hc' hSc
  have hRS : Matrix.Reachable F.meanMatrix R S :=
    Matrix.reachable_of_apply_pos (lt_of_le_of_ne (F.meanMatrix_nonneg R S) (Ne.symm hM))
  have hRc : Matrix.Reachable F.meanMatrix R c' := hRS.trans F.meanMatrix_nonneg hSc
  by_cases hCC : C' = C
  · subst hCC
    exact hS (hC.1.maximal S ⟨c', hc', hSc⟩ ⟨R, hR, hRS⟩)
  · exact hF.noCriticalReach C C' hC hC' (Ne.symm hCC) R hR c' hc' hRc

/-- **The critical class.** For a system `F` with `ReducibleCritical F`, `n·(1 − 𝔉^n(0)) → v^C /
B_C` at every rule of a critical class `C`, by the perturbed Kolmogorov estimate
`DepthTail.ComplementLike.tendsto_mul_perturbed`. -/
theorem depthTail_class {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (R : V) (hR : R ∈ C) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (F.evalReal)^[n] 0 R)) atTop
      (𝓝 (v R / classConstant F u v)) := by
  classical
  obtain ⟨K, r, hK, hr0, hr1, hbelow⟩ := depthTail_below_geometric hF
  obtain ⟨hpos, hzero, hum, hvm, hdot⟩ := huv
  have key := tendsto_class_of_below F C hF.probabilistic (isIrreducible_restrict F C hC.1)
    (u := fun R : C => u R) (v := fun R : C => v R) (fun R => (hpos R R.2).1)
    (fun R => (hpos R R.2).2) (vecMul_restrict F C hum)
    (mulVec_restrict F C (fun i hi => (hzero i hi).2) hvm)
    (by rw [dotProduct_restrict C (fun i hi => (hzero i hi).1)]; exact hdot)
    (exists_two_le_restrict F C (hF.branching C hC)) hK hr0 hr1
    (fun n R' S hS hM => hbelow n S (notReach_of_reference hF hC R'.2 hS hM))
  have hB : ((fun R : C => u R) ⬝ᵥ (restrictSystem F C).hessianOne (fun S : C => v S)) / 2 =
      classConstant F u v := by
    rw [dot_hessianOne_restrict F C (fun i hi => (hzero i hi).1) (fun i hi => (hzero i hi).2)]
    rfl
  rw [hB] at key
  have := (tendsto_pi_nhds.1 key) ⟨R, hR⟩
  simpa [div_eq_inv_mul] using this

omit [Fintype V] [DecidableEq V] in
/-- A convergent sequence in a finite product is bounded coordinatewise. -/
theorem exists_abs_le_of_tendsto [Finite V] {u : ℕ → V → ℝ} {γ : V → ℝ}
    (hu : Tendsto u atTop (𝓝 γ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (R : V), |u n R| ≤ B := by
  have := Fintype.ofFinite V
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u hu)
  refine ⟨max B 0, le_max_right _ _, fun n R => ?_⟩
  have h1 := hB (u n) ⟨n, rfl⟩
  have h2 : ‖u n R‖ ≤ ‖u n‖ := norm_le_pi_norm (u n) R
  rw [Real.norm_eq_abs] at h2
  exact h2.trans (h1.trans (le_max_left _ _))

/-- **The assembly on the rules off the limit set.** Let `x_{n+1} = M x_n − e_n` with `M`
nonnegative, `x_n ≥ 0`, `0 ≤ e_n ≤ c (Σ x_n)²` for a constant `c ≥ 0`, `κ` fixed by `M`, and `T` a
set of rules with `ρ(M_TT) < 1`. If `n x_n` converges to `κ` off `T`, then `n x_n → κ` everywhere
(the above-class recursion after a bound for `n x_n` on `T`). -/
theorem tendsto_smul_of_block [Nonempty V] {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {T : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn M T).map Complex.ofReal) < 1)
    {x e : ℕ → V → ℝ} (hx0 : ∀ n S, 0 ≤ x n S) (he0 : ∀ n S, 0 ≤ e n S)
    (hrec : ∀ n, x (n + 1) = M *ᵥ x n - e n) {c : ℝ}
    (hc0 : 0 ≤ c) (he1 : ∀ n S, e n S ≤ c * (∑ S', x n S') ^ 2) {κ : V → ℝ} (hκ : M *ᵥ κ = κ)
    (hK : ∀ R, R ∉ T → Tendsto (fun n : ℕ => (n : ℝ) * x n R) atTop (𝓝 (κ R))) :
    Tendsto (fun n : ℕ => (n : ℝ) • x n) atTop (𝓝 κ) := by
  classical
  have hD : ∀ i j, 0 ≤ Matrix.blockOn M T i j := Matrix.blockOn_nonneg hM T
  obtain ⟨h, q, hh, hq0, hq1, hDh⟩ := exists_contraction hD hρ
  set D := Matrix.blockOn M T with hDdef
  set k : ℕ → V → ℝ := fun n => Tᶜ.indicator (x n) with hk
  set w : ℕ → V → ℝ := fun n => T.indicator (x n) with hw
  set b : ℕ → V → ℝ := fun n R => if R ∈ T then (M *ᵥ k n) R else 0 with hb
  set e' : ℕ → V → ℝ := fun n R => if R ∈ T then e n R else 0 with he'
  have hxwk : ∀ n S, x n S = w n S + k n S := fun n S =>
    (congrFun (Set.indicator_self_add_compl T (x n)) S).symm
  have hw0 : ∀ n S, 0 ≤ w n S := fun n S => Set.indicator_nonneg (fun a _ => hx0 n a) S
  have he'0 : ∀ n R, 0 ≤ e' n R := fun n R => by
    by_cases hR : R ∈ T <;> simp [he', hR, he0 n R]
  -- the recursion on `T`
  have hrec' : ∀ n, w (n + 1) = D *ᵥ w n + b n - e' n := by
    intro n
    funext R
    by_cases hR : R ∈ T
    · have := congrFun (hrec n) R
      rw [Pi.sub_apply, Matrix.mulVec_apply_eq_blockOn_mulVec_add M (x n) hR, ← hDdef] at this
      simp only [hw, hk, hb, he', hR, if_true, Pi.add_apply, Pi.sub_apply,
        Set.indicator_of_mem hR]
      exact this
    · simp [hw, hb, he', hR, Matrix.mulVec, dotProduct, hDdef, Matrix.blockOn_of_notMem_left hR]
  -- `n b_n` converges
  set β : V → ℝ := T.indicator (M *ᵥ Tᶜ.indicator κ) with hβ
  have hnb : Tendsto (fun n : ℕ => (n : ℝ) • b n) atTop (𝓝 β) := by
    rw [tendsto_pi_nhds]
    intro R
    by_cases hR : R ∈ T
    · simp only [hb, hβ, hR, if_true, Set.indicator_of_mem hR, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine tendsto_finsetSum _ fun S _ => ?_
      by_cases hS : S ∈ T
      · simp [hk, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hS)]
      · have := (hK S hS).const_mul (M R S)
        simp only [hk, Set.indicator_of_mem (Set.mem_compl hS)]
        refine this.congr fun n => by ring
    · simp [hb, hβ, hR]
  obtain ⟨Bd, -, hBd⟩ := exists_abs_le_of_tendsto hnb
  obtain ⟨Z0, hZ0⟩ := exists_natCast_mul_le_of_contraction hD hh hDh hq1 hw0
    (fun n i => (congrFun (hrec' n) i).trans_le (sub_le_self _ (he'0 n i))) (B := Bd)
    fun n i => (le_abs_self _).trans (hBd n i)
  have hbdd : ∃ Z : ℝ, ∀ (n : ℕ) j, |(n : ℝ) * w n j| ≤ Z * h j := by
    refine ⟨Z0, fun n j => ?_⟩
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hw0 n j))]
    exact hZ0 n j
  -- `n x_n` is bounded in total
  set Lk : V → ℝ := Tᶜ.indicator κ with hLk
  have hnk : Tendsto (fun n : ℕ => (n : ℝ) • k n) atTop (𝓝 Lk) := by
    rw [tendsto_pi_nhds]
    intro S
    by_cases hS : S ∈ T
    · simp [hk, hLk, hS]
    · simpa [hk, hLk, hS] using hK S hS
  obtain ⟨Bk, hBk0, hBk⟩ := exists_abs_le_of_tendsto hnk
  set Sx : ℝ := |Z0| * ∑ S, h S + (Fintype.card V : ℝ) * Bk with hSx
  have hSx0 : 0 ≤ Sx := by
    have : 0 ≤ ∑ S, h S := Finset.sum_nonneg fun S _ => (hh S).le
    positivity
  have hsum : ∀ n : ℕ, (n : ℝ) * ∑ S, x n S ≤ Sx := by
    intro n
    rw [Finset.mul_sum]
    have h1 : ∀ S, (n : ℝ) * x n S ≤ |Z0| * h S + Bk := by
      intro S
      rw [hxwk n S, mul_add]
      have a1 : (n : ℝ) * w n S ≤ |Z0| * h S :=
        (hZ0 n S).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hh S).le)
      have a2 : (n : ℝ) * k n S ≤ Bk := by
        have := hBk n S
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact (le_abs_self _).trans this
      linarith
    calc ∑ S, (n : ℝ) * x n S ≤ ∑ S, (|Z0| * h S + Bk) := Finset.sum_le_sum fun S _ => h1 S
      _ = Sx := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [hSx]
  have hne : Tendsto (fun n : ℕ => (n : ℝ) • e' n) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro R
    refine tendsto_natCast_mul_zero_of_le_sq (e := fun n => e' n R) (c := c)
      (y := fun n => ∑ S, x n S) (S := Sx) (Eventually.of_forall fun n => he'0 n R)
      (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => Finset.sum_nonneg fun S _ => hx0 n S)
      (Eventually.of_forall hsum)
    by_cases hR : R ∈ T
    · simpa [he', hR] using he1 n R
    · simp only [he', hR, if_false]; positivity
  -- the fixed-point equation on `T`
  set L : V → ℝ := T.indicator κ with hL
  have hLeq : L = D *ᵥ L + β := (Matrix.blockOn_mulVec_add_eq_of_mulVec_eq hκ T).symm
  have hmain := tendsto_smul_of_recursion hD hh hDh hq0 hq1 hLeq hrec' hnb hne hbdd
  rw [tendsto_pi_nhds]
  intro R
  by_cases hR : R ∈ T
  · have := (tendsto_pi_nhds.1 hmain) R
    simpa [hw, hL, Set.indicator_of_mem hR] using this
  · simpa using hK R hR

/-- **The depth tail.** At a reducible critical system, probabilistic with critical mean matrix, no
critical class reaching another (NC) and every critical class branching (BR), for every depth-tail
vector `κ`, `n (𝟙 − 𝔉^n(0)) → κ`. The rules in no critical class are handled by the above-class
recursion, the critical classes by `depthTail_class`. Here `(u C, v C)` is the Perron pair of every
critical class `C`. -/
theorem tendsto_mul_one_sub_iterate_reducible {F : MonotonePolySystem V}
    (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) :
    Tendsto (fun n : ℕ => (n : ℝ) • (1 - (F.evalReal)^[n] 0)) atTop (𝓝 κ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact tendsto_pi_nhds.2 fun R => (hV.false R).elim
  set M := F.meanMatrix with hMdef
  have hMnn : ∀ i j, 0 ≤ M i j := F.meanMatrix_nonneg
  set T : Set V := {R | ¬ ∃ C, IsCriticalClass M C ∧ R ∈ C} with hT
  have hρ : spectralRadius ℂ ((Matrix.blockOn M T).map Complex.ofReal) < 1 :=
    spectralRadius_blockOn_notReach_lt_one hMnn hF.radius.le fun C hC c hc hcT =>
      hcT ⟨C, hC, hc⟩
  set x : ℕ → V → ℝ := fun n => 1 - (F.evalReal)^[n] 0 with hx
  set e : ℕ → V → ℝ := fun n => M *ᵥ x n - x (n + 1) with he
  have hx0 : ∀ n S, 0 ≤ x n S := fun n S => by
    simp only [hx, Pi.sub_apply, Pi.one_apply]
    linarith [F.iterate_evalReal_le_one hF.probabilistic n S]
  have hx1 : ∀ n S, x n S ≤ 1 := fun n S => by
    simp only [hx, Pi.sub_apply, Pi.one_apply]
    linarith [F.iterate_evalReal_nonneg n S]
  have hxs : ∀ n, x (n + 1) = 1 - F.evalReal ((F.evalReal)^[n] 0) := fun n => by
    simp only [hx]; rw [Function.iterate_succ_apply']
  have hrec : ∀ n, x (n + 1) = M *ᵥ x n - e n := fun n => by simp [he]
  have he0 : ∀ n S, 0 ≤ e n S := fun n S => by
    have h1 := F.one_sub_evalReal_le hF.probabilistic (y := (F.evalReal)^[n] 0)
      (F.iterate_evalReal_nonneg n) (F.iterate_evalReal_le_one hF.probabilistic n) S
    have : (1 - (F.evalReal)^[n] 0) = x n := rfl
    rw [this] at h1
    have h1' : 1 - F.evalReal ((F.evalReal)^[n] 0) S ≤ (M *ᵥ x n) S := h1
    simp only [he, Pi.sub_apply, hxs n, Pi.one_apply]
    linarith
  obtain ⟨c, hc0, hc⟩ :=
    MonotonePolySystem.exists_mulVec_sub_one_sub_evalReal_one_sub_le F hF.probabilistic
  have he1 : ∀ n S, e n S ≤ c * (∑ S', x n S') ^ 2 := fun n S => by
    have := hc (x n) (hx0 n) (hx1 n) S
    have h2 : 1 - x n = (F.evalReal)^[n] 0 := sub_sub_cancel _ _
    rw [h2] at this
    simp only [he, Pi.sub_apply, hxs n, Pi.one_apply]
    exact this
  refine tendsto_smul_of_block hMnn hρ hx0 he0 hrec hc0 he1 hκ.fixed fun R hR => ?_
  have hRC : ∃ C, IsCriticalClass M C ∧ R ∈ C := by
    by_contra hn; exact hR hn
  obtain ⟨C, hC, hRC⟩ := hRC
  have := depthTail_class hF hC (huv C hC) R hRC
  rw [hκ.on_class C hC R hRC]
  exact this

/-- Two classes of a matrix sharing a rule are equal. -/
theorem IsClass.eq_of_mem {M : Matrix V V ℝ} {C C' : Set V}
    (hC : Matrix.IsClass M C) (hC' : Matrix.IsClass M C') {x : V} (hx : x ∈ C) (hx' : x ∈ C') :
    C = C' := by
  ext y
  constructor
  · intro hy
    exact hC'.maximal y ⟨x, hx', hC.connected y hy x hx⟩ ⟨x, hx', hC.connected x hx y hy⟩
  · intro hy
    exact hC.maximal y ⟨x, hx, hC'.connected y hy x hx'⟩ ⟨x, hx, hC'.connected x hx' y hy⟩

/-- The class constant of a critical class of a reducible critical system is positive, as every
critical class branches (BR). Here the system is probabilistic with critical mean matrix, no
critical class reaches another, and `(u, v)` is the Perron pair of the class. -/
theorem classConstant_pos {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) :
    0 < classConstant F u v := by
  classical
  obtain ⟨hpos, hzero, -, -, -⟩ := huv
  obtain ⟨R, k, hk, h2⟩ := exists_two_le_restrict F C (hF.branching C hC)
  have hu : ∀ R : C, 0 < u R := fun R => (hpos R R.2).1
  have hv : ∀ R : C, 0 < v R := fun R => (hpos R R.2).2
  have h : 0 < (fun R : C => u R) ⬝ᵥ (restrictSystem F C).hessianOne (fun R : C => v R) :=
    Finset.sum_pos' (fun S _ => mul_nonneg (hu S).le
      ((restrictSystem F C).hessianOne_nonneg (fun T => (hv T).le) S))
      ⟨R, Finset.mem_univ R, mul_pos (hu R)
        ((restrictSystem F C).hessianOne_pos hv hk h2)⟩
  rw [dot_hessianOne_restrict F C (fun i hi => (hzero i hi).1) (fun i hi => (hzero i hi).2)] at h
  unfold classConstant
  positivity

/-- **Positivity propagates backwards along paths.** For a nonnegative fixed vector of a
nonnegative matrix, positivity at `c` gives positivity at every rule with a path to `c`. -/
theorem pos_of_reachable {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {κ : V → ℝ}
    (hκ0 : ∀ R, 0 ≤ κ R) (hfix : M *ᵥ κ = κ) {c : V} (hc : 0 < κ c) :
    ∀ (k : ℕ) (R : V), 0 < (M ^ (k + 1)) R c → 0 < κ R := by
  have hge : ∀ R S, M R S * κ S ≤ κ R := fun R S => by
    have := congrFun hfix R
    rw [← this]
    exact Finset.single_le_sum (f := fun S => M R S * κ S) (fun j _ => mul_nonneg (hM R j) (hκ0 j))
      (Finset.mem_univ S)
  intro k
  induction k with
  | zero =>
      intro R hR
      rw [pow_one] at hR
      exact lt_of_lt_of_le (mul_pos hR hc) (hge R c)
  | succ k ih =>
      intro R hR
      rw [pow_succ', Matrix.mul_apply] at hR
      by_contra hneg
      have hz : ∀ S, M R S * (M ^ (k + 1)) S c ≤ 0 := fun S => by
        by_cases h1 : M R S = 0
        · simp [h1]
        · have h1' : 0 < M R S := lt_of_le_of_ne (hM R S) (Ne.symm h1)
          have h2 : ¬ 0 < (M ^ (k + 1)) S c := fun h2 => by
            have := ih S h2
            exact hneg (lt_of_lt_of_le (mul_pos h1' this) (hge R S))
          exact mul_nonpos_of_nonneg_of_nonpos h1'.le (not_lt.1 h2)
      exact absurd hR (not_lt.2 (Finset.sum_nonpos fun S _ => hz S))

/-- **A Neumann solution vanishes on a reference-closed set of rules meeting no critical class.**
If `L = β + D L` with `D` the block of `M` on `T`, `N ⊆ T` is closed under the references of `M`
and `β` vanishes on `N`, and the block of `M` on `N` has radius below one, then `L = 0` on `N`. -/
theorem vanishes_on_closed {M : Matrix V V ℝ} {T N : Set V} (hNT : N ⊆ T)
    (hclosed : ∀ R S, R ∈ N → M R S ≠ 0 → S ∈ N)
    (hρ : spectralRadius ℂ ((Matrix.blockOn M N).map Complex.ofReal) < 1) {β L : V → ℝ}
    (hβ : ∀ R ∈ N, β R = 0) (hL : L = β + Matrix.blockOn M T *ᵥ L) : ∀ R ∈ N, L R = 0 := by
  classical
  set y : V → ℝ := fun R => if R ∈ N then L R else 0 with hy
  have hyeq : y = (0 : V → ℝ) + Matrix.blockOn M N *ᵥ y := by
    funext R
    by_cases hR : R ∈ N
    · have h1 := congrFun hL R
      simp only [Pi.add_apply, hβ R hR, zero_add] at h1
      simp only [hy, hR, if_true, Pi.add_apply, Pi.zero_apply, zero_add]
      rw [h1]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ N
      · rw [Matrix.blockOn_of_mem (hNT hR) (hNT hS), Matrix.blockOn_of_mem hR hS]
        simp [hS]
      · have : M R S = 0 := by_contra fun h => hS (hclosed R S hR h)
        rw [Matrix.blockOn_of_notMem_right hS]
        by_cases hST : S ∈ T
        · rw [Matrix.blockOn_of_mem (hNT hR) hST, this]; simp
        · rw [Matrix.blockOn_of_notMem_right hST]; simp
    · simp [hy, hR, Matrix.mulVec, dotProduct, Matrix.blockOn_of_notMem_left hR]
  have := Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ hyeq
  intro R hR
  have h0 : y R = 0 := by
    rw [this]; simp [Matrix.neumannSolve]
  simpa [hy, hR] using h0

/-- **Existence of the depth-tail vector** on a nonempty index type: the class part is `v^C / B_C`,
with `B_C` the class constant, and the part above the classes is the Neumann solution of the block
above them. Here the system is probabilistic with critical mean matrix, no critical class reaches
another, and every critical class branches, and `(u C, v C)` is the Perron pair of every critical
class `C`. -/
theorem exists_isDepthTailVector_of_nonempty [Nonempty V] {F : MonotonePolySystem V}
    (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C)) :
    ∃ κ, IsDepthTailVector F u v κ ∧ ∀ R, 0 < κ R ↔
      ∃ C, IsCriticalClass F.meanMatrix C ∧ ∃ c ∈ C, Matrix.Reachable F.meanMatrix R c := by
  classical
  set M := F.meanMatrix with hMdef
  have hMnn : ∀ i j, 0 ≤ M i j := F.meanMatrix_nonneg
  set T : Set V := {R | ¬ ∃ C, IsCriticalClass M C ∧ R ∈ C} with hT
  set N : Set V := {R | ∀ C, IsCriticalClass M C → ∀ c ∈ C, ¬ Matrix.Reachable M R c} with hN
  have hNT : N ⊆ T := fun R hR ⟨C, hC, hRC⟩ => hR C hC R hRC (hC.1.connected R hRC R hRC)
  have hclosed : ∀ R S, R ∈ N → M R S ≠ 0 → S ∈ N := fun R S hR hne C hC c hc hSc =>
    hR C hC c hc ((Matrix.reachable_of_apply_pos
      (lt_of_le_of_ne (hMnn R S) (Ne.symm hne))).trans hMnn hSc)
  have hρN : spectralRadius ℂ ((Matrix.blockOn M N).map Complex.ofReal) < 1 :=
    spectralRadius_blockOn_notReach_lt_one hMnn hF.radius.le fun C hC c hc hcN =>
      hcN C hC c hc (hC.1.connected c hc c hc)
  have hρT : spectralRadius ℂ ((Matrix.blockOn M T).map Complex.ofReal) < 1 :=
    spectralRadius_blockOn_notReach_lt_one hMnn hF.radius.le fun C hC c hc hcT => hcT ⟨C, hC, hc⟩
  have hDnn : ∀ i j, 0 ≤ Matrix.blockOn M T i j := Matrix.blockOn_nonneg hMnn T
  -- the class part
  set kp : V → ℝ := fun R =>
    if h : ∃ C, IsCriticalClass M C ∧ R ∈ C
    then v h.choose R / classConstant F (u h.choose) (v h.choose) else 0 with hkp
  have hkp_cls : ∀ C, IsCriticalClass M C → ∀ R ∈ C,
      kp R = v C R / classConstant F (u C) (v C) := by
    intro C hC R hR
    have h : ∃ C, IsCriticalClass M C ∧ R ∈ C := ⟨C, hC, hR⟩
    have hs := h.choose_spec
    have : h.choose = C := IsClass.eq_of_mem hs.1.1 hC.1 hs.2 hR
    simp only [hkp, dif_pos h, this]
  have hkp_off : ∀ R, R ∈ T → kp R = 0 := fun R hR => by
    have : ¬ ∃ C, IsCriticalClass M C ∧ R ∈ C := hR
    simp [hkp, this]
  have hkp0 : ∀ R, 0 ≤ kp R := fun R => by
    by_cases h : ∃ C, IsCriticalClass M C ∧ R ∈ C
    · obtain ⟨C, hC, hRC⟩ := h
      rw [hkp_cls C hC R hRC]
      exact div_nonneg ((huv C hC).1 R hRC).2.le (classConstant_pos hF hC (huv C hC)).le
    · simp [hkp, h]
  -- the part above the classes
  set β : V → ℝ := fun R => if R ∈ T then (M *ᵥ kp) R else 0 with hβ
  set D := Matrix.blockOn M T with hD
  set L : V → ℝ := Matrix.neumannSolve D β with hLdef
  have hβ0 : ∀ R, 0 ≤ β R := fun R => by
    by_cases hR : R ∈ T
    · simp only [hβ, hR, if_true]
      exact Finset.sum_nonneg fun S _ => mul_nonneg (hMnn R S) (hkp0 S)
    · simp [hβ, hR]
  have hLeq : L = β + D *ᵥ L := Matrix.neumannSolve_affine hρT β
  have hL0 : ∀ R, 0 ≤ L R := Matrix.neumannSolve_nonneg hDnn hβ0
  have hLoff : ∀ R, R ∉ T → L R = 0 := fun R hR => by
    have := congrFun hLeq R
    simpa [hβ, hR, Matrix.mulVec, dotProduct, hD, Matrix.blockOn_of_notMem_left hR] using this
  have hβN : ∀ R ∈ N, β R = 0 := by
    intro R hR
    simp only [hβ, hNT hR, if_true, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hz : M R S = 0
    · simp [hz]
    · rw [hkp_off S (hNT (hclosed R S hR hz))]; simp
  have hLN : ∀ R ∈ N, L R = 0 := vanishes_on_closed hNT hclosed hρN hβN hLeq
  have hML : ∀ R, R ∈ T → (M *ᵥ L) R = (D *ᵥ L) R := by
    intro R hR
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ T
    · rw [hD, Matrix.blockOn_of_mem hR hS]
    · rw [hLoff S hS]; simp
  have hκ0 : ∀ R, 0 ≤ (kp + L) R := fun R => add_nonneg (hkp0 R) (hL0 R)
  have hfix : M *ᵥ (kp + L) = kp + L := by
    funext R
    by_cases hR : R ∈ T
    · rw [Matrix.mulVec_add]
      have h1 := congrFun hLeq R
      simp only [Pi.add_apply, hβ, hR, if_true] at h1 ⊢
      rw [hML R hR, hkp_off R hR]
      linarith
    · have hex : ∃ C, IsCriticalClass M C ∧ R ∈ C := by
        by_contra hn; exact hR hn
      obtain ⟨C, hC, hRC⟩ := hex
      obtain ⟨hpos, -, -, hvm, -⟩ := huv C hC
      have hBpos := classConstant_pos hF hC (huv C hC)
      have hcl : ∀ S, M R S * (kp S + L S) = Matrix.blockOn M C R S *
          (v C S / classConstant F (u C) (v C)) := by
        intro S
        by_cases hS : S ∈ C
        · have hST : S ∉ T := fun h => h ⟨C, hC, hS⟩
          rw [Matrix.blockOn_of_mem hRC hS, hkp_cls C hC S hS, hLoff S hST]; ring
        · rw [Matrix.blockOn_of_notMem_right hS, zero_mul]
          by_cases hz : M R S = 0
          · simp [hz]
          · have hSN : S ∈ N := notReach_of_reference hF hC hRC hS hz
            rw [hkp_off S (hNT hSN), hLN S hSN]; simp
      have hsum : (M *ᵥ (kp + L)) R = v C R / classConstant F (u C) (v C) := by
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
        rw [Finset.sum_congr rfl fun S _ => hcl S]
        have := congrFun hvm R
        simp only [Matrix.mulVec, dotProduct] at this
        rw [← this, Finset.sum_div]
        exact Finset.sum_congr rfl fun S _ => by ring
      rw [hsum, Pi.add_apply, hkp_cls C hC R hRC, hLoff R hR]; ring
  refine ⟨kp + L, ⟨hfix, hκ0, fun R hR => ?_, fun C hC R hRC => ?_⟩, fun R => ⟨fun hpos => ?_, ?_⟩⟩
  · have hRN : R ∈ N := hR
    simp only [Pi.add_apply]
    rw [hkp_off R (hNT hRN), hLN R hRN]; simp
  · have hRT : R ∉ T := fun h => h ⟨C, hC, hRC⟩
    simp only [Pi.add_apply]
    rw [hkp_cls C hC R hRC, hLoff R hRT]; simp
  · by_contra hn
    have hRN : R ∈ N := fun C hC c hc hRc => hn ⟨C, hC, c, hc, hRc⟩
    simp only [Pi.add_apply] at hpos
    rw [hkp_off R (hNT hRN), hLN R hRN] at hpos
    simp at hpos
  · rintro ⟨C, hC, c, hc, k, hk, hkpos⟩
    have hcpos : 0 < (kp + L) c := by
      simp only [Pi.add_apply]
      rw [hkp_cls C hC c hc]
      have := ((huv C hC).1 c hc).2
      have := classConstant_pos hF hC (huv C hC)
      have := hL0 c
      positivity
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact pos_of_reachable hMnn hκ0 hfix hcpos k' R hkpos

/-- **Finishing and the depth-tail vector.** Every rule finishes with probability one, and the
vector exists and is positive exactly at the rules that reach a critical class. Here the system is
probabilistic with critical mean matrix, no critical class reaches another, and every critical class
branches, and `(u C, v C)` is the Perron pair of every critical class `C`. -/
theorem exists_isDepthTailVector {F : MonotonePolySystem V} (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C)) :
    F.leastSolution = 1 ∧ ∃ κ, IsDepthTailVector F u v κ ∧ ∀ R, 0 < κ R ↔
      ∃ C, IsCriticalClass F.meanMatrix C ∧ ∃ c ∈ C, Matrix.Reachable F.meanMatrix R c := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨funext fun R => (hV.false R).elim, fun _ => 0,
      ⟨funext fun R => (hV.false R).elim, fun R => (hV.false R).elim, fun R => (hV.false R).elim,
        fun _ _ R => (hV.false R).elim⟩, fun R => (hV.false R).elim⟩
  obtain ⟨κ, hκ, hpos⟩ := exists_isDepthTailVector_of_nonempty hF huv
  refine ⟨?_, κ, hκ, hpos⟩
  have hlim := tendsto_zero_of_tendsto_smul (tendsto_mul_one_sub_iterate_reducible hF huv hκ)
  funext R
  have h1 : Tendsto (fun n => 1 - (F.evalReal)^[n] 0 R) atTop (𝓝 0) := (tendsto_pi_nhds.1 hlim) R
  have h2 : Tendsto (fun n => (F.evalReal)^[n] 0 R) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa using this
  have hle := F.leastSolution_le_one hF.probabilistic R
  have hne : F.leastSolution R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have h3 := F.tendsto_iterate_evalReal hne
  have h4 : (F.leastSolution R).toReal = 1 := tendsto_nhds_unique h3 h2
  rw [← ENNReal.ofReal_toReal hne, h4]
  simp

end PricedGrammars.DepthTail

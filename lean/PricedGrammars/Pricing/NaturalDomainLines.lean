/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
public import PricedGrammars.Pricing.EscortRows
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Pricing.NaturalDomain
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Collision.PoweredEscort
import PricedGrammars.Pricing.GeometricMixtureRows
import PricedGrammars.Pricing.NaturalDomainInterior

/-!
# Lines through the natural domain

The interior of the natural domain `D_s` is convex and open, so a line through one of its points
meets it in an open interval. This module states the line theorem and its slice form on a
productive skeleton preconditioned at `s`, and identifies four one-parameter families
of named laws with lines in log-weights: the geometric mixture of two safe laws (the line through
`log P` and `log Q`), the escort rows of a safe law (the line `β·log P` through the origin), the
size-tilt rows of a strictly positive law (the line `log P + (log x)·𝟙`) and the maximum-entropy
rows of an admissible grammar (the line `−θ·γ` through the counting table).

## Main results

The first four are stated on a productive skeleton preconditioned at `s`.

* `NaturalDomain.natDomain_line` — for a line `θ₀ + t·v` through an interior point: the parameters
  of interior points form an open interval containing `0`, equal to the interior of the parameter
  set of `D_s`; each names a safe law; at a frontier parameter the tree total is infinite or the
  table lies in `D_s` and names a strictly positive critical law.
* `NaturalDomain.natDomain_slice` — for a safe law `P` and statistics `f_1, …, f_k`: the parameters
  `l` with `log P + Σ_i l_i • f_i` interior form an open convex set containing `0`; on `D_s` the
  table names the law proportional to `exp(Σ_i l_i·f_i(τ))·P(τ)`; interior parameters name safe
  laws and frontier parameters diverge or name strictly positive critical laws.
* `NaturalDomain.natDomain_geometricMixture` — for two safe laws, the two-law sum, the geometric
  mixture law and its rows are the tree total, the named law and the named rows of
  `α·log P + (1 − α)·log Q` at every real `α`; for `α ∈ [0, 1]` the table is interior.
* `NaturalDomain.natDomain_escort` — for a safe law, the powered sum and the escort rows are the
  tree total and the named rows of `β·log P` at every real `β`; with infinitely many derivations
  from `s` the table is interior exactly above the critical order `Skeleton.discoveryExponent`;
  with finitely many it is interior at every order and the escort rows are safe.
* `NaturalDomain.natDomain_sizeTilt` — for a strictly positive law, the size transform and the
  size-tilt rows are the tree total and the named rows of `log P + (log x)·𝟙` for `x > 0`, interior
  exactly below the size wall; `NaturalDomain.add_log_smul_one_mem_interior_iff` is the general
  form.
* `NaturalDomain.natDomain_maxEntropy` — at an admissible grammar, the charge census and the
  maximum-entropy rows are the tree total and the named rows of `−θ·γ`, interior exactly above
  the abscissa `Skeleton.chargeCensusWall`.
* `NaturalDomain.poweredSum_eq_treeTotal`, `NaturalDomain.escortRows_eq_namedRows`,
  `NaturalDomain.poweredSum_eq_top_of_neg` — the escort pieces (strict positivity; for the last,
  that the powered sum at a negative order is infinite, also properness and infinitely many
  derivations).

## Modeling decisions

* **Off the domain.** The identities of the laws and of the rows are stated at every parameter.
  Where a normaliser is infinite the table names no law, and the two sides compare the value `0`
  that the law and the rows read there; they have content where the normaliser is finite.
* **Lines are read, not walked.** Each statement reads the law a table on the line names; nothing
  steps a table or sets a row. The named laws of the families are the rows the corresponding
  declarations already compute (`Skeleton.geometricMixtureRows`, `Skeleton.escortRows`,
  `Skeleton.sizeTiltRows`, `Skeleton.maxEntropyRows`), identified here with named rows.
* **Open intervals.** "An open interval" is `IsOpen` together with `Set.OrdConnected`; for vector
  parameters the slice is read as an open convex set.
* **The mixture order** weighs `log P` by `α`, as `Skeleton.twoLawPoweredSum` does.
* **Safe laws** are written out as proper, strictly positive and subcritical rows.

## Scope

* The line and slice theorems assume a line or slice through an interior point; a line on the
  boundary is a witness elsewhere (`NaturalDomainWitness.boundary_line_witness`).
* At a frontier parameter only the dichotomy (infinite total, or critical named law) is stated;
  which case occurs is not decided in general.
* The size-tilt identities need only strict positivity of `P`; `NaturalDomain.natDomain_escort` and
  `NaturalDomain.natDomain_geometricMixture` use safety.

## Tags

natural domain, line theorem, geometric mixture, escort, size tilt, maximum entropy
-/

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NaturalDomain

open Skeleton DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

section Safe

variable [DecidableEq V]

/-- An interior table names a safe law (productive, preconditioned at `s`). -/
theorem safe_of_mem_interior (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {θ : G.ProdFun} (h : θ ∈ interior (natDomain s)) :
    G.IsProperLaw (G.namedRows (expTable θ)) ∧
      G.IsPositiveLaw (G.namedRows (expTable θ)) ∧
      G.IsSubcriticalLaw (G.namedRows (expTable θ)) := by
  have hθ : θ ∈ natDomain s := interior_subset h
  obtain ⟨hP, hpos, -⟩ := namedRows_of_mem_natDomain hG hpre hθ
  exact ⟨hP, hpos, (mem_interior_natDomain_iff_isSubcriticalLaw hG hpre hθ).1 h⟩

/-- A table outside the interior has an infinite tree total or names a strictly positive
critical law (productive, preconditioned at `s`). -/
theorem top_or_critical_of_not_mem_interior (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {θ : G.ProdFun} (h : θ ∉ interior (natDomain s)) :
    treeTotal θ s = ⊤ ∨ (θ ∈ natDomain s ∧
      G.IsProperLaw (G.namedRows (expTable θ)) ∧
      G.IsPositiveLaw (G.namedRows (expTable θ)) ∧
      Matrix.realRadius (G.meanMatrix (G.namedRows (expTable θ))) = 1) := by
  by_cases hθ : θ ∈ natDomain s
  · exact Or.inr ⟨hθ, namedRows_critical_of_not_mem_interior hG hpre ⟨hθ, h⟩⟩
  · exact Or.inl (not_not.1 hθ)

end Safe

/-! ### The line theorem -/

/-- An affine combination of two points of a line is the point at the combined parameter. -/
theorem line_comb (θ₀ v : G.ProdFun) {t t' a b : ℝ} (hab : a + b = 1) :
    θ₀ + (a * t + b * t') • v = a • (θ₀ + t • v) + b • (θ₀ + t' • v) := by
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
    ← add_smul]

/-- On a line through an interior point, a parameter interior to the parameter set of `D_s` is
the parameter of an interior point. -/
theorem line_mem_interior_of_mem_interior_preimage {s : V} {θ₀ v : G.ProdFun}
    (h₀ : θ₀ ∈ interior (natDomain s)) {t : ℝ}
    (ht : t ∈ interior {t : ℝ | θ₀ + t • v ∈ natDomain s}) :
    θ₀ + t • v ∈ interior (natDomain s) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ht)
  have hseg : ∀ t' : ℝ, θ₀ + t' • v ∈ natDomain s → 0 < t / t' → t / t' < 1 →
      θ₀ + t • v ∈ interior (natDomain s) := by
    intro t' ht' hpos hlt
    refine (convex_natDomain s).openSegment_interior_closure_subset_interior h₀
      (subset_closure ht') ?_
    rw [openSegment_eq_image']
    refine ⟨t / t', ⟨hpos, hlt⟩, ?_⟩
    have ht'0 : t' ≠ 0 := by
      rintro rfl
      simp at hpos
    simp only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ t ht'0]
  rcases lt_trichotomy t 0 with htn | rfl | htp
  · refine hseg (t - ε / 2) (hball ?_) ?_ ?_
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    · exact div_pos_of_neg_of_neg htn (by linarith)
    · rw [div_lt_one_of_neg (by linarith)]
      linarith
  · simpa using h₀
  · refine hseg (t + ε / 2) (hball ?_) ?_ ?_
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    · exact div_pos htp (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith

variable [DecidableEq V] in
/-- **The line theorem.** On a productive skeleton preconditioned at `s`, let the line
`θ₀ + t·v` pass through an interior point of `D_s` at `t = 0`. The parameters of its interior
points form an open interval containing `0`, equal to the interior of the parameter set of
`D_s`; each names a safe law; at a frontier parameter the tree total is infinite or the line is in
`D_s` and names a strictly positive critical law. -/
theorem natDomain_line (G : Skeleton V) (hG : G.Productive) (s : V)
    (hpre : G.IsPreconditioned s) (θ₀ v : G.ProdFun) (h₀ : θ₀ ∈ interior (natDomain s)) :
    {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} =
        interior {t : ℝ | θ₀ + t • v ∈ natDomain s} ∧
    IsOpen {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} ∧
    Set.OrdConnected {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} ∧
    (0 : ℝ) ∈ {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} ∧
    (∀ t : ℝ, θ₀ + t • v ∈ interior (natDomain s) →
      G.IsProperLaw (G.namedRows (expTable (θ₀ + t • v))) ∧
      G.IsPositiveLaw (G.namedRows (expTable (θ₀ + t • v))) ∧
      G.IsSubcriticalLaw (G.namedRows (expTable (θ₀ + t • v)))) ∧
    ∀ t ∈ frontier {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)},
      treeTotal (θ₀ + t • v) s = ⊤ ∨
      (θ₀ + t • v ∈ natDomain s ∧
        G.IsProperLaw (G.namedRows (expTable (θ₀ + t • v))) ∧
        G.IsPositiveLaw (G.namedRows (expTable (θ₀ + t • v))) ∧
        Matrix.realRadius (G.meanMatrix (G.namedRows (expTable (θ₀ + t • v)))) = 1) := by
  have hcont : Continuous fun t : ℝ => θ₀ + t • v := by fun_prop
  have hopen : IsOpen {t : ℝ | θ₀ + t • v ∈ interior (natDomain s)} :=
    isOpen_interior.preimage hcont
  have hconv : Convex ℝ (interior (natDomain (G := G) s)) := (convex_natDomain s).interior
  refine ⟨subset_antisymm (hopen.subset_interior_iff.2 fun t
      (ht : θ₀ + t • v ∈ interior (natDomain s)) => (interior_subset ht : θ₀ + t • v ∈ natDomain s))
    fun t ht => line_mem_interior_of_mem_interior_preimage h₀ ht, hopen, ?_, by simpa using h₀,
    fun t ht => safe_of_mem_interior hG hpre ht, fun t ht => ?_⟩
  · rw [← convex_iff_ordConnected]
    intro t ht t' ht' a b ha hb hab
    change θ₀ + (a • t + b • t') • v ∈ interior (natDomain s)
    rw [smul_eq_mul, smul_eq_mul, line_comb θ₀ v hab]
    exact hconv ht ht' ha hb hab
  · rw [hopen.frontier_eq] at ht
    exact top_or_critical_of_not_mem_interior hG hpre ht.2

/-! ### The slice form -/

/-- An affine combination of two points of a slice is the point at the combined parameter. -/
theorem slice_comb (θ : G.ProdFun) {k : ℕ} (f : Fin k → G.ProdFun) (l l' : Fin k → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    θ + ∑ i, (a • l + b • l') i • f i =
      a • (θ + ∑ i, l i • f i) + b • (θ + ∑ i, l' i • f i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
    smul_add, Finset.smul_sum, smul_smul]
  rw [add_add_add_comm, ← add_smul, hab, one_smul]

variable [DecidableEq V] in
/-- **The slice form.** On a productive skeleton preconditioned at `s`, for a safe law
`P` and statistics `f_1, …, f_k`: the parameters `l` at which `log P + Σ_i l_i • f_i` is interior
form an open convex set containing `0`; on `D_s` the table names the law proportional to
`exp(Σ_i l_i f_i(τ))·P(τ)`; at an interior parameter the named law is safe; at a
frontier parameter the tree total is infinite or the named law is strictly positive and
critical.

Kept, though the proof does not read it: that the parameter lies in `D_s`, in the clause on the
named law. A log-linear law is a law on the natural domain only. -/
theorem natDomain_slice (G : Skeleton V) (hG : G.Productive) (s : V)
    (hpre : G.IsPreconditioned s) (P : G.ProdFun)
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P) (k : ℕ)
    (f : Fin k → G.ProdFun) :
    IsOpen {l : Fin k → ℝ | G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)} ∧
    Convex ℝ {l : Fin k → ℝ | G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)} ∧
    (0 : Fin k → ℝ) ∈
      {l : Fin k → ℝ | G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)} ∧
    (∀ l : Fin k → ℝ, G.shareLogits P + ∑ i, l i • f i ∈ natDomain s →
      ∀ τ : G.Derivation s, logLinearLaw (G.shareLogits P + ∑ i, l i • f i) s τ =
        Real.exp (∑ i, l i * τ.pathStat (f i)) * τ.prob P /
          ∑' τ' : G.Derivation s, Real.exp (∑ i, l i * τ'.pathStat (f i)) * τ'.prob P) ∧
    (∀ l : Fin k → ℝ, G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s) →
      G.IsProperLaw (G.namedRows (expTable (G.shareLogits P + ∑ i, l i • f i))) ∧
      G.IsPositiveLaw (G.namedRows (expTable (G.shareLogits P + ∑ i, l i • f i))) ∧
      G.IsSubcriticalLaw (G.namedRows (expTable (G.shareLogits P + ∑ i, l i • f i)))) ∧
    ∀ l ∈ frontier
        {l : Fin k → ℝ | G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)},
      treeTotal (G.shareLogits P + ∑ i, l i • f i) s = ⊤ ∨
      (G.shareLogits P + ∑ i, l i • f i ∈ natDomain s ∧
        G.IsProperLaw (G.namedRows (expTable (G.shareLogits P + ∑ i, l i • f i))) ∧
        G.IsPositiveLaw (G.namedRows (expTable (G.shareLogits P + ∑ i, l i • f i))) ∧
        Matrix.realRadius (G.meanMatrix
          (G.namedRows (expTable (G.shareLogits P + ∑ i, l i • f i)))) = 1) := by
  obtain ⟨hPp, hPpos, hPsub⟩ := hP
  have hcont : Continuous fun l : Fin k → ℝ => G.shareLogits P + ∑ i, l i • f i := by
    fun_prop
  have hopen : IsOpen {l : Fin k → ℝ |
      G.shareLogits P + ∑ i, l i • f i ∈ interior (natDomain s)} :=
    isOpen_interior.preimage hcont
  have hconv : Convex ℝ (interior (natDomain (G := G) s)) := (convex_natDomain s).interior
  have hprob : ∀ τ : G.Derivation s, τ.prob P = Real.exp (τ.pathStat (G.shareLogits P)) :=
    fun τ => Derivation.prob_eq_exp_pathStat hPpos τ
  have hexp : ∀ (l : Fin k → ℝ) (τ : G.Derivation s),
      Real.exp (τ.pathStat (G.shareLogits P + ∑ i, l i • f i)) =
        Real.exp (∑ i, l i * τ.pathStat (f i)) * τ.prob P := fun l τ => by
    rw [pathStat_add_sum_smul, hprob, Real.exp_add, mul_comm]
  refine ⟨hopen, fun l hl l' hl' a b ha hb hab => ?_, ?_, fun l _ τ => ?_,
    fun l hl => safe_of_mem_interior hG hpre hl, fun l hl => ?_⟩
  · change G.shareLogits P + ∑ i, (a • l + b • l') i • f i ∈ interior (natDomain s)
    rw [slice_comb _ f l l' hab]
    exact hconv hl hl' ha hb hab
  · change G.shareLogits P + ∑ i, (0 : Fin k → ℝ) i • f i ∈ interior (natDomain s)
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact (shareLogits_mem_interior_of_safe hG hpre hPp hPpos hPsub).1
  · rw [logLinearLaw, toReal_treeTotal, hexp]
    simp only [hexp]
  · rw [hopen.frontier_eq] at hl
    exact top_or_critical_of_not_mem_interior hG hpre hl.2

/-! ### Instances: the geometric mixture -/

variable [DecidableEq V] in
/-- **The geometric mixture is a line.** On a productive skeleton preconditioned at `s`, for two
safe laws `P`, `Q` (proper, strictly positive, subcritical), the geometric mixture of order `α` is
the table `α·log P + (1 − α)·log Q` at every real `α`: its two-law sum is the tree total there, its
law the named law, its rows the named rows; and for `α ∈ [0, 1]` the table is interior. -/
theorem natDomain_geometricMixture (G : Skeleton V) (hG : G.Productive) (s : V)
    (hpre : G.IsPreconditioned s) (P Q : G.ProdFun)
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hQ : G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q) :
    (∀ α : ℝ, G.twoLawPoweredSum P Q α s =
      treeTotal (α • G.shareLogits P + (1 - α) • G.shareLogits Q) s) ∧
    (∀ α : ℝ, geometricMixtureLaw G P Q α s =
      logLinearLaw (α • G.shareLogits P + (1 - α) • G.shareLogits Q) s) ∧
    (∀ α : ℝ, geometricMixtureRows G P Q α =
      G.namedRows (expTable (α • G.shareLogits P + (1 - α) • G.shareLogits Q))) ∧
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      α • G.shareLogits P + (1 - α) • G.shareLogits Q ∈ interior (natDomain s) := by
  have hP0 : ∀ R (p : G.Production R), 0 ≤ P R p := hP.1.1
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := hQ.1.1
  have hw : ∀ α : ℝ, G.geometricMixtureWeights P Q α =
      expTable (α • G.shareLogits P + (1 - α) • G.shareLogits Q) := fun α => by
    funext R p
    simp only [geometricMixtureWeights, hP.2.1 R p, if_true, expTable_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, shareLogits, Real.rpow_def_of_pos (hP.2.1 R p),
      Real.rpow_def_of_pos (hQ.2.1 R p), ← Real.exp_add]
    ring_nf
  have htot : ∀ α : ℝ, G.twoLawPoweredSum P Q α s =
      treeTotal (α • G.shareLogits P + (1 - α) • G.shareLogits Q) s := fun α => by
    rw [← sizeTransform_geometricMixtureWeights hP0 hQ.2.1 α s,
      ← NamedLaw.treeTotal_eq_sizeTransform _ (by rw [hw α]; exact fun T p =>
        (expTable_pos _ T p).le), hw α, treeTotal_eq_treeTotal_expTable]
  refine ⟨htot, fun α => ?_, fun α => ?_, fun α hα => ?_⟩
  · funext τ
    rw [geometricMixtureLaw, logLinearLaw, htot α,
      ← Derivation.prob_geometricMixtureWeights hP0 hQ0 α τ, hw α, prob_expTable]
  · rw [← hw α, namedRows_geometricMixtureWeights hP0 hQ.2.1 α]
  · exact (convex_natDomain s).interior
      (shareLogits_mem_interior_of_safe hG hpre hP.1 hP.2.1 hP.2.2).1
      (shareLogits_mem_interior_of_safe hG hpre hQ.1 hQ.2.1 hQ.2.2).1
      hα.1 (sub_nonneg.2 hα.2) (add_sub_cancel α 1)

/-! ### Instances: the escort -/

/-- The powered sum of a strictly positive law is the tree total of the scaled log table. -/
theorem poweredSum_eq_treeTotal {P : G.ProdFun} (hpos : G.IsPositiveLaw P) (β : ℝ) (R : V) :
    G.poweredSum P β R = treeTotal (β • G.shareLogits P) R := by
  rw [poweredSum, treeTotal]
  refine tsum_congr fun τ => ?_
  rw [ENNReal.ofReal_rpow_of_pos (RootConditioning.prob_pos hpos τ), pathStat_smul,
    Derivation.prob_eq_exp_pathStat hpos τ, ← Real.exp_mul, mul_comm]
  rfl

/-- The escort rows of a strictly positive law are the rows named by the scaled log table, at
every real order. -/
theorem escortRows_eq_namedRows {P : G.ProdFun} (hpos : G.IsPositiveLaw P) (β : ℝ) :
    escortRows G P β = G.namedRows (expTable (β • G.shareLogits P)) := by
  funext R p
  have hZ : ∀ S, (sizeTransform G (expTable (β • G.shareLogits P)) 1 S).toReal =
      (G.poweredSum P β S).toReal := fun S => by
    rw [← NamedLaw.treeTotal_eq_sizeTransform _ fun T q => (expTable_pos _ T q).le,
      ← treeTotal_eq_treeTotal_expTable, poweredSum_eq_treeTotal hpos]
  rw [escortRows_apply, namedRows_apply]
  simp only [hZ, expTable_apply, Pi.smul_apply, smul_eq_mul, shareLogits,
    Real.rpow_def_of_pos (hpos R p), mul_comm β]

/-- At a negative order the powered sum over infinitely many derivations diverges. Here `P` is
proper and strictly positive. -/
theorem poweredSum_eq_top_of_neg {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) {s : V} [Infinite (G.Derivation s)] {β : ℝ} (hβ : β < 0) :
    G.poweredSum P β s = ⊤ := by
  refine eq_top_mono (ENNReal.tsum_le_tsum fun τ => ?_)
    (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero)
  refine ENNReal.one_le_rpow_of_pos_of_le_one_of_neg ?_ ?_ hβ
  · exact ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hpos τ)
  · exact ENNReal.ofReal_le_one.2 (EntropyLedger.prob_le_one hP τ)

variable [DecidableEq V] in
/-- **The escort rows lie on the line through the origin along `log P`.** On a productive skeleton
preconditioned at `s`, for a safe law `P` (proper, strictly positive, subcritical): the powered sum
of order `β` is the tree total of `β·log P` and the escort rows its named rows, at every real `β`;
when `Der(s)` is infinite the table is interior exactly above the critical order; when `Der(s)` is
finite it is interior at every real order and the escort is safe. -/
theorem natDomain_escort (G : Skeleton V) (hG : G.Productive) (s : V)
    (hpre : G.IsPreconditioned s) (P : G.ProdFun)
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P) :
    (∀ β : ℝ, G.poweredSum P β s = treeTotal (β • G.shareLogits P) s) ∧
    (∀ β : ℝ, escortRows G P β = G.namedRows (expTable (β • G.shareLogits P))) ∧
    (Infinite (G.Derivation s) → ∀ β : ℝ,
      β • G.shareLogits P ∈ interior (natDomain s) ↔ G.discoveryExponent P s < β) ∧
    (Finite (G.Derivation s) → ∀ β : ℝ,
      β • G.shareLogits P ∈ interior (natDomain s) ∧
      G.IsProperLaw (escortRows G P β) ∧ G.IsPositiveLaw (escortRows G P β) ∧
      G.IsSubcriticalLaw (escortRows G P β)) := by
  obtain ⟨hPp, hPpos, hPsub⟩ := hP
  have hdrawn := isDrawnRows_of_laws hPp hPpos hPsub
  refine ⟨fun β => poweredSum_eq_treeTotal hPpos β s,
    fun β => escortRows_eq_namedRows hPpos β, fun hinf β => ?_, fun hfin β => ?_⟩
  · constructor
    · intro hint
      have hcont : Continuous fun t : ℝ => t • G.shareLogits P := by fun_prop
      have h0 : ∀ᶠ t in 𝓝 β, t • G.shareLogits P ∈ natDomain s := by
        have h1 : ∀ᶠ t in 𝓝 β, t • G.shareLogits P ∈ interior (natDomain s) :=
          hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
        exact h1.mono fun t ht => interior_subset ht
      obtain ⟨t, ht, htlt⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Iio β))).exists
      have hfin : G.poweredSum P t s ≠ ⊤ := by
        rw [poweredSum_eq_treeTotal hPpos]
        exact ht
      have ht0 : 0 ≤ t := by
        by_contra hneg
        exact hfin (poweredSum_eq_top_of_neg hPp hPpos (not_le.1 hneg))
      refine lt_of_le_of_lt ?_ htlt
      exact csInf_le ⟨0, fun x hx => hx.1⟩ ⟨ht0, hfin⟩
    · intro hlt
      have hmem : β • G.shareLogits P ∈ natDomain s := by
        rw [mem_natDomain, ← poweredSum_eq_treeTotal hPpos]
        exact PricedDiscoveryLaw.poweredSum_ne_top_of_lt hdrawn hlt
      rw [mem_interior_natDomain_iff_isSubcriticalLaw hG hpre hmem,
        ← escortRows_eq_namedRows hPpos, escortRows_def]
      exact isSubcriticalLaw_escortRows hdrawn hpre hlt
  · have hall : natDomain (G := G) s = Set.univ := by
      refine Set.eq_univ_of_forall fun θ => ?_
      exact (treeTotal_ne_top_iff_summable θ s).2 (Summable.of_finite)
    have hint : β • G.shareLogits P ∈ interior (natDomain s) := by
      rw [hall, interior_univ]
      exact Set.mem_univ _
    rw [escortRows_eq_namedRows hPpos]
    exact ⟨hint, safe_of_mem_interior hG hpre hint⟩

/-! ### Instances: the size tilt -/

/-- **The size line leaves the interior at the size wall**: for `x > 0`, raising a table by `log x`
keeps it interior exactly while `x` is below the size wall of its weight table. -/
theorem add_log_smul_one_mem_interior_iff (θ : G.ProdFun) (s : V) {x : ℝ} (hx : 0 < x) :
    θ + Real.log x • (1 : G.ProdFun) ∈ interior (natDomain s) ↔
      ENNReal.ofReal x < G.sizeWall (expTable θ) s := by
  rw [mem_interior_natDomain_iff]
  constructor
  · rintro ⟨c, hc, hmem⟩
    rw [add_assoc, ← add_smul, mem_natDomain, treeTotal_add_smul_one] at hmem
    refine lt_of_lt_of_le ?_ (ofReal_le_sizeWall (Real.exp_pos _) hmem)
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_add, Real.exp_log hx]
    exact lt_mul_of_one_lt_right hx (Real.one_lt_exp_iff.2 hc)
  · intro hlt
    obtain ⟨y, -, hxy, hyw⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hy : x < y := by
      by_contra h
      exact (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 h))) hxy
    refine ⟨Real.log y - Real.log x, sub_pos.2 (Real.log_lt_log hx hy), ?_⟩
    rw [add_assoc, ← add_smul, add_sub_cancel, mem_natDomain, treeTotal_add_smul_one,
      Real.exp_log (hx.trans hy)]
    exact sizeTransform_ne_top_of_lt_sizeWall hyw

/-- **The size-tilt rows lie on the line along `𝟙`.** For a strictly positive law `P` and
`x > 0`, the size transform at `x` is the tree total of `log P + (log x)·𝟙` and the size-tilt
rows its named rows; the table is interior exactly when `x` is below the size wall of `P`. -/
theorem natDomain_sizeTilt (G : Skeleton V) (s : V) (P : G.ProdFun) (hpos : G.IsPositiveLaw P) :
    (∀ x : ℝ, 0 < x → BranchingGap.sizeTransform G P x s =
      treeTotal (G.shareLogits P + Real.log x • (1 : G.ProdFun)) s) ∧
    (∀ x : ℝ, 0 < x → G.sizeTiltRows P x =
      G.namedRows (expTable (G.shareLogits P + Real.log x • (1 : G.ProdFun)))) ∧
    ∀ x : ℝ, 0 < x →
      (G.shareLogits P + Real.log x • (1 : G.ProdFun) ∈ interior (natDomain s) ↔
        ENNReal.ofReal x < G.sizeWall P s) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [treeTotal_add_smul_one, expTable_shareLogits hpos, Real.exp_log hx]
  · rw [expTable_add_smul_one, expTable_shareLogits hpos, Real.exp_log hx,
      sizeTiltRows_eq_namedRows P hx.le]
  · rw [add_log_smul_one_mem_interior_iff _ s hx, expTable_shareLogits hpos]

/-! ### Instances: the maximum-entropy law -/

/-- **The maximum-entropy law is the line through the counting table along `−γ`.** At an
admissible grammar with start `s` and charge `γ`: the charge census at `θ` is the tree total of
`−θ·γ` and the maximum-entropy rows its named rows; the table is interior exactly beyond the
abscissa of convergence. -/
theorem natDomain_maxEntropy (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) :
    (∀ θ : ℝ, G.chargeCensus γ θ s = treeTotal ((-θ) • γ) s) ∧
    (∀ θ : ℝ, G.maxEntropyRows γ θ = G.namedRows (expTable ((-θ) • γ))) ∧
    ∀ θ : ℝ, (-θ) • γ ∈ interior (natDomain s) ↔ G.chargeCensusWall γ s < (θ : EReal) := by
  have hcen : ∀ θ : ℝ, G.chargeCensus γ θ s = treeTotal ((-θ) • γ) s := fun θ => by
    rw [chargeCensus, treeTotal]
    refine tsum_congr fun τ => ?_
    rw [pathStat_smul, neg_mul]
  refine ⟨hcen, fun θ => ?_, fun θ => ?_⟩
  · rw [maxEntropyRows]
    congr 1
    funext T q
    simp only [expTable_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
  constructor
  · intro hint
    have hcont : Continuous fun t : ℝ => (-t) • γ := by fun_prop
    have h1 : ∀ᶠ t in 𝓝 θ, (-t) • γ ∈ interior (natDomain s) :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
    obtain ⟨t, ht, htlt⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Iio θ))).exists
    have hfin : G.chargeCensus γ t s ≠ ⊤ := by
      rw [hcen]
      exact interior_subset ht
    exact lt_of_le_of_lt (chargeCensusWall_le_of_ne_top hfin) (EReal.coe_lt_coe_iff.2 htlt)
  · intro hlt
    obtain ⟨θ₀, hθ₀, hfin⟩ := exists_lt_chargeCensus_ne_top hlt
    have hγ := hadm.charge_pos
    obtain ⟨δ, hδ, hδ'⟩ := Finite.exists_pos_le_of_forall_pos
      (f := fun a : Σ R, G.Production R => γ a.1 a.2) fun a => hγ _ _
    have hδγ : ∀ R (p : G.Production R), δ ≤ γ R p := fun R p => hδ' ⟨R, p⟩
    rw [mem_interior_natDomain_iff]
    refine ⟨(θ - θ₀) * δ, mul_pos (sub_pos.2 hθ₀) hδ, ?_⟩
    rw [hcen] at hfin
    refine ne_top_of_le_ne_top hfin (treeTotal_mono (fun R p => ?_) s)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    have := mul_le_mul_of_nonneg_left (hδγ R p) (sub_pos.2 hθ₀).le
    linarith

end NaturalDomain

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.SpineLaw
import PricedGrammars.Classical.NonnegKernel.HarmonicIterate
import PricedGrammars.Countable.Finishing

/-!
# Tree-law visitation, tree-law expected uses and the invariant-measure cone

For rows `Q` on a countable skeleton (the rows of a law, or any row function), the *tree-law
visitation* from a start `s` is `Gr_Q(s, R) = Σ_n M^n(s, R)`, the series of the powers of the mean
matrix `M = M_Q` read from `s`: the least solution in `[0, ∞]^V` of `v = 𝟙_s + Mᵀ v`. The *tree-law
expected uses* of a production `p` of `R` are `Gr_Q(s, R)·Q(p|R)`, and the *invariant-measure cone*
`𝒩_∞(Q)` is the set of finite nonnegative invariant measures of `M` (`ϰ = Mᵀ ϰ`). The module reads
the tree-law visitation in the two ways it is a law's expectation, and proves that it is the least
solution of its equation and that every finite solution is it plus an invariant measure.

## Main definitions

* `PricedGrammars.CountableSkeleton.treeLawVisitation` — `Gr_Q(s, ·)`, the tree-law visitation of
  `M_Q` from `s`.
* `PricedGrammars.CountableSkeleton.treeLawExpectedUses` — `t_s(p) = Gr_Q(s, R)·Q(p|R)`.
* `PricedGrammars.CountableSkeleton.invariantMeasureCone` — `𝒩_∞(Q)`.
* `PricedGrammars.CountableSkeleton.Derivation.statisticSum` — `X^f(τ)`, a statistic of the
  productions summed over the nodes of a finished derivation; `Derivation.visitCount` and
  `Derivation.useCount` are its instances counting the nodes of a rule and the uses of a
  production.

## Main results

* `PricedGrammars.CountableSkeleton.treeLawVisitation_eq_potential`,
  `PricedGrammars.CountableSkeleton.isLeast_treeLawVisitation`,
  `PricedGrammars.CountableSkeleton.treeLawVisitation_le_of_le` — `Gr_Q(s, ·)` is the potential of
  `Mᵀ` at `𝟙_s`, the least solution of `v = 𝟙_s + Mᵀ v`, and lies below every supersolution; any
  rows.
* `PricedGrammars.CountableSkeleton.exists_mem_invariantMeasureCone_eq_treeLawVisitation_add`,
  `PricedGrammars.CountableSkeleton.image_treeLawVisitation_add_invariantMeasureCone` — every finite
  solution is `Gr_Q(s, ·) + ϰ` with `ϰ ∈ 𝒩_∞(Q)`; when `Gr_Q(s, ·)` is finite these are all the
  finite solutions; any rows.
* `PricedGrammars.CountableSkeleton.tendsto_iterate_treeLawVisitation_add` — the iteration
  `v ↦ 𝟙_s + Mᵀ v` started at `ϰ ∈ 𝒩_∞(Q)` converges to `Gr_Q(s, ·) + ϰ`.
* `PricedGrammars.CountableSkeleton.potential_eq_tsum_treeLawVisitation_mul`,
  `PricedGrammars.CountableSkeleton.expectedCharge_eq_tsum_treeLawVisitation_mul` — the potential of
  `f` from `s` is `Σ_R Gr_Q(s, R) f(R)`; in particular `Γ̄^γ_Q(s) = Σ_R Gr_Q(s, R) d(R)`, with
  `d(R) = Σ_p Q(p|R)·γ(p)` the charge per node; any rows.
* The tree-law reading, at every proper law, finishing or not, under countably many rules:
  `PricedGrammars.CountableSkeleton.lintegral_tsum_sum_generation_eq_tsum_treeLawVisitation_mul`
  (the expected total of a statistic `f ≥ 0` of the productions over the derivation tree is
  `Σ_R Gr_Q(s, R)⟨f⟩_R`, with `⟨f⟩_R = Σ_p Q(p|R) f(p)`),
  `PricedGrammars.CountableSkeleton.lintegral_tsum_visits_eq_treeLawVisitation` (expected `R`-nodes
  is `Gr_Q(s, R)`), `PricedGrammars.CountableSkeleton.lintegral_tsum_uses_eq_treeLawExpectedUses`
  (the tree-law expected uses of `p` are `Gr_Q(s, R)·Q(p|R)`).
* The reading on finished derivations, at a law that finishes from `s` (`q(s) = 1`):
  `PricedGrammars.CountableSkeleton.tsum_derivMass_mul_statisticSum_eq`,
  `PricedGrammars.CountableSkeleton.tsum_derivMass_mul_visitCount_eq`,
  `PricedGrammars.CountableSkeleton.tsum_derivMass_mul_useCount_eq`; and at every law the
  finished sums lie below: `PricedGrammars.CountableSkeleton.tsum_derivMass_mul_statisticSum_le`.
* `PricedGrammars.CountableSkeleton.extinctionVector_eq_one_of_treeLawVisitation_ne_zero` — where a
  law finishes from `s`, it finishes from every rule it visits.
* `PricedGrammars.CountableSkeleton.treeLawVisitation_eq_of_forall_treeLawVisitation_ne_zero`,
  `PricedGrammars.CountableSkeleton.eq_treeLawVisitation_of_treeLawExpectedUses_eq_mul` — uses fix
  rows and tree-law visitation: rows that agree on the visited rules have one tree-law visitation,
  and if a law's tree-law expected uses are `n(R)·Q(p|R)` with `n` finite, then `n` is the tree-law
  visitation of `Q`.

## Modeling decisions

* **One object, two readings.** `treeLawVisitation` is defined from the mean matrix alone, for any
  row function (rows of mass below one included, as for `meanMatrix`); it is read as a law's
  expectation in two ways: under the law of the derivation tree (every proper law, finishing or not)
  and on finished derivations (where the law finishes from the start). Without finishing, the
  finished sums are bounded above by the tree-law ones
  (`PricedGrammars.CountableSkeleton.tsum_derivMass_mul_statisticSum_le`).
* **Values in `[0, ∞]`.** `Gr_Q(s, R) = ∞` is kept; no finiteness is assumed where none is named.
* **Measures act on the left** as `Mᵀ • ϰ`; the cone is the set of finite `Mᵀ`-harmonic vectors.
* **Counts as extended numbers.** `Derivation.visitCount` and `Derivation.useCount` are node
  sums in `[0, ∞]` (each a finite natural number for a finished derivation), the integrands of the
  readings.
* The point mass `𝟙_s` is `Pi.single s 1`, under a given decidable equality on the rules.

## Scope

* The finished reading needs `q(s) = 1`; without it the finished sums are only bounded above
  (`tsum_derivMass_mul_statisticSum_le`); their value at a law that does not finish is not given
  here.
* The tree-law readings assume countably many rules (`[Countable V]`), as the tree law's own
  readings do.
* Nothing here identifies `𝒩_∞(Q)` beyond its definition; the cone of a given law is a property of
  that law.

## Tags

tree-law visitation, tree-law expected uses, invariant measure, many-to-one formula, derivation
tree, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### The objects -/

/-- **The tree-law visitation** `Gr_Q(s, R) = Σ_n M_Q^n(s, R)` of rows `Q` from a start `s`: the row
at `s` of the series of the powers of the mean matrix, in `[0, ∞]`; the expected number of `R`-nodes
when `Q` is a law. -/
def treeLawVisitation (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) : V → ℝ≥0∞ :=
  fun R => (G.meanMatrix Q).green s R

/-- **The tree-law expected uses** `t_s(p) = Gr_Q(s, R)·Q(p|R)` of a production `p` of a rule `R`,
for rows `Q` and a start `s`.
-/
def treeLawExpectedUses (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) (R : V) (p : G.Production R) :
    ℝ≥0∞ :=
  G.treeLawVisitation Q s R * Q R p

/-- **The invariant-measure cone** `𝒩_∞(Q)`: the finite nonnegative invariant measures of the mean
matrix `M_Q` of the rows `Q`, `ϰ = M_Qᵀ ϰ` with `ϰ(R) < ∞` at every rule. -/
def invariantMeasureCone (Q : ∀ R, G.Production R → ℝ≥0∞) : Set (V → ℝ≥0∞) :=
  {ϰ | (G.meanMatrix Q).transpose.IsHarmonic ϰ ∧ ∀ R, ϰ R ≠ ⊤}

variable {G}

/-- **The statistic sum** `X^f(τ) = Σ_{u ∈ τ} f(p_u)` of a finished derivation: a statistic of
the productions, summed over the nodes. -/
def Derivation.statisticSum (f : ∀ R, G.Production R → ℝ≥0∞) {S : V} (τ : G.Derivation S) :
    ℝ≥0∞ :=
  τ.nodeSum fun T σ => match σ with | .node q _ => f T q

open Classical in
/-- **The number of `R`-nodes** of a finished derivation. -/
def Derivation.visitCount (R : V) {S : V} (τ : G.Derivation S) : ℝ≥0∞ :=
  τ.statisticSum fun T _ => if T = R then 1 else 0

open Classical in
/-- **The number of uses of a production** `p` of `R` in a finished derivation: the nodes that
apply `p`. -/
def Derivation.useCount {R : V} (p : G.Production R) {S : V} (τ : G.Derivation S) : ℝ≥0∞ :=
  τ.statisticSum fun T q => if (⟨T, q⟩ : Σ T, G.Production T) = ⟨R, p⟩ then 1 else 0

/-! ### The equation and its solutions -/

theorem treeLawVisitation_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (s R : V) :
    G.treeLawVisitation Q s R = (G.meanMatrix Q).green s R := rfl

theorem treeLawExpectedUses_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (s R : V) (p : G.Production R) :
    G.treeLawExpectedUses Q s R p = G.treeLawVisitation Q s R * Q R p := rfl

/-- **The tree-law visitation is the potential of the transposed mean matrix at the start.** -/
theorem treeLawVisitation_eq_potential [DecidableEq V] (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    G.treeLawVisitation Q s = (G.meanMatrix Q).transpose.potential (Pi.single s 1) :=
  funext fun R => (NonnegKernel.potential_transpose_single _ s R).symm

/-- **The tree-law visitation from `s` solves `v = 𝟙_s + Mᵀ v`**, with `M` the mean matrix of the
rows. -/
theorem treeLawVisitation_eq_single_add [DecidableEq V] (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    G.treeLawVisitation Q s = Pi.single s 1 + (G.meanMatrix Q).transpose • G.treeLawVisitation Q s
        := by
  rw [treeLawVisitation_eq_potential]
  exact NonnegKernel.potential_eq _ _

/-- **The tree-law visitation is the least solution of `v = 𝟙_s + Mᵀ v`** in `[0, ∞]^V`, with `M`
the mean matrix of the rows and `s` the start. -/
theorem isLeast_treeLawVisitation [DecidableEq V] (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    IsLeast {v | v = Pi.single s 1 + (G.meanMatrix Q).transpose • v} (G.treeLawVisitation Q s) := by
  rw [treeLawVisitation_eq_potential]
  exact NonnegKernel.isLeast_potential_of_eq _ _

/-- **Every supersolution bounds the tree-law visitation**: `𝟙_s + Mᵀ u ≤ u` gives `Gr_Q(s, ·) ≤ u`,
with `M` the mean matrix of the rows `Q`.
-/
theorem treeLawVisitation_le_of_le [DecidableEq V] {Q : ∀ R, G.Production R → ℝ≥0∞} {s : V}
    {u : V → ℝ≥0∞} (hu : Pi.single s 1 + (G.meanMatrix Q).transpose • u ≤ u) :
    G.treeLawVisitation Q s ≤ u := by
  rw [treeLawVisitation_eq_potential]
  exact NonnegKernel.potential_le_of_le _ hu

/-- **Every finite solution is the tree-law visitation plus an invariant measure**: a finite `v`
with `v = 𝟙_s + Mᵀ v`, `M = M_Q`, is `Gr_Q(s, ·) + ϰ`, `ϰ ∈ 𝒩_∞(Q)`. -/
theorem exists_mem_invariantMeasureCone_eq_treeLawVisitation_add [DecidableEq V]
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s : V} {v : V → ℝ≥0∞}
    (hv : v = Pi.single s 1 + (G.meanMatrix Q).transpose • v) (hfin : ∀ R, v R ≠ ⊤) :
    ∃ ϰ ∈ G.invariantMeasureCone Q, v = G.treeLawVisitation Q s + ϰ := by
  obtain ⟨hh, hne, heq⟩ := NonnegKernel.riesz_decomposition hv hfin
  exact ⟨_, ⟨hh, hne⟩, by rw [treeLawVisitation_eq_potential, heq]⟩

/-- **The tree-law visitation plus an invariant measure solves `v = 𝟙_s + Mᵀ v`**, with `M` the mean
matrix of the rows. -/
theorem treeLawVisitation_add_eq_single_add [DecidableEq V] {Q : ∀ R, G.Production R → ℝ≥0∞} {s : V}
    {ϰ : V → ℝ≥0∞} (hϰ : ϰ ∈ G.invariantMeasureCone Q) :
    G.treeLawVisitation Q s + ϰ =
      Pi.single s 1 + (G.meanMatrix Q).transpose • (G.treeLawVisitation Q s + ϰ) := by
  rw [treeLawVisitation_eq_potential]
  exact NonnegKernel.potential_add_eq_of_isHarmonic _ _ hϰ.1

/-- **The finite solutions of `v = 𝟙_s + M_Qᵀ v` are exactly `Gr_Q(s, ·) + 𝒩_∞(Q)`** when the
tree-law visitation is finite. -/
theorem image_treeLawVisitation_add_invariantMeasureCone [DecidableEq V]
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s : V} (hfin : ∀ R, G.treeLawVisitation Q s R ≠ ⊤) :
    (G.treeLawVisitation Q s + ·) '' G.invariantMeasureCone Q =
      {v | v = Pi.single s 1 + (G.meanMatrix Q).transpose • v ∧ ∀ R, v R ≠ ⊤} := by
  rw [treeLawVisitation_eq_potential] at hfin ⊢
  exact NonnegKernel.image_potential_add_eq hfin

/-- **The iteration from an invariant measure converges to the tree-law visitation plus it**: the
iteration `v ↦ 𝟙_s + Mᵀ v` started at `ϰ ∈ 𝒩_∞(Q)` tends to `Gr_Q(s, ·) + ϰ` at every rule, with
`M = M_Q`. -/
theorem tendsto_iterate_treeLawVisitation_add [DecidableEq V] {Q : ∀ R, G.Production R → ℝ≥0∞}
    {s : V} {ϰ : V → ℝ≥0∞} (hϰ : ϰ ∈ G.invariantMeasureCone Q) (R : V) :
    Filter.Tendsto
      (fun n => (((G.meanMatrix Q).transpose.affineOrderHom (Pi.single s 1))^[n] ϰ) R)
      Filter.atTop (nhds (G.treeLawVisitation Q s R + ϰ R)) := by
  rw [treeLawVisitation_eq_potential]
  exact NonnegKernel.tendsto_iterate_affineOrderHom_of_isHarmonic _ _ hϰ.1 R

/-! ### The tree-law visitation as weights of a potential -/

/-- **A potential read through the tree-law visitation**: `(G_M f)(s) = Σ_R Gr_Q(s, R)·f(R)`, with
`G_M f` the potential of `f ≥ 0` under the mean matrix `M` of the rows `Q`. -/
theorem potential_eq_tsum_treeLawVisitation_mul (Q : ∀ R, G.Production R → ℝ≥0∞) (f : V → ℝ≥0∞)
    (s : V) : (G.meanMatrix Q).potential f s = ∑' R, G.treeLawVisitation Q s R * f R := by
  rw [← NonnegKernel.green_smul, NonnegKernel.smul_apply]
  rfl

/-- **The expected charge is the visit-weighted charge per node**:
`Γ̄^γ_Q(s) = Σ_R Gr_Q(s, R)·d(R)`, with `d(R) = Σ_p Q(p|R)·γ(p)` the charge per node. -/
theorem expectedCharge_eq_tsum_treeLawVisitation_mul (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    G.expectedCharge γ Q s = ∑' R, G.treeLawVisitation Q s R * G.chargePerNode γ Q R :=
  potential_eq_tsum_treeLawVisitation_mul Q _ s

/-- The tree-law visitation of `R` from `s` is read off the row means of the indicator of `R`, at a
proper law `Q`: `Σ_T Gr_Q(s, T)·Σ_p Q(p|T)·𝟙[T = R] = Gr_Q(s, R)`. -/
theorem tsum_treeLawVisitation_mul_tsum_rows_mul_ite [DecidableEq V] (Q : G.ProperLaw) (s R : V) :
    ∑' T, G.treeLawVisitation Q.rows s T * ∑' p, Q.rows T p * (if T = R then 1 else 0) =
      G.treeLawVisitation Q.rows s R := by
  simp_rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
  rw [tsum_eq_single R fun T hT => by simp [hT]]
  simp

open Classical in
/-- Reading the tree-law expected uses off the row means of their indicator. -/
theorem tsum_treeLawVisitation_mul_tsum_rows_mul_ite_sigma (Q : ∀ R, G.Production R → ℝ≥0∞)
    (s : V) {R : V} (p : G.Production R) :
    ∑' T, G.treeLawVisitation Q s T *
        ∑' q, Q T q * (if (⟨T, q⟩ : Σ T, G.Production T) = ⟨R, p⟩ then 1 else 0) =
      G.treeLawExpectedUses Q s R p := by
  rw [tsum_eq_single R fun T hT => by simp [hT], tsum_eq_single p fun q hq => by simp [hq]]
  simp [treeLawExpectedUses_apply]

/-! ### The reading under the law of the derivation tree -/

open scoped ProductionSpace

/-- **The additive contract under the tree law**: at every proper law, finishing or not, the
expected total of a statistic `f ≥ 0` of the productions over the derivation tree from `s` is
`Σ_R Gr_Q(s, R)·Σ_p Q(p|R) f(p)`. -/
theorem lintegral_tsum_sum_generation_eq_tsum_treeLawVisitation_mul [Countable V] (Q : G.ProperLaw)
    (f : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    ∫⁻ ω, ∑' n, ∑ u ∈ generation G.mult n s ω, f (typeAt s u) (markAt s ω u)
        ∂Q.productionArrayLaw =
      ∑' R, G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * f R p := by
  rw [ProperLaw.productionArrayLaw,
    lintegral_tsum_sum_generation Q.productionMeasure measurableChildren_mult
      (fun _ => Measurable.of_discrete) s,
    meanMatrix_offspringLaw_mult, ← potential_eq_tsum_treeLawVisitation_mul]
  simp_rw [ProperLaw.lintegral_productionMeasure]

open Classical in
/-- **Visits under the tree law**: at every proper law, finishing or not, the expected number of
`R`-nodes of the derivation tree from `s` is `Gr_Q(s, R)`. -/
theorem lintegral_tsum_visits_eq_treeLawVisitation [Countable V] (Q : G.ProperLaw) (s R : V) :
    ∫⁻ ω, ∑' n, ∑ u ∈ generation G.mult n s ω, (if typeAt s u = R then 1 else 0 : ℝ≥0∞)
        ∂Q.productionArrayLaw =
      G.treeLawVisitation Q.rows s R := by
  rw [lintegral_tsum_sum_generation_eq_tsum_treeLawVisitation_mul Q (fun T _ => if T = R then 1 else
      0)]
  exact tsum_treeLawVisitation_mul_tsum_rows_mul_ite Q s R

open Classical in
/-- **Uses are visits times the row, under the tree law**: at every proper law, finishing or
not, the expected number of nodes of the derivation tree from `s` applying `p` is
`Gr_Q(s, R)·Q(p|R)`. -/
theorem lintegral_tsum_uses_eq_treeLawExpectedUses [Countable V] (Q : G.ProperLaw) (s : V) {R : V}
    (p : G.Production R) :
    ∫⁻ ω, ∑' n, ∑ u ∈ generation G.mult n s ω,
        (if (⟨typeAt s u, markAt s ω u⟩ : Σ T, G.Production T) = ⟨R, p⟩ then 1 else 0 : ℝ≥0∞)
        ∂Q.productionArrayLaw =
      G.treeLawExpectedUses Q.rows s R p := by
  rw [lintegral_tsum_sum_generation_eq_tsum_treeLawVisitation_mul Q
    (fun T q => if (⟨T, q⟩ : Σ T, G.Production T) = ⟨R, p⟩ then 1 else 0)]
  exact tsum_treeLawVisitation_mul_tsum_rows_mul_ite_sigma Q.rows s p

/-! ### The reading on finished derivations -/

/-- **Where a law finishes from `s`, it finishes from every rule it visits**: `q(s) = 1` and
`Gr_Q(s, R) ≠ 0` give `q(R) = 1`, with `q` the finishing probabilities. -/
theorem extinctionVector_eq_one_of_treeLawVisitation_ne_zero (Q : G.ProperLaw) {s R : V}
    (hs : G.extinctionVector Q.rows s = 1) (hR : G.treeLawVisitation Q.rows s R ≠ 0) :
    G.extinctionVector Q.rows R = 1 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply] at hR
  obtain ⟨n, hn⟩ : ∃ n, (G.meanMatrix Q.rows ^ n) s R ≠ 0 :=
    not_forall.mp fun h => hR (ENNReal.tsum_eq_zero.2 h)
  induction n generalizing R with
  | zero =>
    by_cases h : s = R
    · exact h ▸ hs
    · exact absurd (NonnegKernel.one_apply_of_ne h) (by simpa using hn)
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply] at hn
    obtain ⟨T, hT⟩ : ∃ T, (G.meanMatrix Q.rows ^ n) s T * G.meanMatrix Q.rows T R ≠ 0 :=
      not_forall.mp fun h => hn (ENNReal.tsum_eq_zero.2 h)
    have hT1 : G.extinctionVector Q.rows T = 1 := by
      refine ih (R := T) ?_ (left_ne_zero_of_mul hT)
      exact fun h0 => left_ne_zero_of_mul hT (ENNReal.tsum_eq_zero.1 h0 n)
    have hM := right_ne_zero_of_mul hT
    rw [meanMatrix_apply] at hM
    obtain ⟨p, hp⟩ : ∃ p, Q.rows T p * (G.mult T p R : ℝ≥0∞) ≠ 0 :=
      not_forall.mp fun h => hM (ENNReal.tsum_eq_zero.2 h)
    refine extinctionVector_eq_one_of_mem_support Q hT1 (left_ne_zero_of_mul hp) ?_
    rw [Finsupp.mem_support_iff]
    exact_mod_cast right_ne_zero_of_mul hp

/-- The finished-derivation mean of a statistic of the root production: `Σ_σ Q(σ)·f(p_σ)` over the
finished derivations from `T` is `Σ_p Q(p|T) f(p) Π_S q(S)^{c_p(S)}`, with `q` the tree total of the
rows `Q`. -/
theorem tsum_derivMass_mul_rootStatistic (Q : ∀ R, G.Production R → ℝ≥0∞)
    (f : ∀ R, G.Production R → ℝ≥0∞) (T : V) :
    ∑' σ : G.Derivation T, G.derivMass Q σ * (match σ with | .node q _ => f T q) =
      ∑' q, Q T q * f T q * (G.mult T q).prod fun S k => G.extinctionVector Q S ^ k := by
  rw [tsum_derivation_eq]
  refine tsum_congr fun q => ?_
  simp only [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
  simp_rw [mul_comm (Q T q * _) (f T q), mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    tsum_prod_ref q fun S τ => G.derivMass Q τ]
  simp_rw [tsum_derivMass]
  ring

/-- **The finished sums lie below the visit-weighted row means**, at every law: for `f ≥ 0`,
`Σ_τ Q(τ)·X^f(τ) ≤ Σ_R Gr_Q(s, R)·Σ_p Q(p|R) f(p)` over the finished derivations from `s`. -/
theorem tsum_derivMass_mul_statisticSum_le (Q : G.ProperLaw) (f : ∀ R, G.Production R → ℝ≥0∞)
    (s : V) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.statisticSum f ≤
      ∑' R, G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * f R p := by
  refine (tsum_derivMass_mul_nodeSum_le (extinctionVector_le_one Q) _ s).trans ?_
  rw [potential_eq_tsum_treeLawVisitation_mul]
  refine ENNReal.tsum_le_tsum fun R => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [tsum_derivMass_mul_rootStatistic]
  refine ENNReal.tsum_le_tsum fun q => ?_
  refine mul_le_of_le_one_right' ?_
  refine Finset.prod_le_one' fun S _ => pow_le_one' (extinctionVector_le_one Q S) _

/-- **The additive contract on finished derivations**: at a law that finishes from `s`, for every
statistic `f ≥ 0` of the productions, `Σ_τ Q(τ)·X^f(τ) = Σ_R Gr_Q(s, R)·Σ_p Q(p|R) f(p)` in
`[0, ∞]`. -/
theorem tsum_derivMass_mul_statisticSum_eq (Q : G.ProperLaw) (f : ∀ R, G.Production R → ℝ≥0∞)
    {s : V} (hs : G.extinctionVector Q.rows s = 1) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.statisticSum f =
      ∑' R, G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * f R p := by
  refine (tsum_derivMass_mul_nodeSum_eq Q _ hs).trans ?_
  rw [potential_eq_tsum_treeLawVisitation_mul]
  refine tsum_congr fun R => ?_
  by_cases hR : G.treeLawVisitation Q.rows s R = 0
  · simp [hR]
  congr 1
  rw [tsum_derivMass_mul_rootStatistic]
  refine tsum_congr fun q => ?_
  by_cases hq : Q.rows R q = 0
  · have hq' : Q.productionLaw R q = 0 := hq
    simp [hq']
  rw [Finsupp.prod, Finset.prod_eq_one fun S hS => ?_, mul_one]
  rw [extinctionVector_eq_one_of_mem_support Q
    (extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hR) hq hS, one_pow]

/-- **Visits on finished derivations**: at a law that finishes from `s`, the expected number of
`R`-nodes over the finished derivations from `s` is `Gr_Q(s, R)`. -/
theorem tsum_derivMass_mul_visitCount_eq (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) (R : V) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.visitCount R = G.treeLawVisitation Q.rows s R
        := by
  classical
  unfold Derivation.visitCount
  rw [tsum_derivMass_mul_statisticSum_eq Q _ hs]
  convert tsum_treeLawVisitation_mul_tsum_rows_mul_ite Q s R

/-- **Uses are visits times the row, on finished derivations**: at a law that finishes from `s`,
the expected uses of `p` over the finished derivations from `s` are `Gr_Q(s, R)·Q(p|R)`. -/
theorem tsum_derivMass_mul_useCount_eq (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) {R : V} (p : G.Production R) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.useCount p = G.treeLawExpectedUses Q.rows s R p
        := by
  classical
  unfold Derivation.useCount
  rw [tsum_derivMass_mul_statisticSum_eq Q _ hs]
  convert tsum_treeLawVisitation_mul_tsum_rows_mul_ite_sigma Q.rows s p

/-! ### Uses fix rows and tree-law visitation -/

/-- The transposed mean matrix acting on `v` reads only the rows at the rules where `v ≠ 0`. -/
theorem transpose_meanMatrix_smul_congr {Q Q' : ∀ R, G.Production R → ℝ≥0∞} {v : V → ℝ≥0∞}
    (h : ∀ S, v S ≠ 0 → Q' S = Q S) :
    (G.meanMatrix Q').transpose • v = (G.meanMatrix Q).transpose • v := by
  funext R
  simp only [NonnegKernel.smul_apply, NonnegKernel.transpose_apply, meanMatrix_apply]
  refine tsum_congr fun S => ?_
  by_cases hS : v S = 0
  · simp [hS]
  · rw [h S hS]

/-- **Rows that agree on the visited rules give one tree-law visitation**: if `Q'` and `Q` have the
same row at every rule `Q'` visits from `s`, their tree-law visitations from `s` agree. -/
theorem treeLawVisitation_eq_of_forall_treeLawVisitation_ne_zero {Q Q' : ∀ R, G.Production R → ℝ≥0∞}
    {s : V}
    (h : ∀ S, G.treeLawVisitation Q' s S ≠ 0 → Q' S = Q S) :
    G.treeLawVisitation Q' s = G.treeLawVisitation Q s := by
  classical
  have h1 : G.treeLawVisitation Q s ≤ G.treeLawVisitation Q' s := by
    refine (isLeast_treeLawVisitation Q s).2 ?_
    change _ = _
    conv_lhs => rw [treeLawVisitation_eq_single_add Q' s]
    rw [transpose_meanMatrix_smul_congr h]
  have h2 : G.treeLawVisitation Q' s ≤ G.treeLawVisitation Q s := by
    refine (isLeast_treeLawVisitation Q' s).2 ?_
    change _ = _
    conv_lhs => rw [treeLawVisitation_eq_single_add Q s]
    rw [transpose_meanMatrix_smul_congr (Q := Q') (Q' := Q) fun S hS =>
      (h S fun h0 => hS (le_antisymm ((h1 S).trans h0.le) zero_le)).symm]
  exact le_antisymm h2 h1

/-- **Uses fix rows and tree-law visitation**: if the tree-law expected uses of a law `Q'` from `s`
are `n(R)·Q(p|R)` for a law `Q` and a finite `n`, then `n` is the tree-law visitation of `Q` from
`s` (so no finite vector with rows `Q` other than `Gr_Q(s, ·)·Q` is a law's tree-law expected uses
from `s`). -/
theorem eq_treeLawVisitation_of_treeLawExpectedUses_eq_mul {Q Q' : G.ProperLaw} {s : V} {n : V
    → ℝ≥0∞}
    (hn : ∀ R, n R ≠ ⊤) (h : ∀ R p, G.treeLawExpectedUses Q'.rows s R p = n R * Q.rows R p) :
    n = G.treeLawVisitation Q.rows s := by
  have hv : G.treeLawVisitation Q'.rows s = n := by
    funext R
    have := congrArg (fun g : G.Production R → ℝ≥0∞ => ∑' p, g p) (funext (h R))
    simpa [treeLawExpectedUses_apply, ENNReal.tsum_mul_left, Q.tsum_rows, Q'.tsum_rows] using this
  rw [← hv]
  refine treeLawVisitation_eq_of_forall_treeLawVisitation_ne_zero fun S hS => funext fun p => ?_
  have hS' := hS
  rw [hv] at hS'
  have := h S p
  rw [treeLawExpectedUses_apply, hv] at this
  exact (ENNReal.mul_right_inj hS' (hn S)).1 this

end CountableSkeleton

end PricedGrammars

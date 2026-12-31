/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.ClassDSizeTail
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Analysis.ENNRealSumBounds
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.PerronVectorUnique
import PricedGrammars.Countable.ClassDKestenStigum
import PricedGrammars.Countable.ClassDKolmogorov
import PricedGrammars.Countable.ClassDStructure
import PricedGrammars.Countable.ClassDSubcriticalSurvival
import PricedGrammars.Countable.ClassDYaglom

/-!
# The named limit theorems of class D, at one Perron triple

A law `Q` of class D on a countable skeleton (`PricedGrammars.CountableSkeleton.IsClassD`: an
irreducible mean matrix `M_Q` with a bounded Perron vector, boundedly many references per
production, a finishing floor and a Doeblin condition) carries one Perron triple: the eigenvalue
`ρ_pf`, the bounded Perron vector `v^pf` and the left Perron vector `u^pf` normalised by `⟨u^pf,
v^pf⟩ = 1`. This module chooses the triple once, shows that it is unique up to one positive factor
on `v^pf` (and its inverse on `u^pf`), defines the constant `B = ⟨u^pf, sq(v^pf)⟩` once, identifies
it with the real second-derivative form `½ Σ_S u^pf_S 𝔉″_S(𝟙)[v^pf, v^pf]`, and states each limit
theorem of class D at the triple with no Perron vector left as a hypothesis: Kolmogorov's estimate,
Kesten's limit, Yaglom's theorem and the size tail at `ρ_pf = 1`, Harris's and Kesten–Stigum's
theorems at `ρ_pf > 1` (with the single fixed point at `ρ_pf ≤ 1`), and subcritical survival at
`ρ_pf < 1`. Each clause theorem is one application of the class-D theorem it names.

## Main definitions

* `PricedGrammars.CountableSkeleton.IsClassD.perronVector` — `v^pf` with `ρ_pf`, chosen once.
* `PricedGrammars.CountableSkeleton.IsClassD.leftPerronVector` — `u^pf`, `⟨u^pf, v^pf⟩ = 1`.
* `PricedGrammars.CountableSkeleton.IsClassD.halfVariance` — `B = ⟨u^pf, sq(v^pf)⟩`.

## Main results

* `PricedGrammars.CountableSkeleton.IsClassD.perronTriple` — on a nonempty rule set:
  `0 < ρ_pf < ∞`; `u^pf M_Q = ρ_pf u^pf`, `⟨u^pf, v^pf⟩ = 1`, `u^pf` summable and positive at every
  rule; every bounded Perron vector of `M_Q` has eigenvalue `ρ_pf` and is a positive finite
  multiple of `v^pf`; every left eigenvector at `ρ_pf` normalised against `v^pf` is `u^pf`.
* `PricedGrammars.CountableSkeleton.toReal_pairMean` — for any law and any vector finite at
  every rule, `sq(x)(T) = ½ 𝔉″_T(𝟙)[x, x]` in `ℝ` (`MarkedGaltonWatson.hessianOne`).
* `PricedGrammars.CountableSkeleton.IsClassD.halfVariance_ne_top_and_toReal_eq` — `B < ∞`, and
  `B` read in `ℝ` is `½ Σ_S u^pf_S 𝔉″_S(𝟙)[v^pf, v^pf]`;
  `PricedGrammars.CountableSkeleton.IsClassD.halfVariance_pos` — `B > 0` at `ρ_pf = 1`.
* `PricedGrammars.CountableSkeleton.IsClassD.kolmogorov_estimate` — at `ρ_pf = 1`,
  `n · Q_R(a node at depth n) → v^pf_R / B` uniformly in `R`.
* `PricedGrammars.CountableSkeleton.IsClassD.kesten_limit` — at `ρ_pf = 1`, given a node at depth
  `n`, the generations (pointwise and in total variation) and the root's production tend to
  their `v^pf`-size-biased laws.
* `PricedGrammars.CountableSkeleton.IsClassD.yaglom_limit` — at `ρ_pf = 1`, given a node at depth
  `n`, the Laplace functional of `Z_n / n` tends to `1 / (1 + B ⟨u^pf, f⟩)` and `Z_n / n → W u^pf`
  in law against finitely many test functions, `W` exponential of mean `B`.
* `PricedGrammars.CountableSkeleton.IsClassD.sizeTail_limit` — at `ρ_pf = 1`, the law finishes
  and `√n · Q_R(|τ| > n) → v^pf_R √(Σ_T u^pf_T / (π B))`.
* `PricedGrammars.CountableSkeleton.IsClassD.harris_kestenStigum_limit` — at `ρ_pf > 1`, Harris's
  martingale and variance, the fixed points `𝟙` and `q`, `{W = 0}` finishing and
  `Z_n / ρ_pf^n → W u^pf` (coordinatewise, against bounded test functions, in the `ℓ¹` distance
  weighted by `v^pf` and in the plain `ℓ¹` distance over the rules, almost surely and in mean
  square); at `ρ_pf ≤ 1` the single fixed point `𝟙`.
* `PricedGrammars.CountableSkeleton.IsClassD.subcritical_survival_rate` — at `ρ_pf < 1`, for
  `x_n = 1 − T_Q^n(0)`, `⟨u^pf, x_n⟩ ~ κ ρ_pf^n` with `0 < κ < ∞`, `c₁ ρ_pf^n ≤ x_n ≤ c₂ ρ_pf^n`
  uniformly, and `x_n / ρ_pf^n → κ v^pf` uniformly.

## Modeling decisions

* **One triple.** `v^pf` is one bounded Perron vector of `M_Q` chosen among those class D provides;
  `u^pf` is the left eigenvector at `ρ_pf` normalised against that `v^pf` (`0` on an empty rule set,
  where no normalised vector exists). The limit constants at `ρ_pf = 1` are unchanged when `v^pf` is
  scaled by `t > 0` and `u^pf` by `t⁻¹` (`B` scales by `t`;
  `PricedGrammars.CountableSkeleton.tsum_mul_pairMean_rescale`), and
  `PricedGrammars.CountableSkeleton.IsClassD.perronTriple` shows that no other choice exists up to
  that scaling, so the choice is faithful to "the" Perron triple.
* **One `B`.** `B` is the series `Σ_T u^pf_T sq(v^pf)(T)` in `[0, ∞]` of the unordered pairs of
  distinct references (no factor two); every clause reads it through `ENNReal.toReal`. The real
  second-derivative form, in which the Kolmogorov and Yaglom theorems are proved, is the same
  number (`PricedGrammars.CountableSkeleton.IsClassD.halfVariance_ne_top_and_toReal_eq`).
* **Events.** `Q_R(a node at depth n)` is `1 − heightMass Q.rows n R` in the Kolmogorov clause and
  `1 − T_Q^n(0)(R)` in the subcritical clause (the same number,
  `PricedGrammars.CountableSkeleton.heightMass_eq_iterate`); the conditional laws are those of the
  production array given that generation `n` from `R` is nonempty, which at `ρ_pf = 1` is the
  reading of "given survival" (survival itself has probability zero there).
* **A rule.** Where no rule is given in the statement, the clause asks for a nonempty rule set
  (`[Nonempty V]`): the triple's normalisation needs one rule.
* **Conditions used.** Choosing the triple uses the bounded Perron vector, boundedly many references
  per production (a finite `ρ_pf`) and the Doeblin condition (the left vector). Beyond that,
  irreducibility is not used by the Kolmogorov, Kesten and Yaglom clauses; irreducibility and the
  finishing floor are not used by the subcritical clause; the size tail and the Harris–Kesten–Stigum
  clause use every condition of class D (the latter uses irreducibility only for the fixed points).

## Scope

* Each clause is stated at the triple only; the forms with any bounded Perron vector and any
  normalised left eigenvector are the class-D theorems each clause applies.
* The size tail converges at each rule, not uniformly in the rule.
* `Z_n / n → W u^pf` at `ρ_pf = 1` is stated against finitely many bounded test functions jointly;
  neither weak convergence of `Z_n / n` as a random vector on all rules nor an `ℓ¹` form is
  stated there.
* The constant `κ` of the subcritical clause is existential.

## Tags

class D, Perron vector, left Perron vector, Kolmogorov's estimate, Kesten's tree, Yaglom's
theorem, size tail, Harris, Kesten–Stigum, subcritical survival, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real MarkedGaltonWatson
open scoped ENNReal NNReal

universe w

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The Perron triple of a class-D law -/

/-- **The bounded Perron vector of a class-D law**, `v^pf` with its eigenvalue `ρ_pf` (the field
`NonnegKernel.BoundedPerronVector.radius`): one bounded, uniformly positive eigenvector
`M_Q v^pf = ρ_pf v^pf` of the mean matrix, chosen once among those class D provides. -/
def IsClassD.perronVector {Q : ∀ R, G.Production R → ℝ≥0∞} (hD : G.IsClassD Q) :
    (G.meanMatrix Q).BoundedPerronVector :=
  hD.2.1.some

open Classical in
/-- **The left Perron vector of a class-D law**, `u^pf`: the left eigenvector `u^pf M_Q = ρ_pf u^pf`
of the mean matrix normalised by `⟨u^pf, v^pf⟩ = 1`, for `v^pf` the chosen
`PricedGrammars.CountableSkeleton.IsClassD.perronVector` (for a proper law it exists and is unique
when there is a rule: `PricedGrammars.CountableSkeleton.IsClassD.perronTriple`; `0` where no such
vector exists, as on an empty rule set). -/
def IsClassD.leftPerronVector {Q : ∀ R, G.Production R → ℝ≥0∞} (hD : G.IsClassD Q) :
    V → ℝ≥0∞ :=
  if h : ∃ u : V → ℝ≥0∞, (G.meanMatrix Q).transpose • u = hD.perronVector.radius • u ∧
      ∑' R, u R * hD.perronVector.vec R = 1 then h.choose else 0

/-- **The half-variance of the offspring in the Perron direction** of a class-D law,
`B = ⟨u^pf, sq(v^pf)⟩`, `sq(x)(T) = 𝔼_T Σ_{i<j} x(ξᵢ) x(ξⱼ)`
(`PricedGrammars.CountableSkeleton.pairMean`): the sum over the rules, weighted by `u^pf`, of the
mean products of `v^pf` over the unordered pairs of distinct references of the drawn production. -/
def IsClassD.halfVariance {Q : ∀ R, G.Production R → ℝ≥0∞} (hD : G.IsClassD Q) : ℝ≥0∞ :=
  ∑' T, hD.leftPerronVector T * G.pairMean Q hD.perronVector.vec T

/-- The chosen left Perron vector of a class-D law is a left eigenvector at `ρ_pf`, normalised by
`⟨u^pf, v^pf⟩ = 1`. -/
theorem IsClassD.leftPerronVector_spec [Nonempty V] {Q : G.ProperLaw} (hD : G.IsClassD Q.rows) :
    (G.meanMatrix Q.rows).transpose • hD.leftPerronVector =
        hD.perronVector.radius • hD.leftPerronVector ∧
      ∑' R, hD.leftPerronVector R * hD.perronVector.vec R = 1 := by
  obtain ⟨n, c, 𝔡, hDn⟩ := hD.2.2.2.2
  have hex : ∃ u : V → ℝ≥0∞, (G.meanMatrix Q.rows).transpose • u = hD.perronVector.radius • u ∧
      ∑' R, u R * hD.perronVector.vec R = 1 := by
    obtain ⟨u, hu, hu1, -⟩ := hD.perronVector.exists_transpose_smul_eq
      (radius_ne_top_of_hasBoundedRefs hD.2.2.1 Q _) hDn
    exact ⟨u, hu, hu1⟩
  rw [IsClassD.leftPerronVector, dif_pos hex]
  exact hex.choose_spec

/-- **The Perron triple of a class-D law exists and is unique up to normalisation.** For a law of
class D on a nonempty rule set: `0 < ρ_pf < ∞`; `u^pf M_Q = ρ_pf u^pf`, `⟨u^pf, v^pf⟩ = 1`,
`u^pf` summable and positive at every rule; every bounded Perron vector of `M_Q` has eigenvalue
`ρ_pf` and is a positive finite multiple of `v^pf`; and every left eigenvector at `ρ_pf`
normalised against `v^pf` is `u^pf`. -/
theorem IsClassD.perronTriple [Nonempty V] {Q : G.ProperLaw} (hD : G.IsClassD Q.rows) :
    (hD.perronVector.radius ≠ 0 ∧ hD.perronVector.radius ≠ ⊤) ∧
      (G.meanMatrix Q.rows).transpose • hD.leftPerronVector =
        hD.perronVector.radius • hD.leftPerronVector ∧
      ∑' R, hD.leftPerronVector R * hD.perronVector.vec R = 1 ∧
      ∑' R, hD.leftPerronVector R ≠ ⊤ ∧ (∀ R, hD.leftPerronVector R ≠ 0) ∧
      (∀ P : (G.meanMatrix Q.rows).BoundedPerronVector, P.radius = hD.perronVector.radius ∧
        ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ P.vec = c • hD.perronVector.vec) ∧
      ∀ w : V → ℝ≥0∞, (G.meanMatrix Q.rows).transpose • w = hD.perronVector.radius • w →
        ∑' R, w R * hD.perronVector.vec R = 1 → w = hD.leftPerronVector := by
  obtain ⟨hu, hu1⟩ := hD.leftPerronVector_spec
  obtain ⟨n, c, 𝔡, hDn⟩ := hD.2.2.2.2
  have hρ : hD.perronVector.radius ≠ ⊤ := radius_ne_top_of_hasBoundedRefs hD.2.2.1 Q _
  obtain ⟨u', hu', hu1', hsum', -⟩ := hD.perronVector.exists_transpose_smul_eq hρ hDn
  have huu : u' = hD.leftPerronVector :=
    hD.perronVector.eq_of_transpose_smul_eq hρ hDn hu' hu hu1' hu1
  refine ⟨⟨hD.perronVector.radius_ne_zero hDn, hρ⟩, hu, hu1, huu ▸ hsum',
    fun R => hD.perronVector.ne_zero_of_isIrreducible hD.1 hρ hDn hu hu1 R, fun P => ?_,
    fun w hw hw1 => hD.perronVector.eq_of_transpose_smul_eq hρ hDn hw hu hw1 hu1⟩
  obtain ⟨hrad, hvec⟩ := hD.perronVector.radius_eq_and_vec_eq_smul_of_isDoeblin P hρ hDn hu hu1
  refine ⟨hrad, _, ?_, ?_, hvec⟩
  · intro h0
    have := congrFun hvec (Classical.arbitrary V)
    rw [Pi.smul_apply, h0, zero_smul] at this
    exact (P.vec_pos _).ne' this
  · intro htop
    have := congrFun hvec (Classical.arbitrary V)
    rw [Pi.smul_apply, htop, smul_eq_mul, ENNReal.top_mul (hD.perronVector.vec_pos _).ne'] at this
    exact P.vec_ne_top _ this

/-! ### The constant `B` -/

open Classical in
/-- **The pair mean is half the second derivative of the tree system at `𝟙`**: for a law and a
vector `x` finite at every rule, `sq(x)(T)` read in `ℝ` is
`½ 𝔉″_T(𝟙)[x, x] = ½ 𝔼_T ((Σ_S c_S x_S)² − Σ_S c_S x_S²)`
(`MarkedGaltonWatson.hessianOne` of the rows read as laws). -/
theorem toReal_pairMean (Q : G.ProperLaw) {x : V → ℝ≥0∞} (hx : ∀ S, x S ≠ ⊤) (T : V) :
    (G.pairMean Q.rows x T).toReal =
      hessianOne G.mult Q.productionMeasure (fun S => (x S).toReal) T / 2 := by
  set F : G.Production T → ℝ≥0∞ := fun p => ∑ S ∈ (G.mult T p).support,
    ∑ S' ∈ (G.mult T p).support,
      ((G.mult T p S * (G.mult T p S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * x S * x S'
  have hF : ∀ p, F p ≠ ⊤ := fun p => by
    simp only [F]
    exact ENNReal.sum_ne_top.2 fun S _ => ENNReal.sum_ne_top.2 fun S' _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)) (hx S')
  have hpt : ∀ p : G.Production T,
      ((G.mult T p).sum (fun S k => (k : ℝ) * (x S).toReal) ^ 2 -
        (G.mult T p).sum fun S k => (k : ℝ) * (x S).toReal ^ 2) = (F p).toReal := by
    intro p
    set c := G.mult T p
    simp only [F]
    rw [ENNReal.toReal_sum fun S _ => ENNReal.sum_ne_top.2 fun S' _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)) (hx S')]
    simp only [Finsupp.sum, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [ENNReal.toReal_sum fun S' _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)) (hx S')]
    have hcast : ∀ S' ∈ c.support,
        (((c S * (c S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * x S * x S').toReal =
          (c S : ℝ) * (c S' : ℝ) * ((x S).toReal * (x S').toReal) -
            (if S = S' then (c S : ℝ) * ((x S).toReal * (x S').toReal) else 0) := by
      intro S' hS'
      have h1 : (if S = S' then 1 else 0) ≤ c S' := by
        split_ifs
        · exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hS')
        · exact Nat.zero_le _
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul,
        Nat.cast_sub h1]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    rw [if_pos hS]
    congr 1
    exact Finset.sum_congr rfl fun S' _ => by ring
  rw [pairMean, ENNReal.toReal_div, ENNReal.toReal_ofNat, hessianOne]
  congr 1
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_toReal (Measurable.of_discrete.aemeasurable)
      (Eventually.of_forall fun p => lt_top_iff_ne_top.2 (hF p)),
    ProperLaw.lintegral_productionMeasure]

/-- For a law of class D, `B = ⟨u^pf, sq(v^pf)⟩` is finite, and read in `ℝ` it is the
second-derivative form `B = ½ Σ_S u^pf_S 𝔉″_S(𝟙)[v^pf, v^pf]` (the form of
`PricedGrammars.CountableSkeleton.IsClassD.tendstoUniformly_mul_one_sub_heightMass` and
`PricedGrammars.CountableSkeleton.IsClassD.yaglom`). -/
theorem IsClassD.halfVariance_ne_top_and_toReal_eq [Nonempty V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) :
    hD.halfVariance ≠ ⊤ ∧ hD.halfVariance.toReal = ∑' S, (hD.leftPerronVector S).toReal *
      hessianOne G.mult Q.productionMeasure (fun T => (hD.perronVector.vec T).toReal) S / 2 := by
  obtain ⟨-, -, -, hsum, -⟩ := hD.perronTriple
  obtain ⟨bd, hbd⟩ := hD.2.2.1
  obtain ⟨b, hb⟩ := hD.perronVector.upper
  have hpm : ∀ T, G.pairMean Q.rows hD.perronVector.vec T ≤ (bd : ℝ≥0∞) ^ 2 * (b : ℝ≥0∞) ^ 2 :=
    pairMean_le Q hbd hb
  have hK : (bd : ℝ≥0∞) ^ 2 * (b : ℝ≥0∞) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hterm : ∀ T, hD.leftPerronVector T * G.pairMean Q.rows hD.perronVector.vec T ≠ ⊤ :=
    fun T => ENNReal.mul_ne_top (ENNReal.ne_top_of_tsum_ne_top hsum T)
      (ne_top_of_le_ne_top hK (hpm T))
  refine ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum hK) ?_, ?_⟩
  · rw [IsClassD.halfVariance, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun T => mul_le_mul' le_rfl (hpm T)
  · rw [IsClassD.halfVariance, ENNReal.tsum_toReal_eq hterm]
    refine tsum_congr fun T => ?_
    rw [ENNReal.toReal_mul, toReal_pairMean Q (hD.perronVector.vec_ne_top) T, mul_div_assoc]

/-- For a law of class D at `ρ_pf = 1`, `B = ⟨u^pf, sq(v^pf)⟩` is positive and finite. -/
theorem IsClassD.halfVariance_pos [Countable V] [Nonempty V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (hρ : hD.perronVector.radius = 1) :
    0 < hD.halfVariance.toReal := by
  obtain ⟨hu, hu1⟩ := hD.leftPerronVector_spec
  rw [hD.halfVariance_ne_top_and_toReal_eq.2]
  exact hD.pos_tsum_mul_hessianOne hD.perronVector hρ (by rw [hu, hρ, one_smul]) hu1

/-! ### The clauses -/

/-- **Kolmogorov's estimate on class D**: at `ρ_pf = 1`,
`n · Q_R(a node at depth n) → v^pf_R / B` uniformly in the rule `R`.
Irreducibility is not used. -/
theorem IsClassD.kolmogorov_estimate [Countable V] {Q : G.ProperLaw} (hD : G.IsClassD Q.rows)
    (hρ : hD.perronVector.radius = 1) :
    TendstoUniformly (fun (n : ℕ) R => (n : ℝ) * (1 - (G.heightMass Q.rows n R).toReal))
      (fun R => (hD.perronVector.vec R).toReal / hD.halfVariance.toReal) atTop := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Metric.tendstoUniformly_iff]
    exact fun ε _ => Eventually.of_forall fun _ R => isEmptyElim R
  obtain ⟨hu, hu1⟩ := hD.leftPerronVector_spec
  rw [hD.halfVariance_ne_top_and_toReal_eq.2]
  exact hD.tendstoUniformly_mul_one_sub_heightMass hD.perronVector hρ
    (by rw [hu, hρ, one_smul]) hu1

/-- **Kesten's limit on class D**: at `ρ_pf = 1`, given a node at depth `n`, (1) the law of the
`k`-th generation `Z_k` of the derivation from `R` tends to its `v^pf`-size-biased law,
`Q_R(Z_k = j | a node at depth n) → ⟨j, v^pf⟩ Q_R(Z_k = j) / v^pf_R`, pointwise in `j` and (2)
in total variation over the count vectors `j`; (3) the root's production tends to the
size-biased production law `p ↦ Q(p|R) Σ_S c_p(S) v^pf_S / v^pf_R`.
Irreducibility is not used. -/
theorem IsClassD.kesten_limit [Countable V] {Q : G.ProperLaw} (hD : G.IsClassD Q.rows)
    (hρ : hD.perronVector.radius = 1) :
    (∀ (R : V) (k : ℕ) (j : V →₀ ℕ),
      Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j}) atTop
        (𝓝 ((j.sum fun S i => (i : ℝ) * (hD.perronVector.vec S).toReal) *
          Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
            (hD.perronVector.vec R).toReal))) ∧
    (∀ (R : V) (k : ℕ), Tendsto (fun n => ∑' j : V →₀ ℕ,
        |(Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j} -
          (j.sum fun S i => (i : ℝ) * (hD.perronVector.vec S).toReal) *
            Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
              (hD.perronVector.vec R).toReal|) atTop (𝓝 0)) ∧
    ∀ (R : V) (p : G.Production R),
      Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | ω [] R = p}) atTop
        (𝓝 ((Q.rows R p).toReal *
          ((G.mult R p).sum fun S i => (i : ℝ) * (hD.perronVector.vec S).toReal) /
            (hD.perronVector.vec R).toReal)) := by
  have hspec : ∀ R : V, NonnegKernel.transpose (G.meanMatrix Q.rows) • hD.leftPerronVector =
      hD.leftPerronVector ∧ ∑' S, hD.leftPerronVector S * hD.perronVector.vec S = 1 := by
    intro R
    have : Nonempty V := ⟨R⟩
    obtain ⟨hu, hu1⟩ := hD.leftPerronVector_spec
    exact ⟨by rw [hu, hρ, one_smul], hu1⟩
  exact ⟨fun R k j => hD.tendsto_cond_generationVector_eq hD.perronVector hρ (hspec R).1
      (hspec R).2 R k j,
    fun R k => hD.tendsto_tsum_abs_cond_generationVector_sub hD.perronVector hρ (hspec R).1
      (hspec R).2 R k,
    fun R p => hD.tendsto_cond_root_eq hD.perronVector hρ (hspec R).1 (hspec R).2 R p⟩

/-- **Yaglom's theorem on class D**: at `ρ_pf = 1`, from every rule `R`, given a node at depth
`n`, (1) for every bounded test function `f ≥ 0` on the rules,
`𝔼_R[exp (−⟨Z_n, f⟩ / n) | a node at depth n] → 1 / (1 + B ⟨u^pf, f⟩)`; and (2) `Z_n / n → W u^pf`
in law against finitely many test functions jointly: for every finite family of bounded test
functions `f i ≥ 0` and every bounded continuous `Φ`,
`𝔼_R[Φ((⟨Z_n, f i⟩ / n)_i) | a node at depth n] → ∫ Φ(w (⟨u^pf, f i⟩)_i) d(expMeasure B⁻¹)(w)`,
`W` exponential of mean `B`. Irreducibility is not used, nor `⟨u^pf, f⟩ > 0`. -/
theorem IsClassD.yaglom_limit [Countable V] {Q : G.ProperLaw} (hD : G.IsClassD Q.rows)
    (hρ : hD.perronVector.radius = 1) (R : V) :
    (∀ f : V → ℝ, (∀ S, 0 ≤ f S) → BddAbove (Set.range f) →
      Tendsto (fun n : ℕ => ∫ ω, Real.exp (-((generationVector G.mult n R ω).sum
          fun S k => (k : ℝ) * f S) / n)
            ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
        atTop (𝓝 (1 / (1 + hD.halfVariance.toReal *
          ∑' S, (hD.leftPerronVector S).toReal * f S)))) ∧
    (∀ (ι : Type w) [Finite ι] (f : ι → V → ℝ), (∀ i S, 0 ≤ f i S) →
      (∀ i, BddAbove (Set.range (f i))) → ∀ Φ : BoundedContinuousFunction (ι → ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ ω, Φ (fun i => ((generationVector G.mult n R ω).sum
          fun S k => (k : ℝ) * f i S) / n)
            ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
        atTop (𝓝 (∫ w, Φ (w • fun i => ∑' S, (hD.leftPerronVector S).toReal * f i S)
          ∂(expMeasure hD.halfVariance.toReal⁻¹)))) := by
  have : Nonempty V := ⟨R⟩
  obtain ⟨hu, hu1⟩ := hD.leftPerronVector_spec
  rw [hD.halfVariance_ne_top_and_toReal_eq.2]
  exact hD.yaglom hD.perronVector hρ (by rw [hu, hρ, one_smul]) hu1 R

/-- **The size law of class D, tail form**: at `ρ_pf = 1`, at every rule `R` the law finishes and
`√n · Q_R(|τ| > n) → v^pf_R · √(Σ_T u^pf_T / (π B))`, the derivations counted by their nodes.
Every condition of class D is used by the proof. -/
theorem IsClassD.sizeTail_limit {Q : G.ProperLaw} (hD : G.IsClassD Q.rows)
    (hρ : hD.perronVector.radius = 1) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ = 1 ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * (∑' τ : G.Derivation R,
        if n < τ.nodeCount then G.derivMass Q.rows τ else 0).toReal) atTop
        (𝓝 ((hD.perronVector.vec R).toReal *
          √((∑' T, hD.leftPerronVector T).toReal / (π * hD.halfVariance.toReal)))) := by
  have : Nonempty V := ⟨R⟩
  obtain ⟨hu, hu1⟩ := hD.leftPerronVector_spec
  exact IsClassD.tendsto_sqrt_mul_sizeTail Q hD hD.perronVector hρ hu hu1 R

/-- **Harris's and Kesten–Stigum's theorems in class D**: for a law of class D, at
`ρ_pf > 1` and at every rule `R`, the conclusions of
`PricedGrammars.CountableSkeleton.IsClassD.harris_kestenStigum` at the Perron triple: the
martingale `W_n = ⟨Z_n, v^pf⟩ / ρ_pf^n` of mean `v^pf(R)`, its almost sure and `L²` limit
`W ≥ 0` with `𝔼 W = v^pf(R)` and Harris's variance series; the fixed points of the tree system in
`[0, 1]^V` are exactly `𝟙` and `q`, with `0 < q < 𝟙`; `{W = 0}` is finishing; and
`Z_n / ρ_pf^n → W u^pf` coordinatewise, against bounded test functions and in the `ℓ¹` distance
weighted by `v^pf`, almost surely and in mean square; also in the plain `ℓ¹` distance over the
rules, `Σ_S |Z_n(S) / ρ_pf^n − W u^pf(S)| → 0`, almost surely and in mean square. At
`ρ_pf ≤ 1`, `𝟙` is the only fixed point. -/
theorem IsClassD.harris_kestenStigum_limit [Countable V] [Nonempty V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) :
    ((1 < hD.perronVector.radius →
      (∀ R : V,
        Martingale (fun n ω => ((∑ u ∈ generation G.mult n R ω,
            hD.perronVector.vec (typeAt R u)) / hD.perronVector.radius ^ n).toReal)
            filtration Q.productionArrayLaw ∧
          (∀ n, ∫ ω, ((∑ u ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R u)) /
            hD.perronVector.radius ^ n).toReal ∂Q.productionArrayLaw =
              (hD.perronVector.vec R).toReal) ∧
          (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => ((∑ u ∈ generation G.mult n R ω,
            hD.perronVector.vec (typeAt R u)) / hD.perronVector.radius ^ n).toReal) atTop
              (𝓝 (filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
                hD.perronVector.vec (typeAt R u)) / hD.perronVector.radius ^ n).toReal)
                  Q.productionArrayLaw ω))) ∧
          Tendsto (fun n => eLpNorm
            ((fun ω => ((∑ u ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R u)) /
              hD.perronVector.radius ^ n).toReal) - filtration.limitProcess (fun n ω =>
                ((∑ u ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R u)) /
                  hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw) 2
                Q.productionArrayLaw) atTop (𝓝 0) ∧
          (∀ᵐ ω ∂Q.productionArrayLaw, 0 ≤ filtration.limitProcess (fun n ω =>
            ((∑ u ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R u)) /
              hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω) ∧
          ∫ ω, filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
            hD.perronVector.vec (typeAt R u)) / hD.perronVector.radius ^ n).toReal)
              Q.productionArrayLaw ω ∂Q.productionArrayLaw = (hD.perronVector.vec R).toReal ∧
          HasSum (fun k => (∑' T, ((G.meanMatrix Q.rows ^ k) R T).toReal *
              ((∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) *
                hD.perronVector.vec S) ^ 2).toReal -
                (hD.perronVector.radius * hD.perronVector.vec T).toReal ^ 2)) /
                  hD.perronVector.radius.toReal ^ (2 * (k + 1)))
            (Var[filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
              hD.perronVector.vec (typeAt R u)) / hD.perronVector.radius ^ n).toReal)
                Q.productionArrayLaw; Q.productionArrayLaw])) ∧
      {s | G.IsTreeSystemFixedPoint Q.rows s} = {1, G.extinctionVector Q.rows} ∧
      (∀ R, 0 < G.extinctionVector Q.rows R ∧ G.extinctionVector Q.rows R < 1) ∧
      (∀ R : V,
        {ω | filtration.limitProcess (fun n ω =>
            ((∑ u ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R u)) /
              hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω = 0}
            =ᵐ[Q.productionArrayLaw] (Extinct G.mult R : Set _) ∧
        Q.productionArrayLaw {ω | filtration.limitProcess (fun n ω =>
            ((∑ u ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R u)) /
              hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω = 0} =
            G.extinctionVector Q.rows R ∧
          ∀ᵐ ω ∂Q.productionArrayLaw, ω ∉ Extinct G.mult R → 0 < filtration.limitProcess
            (fun n ω => ((∑ u ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R u)) /
              hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω) ∧
      (∀ R : V,
        (∀ᵐ ω ∂Q.productionArrayLaw, ∀ S, Tendsto
          (fun n => (generationVector G.mult n R ω S : ℝ) / hD.perronVector.radius.toReal ^ n)
          atTop (𝓝 (filtration.limitProcess (fun n ω => ((∑ x ∈ generation G.mult n R ω,
            hD.perronVector.vec (typeAt R x)) / hD.perronVector.radius ^ n).toReal)
              Q.productionArrayLaw ω * (hD.leftPerronVector S).toReal))) ∧
        (∀ S, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (((generationVector G.mult n R ω S : ℝ) /
            hD.perronVector.radius.toReal ^ n - filtration.limitProcess (fun n ω =>
              ((∑ x ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R x)) /
                hD.perronVector.radius ^ n).toReal)
                Q.productionArrayLaw ω * (hD.leftPerronVector S).toReal) ^ 2)
            ∂Q.productionArrayLaw) atTop (𝓝 0)) ∧
        (∀ (f : V → ℝ≥0∞) (B : ℝ≥0∞), B ≠ ⊤ → (∀ S, f S ≤ B) →
          (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto
            (fun n => ((∑ x ∈ generation G.mult n R ω, f (typeAt R x)) /
              hD.perronVector.radius ^ n).toReal) atTop
            (𝓝 (filtration.limitProcess (fun n ω => ((∑ x ∈ generation G.mult n R ω,
              hD.perronVector.vec (typeAt R x)) / hD.perronVector.radius ^ n).toReal)
                Q.productionArrayLaw ω * (∑' S, hD.leftPerronVector S * f S).toReal))) ∧
          Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((((∑ x ∈ generation G.mult n R ω,
            f (typeAt R x)) / hD.perronVector.radius ^ n).toReal - filtration.limitProcess
              (fun n ω => ((∑ x ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R x)) /
                hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω *
                  (∑' S, hD.leftPerronVector S * f S).toReal) ^ 2) ∂Q.productionArrayLaw)
            atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => ∑' S, hD.perronVector.vec S *
          ENNReal.ofReal |(generationVector G.mult n R ω S : ℝ) /
            hD.perronVector.radius.toReal ^ n - filtration.limitProcess
            (fun n ω => ((∑ x ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R x)) /
              hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω *
                (hD.leftPerronVector S).toReal|) atTop (𝓝 0)) ∧
        Tendsto (fun n => ∫⁻ ω, (∑' S, hD.perronVector.vec S *
          ENNReal.ofReal |(generationVector G.mult n R ω S : ℝ) /
            hD.perronVector.radius.toReal ^ n - filtration.limitProcess
            (fun n ω => ((∑ x ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R x)) /
              hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω *
                (hD.leftPerronVector S).toReal|) ^ 2
            ∂Q.productionArrayLaw) atTop (𝓝 0))) ∧
    (hD.perronVector.radius ≤ 1 → {s | G.IsTreeSystemFixedPoint Q.rows s} = {1})) ∧
    (1 < hD.perronVector.radius → ∀ R : V,
      (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => ∑' S,
        ENNReal.ofReal |(generationVector G.mult n R ω S : ℝ) /
          hD.perronVector.radius.toReal ^ n - filtration.limitProcess
          (fun n ω => ((∑ x ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R x)) /
            hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω *
              (hD.leftPerronVector S).toReal|) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫⁻ ω, (∑' S,
        ENNReal.ofReal |(generationVector G.mult n R ω S : ℝ) /
          hD.perronVector.radius.toReal ^ n - filtration.limitProcess
          (fun n ω => ((∑ x ∈ generation G.mult n R ω, hD.perronVector.vec (typeAt R x)) /
            hD.perronVector.radius ^ n).toReal) Q.productionArrayLaw ω *
              (hD.leftPerronVector S).toReal|) ^ 2
          ∂Q.productionArrayLaw) atTop (𝓝 0)) := by
  obtain ⟨hu, hu1⟩ := hD.leftPerronVector_spec
  have h := hD.harris_kestenStigum hD.perronVector hu hu1
  refine ⟨h, fun h1 R => ?_⟩
  obtain ⟨a, ha, hva⟩ := hD.perronVector.lower
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  have hinv : ((a : ℝ≥0∞)⁻¹) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ha0)
  obtain ⟨-, -, -, has, hL2⟩ := (h.1 h1).2.2.2.2 R
  refine ⟨?_, ?_⟩
  · filter_upwards [has] with ω hω
    have hup := ENNReal.Tendsto.const_mul hω (Or.inr (ENNReal.inv_ne_top.2 ha0))
    rw [mul_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => zero_le)
      fun n => ENNReal.tsum_le_inv_mul_tsum_mul ha0 ENNReal.coe_ne_top hva
  · have hup := ENNReal.Tendsto.const_mul hL2 (Or.inr hinv)
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => zero_le)
      fun n => ?_
    rw [← lintegral_const_mul' _ _ hinv]
    refine lintegral_mono fun ω => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ zero_le
      (ENNReal.tsum_le_inv_mul_tsum_mul ha0 ENNReal.coe_ne_top hva) 2

/-- **Subcritical survival in class D**: at `ρ_pf < 1`, writing `x_n = 1 − T_Q^n(0)` (read as the
probability of a node at depth `n`), there is `κ ∈ (0, ∞)` with `⟨u^pf, x_n⟩ / ρ_pf^n → κ` and
`⟨u^pf, x_n⟩ ~ κ ρ_pf^n`; constants `0 < c₁`, `c₂ < ∞` with `c₁ ρ_pf^n ≤ x_n(R) ≤ c₂ ρ_pf^n` at
every rule; and `x_n / ρ_pf^n → κ v^pf` uniformly over the rules. Neither irreducibility nor the
finishing floor is used. -/
theorem IsClassD.subcritical_survival_rate [Nonempty V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (hρ : hD.perronVector.radius < 1) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ⊤ ∧
      Tendsto (fun n => (∑' R, hD.leftPerronVector R *
          (1 - (G.generatingMap Q.rows)^[n] 0 R)) / hD.perronVector.radius ^ n) atTop (𝓝 κ) ∧
      Asymptotics.IsEquivalent atTop
        (fun n => (∑' R, hD.leftPerronVector R * (1 - (G.generatingMap Q.rows)^[n] 0 R)).toReal)
        (fun n => κ.toReal * hD.perronVector.radius.toReal ^ n) ∧
      (∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₂ ≠ ⊤ ∧ ∀ n R,
        c₁ * hD.perronVector.radius ^ n ≤ 1 - (G.generatingMap Q.rows)^[n] 0 R ∧
          1 - (G.generatingMap Q.rows)^[n] 0 R ≤ c₂ * hD.perronVector.radius ^ n) ∧
      TendstoUniformly
        (fun N R => (1 - (G.generatingMap Q.rows)^[N] 0 R).toReal /
          hD.perronVector.radius.toReal ^ N)
        (fun R => κ.toReal * (hD.perronVector.vec R).toReal) atTop := by
  obtain ⟨hu, hu1⟩ := hD.leftPerronVector_spec
  exact hD.subcritical_survival hD.perronVector hρ hu hu1

end CountableSkeleton

end PricedGrammars

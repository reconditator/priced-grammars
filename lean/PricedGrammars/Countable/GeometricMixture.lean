/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Classical.Analysis.ENNRealWeightedMean
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.NamedLaw

/-!
# The geometric mixture of two laws on a countable skeleton

For two laws `P`, `Q` on one countable skeleton and an order `α ∈ [0, 1]`, the *mixture weights* are
`ω_α(p) = P(p|R)^α·Q(p|R)^{1−α}`, the *two-law powered sums* are
`Z^{(α)}(R) = Σ_τ P(τ)^α·Q(τ)^{1−α}` over the finite derivations from `R`, the *geometric mixture*
from `R` is `μ_α(τ) = P(τ)^α·Q(τ)^{1−α} / Z^{(α)}(R)`, and its *rows* are
`Q_α(p|R) = ω_α(p)·Π_S Z^{(α)}(S)^{c_p(S)} / Z^{(α)}(R)`, the named law of the mixture weights. All
of these are formulas reading the two laws; no row of either law is changed. This module proves, on
every productive countable skeleton with no finiteness of rows or rules and for two strictly
positive laws: the derivation-wise weighted mean inequality makes `0 < Z^{(α)} ≤ 1`; the rows `Q_α`
are proper and strictly positive, the law they generate finishes and gives every finite derivation
its geometric-mixture mass; and its expected charge is at most
`(α·Γ̄^γ_P + (1 − α)·Γ̄^γ_Q) / Z^{(α)}`. So the strictly positive laws of finite expected charge are
closed under geometric mixture.

## Main definitions

* `CountableSkeleton.geometricMixtureWeights` — the mixture weights `ω_α`.
* `CountableSkeleton.twoLawPoweredSum` — the two-law powered sums `Z^{(α)}`.
* `CountableSkeleton.geometricMixtureLaw` — the geometric mixture `μ_α` from a rule, a mass on
  the finite derivations.
* `CountableSkeleton.geometricMixtureRows` — the rows `Q_α`.

## Main results

All for `0 ≤ α ≤ 1` except where a bullet says every order.
* `CountableSkeleton.twoLawPoweredSum_le_one` — `Z^{(α)}(R) ≤ 1` for two laws; every rule.
* `CountableSkeleton.twoLawPoweredSum_pos` — `0 < Z^{(α)}(R)` for two strictly positive laws at a
  productive rule; every order.
* `CountableSkeleton.tsum_geometricMixtureRows`, `CountableSkeleton.geometricMixtureRows_pos` —
  for two strictly positive laws on a productive skeleton the rows `Q_α` are proper and strictly
  positive.
* `CountableSkeleton.derivMass_geometricMixtureRows`,
  `CountableSkeleton.isFinishing_geometricMixtureRows` — under the same hypotheses the law the rows
  generate gives each finite derivation from `R` the mass `μ_α(τ)` and finishes from every rule.
* `CountableSkeleton.tsum_geometricMixtureLaw_mul_accumulatedCharge_le` —
  `𝔼_{μ_α}[Γ] ≤ (α·𝔼_P[Γ] + (1 − α)·𝔼_Q[Γ]) / Z^{(α)}(R)`, the expectations taken over the finite
  derivations; any row functions, any charge.
* `CountableSkeleton.expectedCharge_geometricMixtureRows_le` — for two strictly positive laws
  on a productive skeleton, `Γ̄^γ_{Q_α}(R) ≤ (α·Γ̄^γ_P(R) + (1 − α)·Γ̄^γ_Q(R)) / Z^{(α)}(R)`; any
  charge.
* `CountableSkeleton.exists_mem_lawsOfFiniteExpectedCharge_geometricMixtureRows` — on a productive
  skeleton, for `P, Q` of finite expected charge, strictly positive, the rows `Q_α` form a law of
  finite expected charge: `Q_α ∈ Lfc_γ`; any charge.

## Modeling decisions

* **Powers in `[0, ∞]`.** `P(p|R)^α` is `ENNReal.rpow`, so `0^α = 0` for `α > 0` and `0^0 = 1`; on
  strictly positive laws, the case of every headline, no convention is read.
* **The powered sums are a tree total.** `Z^{(α)}` is defined as the series over derivations, as
  stated; it equals the tree total `extinctionVector ω_α` of the mixture weights
  (`CountableSkeleton.twoLawPoweredSum_eq_extinctionVector`), so `Q_α` is the named law
  `CountableSkeleton.namedLaw` of `ω_α` (`CountableSkeleton.geometricMixtureRows_eq`).
* **Expectations over finite derivations.** `𝔼_P[Γ]` is the series
  `Σ_τ P(τ)·Γ(τ)` over the finite derivations, `Γ(τ)` the accumulated charge; for a law it is at
  most the expected charge `Γ̄^γ_P` and equal to it where `P` finishes.
* **Productive.** Every rule is assumed productive where the rows must be proper at every rule: at a
  rule with no finite derivation `Z^{(α)} = 0` and the rows are not defined there.

## Scope

Orders outside `[0, 1]`, the mask case of a law with zero entries, the uniqueness of the share
vector that prices to `Q_α` and its read-off are not treated here. The exact
profiles need not form a convex set
(`PricedGrammars/Witness/CountableExactProfilesConvexityWitness.lean`).

## Tags

countable skeleton, geometric mixture, two-law powered sum, named law, expected charge,
finite expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The mixture weights** `ω_α(p) = P(p|R)^α·Q(p|R)^{1−α}` of two row functions at an order
`α`. -/
def geometricMixtureWeights (P Q : ∀ R, G.Production R → ℝ≥0∞) (α : ℝ) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => P R p ^ α * Q R p ^ (1 - α)

/-- **The two-law powered sums** `Z^{(α)}(R) = Σ_τ P(τ)^α·Q(τ)^{1−α}` over the finite derivations
from `R`, `P(τ)` the mass of `τ`. -/
def twoLawPoweredSum (P Q : ∀ R, G.Production R → ℝ≥0∞) (α : ℝ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, G.derivMass P τ ^ α * G.derivMass Q τ ^ (1 - α)

/-- **The geometric mixture** from `R`: the mass `μ_α(τ) = P(τ)^α·Q(τ)^{1−α} / Z^{(α)}(R)` of a
finite derivation from `R`. A law named by a formula on whole derivations. The quotient is in
`[0, ∞]`: `0/0` and `a/∞` read `0`. -/
def geometricMixtureLaw (P Q : ∀ R, G.Production R → ℝ≥0∞) (α : ℝ) (R : V)
    (τ : G.Derivation R) : ℝ≥0∞ :=
  G.derivMass P τ ^ α * G.derivMass Q τ ^ (1 - α) / G.twoLawPoweredSum P Q α R

/-- **The rows of the geometric mixture**
`Q_α(p|R) = ω_α(p)·Π_S Z^{(α)}(S)^{c_p(S)} / Z^{(α)}(R)`: the named law of the mixture weights.
The quotient is in `[0, ∞]`: `0/0` and `a/∞` read `0`. -/
def geometricMixtureRows (P Q : ∀ R, G.Production R → ℝ≥0∞) (α : ℝ) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => G.geometricMixtureWeights P Q α R p *
    ((G.mult R p).prod fun S k => G.twoLawPoweredSum P Q α S ^ k) / G.twoLawPoweredSum P Q α R

variable {G}

/-- The mass of a derivation under the mixture weights is `P(τ)^α·Q(τ)^{1−α}`, at an order
`α ∈ [0, 1]`. -/
theorem derivMass_geometricMixtureWeights (P Q : ∀ R, G.Production R → ℝ≥0∞) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {R : V} (τ : G.Derivation R) :
    G.derivMass (G.geometricMixtureWeights P Q α) τ =
      G.derivMass P τ ^ α * G.derivMass Q τ ^ (1 - α) := by
  change G.derivMass (fun R p => P R p ^ α * Q R p ^ (1 - α)) τ = _
  rw [derivMass_mul (fun R p => P R p ^ α), derivMass_rpow P hα0,
    derivMass_rpow Q (sub_nonneg.mpr hα1)]

/-- **The two-law powered sums are the tree total of the mixture weights, at an order
`α ∈ [0, 1]`.** -/
theorem twoLawPoweredSum_eq_extinctionVector (P Q : ∀ R, G.Production R → ℝ≥0∞) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.twoLawPoweredSum P Q α = G.extinctionVector (G.geometricMixtureWeights P Q α) := by
  funext R
  rw [← tsum_derivMass]
  exact tsum_congr fun τ => (derivMass_geometricMixtureWeights P Q hα0 hα1 τ).symm

/-- **The rows of the geometric mixture are the named-law rows of the mixture weights, at an order
`α ∈ [0, 1]`.** -/
theorem geometricMixtureRows_eq (P Q : ∀ R, G.Production R → ℝ≥0∞) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    G.geometricMixtureRows P Q α = G.extinctionDualRows (G.geometricMixtureWeights P Q α) := by
  funext R p
  rw [geometricMixtureRows, extinctionDualRows_apply,
    twoLawPoweredSum_eq_extinctionVector P Q hα0 hα1]

/-- **The two-law powered sums are at most one** for two laws, at every rule and every order in
`[0, 1]`: the derivation-wise weighted mean inequality `P(τ)^α·Q(τ)^{1−α} ≤ αP(τ) + (1−α)Q(τ)`,
summed. -/
theorem twoLawPoweredSum_le_one (P Q : G.ProperLaw) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (R : V) : G.twoLawPoweredSum P.rows Q.rows α R ≤ 1 := by
  calc G.twoLawPoweredSum P.rows Q.rows α R
      ≤ ∑' τ : G.Derivation R, (ENNReal.ofReal α * G.derivMass P.rows τ +
          ENNReal.ofReal (1 - α) * G.derivMass Q.rows τ) :=
        ENNReal.tsum_le_tsum fun τ => ENNReal.rpow_mul_rpow_one_sub_le _ _ hα0 hα1
    _ = ENNReal.ofReal α * ∑' τ : G.Derivation R, G.derivMass P.rows τ +
          ENNReal.ofReal (1 - α) * ∑' τ : G.Derivation R, G.derivMass Q.rows τ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal α * 1 + ENNReal.ofReal (1 - α) * 1 := by
        gcongr
        · exact tsum_derivMass_le_one P R
        · exact tsum_derivMass_le_one Q R
    _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel,
          ENNReal.ofReal_one]

/-- **The two-law powered sums are positive** for two strictly positive laws at a productive
rule. -/
theorem twoLawPoweredSum_pos {P Q : G.ProperLaw} (hP : IsPositiveLaw P) (hQ : IsPositiveLaw Q)
    (α : ℝ) {R : V} (hR : G.IsProductive R) : 0 < G.twoLawPoweredSum P.rows Q.rows α R := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive hR
  have hpos : ∀ L : G.ProperLaw, IsPositiveLaw L → ∀ r : ℝ, 0 < G.derivMass L.rows τ ^ r :=
    fun L hL r => ENNReal.rpow_pos
      (pos_iff_ne_zero.mpr (derivMass_ne_zero (fun R p => (hL R p).ne') τ))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (derivMass_le_one L τ))
  exact (ENNReal.mul_pos (hpos P hP α).ne' (hpos Q hQ (1 - α)).ne').trans_le (ENNReal.le_tsum τ)

/-- The tree total of the mixture weights of two strictly positive laws on a productive skeleton, at
an order in `[0, 1]`, is nonzero at every rule. -/
theorem extinctionVector_geometricMixtureWeights_ne_zero {P Q : G.ProperLaw}
    (hP : IsPositiveLaw P) (hQ : IsPositiveLaw Q) (hG : G.Productive) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (R : V) :
    G.extinctionVector (G.geometricMixtureWeights P.rows Q.rows α) R ≠ 0 := by
  rw [← twoLawPoweredSum_eq_extinctionVector _ _ hα0 hα1]
  exact (twoLawPoweredSum_pos hP hQ α (hG R)).ne'

/-- The tree total of the mixture weights of two proper laws, at an order in `[0, 1]`, is finite at
every rule. -/
theorem extinctionVector_geometricMixtureWeights_ne_top (P Q : G.ProperLaw) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (R : V) :
    G.extinctionVector (G.geometricMixtureWeights P.rows Q.rows α) R ≠ ⊤ := by
  rw [← twoLawPoweredSum_eq_extinctionVector _ _ hα0 hα1]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (twoLawPoweredSum_le_one P Q hα0 hα1 R)

/-- **The rows of the geometric mixture are proper**: for two strictly positive laws on a productive
skeleton at an order in `[0, 1]` they sum to one at every rule. -/
theorem tsum_geometricMixtureRows {P Q : G.ProperLaw} (hP : IsPositiveLaw P)
    (hQ : IsPositiveLaw Q) (hG : G.Productive) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (R : V) :
    ∑' p, G.geometricMixtureRows P.rows Q.rows α R p = 1 := by
  rw [geometricMixtureRows_eq _ _ hα0 hα1]
  exact tsum_extinctionDualRows
    (extinctionVector_geometricMixtureWeights_ne_zero hP hQ hG hα0 hα1 R)
    (extinctionVector_geometricMixtureWeights_ne_top P Q hα0 hα1 R)

/-- **The rows of the geometric mixture are strictly positive** for two strictly positive laws on a
productive skeleton, at an order in `[0, 1]`. -/
theorem geometricMixtureRows_pos {P Q : G.ProperLaw} (hP : IsPositiveLaw P)
    (hQ : IsPositiveLaw Q) (hG : G.Productive) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (R : V)
    (p : G.Production R) : 0 < G.geometricMixtureRows P.rows Q.rows α R p := by
  have h := isPositiveLaw_namedLaw (G.geometricMixtureWeights P.rows Q.rows α)
    (extinctionVector_geometricMixtureWeights_ne_zero hP hQ hG hα0 hα1)
    (extinctionVector_geometricMixtureWeights_ne_top P Q hα0 hα1)
    (fun R p => (ENNReal.mul_pos
      (ENNReal.rpow_pos (hP R p) (PMF.apply_ne_top _ _)).ne'
      (ENNReal.rpow_pos (hQ R p) (PMF.apply_ne_top _ _)).ne').ne') R p
  rwa [geometricMixtureRows_eq _ _ hα0 hα1]

/-- **The law the rows generate is the geometric mixture**: for two strictly positive laws on a
productive skeleton, at an order `α ∈ [0, 1]`, the mass of every finite derivation `τ` from `R`
under `Q_α` is `μ_α(τ) = P(τ)^α·Q(τ)^{1−α} / Z^{(α)}(R)`. -/
theorem derivMass_geometricMixtureRows {P Q : G.ProperLaw} (hP : IsPositiveLaw P)
    (hQ : IsPositiveLaw Q) (hG : G.Productive) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {R : V}
    (τ : G.Derivation R) :
    G.derivMass (G.geometricMixtureRows P.rows Q.rows α) τ =
      G.geometricMixtureLaw P.rows Q.rows α R τ := by
  rw [geometricMixtureRows_eq _ _ hα0 hα1, derivMass_extinctionDualRows _
    (extinctionVector_geometricMixtureWeights_ne_zero hP hQ hG hα0 hα1)
    (extinctionVector_geometricMixtureWeights_ne_top P Q hα0 hα1),
    derivMass_geometricMixtureWeights _ _ hα0 hα1,
    ← twoLawPoweredSum_eq_extinctionVector _ _ hα0 hα1, geometricMixtureLaw]

/-- **The law the rows of the geometric mixture generate finishes** from every rule, for two
strictly positive laws on a productive skeleton, at an order in `[0, 1]`. -/
theorem isFinishing_geometricMixtureRows {P Q : G.ProperLaw} (hP : IsPositiveLaw P)
    (hQ : IsPositiveLaw Q) (hG : G.Productive) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.IsFinishing (G.geometricMixtureRows P.rows Q.rows α) := by
  rw [geometricMixtureRows_eq _ _ hα0 hα1]
  exact isFinishing_extinctionDualRows _
    (extinctionVector_geometricMixtureWeights_ne_zero hP hQ hG hα0 hα1)
    (extinctionVector_geometricMixtureWeights_ne_top P Q hα0 hα1)

/-- **The expected charge of the geometric mixture**:
`𝔼_{μ_α}[Γ] ≤ (α·𝔼_P[Γ] + (1 − α)·𝔼_Q[Γ]) / Z^{(α)}(R)`, each expectation a series over the
finite derivations from `R`; any row functions, any charge, every order in `[0, 1]`. -/
theorem tsum_geometricMixtureLaw_mul_accumulatedCharge_le (γ : ∀ R, G.Production R → ℝ≥0)
    (P Q : ∀ R, G.Production R → ℝ≥0∞) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (R : V) :
    ∑' τ : G.Derivation R, G.geometricMixtureLaw P Q α R τ * τ.accumulatedCharge γ ≤
      (ENNReal.ofReal α * ∑' τ : G.Derivation R, G.derivMass P τ * τ.accumulatedCharge γ +
        ENNReal.ofReal (1 - α) * ∑' τ : G.Derivation R, G.derivMass Q τ * τ.accumulatedCharge γ) /
        G.twoLawPoweredSum P Q α R := by
  simp_rw [geometricMixtureLaw, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  calc G.derivMass P τ ^ α * G.derivMass Q τ ^ (1 - α) * (G.twoLawPoweredSum P Q α R)⁻¹ *
        τ.accumulatedCharge γ
      = G.derivMass P τ ^ α * G.derivMass Q τ ^ (1 - α) * τ.accumulatedCharge γ *
          (G.twoLawPoweredSum P Q α R)⁻¹ := by ring
    _ ≤ (ENNReal.ofReal α * G.derivMass P τ + ENNReal.ofReal (1 - α) * G.derivMass Q τ) *
          τ.accumulatedCharge γ * (G.twoLawPoweredSum P Q α R)⁻¹ := by
        gcongr
        exact ENNReal.rpow_mul_rpow_one_sub_le _ _ hα0 hα1
    _ = _ := by ring

/-- **The expected charge of the geometric mixture**: for two strictly positive laws on a
productive skeleton, `Γ̄^γ_{Q_α}(R) ≤ (α·Γ̄^γ_P(R) + (1 − α)·Γ̄^γ_Q(R)) / Z^{(α)}(R)` at every
rule; any charge, every order in `[0, 1]`. -/
theorem expectedCharge_geometricMixtureRows_le (γ : ∀ R, G.Production R → ℝ≥0)
    {P Q : G.ProperLaw} (hP : IsPositiveLaw P) (hQ : IsPositiveLaw Q) (hG : G.Productive)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (R : V) :
    G.expectedCharge γ (G.geometricMixtureRows P.rows Q.rows α) R ≤
      (ENNReal.ofReal α * G.expectedCharge γ P.rows R +
        ENNReal.ofReal (1 - α) * G.expectedCharge γ Q.rows R) /
        G.twoLawPoweredSum P.rows Q.rows α R := by
  have hfin := isFinishing_geometricMixtureRows hP hQ hG hα0 hα1
  have hq : G.extinctionVector (G.geometricMixtureRows P.rows Q.rows α) R = 1 :=
    congrFun hfin R
  have hL : ∀ R, ∑' p, G.geometricMixtureRows P.rows Q.rows α R p = 1 :=
    tsum_geometricMixtureRows hP hQ hG hα0 hα1
  let L : G.ProperLaw := ⟨fun R => ⟨G.geometricMixtureRows P.rows Q.rows α R,
    ENNReal.summable.hasSum_iff.mpr (hL R)⟩⟩
  have hLrows : L.rows = G.geometricMixtureRows P.rows Q.rows α := rfl
  rw [← hLrows] at hq ⊢
  rw [← tsum_derivMass_mul_accumulatedCharge_eq γ L hq, hLrows]
  simp_rw [derivMass_geometricMixtureRows hP hQ hG hα0 hα1]
  refine (tsum_geometricMixtureLaw_mul_accumulatedCharge_le γ _ _ hα0 hα1 R).trans ?_
  gcongr
  · exact tsum_derivMass_mul_accumulatedCharge_le γ (extinctionVector_le_one P) R
  · exact tsum_derivMass_mul_accumulatedCharge_le γ (extinctionVector_le_one Q) R

/-- **The laws of finite expected charge are closed under geometric mixture**: on a productive
skeleton, for two strictly positive laws of finite expected charge and an order in `[0, 1]`, the
rows `Q_α` form a strictly positive law of finite expected charge (`Q_α ∈ Lfc_γ`); any charge. -/
theorem exists_mem_lawsOfFiniteExpectedCharge_geometricMixtureRows
    (γ : ∀ R, G.Production R → ℝ≥0) (hG : G.Productive) {P Q : G.ProperLaw}
    (hP : P ∈ G.lawsOfFiniteExpectedCharge γ) (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ L ∈ G.lawsOfFiniteExpectedCharge γ, L.rows = G.geometricMixtureRows P.rows Q.rows α := by
  have hL : ∀ R, ∑' p, G.geometricMixtureRows P.rows Q.rows α R p = 1 :=
    tsum_geometricMixtureRows hP.1 hQ.1 hG hα0 hα1
  refine ⟨⟨fun R => ⟨G.geometricMixtureRows P.rows Q.rows α R,
    ENNReal.summable.hasSum_iff.mpr (hL R)⟩⟩, ⟨fun R p => ?_, fun R => ?_⟩, rfl⟩
  · exact geometricMixtureRows_pos hP.1 hQ.1 hG hα0 hα1 R p
  · refine ne_top_of_le_ne_top ?_ (expectedCharge_geometricMixtureRows_le γ hP.1 hQ.1 hG
      hα0 hα1 R)
    refine ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
      (twoLawPoweredSum_pos hP.1 hQ.1 α (hG R)).ne'
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hP.2 R)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQ.2 R)

end CountableSkeleton

end PricedGrammars

end

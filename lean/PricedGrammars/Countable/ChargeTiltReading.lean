/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.Countable.ChargeTiltBeyondOne
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Analysis.ENNRealSeriesLimit
import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.NamedLaw

/-!
# The charge-tilted reading

For a law `Q`, a charge `γ` and `x ∈ [0, ∞]`, the charge transform `L_x(R) = Σ_τ Q(τ)·x^{Γ(τ)}`
(`CountableSkeleton.chargeTransform`, over the finite derivations) is the tree total of the charge
table `Q(p|R)·x^{γ(p)}`, and the charge tilt
`Q^{(x)}(p|R) = Q(p|R)·x^{γ(p)}·Π_S L_x(S)^{c_p(S)}/L_x(R)` (`CountableSkeleton.chargeTiltRows`) is
the named law of that table. This module reads the tilt; at a strictly positive law on a productive
skeleton and `0 < x < 1`, `L_x` is the least solution in `[0, 1]^V` and is positive; the tilted law
is proper, strictly positive, finishes, and has expected charge at most `1/(e·(−ln x)·L_x(R))`, so
it lies in `Lfc_γ`; as `x ↑ 1`, `L_x → q` and the expected charge of the tilt tends to that of the
conditioned law; every rule is in exactly one of the classes FC, IC, SV. At `x = 1` the tilt is the
conditioned law `Q_fin`; tilts compose (`(Q^{(x)})^{(y)} = Q^{(xy)}`), so `Q` and `Q_fin` have the
same tilts, the tilt at `1/x` undoes the tilt at `x` up to conditioning, and the tilted chart is
injective on the laws that finish; no ratio of sums over the finite derivations separates `Q` from
`Q_fin`, while `q` recovers `Q` from `Q_fin`.

## Main results

* `CountableSkeleton.isLeast_chargeTransform` — a law, `x ≤ 1`: `L_x` is the least solution in
  `[0, 1]^V` of the tree system of the charge table.
* `CountableSkeleton.chargeTransform_pos` — productive skeleton, rows with no zero entry,
  `x ≠ 0`: `L_x > 0`.
* `CountableSkeleton.derivMass_chargeTiltRows`, `CountableSkeleton.isFinishing_chargeTiltRows`,
  `CountableSkeleton.expectedCharge_chargeTiltRows` — where `L_x` is positive and finite at
  every rule: the masses of the tilt telescope to `Q(τ)x^{Γ(τ)}/L_x(R)`, the tilt finishes, and its
  expected charge is `Σ_τ Q(τ)x^{Γ(τ)}Γ(τ)/L_x(R)`.
* `CountableSkeleton.ProperLaw.isPositiveLaw_chargeTiltLawOfNeTop` — a strictly positive law,
  `x ≠ 0`: the tilted law is strictly positive.
* `CountableSkeleton.expectedCharge_chargeTiltRows_le` — a law, `0 < x < 1`, `L_x ≠ 0` at
  every rule: the expected charge of the tilt from `R` is at most `1/(e·(−ln x)·L_x(R))`;
  `CountableSkeleton.ProperLaw.chargeTiltLawOfNeTop_mem_lawsOfFiniteExpectedCharge` — so the
  tilted law of a strictly positive law lies in `Lfc_γ`.
* `CountableSkeleton.tendsto_chargeTransform_extinctionVector` — any rows: `L_x → q` as `x ↑ 1`;
  `CountableSkeleton.tendsto_expectedCharge_chargeTiltRows` — productive, strictly positive
  law: `𝔼_{Q^{(x)}}[Γ] → 𝔼_{Q_fin}[Γ]` in `[0, ∞]`;
  `CountableSkeleton.tendsto_one_sub_chargeTransform_div` — a law, a rule with `q = 1`:
  `(1 − L_x)/(−ln x) → Σ_τ Q(τ)Γ(τ)`, the expected charge.
* `CountableSkeleton.exactlyOne_finiteChargeFinishing_infiniteChargeFinishing_surviving` — a law:
  every rule is in exactly one of FC, IC, SV (that under a charge floor FC is finite expected
  charge is read in `PricedGrammars/Countable/ChargeTiltClasses.lean`).
* `CountableSkeleton.chargeTransform_one`, `CountableSkeleton.chargeTiltRows_one` — at `x = 1`,
  `L_1 = q` and `Q^{(1)} = Q_fin`; any rows.
* `CountableSkeleton.chargeTransform_chargeTiltRows`,
  `CountableSkeleton.chargeTiltRows_chargeTiltRows` — where the transforms are positive and
  finite: `L_y` of the tilt at `x` is `L_{xy}/L_x`, and
  `(Q^{(x)})^{(y)} = Q^{(xy)}`.
* `CountableSkeleton.chargeTiltRows_extinctionDualRows` — `(Q_fin)^{(x)} = Q^{(x)}`;
  `CountableSkeleton.chargeTiltRows_chargeTiltRows_inv` — `(Q^{(x)})^{(1/x)} = Q_fin`;
  `CountableSkeleton.ProperLaw.eq_of_chargeTiltRows_eq` — the tilted chart is injective on the laws
  that finish; `CountableSkeleton.tsum_derivMass_extinctionDualRows_mul_div` — no ratio of sums over
  the finite derivations separates `Q` from `Q_fin`;
  `CountableSkeleton.rows_eq_extinctionDualRows_mul_div` — `q` recovers `Q` from `Q_fin`
  (hypotheses: `q` and, where named, `L_x` positive and finite at every rule, and for the inverse
  tilt and the injectivity `0 < x < ∞`).

## Modeling decisions

* **Sums over finite derivations.** `L_x` and the expected charge `Σ_τ Q(τ)Γ(τ)` of the classes are
  sums over the finite derivations in `[0, ∞]`; no law on infinite derivations is used. The expected
  charge of a law that finishes is the kernel expected charge (`CountableSkeleton.expectedCharge`).
* **`x ∈ [0, ∞]`**, with `0 < x < 1` where the tilt is read; the composition reads `L` at `xy` and
  carries its positivity and finiteness there.
* **Readings, not operations.** The tilted rows and the conditioned rows are read from `Q`; nothing
  here installs them.

## Scope

* As `x ↑ 1` the limits are stated, not the monotonicity of the paths; nor are the readings of IC on
  a finite skeleton, in class T and at the cells, nor the path divergence (PD) form of FC. Pricing
  at the tilted rows taken as shares is read on one witness grammar
  (`PricedGrammars.CountableSkeleton.TiltedPricingWitness`).
* Finiteness of the tilt's expected charge is the bound above; that the chart reads the tilted law
  off exactly under a charge floor is the chart's theorem at `Lfc_γ`
  (`CountableSkeleton.chart_chartInv`), read through membership.

## Tags

countable skeleton, charge tilt, Esscher tilt, Laplace transform, conditioned law, finishing
classes, Doob transform
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The charge transform as a least solution, and its positivity -/

/-- **The charge transform is the least solution in `[0, 1]^V`** of the tree system of the charge
table `Q(p|R)·x^{γ(p)}`, for a law and `x ≤ 1`. -/
theorem isLeast_chargeTransform (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {x : ℝ≥0∞}
    (hx : x ≤ 1) :
    IsLeast {s | s ≤ 1 ∧ G.generatingMap (fun R p => Q.rows R p * x ^ (γ R p : ℝ)) s = s}
      (G.chargeTransform γ Q.rows x) := by
  refine ⟨⟨(chargeTransform_le_extinctionVector γ Q.rows hx).trans (extinctionVector_le_one Q),
    ?_⟩, fun s hs => ?_⟩
  · rw [chargeTransform_eq_extinctionVector]
    exact generatingMap_extinctionVector _
  · rw [chargeTransform_eq_extinctionVector]
    exact extinctionVector_le_of_generatingMap_le hs.2.le

/-- **The charge transform is positive** on a productive skeleton, at rows with no zero entry and
any `x ≠ 0`. -/
theorem chargeTransform_pos (γ : ∀ R, G.Production R → ℝ≥0) {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hG : G.Productive) (hQ : ∀ R p, Q R p ≠ 0) {x : ℝ≥0∞} (hx : x ≠ 0) (R : V) :
    0 < G.chargeTransform γ Q x R := by
  rw [chargeTransform_eq_extinctionVector]
  exact extinctionVector_pos (fun R p => mul_ne_zero (hQ R p)
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hx) NNReal.zero_le_coe).ne') (hG R)

/-! ### The tilted law: proper, strictly positive, finishing -/

/-- **The masses of the charge tilt telescope**: where `L_x` is positive and finite at every
rule, the mass of a finite derivation `τ` from `R` under the charge tilt is
`Q(τ)·x^{Γ(τ)}/L_x(R)`. -/
theorem derivMass_chargeTiltRows (γ : ∀ R, G.Production R → ℝ≥0) {Q : ∀ R, G.Production R → ℝ≥0∞}
    {x : ℝ≥0∞} (h0 : ∀ R, G.chargeTransform γ Q x R ≠ 0)
    (htop : ∀ R, G.chargeTransform γ Q x R ≠ ⊤) {R : V} (τ : G.Derivation R) :
    G.derivMass (G.chargeTiltRows γ Q x) τ =
      G.derivMass Q τ * x ^ (τ.accumulatedCharge γ).toReal / G.chargeTransform γ Q x R := by
  rw [chargeTransform_eq_extinctionVector] at h0 htop ⊢
  rw [chargeTiltRows_eq_extinctionDualRows, derivMass_extinctionDualRows _ h0 htop,
    derivMass_chargeTable]

/-- **The charge tilt finishes** from every rule where `L_x` is positive and finite at every
rule. -/
theorem isFinishing_chargeTiltRows (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {x : ℝ≥0∞} (h0 : ∀ R, G.chargeTransform γ Q x R ≠ 0)
    (htop : ∀ R, G.chargeTransform γ Q x R ≠ ⊤) : G.IsFinishing (G.chargeTiltRows γ Q x) := by
  rw [chargeTransform_eq_extinctionVector] at h0 htop
  rw [chargeTiltRows_eq_extinctionDualRows]
  exact isFinishing_extinctionDualRows _ h0 htop

/-- **The charge tilt of a strictly positive law is strictly positive** at `x ≠ 0`, where `L_x` is
positive and finite at every rule. -/
theorem ProperLaw.isPositiveLaw_chargeTiltLawOfNeTop (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {x : ℝ≥0∞} (hx : x ≠ 0)
    (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (htop : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤) :
    IsPositiveLaw (Q.chargeTiltLawOfNeTop γ x h0 htop) := by
  intro R p
  change 0 < G.chargeTiltRows γ Q.rows x R p
  rw [chargeTiltRows_apply, Finsupp.prod]
  refine ENNReal.div_pos_iff.mpr ⟨mul_ne_zero (mul_ne_zero (hQ R p).ne'
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hx) NNReal.zero_le_coe).ne') ?_, htop R⟩
  exact Finset.prod_ne_zero_iff.mpr fun S _ => pow_ne_zero _ (h0 S).ne'

/-! ### The expected charge of the tilted law -/

/-- **The expected charge of the charge tilt** where `L_x` is positive and finite at every rule:
`Σ_τ Q(τ)·x^{Γ(τ)}·Γ(τ)/L_x(R)` over the finite derivations from `R`. -/
theorem expectedCharge_chargeTiltRows (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {x : ℝ≥0∞} (h0 : ∀ R, G.chargeTransform γ Q x R ≠ 0)
    (htop : ∀ R, G.chargeTransform γ Q x R ≠ ⊤) (R : V) :
    G.expectedCharge γ (G.chargeTiltRows γ Q x) R =
      (∑' τ : G.Derivation R, G.derivMass Q τ * x ^ (τ.accumulatedCharge γ).toReal *
        τ.accumulatedCharge γ) / G.chargeTransform γ Q x R := by
  rw [chargeTransform_eq_extinctionVector] at h0 htop ⊢
  rw [chargeTiltRows_eq_extinctionDualRows, expectedCharge_extinctionDualRows γ _ h0 htop]
  simp_rw [derivMass_chargeTable]

/-- **The expected charge bound of the charge tilt**: for a law, `0 < x < 1` and `L_x` positive
at every rule, the expected charge of the charge tilt from `R` is at most
`1/(e·(−ln x)·L_x(R))`. -/
theorem expectedCharge_chargeTiltRows_le (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {x : ℝ≥0∞} (hx0 : 0 < x) (hx1 : x < 1) (h0 : ∀ R, G.chargeTransform γ Q.rows x R ≠ 0)
    (R : V) :
    G.expectedCharge γ (G.chargeTiltRows γ Q.rows x) R ≤
      ENNReal.ofReal (1 / (Real.exp 1 * -Real.log x.toReal)) / G.chargeTransform γ Q.rows x R := by
  have hbd : ∀ c : ℝ≥0∞, c ≠ ⊤ →
      x ^ c.toReal * c ≤ ENNReal.ofReal (1 / (Real.exp 1 * -Real.log x.toReal)) := by
    intro c hc
    have hxt : x ≠ ⊤ := (hx1.trans ENNReal.one_lt_top).ne
    have hx0' : 0 < x.toReal := ENNReal.toReal_pos hx0.ne' hxt
    have hx1' : x.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx1
    set t := -Real.log x.toReal with ht
    have htpos : 0 < t := by
      rw [ht, neg_pos]
      exact Real.log_neg hx0' hx1'
    set c' := c.toReal with hc'
    have hc'0 : 0 ≤ c' := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hxt, ENNReal.ofReal_rpow_of_pos hx0', ← ENNReal.ofReal_toReal hc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0'.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_def_of_pos hx0', ← hc']
    have hexp : Real.log x.toReal * c' = -(t * c') := by rw [ht]; ring
    rw [hexp]
    have key : t * c' ≤ Real.exp (t * c' - 1) := by
      have := Real.add_one_le_exp (t * c' - 1)
      linarith
    rw [Real.exp_sub] at key
    have he : 0 < Real.exp (t * c') := Real.exp_pos _
    rw [Real.exp_neg, div_eq_mul_inv, one_mul, mul_inv, inv_mul_le_iff₀ he]
    calc c' = t * c' / t := by field_simp
      _ ≤ Real.exp (t * c') / Real.exp 1 / t := by gcongr
      _ = Real.exp (t * c') * ((Real.exp 1)⁻¹ * t⁻¹) := by ring
  rw [expectedCharge_chargeTiltRows γ h0 (chargeTransform_ne_top_of_le_one γ Q hx1.le) R]
  refine ENNReal.div_le_div_right ?_ _
  calc ∑' τ : G.Derivation R, G.derivMass Q.rows τ * x ^ (τ.accumulatedCharge γ).toReal *
        τ.accumulatedCharge γ
      ≤ ∑' τ : G.Derivation R, G.derivMass Q.rows τ *
          ENNReal.ofReal (1 / (Real.exp 1 * -Real.log x.toReal)) :=
        ENNReal.tsum_le_tsum fun τ => by
          rw [mul_assoc]
          exact mul_le_mul' le_rfl (hbd _ (Derivation.accumulatedCharge_ne_top γ τ))
    _ ≤ ENNReal.ofReal (1 / (Real.exp 1 * -Real.log x.toReal)) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (tsum_derivMass_le_one Q R)

/-- **The charge tilt of a strictly positive law lies in `Lfc_γ`**: at `0 < x < 1` with `L_x`
positive at every rule, it is strictly positive and of finite expected charge (so under a charge
floor the chart reads it off exactly, `CountableSkeleton.chart_chartInv`). -/
theorem ProperLaw.chargeTiltLawOfNeTop_mem_lawsOfFiniteExpectedCharge
    (γ : ∀ R, G.Production R → ℝ≥0) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {x : ℝ≥0∞}
    (hx0 : 0 < x) (hx1 : x < 1) (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (htop : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤) :
    Q.chargeTiltLawOfNeTop γ x h0 htop ∈ G.lawsOfFiniteExpectedCharge γ :=
  ⟨Q.isPositiveLaw_chargeTiltLawOfNeTop γ hQ hx0.ne' h0 htop, fun R =>
    ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top (h0 R).ne')
      (expectedCharge_chargeTiltRows_le γ Q hx0 hx1 (fun R => (h0 R).ne') R)⟩

/-! ### Composing tilts; the end of the tilt at `x = 1` -/

/-- **The charge transform of a charge tilt**: where `L_x` is positive and finite at every rule,
`L_y` of the charge tilt at `x` is `L_{xy}/L_x`. -/
theorem chargeTransform_chargeTiltRows (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {x : ℝ≥0∞} (h0 : ∀ R, G.chargeTransform γ Q x R ≠ 0)
    (htop : ∀ R, G.chargeTransform γ Q x R ≠ ⊤) (y : ℝ≥0∞) (R : V) :
    G.chargeTransform γ (G.chargeTiltRows γ Q x) y R =
      G.chargeTransform γ Q (x * y) R / G.chargeTransform γ Q x R := by
  rw [chargeTransform_apply, chargeTransform_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  rw [derivMass_chargeTiltRows γ h0 htop, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    div_eq_mul_inv]
  ring

/-- **Tilts compose**: where `L_x` and `L_{xy}` are positive and finite at every rule, the charge
tilt at `y` of the charge tilt at `x` is the charge tilt at `xy`. -/
theorem chargeTiltRows_chargeTiltRows (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {x y : ℝ≥0∞} (h0 : ∀ R, G.chargeTransform γ Q x R ≠ 0)
    (htop : ∀ R, G.chargeTransform γ Q x R ≠ ⊤)
    (h0' : ∀ R, G.chargeTransform γ Q (x * y) R ≠ 0)
    (htop' : ∀ R, G.chargeTransform γ Q (x * y) R ≠ ⊤) :
    G.chargeTiltRows γ (G.chargeTiltRows γ Q x) y = G.chargeTiltRows γ Q (x * y) := by
  funext R p
  set L := G.chargeTransform γ Q x with hL
  set L' := G.chargeTransform γ Q (x * y) with hL'
  have hM : G.chargeTransform γ (G.chargeTiltRows γ Q x) y = fun S => L' S / L S :=
    funext fun S => chargeTransform_chargeTiltRows γ h0 htop y S
  have hdiv : ((G.mult R p).prod fun S k => (L' S / L S) ^ k) =
      ((G.mult R p).prod fun S k => L' S ^ k) / (G.mult R p).prod fun S k => L S ^ k := by
    simp only [Finsupp.prod, div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib]
    rw [ENNReal.prod_inv_distrib fun S _ T _ _ => Or.inl (pow_ne_zero _ (h0 S))]
    simp only [ENNReal.inv_pow]
  rw [chargeTiltRows_apply, hM, chargeTiltRows_apply, chargeTiltRows_apply, hdiv,
    ENNReal.mul_rpow_of_nonneg _ _ NNReal.zero_le_coe]
  set PL := (G.mult R p).prod fun S k => L S ^ k
  set PL' := (G.mult R p).prod fun S k => L' S ^ k
  have hPL0 : PL ≠ 0 := Finset.prod_ne_zero_iff.mpr fun S _ => pow_ne_zero _ (h0 S)
  have hPLtop : PL ≠ ⊤ := ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (htop S)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (h0' R)) (Or.inl (htop' R)), inv_inv]
  calc Q R p * x ^ (γ R p : ℝ) * PL * (L R)⁻¹ * y ^ (γ R p : ℝ) * (PL' * PL⁻¹) *
        ((L' R)⁻¹ * L R)
      = Q R p * (x ^ (γ R p : ℝ) * y ^ (γ R p : ℝ)) * PL' * (L' R)⁻¹ * (PL * PL⁻¹) *
          ((L R)⁻¹ * L R) := by ring
    _ = _ := by
        rw [ENNReal.mul_inv_cancel hPL0 hPLtop, ENNReal.inv_mul_cancel (h0 R) (htop R), mul_one,
          mul_one]

/-- **At `x = 1` the charge transform is the tree total.** -/
theorem chargeTransform_one (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.chargeTransform γ Q 1 = G.extinctionVector Q := by
  rw [chargeTransform_eq_extinctionVector]
  simp only [ENNReal.one_rpow, mul_one]

/-- **At `x = 1` the charge tilt is the conditioned rows** `Q_fin`. -/
theorem chargeTiltRows_one (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.chargeTiltRows γ Q 1 = G.extinctionDualRows Q := by
  rw [chargeTiltRows_eq_extinctionDualRows]
  simp only [ENNReal.one_rpow, mul_one]

/-- **The tilted chart identifies `Q` with `Q_fin`**: where `q` and `L_x` are positive and finite
at every rule, `(Q_fin)^{(x)} = Q^{(x)}`. -/
theorem chargeTiltRows_extinctionDualRows (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hq0 : ∀ R, G.extinctionVector Q R ≠ 0)
    (hqtop : ∀ R, G.extinctionVector Q R ≠ ⊤) {x : ℝ≥0∞}
    (h0 : ∀ R, G.chargeTransform γ Q x R ≠ 0) (htop : ∀ R, G.chargeTransform γ Q x R ≠ ⊤) :
    G.chargeTiltRows γ (G.extinctionDualRows Q) x = G.chargeTiltRows γ Q x := by
  have h := chargeTiltRows_chargeTiltRows γ (Q := Q) (x := 1) (y := x)
    (by rwa [chargeTransform_one]) (by rwa [chargeTransform_one]) (by rwa [one_mul])
    (by rwa [one_mul])
  rwa [chargeTiltRows_one, one_mul] at h

/-- **The inverse tilt**: where `q` and `L_x` are positive and finite at every rule and
`x ∈ (0, ∞)`, the charge tilt at `1/x` of the charge tilt at `x` is `Q_fin`. -/
theorem chargeTiltRows_chargeTiltRows_inv (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hq0 : ∀ R, G.extinctionVector Q R ≠ 0)
    (hqtop : ∀ R, G.extinctionVector Q R ≠ ⊤) {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxtop : x ≠ ⊤)
    (h0 : ∀ R, G.chargeTransform γ Q x R ≠ 0) (htop : ∀ R, G.chargeTransform γ Q x R ≠ ⊤) :
    G.chargeTiltRows γ (G.chargeTiltRows γ Q x) x⁻¹ = G.extinctionDualRows Q := by
  have hx : x * x⁻¹ = 1 := ENNReal.mul_inv_cancel hx0 hxtop
  rw [chargeTiltRows_chargeTiltRows γ h0 htop (by rwa [hx, chargeTransform_one])
    (by rwa [hx, chargeTransform_one]), hx, chargeTiltRows_one]

/-- For a law that finishes the conditioned rows are its rows. -/
theorem extinctionDualRows_of_isFinishing {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hQ : G.IsFinishing Q) : G.extinctionDualRows Q = Q := by
  funext R p
  rw [extinctionDualRows_apply, hQ]
  simp [Finsupp.prod]

/-- **The tilted chart is injective on the laws that finish**: two laws that finish, with `L_x`
positive and finite at every rule for both and `x ∈ (0, ∞)`, with equal charge tilts at `x`, are
equal. -/
theorem ProperLaw.eq_of_chargeTiltRows_eq (γ : ∀ R, G.Production R → ℝ≥0) {Q Q' : G.ProperLaw}
    (hQ : G.IsFinishing Q.rows) (hQ' : G.IsFinishing Q'.rows) {x : ℝ≥0∞} (hx0 : x ≠ 0)
    (hxtop : x ≠ ⊤) (h0 : ∀ R, G.chargeTransform γ Q.rows x R ≠ 0)
    (htop : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤)
    (h0' : ∀ R, G.chargeTransform γ Q'.rows x R ≠ 0)
    (htop' : ∀ R, G.chargeTransform γ Q'.rows x R ≠ ⊤)
    (h : G.chargeTiltRows γ Q.rows x = G.chargeTiltRows γ Q'.rows x) : Q = Q' := by
  have hq : ∀ R, G.extinctionVector Q.rows R = 1 := fun R => congrFun hQ R
  have hq' : ∀ R, G.extinctionVector Q'.rows R = 1 := fun R => congrFun hQ' R
  refine ProperLaw.rows_injective ?_
  rw [← extinctionDualRows_of_isFinishing hQ, ← extinctionDualRows_of_isFinishing hQ',
    ← chargeTiltRows_chargeTiltRows_inv γ (fun R => by simp [hq]) (fun R => by simp [hq]) hx0
      hxtop h0 htop,
    ← chargeTiltRows_chargeTiltRows_inv γ (fun R => by simp [hq']) (fun R => by simp [hq'])
      hx0 hxtop h0' htop', h]

/-- **With `q` added the reading is injective**: `Q(p|R) = Q_fin(p|R)·q(R)/Π_S q(S)^{c_p(S)}`
where `q` is positive and finite at every rule. -/
theorem rows_eq_extinctionDualRows_mul_div {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hq0 : ∀ R, G.extinctionVector Q R ≠ 0) (hqtop : ∀ R, G.extinctionVector Q R ≠ ⊤) (R : V)
    (p : G.Production R) :
    Q R p = G.extinctionDualRows Q R p * G.extinctionVector Q R /
      (G.mult R p).prod fun S k => G.extinctionVector Q S ^ k := by
  set P := (G.mult R p).prod fun S k => G.extinctionVector Q S ^ k
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun S _ => pow_ne_zero _ (hq0 S)
  have hPtop : P ≠ ⊤ := ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (hqtop S)
  rw [extinctionDualRows_apply]
  simp only [div_eq_mul_inv]
  calc Q R p = Q R p * (P * P⁻¹) * ((G.extinctionVector Q R)⁻¹ * G.extinctionVector Q R) := by
        rw [ENNReal.mul_inv_cancel hP0 hPtop, ENNReal.inv_mul_cancel (hq0 R) (hqtop R), mul_one,
          mul_one]
    _ = _ := by ring

/-- **No reading through the finite derivations separates `Q` from `Q_fin`**: where `q` is
positive and finite at every rule, for any two functions `f`, `g` of the finite derivations from
`R`, the ratio `Σ_τ Q(τ)f(τ) / Σ_τ Q(τ)g(τ)` is the same under `Q` and under `Q_fin`. -/
theorem tsum_derivMass_extinctionDualRows_mul_div {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hq0 : ∀ R, G.extinctionVector Q R ≠ 0) (hqtop : ∀ R, G.extinctionVector Q R ≠ ⊤) {R : V}
    (f g : G.Derivation R → ℝ≥0∞) :
    (∑' τ, G.derivMass (G.extinctionDualRows Q) τ * f τ) /
        ∑' τ, G.derivMass (G.extinctionDualRows Q) τ * g τ =
      (∑' τ, G.derivMass Q τ * f τ) / ∑' τ, G.derivMass Q τ * g τ := by
  have hsum : ∀ h : G.Derivation R → ℝ≥0∞, ∑' τ, G.derivMass (G.extinctionDualRows Q) τ * h τ =
      (∑' τ, G.derivMass Q τ * h τ) * (G.extinctionVector Q R)⁻¹ := fun h => by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun τ => ?_
    rw [derivMass_extinctionDualRows Q hq0 hqtop, div_eq_mul_inv]
    ring
  rw [hsum, hsum, ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 (hqtop R))
    (ENNReal.inv_ne_top.2 (hq0 R))]

/-! ### As `x ↑ 1`: the three classes -/

/-- A sum `Σ_τ w(τ)·x^{Γ(τ)}` over the finite derivations tends to `Σ_τ w(τ)` as `x ↑ 1`. -/
theorem tendsto_tsum_mul_rpow_accumulatedCharge (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (w : G.Derivation R → ℝ≥0∞) :
    Tendsto (fun x : ℝ≥0∞ => ∑' τ, w τ * x ^ (τ.accumulatedCharge γ).toReal) (𝓝[<] 1)
      (𝓝 (∑' τ, w τ)) := by
  refine ENNReal.tendsto_tsum_of_le_of_tendsto ?_ fun τ => ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx τ
    exact mul_le_of_le_one_right' (ENNReal.rpow_le_one (le_of_lt hx) ENNReal.toReal_nonneg)
  · have h := ENNReal.Tendsto.const_mul (a := w τ)
      ((ENNReal.continuous_rpow_const (y := (τ.accumulatedCharge γ).toReal)).tendsto 1)
      (Or.inl (by simp))
    simp only [ENNReal.one_rpow, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- **`L_x → q` as `x ↑ 1`**, at every rule, for any rows. -/
theorem tendsto_chargeTransform_extinctionVector (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    Tendsto (fun x => G.chargeTransform γ Q x R) (𝓝[<] 1) (𝓝 (G.extinctionVector Q R)) := by
  simp only [chargeTransform_apply]
  rw [← tsum_derivMass]
  exact tendsto_tsum_mul_rpow_accumulatedCharge γ _

/-- **The expected charge of the charge tilt tends to that of the conditioned law** as `x ↑ 1`,
for a strictly positive law on a productive skeleton: `𝔼_{Q^{(x)}}[Γ] → 𝔼_{Q_fin}[Γ]` at every
rule, in `[0, ∞]`. -/
theorem tendsto_expectedCharge_chargeTiltRows (γ : ∀ R, G.Production R → ℝ≥0)
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (R : V) :
    Tendsto (fun x => G.expectedCharge γ (G.chargeTiltRows γ Q.rows x) R) (𝓝[<] 1)
      (𝓝 (G.expectedCharge γ (G.extinctionDualRows Q.rows) R)) := by
  have hQ0 : ∀ R p, Q.rows R p ≠ 0 := fun R p => (hQ R p).ne'
  have hq0 : ∀ R, G.extinctionVector Q.rows R ≠ 0 := fun R => (extinctionVector_pos hQ0 (hG R)).ne'
  have hqtop : ∀ R, G.extinctionVector Q.rows R ≠ ⊤ := extinctionVector_ne_top Q
  rw [expectedCharge_extinctionDualRows γ _ hq0 hqtop]
  have hnum := tendsto_tsum_mul_rpow_accumulatedCharge γ
    (fun τ : G.Derivation R => G.derivMass Q.rows τ * τ.accumulatedCharge γ)
  have hden := tendsto_chargeTransform_extinctionVector γ Q.rows R
  refine (ENNReal.Tendsto.div hnum (Or.inr (hq0 R)) hden (Or.inl (hqtop R))).congr' ?_
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ≥0∞), 0 < x :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  filter_upwards [self_mem_nhdsWithin, hpos] with x hx1 hx0
  rw [expectedCharge_chargeTiltRows γ (fun R => (chargeTransform_pos γ hG hQ0 hx0.ne' R).ne')
    (chargeTransform_ne_top_of_le_one γ Q (le_of_lt hx1)) R]
  congr 1
  exact tsum_congr fun τ => by ring

/-- **Every rule is in exactly one of `FC`, `IC`, `SV`** for a law. -/
theorem exactlyOne_finiteChargeFinishing_infiniteChargeFinishing_surviving
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V) :
    (G.IsFiniteChargeFinishing γ Q.rows R ∨ G.IsInfiniteChargeFinishing γ Q.rows R ∨
        G.IsSurviving Q.rows R) ∧
      ¬ (G.IsFiniteChargeFinishing γ Q.rows R ∧ G.IsInfiniteChargeFinishing γ Q.rows R) ∧
      ¬ (G.IsFiniteChargeFinishing γ Q.rows R ∧ G.IsSurviving Q.rows R) ∧
      ¬ (G.IsInfiniteChargeFinishing γ Q.rows R ∧ G.IsSurviving Q.rows R) := by
  refine ⟨?_, fun h => h.1.2 h.2.2, fun h => (h.2.ne h.1.1).elim,
    fun h => (h.2.ne h.1.1).elim⟩
  rcases (extinctionVector_le_one Q R).lt_or_eq with h | h
  · exact Or.inr (Or.inr h)
  · by_cases hc : ∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ = ⊤
    · exact Or.inr (Or.inl ⟨h, hc⟩)
    · exact Or.inl ⟨h, hc⟩

/-- **The expected charge as the slope of `L_x` at `x = 1`**: at a rule from which a law finishes,
`(1 − L_x(R))/(−ln x) → Σ_τ Q(τ)Γ(τ)`, the expected charge, as `x ↑ 1` (in `[0, ∞]`). -/
theorem tendsto_one_sub_chargeTransform_div (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {R : V} (hR : G.extinctionVector Q.rows R = 1) :
    Tendsto (fun x : ℝ≥0∞ => (1 - G.chargeTransform γ Q.rows x R) /
        ENNReal.ofReal (-Real.log x.toReal)) (𝓝[<] 1)
      (𝓝 (∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ)) := by
  set g : ℝ → ℝ → ℝ := fun c t => (1 - Real.exp (-(t * c))) / t with hg
  have hg_le : ∀ c, 0 ≤ c → ∀ t, 0 < t → g c t ≤ c := fun c _ t ht => by
    rw [hg, div_le_iff₀ ht]
    have := Real.add_one_le_exp (-(t * c))
    linarith
  have hg_lim : ∀ c, Tendsto (g c) (𝓝[>] 0) (𝓝 c) := fun c => by
    have hd : HasDerivAt (fun t : ℝ => Real.exp (-(t * c))) (Real.exp (-(0 * c)) * -(1 * c)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const c).neg.exp
    have h := hd.tendsto_slope_zero_right.neg
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, zero_add, smul_eq_mul, neg_neg] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp only [hg]
    ring
  have ht_lim : Tendsto (fun x : ℝ≥0∞ => -Real.log x.toReal) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun x : ℝ≥0∞ => x.toReal) (𝓝 1) (𝓝 1) := by
        simpa using ENNReal.tendsto_toReal ENNReal.one_ne_top
      have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
      simp only [Real.log_one, neg_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ≥0∞), 0 < x :=
        nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
      filter_upwards [self_mem_nhdsWithin, hpos] with x hx1 hx0
      have hxt : x ≠ ⊤ := (hx1.trans ENNReal.one_lt_top).ne
      have hx0' : 0 < x.toReal := ENNReal.toReal_pos hx0.ne' hxt
      have hx1' : x.toReal < 1 := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx1
      exact neg_pos.2 (Real.log_neg hx0' hx1')
  set h : ℝ≥0∞ → G.Derivation R → ℝ≥0∞ := fun x τ => G.derivMass Q.rows τ *
    ENNReal.ofReal (g (τ.accumulatedCharge γ).toReal (-Real.log x.toReal)) with hh
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ≥0∞), 0 < -Real.log x.toReal := ht_lim self_mem_nhdsWithin
  have hlim : Tendsto (fun x => ∑' τ, h x τ) (𝓝[<] 1)
      (𝓝 (∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ)) := by
    refine ENNReal.tendsto_tsum_of_le_of_tendsto ?_ fun τ => ?_
    · filter_upwards [hpos] with x hx τ
      exact mul_le_mul' le_rfl
        ((ENNReal.ofReal_le_ofReal (hg_le _ ENNReal.toReal_nonneg _ hx)).trans_eq
          (ENNReal.ofReal_toReal (Derivation.accumulatedCharge_ne_top γ τ)))
    · refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top
        (derivMass_le_one Q τ)))
      have := ENNReal.tendsto_ofReal ((hg_lim (τ.accumulatedCharge γ).toReal).comp ht_lim)
      rwa [ENNReal.ofReal_toReal (Derivation.accumulatedCharge_ne_top γ τ)] at this
  refine hlim.congr' ?_
  have hpos0 : ∀ᶠ x in 𝓝[<] (1 : ℝ≥0∞), 0 < x :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  filter_upwards [self_mem_nhdsWithin, hpos0, hpos] with x hx1 hx0 ht
  have hxt : x ≠ ⊤ := (hx1.trans ENNReal.one_lt_top).ne
  have hx0' : 0 < x.toReal := ENNReal.toReal_pos hx0.ne' hxt
  have hterm : ∀ τ : G.Derivation R, h x τ = (G.derivMass Q.rows τ -
      G.derivMass Q.rows τ * x ^ (τ.accumulatedCharge γ).toReal) *
        (ENNReal.ofReal (-Real.log x.toReal))⁻¹ := fun τ => by
    set c := (τ.accumulatedCharge γ).toReal
    have hxc : x ^ c = ENNReal.ofReal (Real.exp (-(-Real.log x.toReal * c))) := by
      rw [← ENNReal.ofReal_toReal hxt, ENNReal.ofReal_rpow_of_pos hx0', ENNReal.toReal_ofReal
        hx0'.le, Real.rpow_def_of_pos hx0', neg_mul, neg_neg]
    have hle : Real.exp (-(-Real.log x.toReal * c)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg ht.le ENNReal.toReal_nonneg
    have hQ : G.derivMass Q.rows τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (derivMass_le_one Q τ)
    rw [show G.derivMass Q.rows τ - G.derivMass Q.rows τ * x ^ c =
        G.derivMass Q.rows τ * (1 - x ^ c) by rw [ENNReal.mul_sub fun _ _ => hQ, mul_one],
      mul_assoc, hxc]
    simp only [hh, hg]
    congr 1
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one,
      div_eq_mul_inv]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv, ENNReal.tsum_sub_of_le, tsum_derivMass, hR,
    ← chargeTransform_apply]
  · exact chargeTransform_ne_top_of_le_one γ Q hx1.le R
  · exact fun τ => mul_le_of_le_one_right' (ENNReal.rpow_le_one hx1.le ENNReal.toReal_nonneg)

end CountableSkeleton

end PricedGrammars

end

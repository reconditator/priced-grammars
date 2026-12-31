/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Analysis.ENNRealUnionBound
import PricedGrammars.Classical.Analysis.OneSubExpSlope
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Countable.ChargeTiltBeyondOne
import PricedGrammars.Countable.ClassDStructure
import PricedGrammars.Countable.ClassTTrichotomy
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.NamedLaw
import PricedGrammars.Countable.ThresholdSurvival

/-!
# The three classes of the charge-tilted reading: monotone limits and path divergence

For a law `Q` on a countable skeleton and a charge `γ`, the charge transform
`L_x(R) = Σ_τ Q(τ) x^{Γ(τ)}` (finite derivations `τ` from `R`, `Γ` the accumulated charge) and the
classes `FC`, `IC`, `SV` of a rule are those of `PricedGrammars/Countable/ChargeTilt.lean`. Here:
* `x ↦ L_x(R)` is monotone (any rows), so `L_x` increases to `q` as `x ↑ 1`;
* at a rule with `q(R) = 1`, `(1 - L_x(R)) / (-ln x)` is monotone on `(0, 1)`: with the limit of
  `CountableSkeleton.tendsto_one_sub_chargeTransform_div` it increases to the expected charge;
* under path divergence — the charge sums to `∞` along every infinite path of productions — a law
  of finite expected charge at `R` finishes from `R`, so `FC` at `R` is exactly finite expected
  charge at `R`;
* `IC` read by the rates: in class T, at charges with a floor and a ceiling, it is `ρ_pf = 1`; cell
  2 reads `FC` at a charge with a ceiling, cell 5 reads `IC` at a charge with a floor and cell 4
  reads `SV` at some rule.

## Main results

* `PricedGrammars.CountableSkeleton.monotone_chargeTransform` — `x ↦ L_x(R)` is monotone on
  `[0, ∞]`, for any rows and any charge.
* `PricedGrammars.CountableSkeleton.one_sub_chargeTransform_div_eq_tsum` — at `q(R) = 1` and
  `0 < x < 1`, `(1 - L_x(R)) / t = Σ_τ Q(τ) (1 - e^{-t Γ(τ)}) / t` with `t = -ln x`.
* `PricedGrammars.CountableSkeleton.monotoneOn_one_sub_chargeTransform_div` — at `q(R) = 1`,
  `x ↦ (1 - L_x(R)) / (-ln x)` is monotone on `(0, 1)`; a law.
* `PricedGrammars.CountableSkeleton.exists_production_step_of_expectedCharge_ne_top` — at a
  rule with `q(R) < 1` and finite expected charge, for every `ε > 0` a production `p` of `R` and a
  rule `S` among its references with `q(S) < 1`, finite expected charge and
  `γ(p) + Γ̄(S)/(1 - q(S)) ≤ Γ̄(R)/(1 - q(R)) + ε`; a law, any charge.
* `PricedGrammars.CountableSkeleton.extinctionVector_eq_one_of_expectedCharge_ne_top_of_pathSum`
  — under path divergence a law of finite expected charge at `R` finishes from `R`.
* `PricedGrammars.CountableSkeleton.isFiniteChargeFinishing_iff_of_pathSum` — under path
  divergence `FC` at `R` iff the expected charge at `R` is finite.
* `PricedGrammars.CountableSkeleton.extinctionVector_eq_one_of_expectedCharge_ne_top`,
  `PricedGrammars.CountableSkeleton.isFiniteChargeFinishing_iff_of_hasChargeFloor` — the same
  under a charge floor, which gives path divergence.
* `PricedGrammars.CountableSkeleton.mul_expectedSize_le_expectedCharge`,
  `PricedGrammars.CountableSkeleton.expectedCharge_le_mul_expectedSize` — a floor `c` and a
  ceiling `C` bracket the expected charge by `c` and `C` times the expected size; a law.
* `PricedGrammars.CountableSkeleton.isInfiniteChargeFinishing_iff_of_boundedPerronVector` — with a
  bounded Perron vector, boundedly many references per production or a bounded second moment of
  their number, and charges with a floor and a ceiling, `IC` at `R` iff `ρ_pf = 1` and `q(R) = 1`;
  `PricedGrammars.CountableSkeleton.isInfiniteChargeFinishing_iff_radius_eq_one` — with a finishing
  floor as well (class T), `IC` at `R` iff `ρ_pf = 1`.
* `PricedGrammars.CountableSkeleton.isFiniteChargeFinishing_of_isCell2` (a ceiling),
  `PricedGrammars.CountableSkeleton.isInfiniteChargeFinishing_of_isCell5` (a floor),
  `PricedGrammars.CountableSkeleton.exists_isSurviving_of_isCell4` — the cells 2, 5, 4 read `FC`,
  `IC` and (at some rule) `SV`.

## Modeling decisions

* Path divergence is taken in its path form, `Σ_n γ(p_n) = ∞` along every path of productions
  (`CountableSkeleton.IsProductionPath`); it is the second half of
  `CountableSkeleton.IsPathDivergent`, whose share condition is not used. A charge floor implies
  it.
* The expected charge is `CountableSkeleton.expectedCharge` (the potential of the charge per node);
  no law on infinite derivations is used: the proof extracts, from finite expected charge and
  `q(R) < 1`, a path of productions whose charges have a finite sum.
* The ratio `(1 - L_x) / (-ln x)` is read in `[0, ∞]` with `-ln x` through `ENNReal.ofReal`.

## Scope

* Neither strict positivity of the law nor productivity is used; positivity of the charge enters
  only through a charge floor, where a statement asks for one.
* The reading of `IC` as spectral radius one on a finite skeleton, the dependence of `IC` on an
  unbounded charge (a one-rule witness) and the equality of `L_x` across a lumpable walk family are
  not stated here. Cell 4 is read as `SV` at some rule only.

## Tags

charge tilt, Laplace transform, finishing, path divergence, expected charge
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Monotone limits -/

/-- **The charge transform is monotone in `x`**: `x ↦ L_x(R)` is monotone on `[0, ∞]`, for any
rows and any charge; with `CountableSkeleton.tendsto_chargeTransform_extinctionVector`, `L_x`
increases to `q` as `x ↑ 1`. -/
theorem monotone_chargeTransform (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    Monotone fun x => G.chargeTransform γ Q x R := fun x y hxy => by
  simp only [chargeTransform_apply]
  exact ENNReal.tsum_le_tsum fun τ =>
    mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hxy ENNReal.toReal_nonneg)

/-- **One minus the charge transform as a series**: at a rule from which a law finishes and
`0 < x < 1`, with `t = -ln x`, `(1 - L_x(R)) / t = Σ_τ Q(τ) (1 - e^{-t Γ(τ)}) / t`. -/
theorem one_sub_chargeTransform_div_eq_tsum (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {R : V} (hR : G.extinctionVector Q.rows R = 1) {x : ℝ≥0∞} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - G.chargeTransform γ Q.rows x R) / ENNReal.ofReal (-Real.log x.toReal) =
      ∑' τ : G.Derivation R, G.derivMass Q.rows τ * ENNReal.ofReal
        ((1 - Real.exp (-(-Real.log x.toReal * (τ.accumulatedCharge γ).toReal))) /
          -Real.log x.toReal) := by
  have hxt : x ≠ ⊤ := (hx1.trans ENNReal.one_lt_top).ne
  have hx0' : 0 < x.toReal := ENNReal.toReal_pos hx0.ne' hxt
  have hx1' : x.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx1
  have ht : 0 < -Real.log x.toReal := neg_pos.2 (Real.log_neg hx0' hx1')
  have hterm : ∀ τ : G.Derivation R, G.derivMass Q.rows τ * ENNReal.ofReal
      ((1 - Real.exp (-(-Real.log x.toReal * (τ.accumulatedCharge γ).toReal))) /
        -Real.log x.toReal) = (G.derivMass Q.rows τ -
      G.derivMass Q.rows τ * x ^ (τ.accumulatedCharge γ).toReal) *
        (ENNReal.ofReal (-Real.log x.toReal))⁻¹ := fun τ => by
    set c := (τ.accumulatedCharge γ).toReal
    have hxc : x ^ c = ENNReal.ofReal (Real.exp (-(-Real.log x.toReal * c))) := by
      rw [← ENNReal.ofReal_toReal hxt, ENNReal.ofReal_rpow_of_pos hx0', ENNReal.toReal_ofReal
        hx0'.le, Real.rpow_def_of_pos hx0', neg_mul, neg_neg]
    have hQ : G.derivMass Q.rows τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (derivMass_le_one Q τ)
    rw [show G.derivMass Q.rows τ - G.derivMass Q.rows τ * x ^ c =
        G.derivMass Q.rows τ * (1 - x ^ c) by rw [ENNReal.mul_sub fun _ _ => hQ, mul_one],
      mul_assoc, hxc]
    congr 1
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one,
      div_eq_mul_inv]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv, ENNReal.tsum_sub_of_le, tsum_derivMass, hR,
    ← chargeTransform_apply]
  · exact chargeTransform_ne_top_of_le_one γ Q hx1.le R
  · exact fun τ => mul_le_of_le_one_right' (ENNReal.rpow_le_one hx1.le ENNReal.toReal_nonneg)

/-- **The slope of the charge transform at `x = 1` is approached from below**: at a rule from
which a law finishes, `x ↦ (1 - L_x(R)) / (-ln x)` is monotone on `(0, 1)`; with
`CountableSkeleton.tendsto_one_sub_chargeTransform_div` it increases to the expected charge as
`x ↑ 1`. -/
theorem monotoneOn_one_sub_chargeTransform_div (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {R : V} (hR : G.extinctionVector Q.rows R = 1) :
    MonotoneOn (fun x : ℝ≥0∞ => (1 - G.chargeTransform γ Q.rows x R) /
      ENNReal.ofReal (-Real.log x.toReal)) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  simp only
  rw [one_sub_chargeTransform_div_eq_tsum γ Q hR hx.1 hx.2,
    one_sub_chargeTransform_div_eq_tsum γ Q hR hy.1 hy.2]
  have hpos : ∀ z : ℝ≥0∞, z ∈ Set.Ioo (0 : ℝ≥0∞) 1 → 0 < -Real.log z.toReal := fun z hz => by
    have hzt : z ≠ ⊤ := (hz.2.trans ENNReal.one_lt_top).ne
    have hz0 : 0 < z.toReal := ENNReal.toReal_pos hz.1.ne' hzt
    have hz1 : z.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal hzt ENNReal.one_ne_top).2 hz.2
    exact neg_pos.2 (Real.log_neg hz0 hz1)
  have hyt : y ≠ ⊤ := (hy.2.trans ENNReal.one_lt_top).ne
  have hx0 : 0 < x.toReal := ENNReal.toReal_pos hx.1.ne' (hx.2.trans ENNReal.one_lt_top).ne
  have ht : -Real.log y.toReal ≤ -Real.log x.toReal :=
    neg_le_neg (Real.log_le_log hx0 (ENNReal.toReal_mono hyt hxy))
  refine ENNReal.tsum_le_tsum fun τ => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  exact Real.antitoneOn_one_sub_exp_neg_mul_div _ (hpos y hy) (hpos x hx) ht

/-! ### Path divergence: finite expected charge finishes -/

/-- **One step down the potential**: for a law and any charge, at a rule `R` with `q(R) < 1` and
finite expected charge, for every `ε > 0` there are a production `p` of `R` and a rule `S` among its
references with `q(S) < 1`, finite expected charge, and
`γ(p) + Γ̄(S)/(1 - q(S)) ≤ Γ̄(R)/(1 - q(R)) + ε`. -/
theorem exists_production_step_of_expectedCharge_ne_top (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {ε : ℝ≥0∞} (hε : 0 < ε) {R : V}
    (hs : G.extinctionVector Q.rows R < 1) (hD : G.expectedCharge γ Q.rows R ≠ ⊤) :
    ∃ p : G.Production R, ∃ S, G.mult R p S ≠ 0 ∧ G.extinctionVector Q.rows S < 1 ∧
      G.expectedCharge γ Q.rows S ≠ ⊤ ∧
      (γ R p : ℝ≥0∞) + G.expectedCharge γ Q.rows S / (1 - G.extinctionVector Q.rows S) ≤
        G.expectedCharge γ Q.rows R / (1 - G.extinctionVector Q.rows R) + ε := by
  set q := G.extinctionVector Q.rows with hqdef
  set D := G.expectedCharge γ Q.rows with hDdef
  by_contra hne
  push Not at hne
  set φ := D R / (1 - q R) + ε with hφ
  have hq1 : ∀ S, q S ≤ 1 := extinctionVector_le_one Q
  have hsR0 : 1 - q R ≠ 0 := (tsub_pos_of_lt hs).ne'
  have hsRt : 1 - q R ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  -- per production
  have hprod : ∀ p : G.Production R, φ * (1 - (G.mult R p).prod fun S k => q S ^ k) ≤
      G.prodCharge γ D p := fun p => by
    set w := 1 - (G.mult R p).prod fun S k => q S ^ k
    set X := ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * (1 - q S)
    have hw1 : w ≤ 1 := tsub_le_self
    have hwX : w ≤ X := by
      simp only [w, X]
      rw [← tsum_mult_mul_eq_sum]
      exact tsub_le_iff_left.2 (Finsupp.one_le_prod_pow_add_tsum _ hq1)
    have hS : ∀ S, G.mult R p S ≠ 0 → (φ - γ R p) * (1 - q S) ≤ D S := fun S hbS => by
      rcases (hq1 S).lt_or_eq with hlt | heq
      · by_cases hDS : D S = ⊤
        · rw [hDS]; exact le_top
        have h := hne p S hbS hlt hDS
        have hle : φ - γ R p ≤ D S / (1 - q S) := tsub_le_iff_left.2 h.le
        calc (φ - γ R p) * (1 - q S) ≤ D S / (1 - q S) * (1 - q S) := mul_le_mul_left hle _
          _ = D S := ENNReal.div_mul_cancel (tsub_pos_of_lt hlt).ne'
              (ENNReal.sub_ne_top ENNReal.one_ne_top)
      · rw [heq, tsub_self, mul_zero]; exact bot_le
    have hXD : (φ - γ R p) * X ≤ ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * D S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hSm => ?_
      calc (φ - γ R p) * ((G.mult R p S : ℝ≥0∞) * (1 - q S))
          = (G.mult R p S : ℝ≥0∞) * ((φ - γ R p) * (1 - q S)) := by ring
        _ ≤ (G.mult R p S : ℝ≥0∞) * D S := by
          gcongr; exact hS S (Finsupp.mem_support_iff.1 hSm)
    calc φ * w ≤ ((γ R p : ℝ≥0∞) + (φ - γ R p)) * w := by gcongr; exact le_add_tsub
      _ = γ R p * w + (φ - γ R p) * w := add_mul _ _ _
      _ ≤ γ R p * 1 + (φ - γ R p) * X := by gcongr
      _ ≤ G.prodCharge γ D p := by
          rw [mul_one, prodCharge]
          gcongr
  -- summing over the productions
  have hsum : 1 - q R ≤ ∑' p, Q.rows R p * (1 - (G.mult R p).prod fun S k => q S ^ k) := by
    refine tsub_le_iff_left.2 ?_
    have hqR : q R = ∑' p, Q.rows R p * (G.mult R p).prod fun S k => q S ^ k :=
      (congrFun (generatingMap_extinctionVector Q.rows) R).symm
    rw [hqR, ← ENNReal.tsum_add]
    calc (1 : ℝ≥0∞) = ∑' p, Q.rows R p * 1 := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
      _ ≤ _ := ENNReal.tsum_le_tsum fun p => by
          rw [← mul_add]
          gcongr
          exact le_add_tsub
  have hmain : φ * (1 - q R) ≤ D R := by
    calc φ * (1 - q R) ≤ φ * ∑' p, Q.rows R p * (1 - (G.mult R p).prod fun S k => q S ^ k) := by
          gcongr
      _ = ∑' p, Q.rows R p * (φ * (1 - (G.mult R p).prod fun S k => q S ^ k)) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun p => by ring
      _ ≤ ∑' p, Q.rows R p * G.prodCharge γ D p := ENNReal.tsum_le_tsum fun p => by
          gcongr; exact hprod p
      _ = D R := by
          rw [hDdef, ← expectedCharge_eq_tsum_rows_mul_prodCharge]
  rw [hφ, add_mul, ENNReal.div_mul_cancel hsR0 hsRt] at hmain
  exact absurd hmain (not_le.2 (ENNReal.lt_add_right hD
    (mul_ne_zero hε.ne' hsR0)))

/-- **Under path divergence finite expected charge finishes**: for a law and a charge whose sum
along every path of productions is `∞`, a rule with finite expected charge has `q(R) = 1`. -/
theorem extinctionVector_eq_one_of_expectedCharge_ne_top_of_pathSum
    {γ : ∀ R, G.Production R → ℝ≥0}
    (hpd : ∀ (R : ℕ → V) (p : ∀ n, G.Production (R n)), G.IsProductionPath R p →
      ∑' n, (γ (R n) (p n) : ℝ≥0∞) = ⊤)
    (Q : G.ProperLaw) {R : V} (hD : G.expectedCharge γ Q.rows R ≠ ⊤) :
    G.extinctionVector Q.rows R = 1 := by
  set q := G.extinctionVector Q.rows with hqdef
  set D := G.expectedCharge γ Q.rows with hDdef
  by_contra hq
  have hq1 : q R < 1 := lt_of_le_of_ne (extinctionVector_le_one Q R) hq
  have hstep : ∀ (n : ℕ) (x : {S : V // q S < 1 ∧ D S ≠ ⊤}), ∃ p : G.Production x.1,
      ∃ y : {S : V // q S < 1 ∧ D S ≠ ⊤}, G.mult x.1 p y.1 ≠ 0 ∧
        (γ x.1 p : ℝ≥0∞) + D y.1 / (1 - q y.1) ≤ D x.1 / (1 - q x.1) + 2⁻¹ ^ n := fun n x => by
    obtain ⟨p, S, h1, h2, h3, h4⟩ := exists_production_step_of_expectedCharge_ne_top γ Q
      (ε := 2⁻¹ ^ n) (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n) x.2.1 x.2.2
    exact ⟨p, ⟨S, h2, h3⟩, h1, h4⟩
  choose pf yf hbody hle using hstep
  let seq : ℕ → {S : V // q S < 1 ∧ D S ≠ ⊤} := fun n =>
    Nat.rec ⟨R, hq1, hD⟩ (fun k x => yf k x) n
  have hpath : G.IsProductionPath (fun n => (seq n).1) (fun n => pf n (seq n)) :=
    fun n => hbody n (seq n)
  have hpart : ∀ n, ∑ i ∈ Finset.range n, (γ (seq i).1 (pf i (seq i)) : ℝ≥0∞) +
      D (seq n).1 / (1 - q (seq n).1) ≤ D R / (1 - q R) + ∑ i ∈ Finset.range n, 2⁻¹ ^ i := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc ∑ i ∈ Finset.range n, (γ (seq i).1 (pf i (seq i)) : ℝ≥0∞) +
            γ (seq n).1 (pf n (seq n)) + D (seq (n + 1)).1 / (1 - q (seq (n + 1)).1)
          = ∑ i ∈ Finset.range n, (γ (seq i).1 (pf i (seq i)) : ℝ≥0∞) +
            (γ (seq n).1 (pf n (seq n)) + D (yf n (seq n)).1 / (1 - q (yf n (seq n)).1)) := by
            rw [add_assoc]
        _ ≤ ∑ i ∈ Finset.range n, (γ (seq i).1 (pf i (seq i)) : ℝ≥0∞) +
            (D (seq n).1 / (1 - q (seq n).1) + 2⁻¹ ^ n) := add_le_add le_rfl (hle n (seq n))
        _ = (∑ i ∈ Finset.range n, (γ (seq i).1 (pf i (seq i)) : ℝ≥0∞) +
            D (seq n).1 / (1 - q (seq n).1)) + 2⁻¹ ^ n := by rw [add_assoc]
        _ ≤ D R / (1 - q R) + ∑ i ∈ Finset.range n, 2⁻¹ ^ i + 2⁻¹ ^ n := by gcongr
        _ = D R / (1 - q R) + (∑ i ∈ Finset.range n, 2⁻¹ ^ i + 2⁻¹ ^ n) := by rw [add_assoc]
  have hgeo : ∀ n, ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ i ≤ 2 := fun n => by
    calc ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ i ≤ ∑' i, (2⁻¹ : ℝ≥0∞) ^ i := ENNReal.sum_le_tsum _
      _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hbound : ∑' n, (γ (seq n).1 (pf n (seq n)) : ℝ≥0∞) ≤ D R / (1 - q R) + 2 :=
    ENNReal.tsum_le_of_sum_range_le fun n =>
      le_self_add.trans ((hpart n).trans (by gcongr; exact hgeo n))
  rw [hpd _ _ hpath] at hbound
  exact absurd (top_le_iff.1 hbound) (ENNReal.add_ne_top.2
    ⟨ENNReal.div_ne_top hD (tsub_pos_of_lt hq1).ne', ENNReal.ofNat_ne_top⟩)

/-- **Under path divergence `FC` is exactly finite expected charge**, rule by rule, for a law. -/
theorem isFiniteChargeFinishing_iff_of_pathSum {γ : ∀ R, G.Production R → ℝ≥0}
    (hpd : ∀ (R : ℕ → V) (p : ∀ n, G.Production (R n)), G.IsProductionPath R p →
      ∑' n, (γ (R n) (p n) : ℝ≥0∞) = ⊤)
    (Q : G.ProperLaw) (R : V) :
    G.IsFiniteChargeFinishing γ Q.rows R ↔ G.expectedCharge γ Q.rows R ≠ ⊤ := by
  constructor
  · rintro ⟨hq, h⟩
    rwa [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq] at h
  · intro h
    have hq := extinctionVector_eq_one_of_expectedCharge_ne_top_of_pathSum hpd Q h
    exact ⟨hq, by rwa [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq]⟩

/-- **Under a charge floor a law of finite expected charge at a rule finishes from it**: a
charge floor gives path divergence. -/
theorem extinctionVector_eq_one_of_expectedCharge_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (Q : G.ProperLaw) {R : V}
    (h : G.expectedCharge γ Q.rows R ≠ ⊤) : G.extinctionVector Q.rows R = 1 := by
  obtain ⟨c, hc, hcγ⟩ := hfl
  refine extinctionVector_eq_one_of_expectedCharge_ne_top_of_pathSum (fun R p _ => ?_) Q h
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (c : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne')).symm
    _ ≤ ∑' n, (γ (R n) (p n) : ℝ≥0∞) :=
        ENNReal.tsum_le_tsum fun n => ENNReal.coe_le_coe.mpr (hcγ (R n) (p n))

/-- **Under a charge floor `FC` is exactly finite expected charge**, rule by rule, for a law. -/
theorem isFiniteChargeFinishing_iff_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (Q : G.ProperLaw) (R : V) :
    G.IsFiniteChargeFinishing γ Q.rows R ↔ G.expectedCharge γ Q.rows R ≠ ⊤ := by
  constructor
  · rintro ⟨hq, h⟩
    rwa [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq] at h
  · intro h
    have hq := extinctionVector_eq_one_of_expectedCharge_ne_top hfl Q h
    exact ⟨hq, by rwa [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq]⟩

/-! ### The readings of `IC` by the rates -/

/-- The potential of a constant charge per node is that constant times the expected size. -/
theorem potential_const_eq_mul_expectedSize (Q : ∀ R, G.Production R → ℝ≥0∞) (c : ℝ≥0∞)
    (R : V) : (G.meanMatrix Q).potential (fun _ => c) R = c * G.expectedSize Q R := by
  rw [expectedSize, NonnegKernel.potential_apply, NonnegKernel.potential_apply,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [show (fun _ : V => c) = c • (1 : V → ℝ≥0∞) by funext; simp, smul_comm, Pi.smul_apply,
    smul_eq_mul]

/-- **The expected charge is at least the floor times the expected size**: for a law and charges at
least `c`, `c · size(R) ≤ Γ̄(R)`. -/
theorem mul_expectedSize_le_expectedCharge (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} {c : ℝ≥0} (hc : ∀ R p, c ≤ γ R p) (R : V) :
    (c : ℝ≥0∞) * G.expectedSize Q.rows R ≤ G.expectedCharge γ Q.rows R := by
  have hlo : (fun _ => (c : ℝ≥0∞)) ≤ G.chargePerNode γ Q.rows := fun S => by
    simpa [chargePerNode_unitCharge Q] using chargePerNode_ge_of_floor Q hc S
  rw [← potential_const_eq_mul_expectedSize]
  exact NonnegKernel.potential_mono _ hlo R

/-- **The expected charge is at most the ceiling times the expected size**: for a law and charges at
most `C`, `Γ̄(R) ≤ C · size(R)`. -/
theorem expectedCharge_le_mul_expectedSize (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} {C : ℝ≥0} (hC : ∀ R p, γ R p ≤ C) (R : V) :
    G.expectedCharge γ Q.rows R ≤ C * G.expectedSize Q.rows R := by
  have hhi : G.chargePerNode γ Q.rows ≤ fun _ => (C : ℝ≥0∞) := fun S => by
    simpa [chargePerNode_unitCharge Q] using chargePerNode_le_of_ceiling Q hC S
  rw [← potential_const_eq_mul_expectedSize]
  exact NonnegKernel.potential_mono _ hhi R

/-- **`IC` in class T**: for a law whose mean matrix has a bounded Perron vector, with boundedly
many references per production or a bounded second moment of the number of references, and charges
with a floor and a ceiling, a rule is `IC` iff `ρ_pf = 1` and the law finishes from it. -/
theorem isInfiniteChargeFinishing_iff_of_boundedPerronVector (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    (R : V) :
    G.IsInfiniteChargeFinishing γ Q.rows R ↔
      P.radius = 1 ∧ G.extinctionVector Q.rows R = 1 := by
  obtain ⟨c, hc0, hc⟩ := hfl
  obtain ⟨C, hC⟩ := hb
  have hlo := mul_expectedSize_le_expectedCharge Q hc R
  have hhi := expectedCharge_le_mul_expectedSize Q hC R
  constructor
  · rintro ⟨hq, hD⟩
    rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq] at hD
    refine ⟨le_antisymm (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_), hq⟩
    · exact (extinctionVector_lt_one_of_boundedPerronVector Q P h1 hT2 R).ne hq
    · have hs := (radius_lt_one_iff_expectedSize_ne_top P R).1 h1
      rw [hD, top_le_iff] at hhi
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hs hhi
  · rintro ⟨h1, hq⟩
    refine ⟨hq, ?_⟩
    rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq]
    have hs : G.expectedSize Q.rows R = ⊤ := by
      by_contra hs
      exact (lt_irrefl (1 : ℝ≥0∞)) (h1 ▸ (radius_lt_one_iff_expectedSize_ne_top P R).2 hs)
    rw [hs, ENNReal.mul_top (by exact_mod_cast hc0.ne')] at hlo
    exact top_le_iff.1 hlo

/-- **`IC` is `ρ_pf = 1` in class T**: for a law on a countable skeleton with a bounded Perron
vector, boundedly many references per production or a bounded second moment of the number of
references, a finishing floor, and charges with a floor and a ceiling, a rule is `IC` iff
`ρ_pf = 1`. -/
theorem isInfiniteChargeFinishing_iff_radius_eq_one [Countable V] (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows)
    (hT3 : G.HasFinishingFloor Q.rows) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) (R : V) :
    G.IsInfiniteChargeFinishing γ Q.rows R ↔ P.radius = 1 := by
  rw [isInfiniteChargeFinishing_iff_of_boundedPerronVector Q P hT2 hfl hb R]
  exact ⟨fun h => h.1, fun h1 => ⟨h1, congrFun (isFinishing_of_radius_eq_one Q P hT3 h1) R⟩⟩

/-- At a global rate one attained at `R`, the expected size from `R` is finite. -/
theorem expectedSize_ne_top_of_isGlobalRateAttained {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (h1 : G.globalRate Q R = 1) (ha : G.IsGlobalRateAttained Q R) :
    G.expectedSize Q R ≠ ⊤ := by
  have h := ha
  rw [IsGlobalRateAttained, NonnegKernel.IsRowGrowthRateAttained,
    PowerSeries.ConvergesAtRadius, PowerSeries.radiusENNReal] at h
  have hc : PowerSeries.coeffGrowthRate ((G.meanMatrix Q).rowSumSeries R) = 1 := by
    rw [← NonnegKernel.rowGrowthRate_eq_coeffGrowthRate]; exact h1
  rw [hc, inv_one] at h
  rw [expectedSize, NonnegKernel.potential_one_eq_evalENNReal_rowSumSeries]
  exact h

/-- **Cell 2 reads `FC`**: for a law of cell 2 (global rate one, attained, at every rule) and a
charge with a ceiling, every rule is `FC`. -/
theorem isFiniteChargeFinishing_of_isCell2 (Q : G.ProperLaw) (h : G.IsCell2 Q.rows)
    {γ : ∀ R, G.Production R → ℝ≥0} (hb : G.IsBoundedCharge γ) (R : V) :
    G.IsFiniteChargeFinishing γ Q.rows R := by
  obtain ⟨C, hC⟩ := hb
  have hs := expectedSize_ne_top_of_isGlobalRateAttained (h R).1 (h R).2
  have hq := extinctionVector_eq_one_of_expectedSize_ne_top Q hs
  refine ⟨hq, ?_⟩
  rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hs)
    (expectedCharge_le_mul_expectedSize Q hC R)

/-- **Cell 5 reads `IC`**: for a law of cell 5 (global rate above one at every rule, finishing)
and a charge with a floor, every rule is `IC`. -/
theorem isInfiniteChargeFinishing_of_isCell5 (Q : G.ProperLaw) (h : G.IsCell5 Q.rows)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (R : V) :
    G.IsInfiniteChargeFinishing γ Q.rows R := by
  obtain ⟨c, hc0, hc⟩ := hfl
  have hq : G.extinctionVector Q.rows R = 1 := congrFun h.2 R
  refine ⟨hq, ?_⟩
  rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q hq]
  have hs : G.expectedSize Q.rows R = ⊤ := by
    rw [expectedSize, NonnegKernel.potential_one_eq_evalENNReal_rowSumSeries]
    refine PowerSeries.evalENNReal_eq_top_of_radiusENNReal_lt ?_
    have hc : PowerSeries.coeffGrowthRate ((G.meanMatrix Q.rows).rowSumSeries R) =
        G.globalRate Q.rows R := (NonnegKernel.rowGrowthRate_eq_coeffGrowthRate _ _).symm
    rw [PowerSeries.radiusENNReal, hc, ENNReal.inv_lt_one]
    exact h.1 R
  have hlo := mul_expectedSize_le_expectedCharge Q hc R
  rw [hs, ENNReal.mul_top (by exact_mod_cast hc0.ne')] at hlo
  exact top_le_iff.1 hlo

/-- **Cell 4 reads `SV`**: a law of cell 4 survives with positive probability from some rule. -/
theorem exists_isSurviving_of_isCell4 (Q : G.ProperLaw) (h : G.IsCell4 Q.rows) :
    ∃ R, G.IsSurviving Q.rows R := by
  by_contra hne
  push Not at hne
  exact h.2 (funext fun R => le_antisymm (extinctionVector_le_one Q R) (not_lt.1 (hne R)))

end CountableSkeleton

end PricedGrammars

end

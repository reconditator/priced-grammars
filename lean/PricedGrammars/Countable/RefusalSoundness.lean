/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
public import PricedGrammars.Estimation.CountConditions
import PricedGrammars.Classical.Analysis.ENNRealElementary
import PricedGrammars.Countable.FlowsAndUses

/-!
# Count conditions and the soundness of the refusal certificate on a countable skeleton

Count conditions are finitely many pairs `(a_i, a_{i,0})`, `a_i` real on productions; a vector
`N ≥ 0` on productions meets them when every series `Σ_p a_i(p)·N(p)` converges and is at most
`a_{i,0}`. A refusal certificate is a pair `(ζ, π)`, `ζ ≥ 0` on the conditions and `π` real on
rules, whose reduced cost `r(p) = Σ_i ζ_i a_i(p) + π(R) − Σ_S c_p(S) π(S)` is nonnegative at every
production, with value `Σ_i ζ_i a_{i,0} + π(s)` negative, or nonpositive with `r > 0` somewhere.

On a countable skeleton the certificate's argument is a telescoping sum: for a vector conserving
flow with root mass `𝟙_s`, `Σ_p r(p) N(p) = Σ_i ζ_i Σ_p a_i(p) N(p) + π(s)`. The proof of that
identity uses `Σ_R |π(R)| N(R) < ∞`; it holds when `π` is bounded and the total `Σ_R N(R)` is finite
— in particular for the expected uses of every law of finite expected size. Under it, a certificate
refuses every such vector that is positive on every production.

## Main definitions

* `PricedGrammars.CountableSkeleton.MeetsCountConditions` — a vector meets count conditions.
* `PricedGrammars.CountableSkeleton.refusalReducedCost` — the reduced cost of `(ζ, π)`.
* `PricedGrammars.CountableSkeleton.IsRefusalCertificate` — a refusal certificate; its value is
  the library's `PricedGrammars.Skeleton.refusalValue`, which does not depend on the skeleton.

## Main results

* `PricedGrammars.CountableSkeleton.tsum_refusalReducedCost_mul` — the telescoping identity, for
  a vector conserving flow with root mass `𝟙_s` and of finite total, `π` bounded, every series
  `Σ_p a_i(p) N(p)` convergent.
* `PricedGrammars.CountableSkeleton.tsum_refusalReducedCost_mul_le_refusalValue` — under the same
  hypotheses and `ζ ≥ 0`, a vector meeting the conditions has `Σ_p r(p) N(p) ≤ value`.
* `PricedGrammars.CountableSkeleton.not_meetsCountConditions_of_isRefusalCertificate` — a
  certificate with bounded `π` refuses every vector of finite total, conserving flow with root mass
  `𝟙_s` at its start `s`, that is positive on every production.
* `PricedGrammars.CountableSkeleton.not_meetsCountConditions_treeLawExpectedUses` — in particular
  the expected uses of a law of finite expected size from `s`, positive on every production, do not
  meet conditions that have such a certificate.

## Modeling decisions

* Vectors on productions take values in `[0, ∞]`, as expected uses do; the conditions read
  their real values. Finite total makes every value finite.
* The series over productions are over the sigma type `Σ R, G.Production R`, countable.
* `π` bounded is the hypothesis that makes `Σ_R |π(R)| N(R)` finite at finite total; it is kept as
  a bound `|π(R)| ≤ B`.

## Scope

* Completeness (a certificate exists whenever no law meets the conditions) is not stated here.
* Certificates with unbounded `π`, and vectors of infinite total, are not covered: the telescoping
  identity can fail there
  (`CountableSkeleton.ChainFlowWitness.isRefusalCertificate_terminalConditions`, with the flow of a
  law that does not finish).

## Tags

count conditions, refusal certificate, Farkas, flow conservation, expected uses, countable skeleton
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The objects -/

variable (G) in
/-- **A vector on productions meets the count conditions** `(a_i, a_{i,0})`: its entries are
finite, and every series `Σ_p a_i(p)·N(p)` converges and is at most `a_{i,0}`. -/
def MeetsCountConditions {k : ℕ} (a : Fin k → ∀ R, G.Production R → ℝ) (abar : Fin k → ℝ)
    (N : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  (∀ R (p : G.Production R), N R p ≠ ⊤) ∧
    ∀ i, Summable (fun x : Σ R, G.Production R => a i x.1 x.2 * (N x.1 x.2).toReal) ∧
    ∑' x : Σ R, G.Production R, a i x.1 x.2 * (N x.1 x.2).toReal ≤ abar i

variable (G) in
/-- **The reduced cost** of multipliers `ζ` and potentials `π` at a production `p` of `R`:
`r(p) = Σ_i ζ_i a_i(p) + π(R) − Σ_S c_p(S) π(S)`. -/
def refusalReducedCost {k : ℕ} (a : Fin k → ∀ R, G.Production R → ℝ) (ζ : Fin k → ℝ)
    (π : V → ℝ) (R : V) (p : G.Production R) : ℝ :=
  ∑ i, ζ i * a i R p + π R - (G.mult R p).sum fun S c => (c : ℝ) * π S

variable (G) in
/-- **A refusal certificate** for count conditions at the start `s`: nonnegative multipliers,
nonnegative reduced cost at every production, and a value `Σ_i ζ_i a_{i,0} + π(s)` that is
negative, or nonpositive with a positive reduced cost somewhere. -/
def IsRefusalCertificate {k : ℕ} (a : Fin k → ∀ R, G.Production R → ℝ) (abar : Fin k → ℝ)
    (s : V) (ζ : Fin k → ℝ) (π : V → ℝ) : Prop :=
  (∀ i, 0 ≤ ζ i) ∧ (∀ R (p : G.Production R), 0 ≤ G.refusalReducedCost a ζ π R p) ∧
    (Skeleton.refusalValue abar ζ π s < 0 ∨
      (Skeleton.refusalValue abar ζ π s ≤ 0 ∧
        ∃ R, ∃ p : G.Production R, 0 < G.refusalReducedCost a ζ π R p))

/-! ### Sums over productions in `[0, ∞]` -/

/-- A rule weight summed against a vector on productions is summed against its rule masses. -/
theorem tsum_sigma_mul_eq (N : ∀ R, G.Production R → ℝ≥0∞) (g : V → ℝ≥0∞) :
    ∑' x : Σ R, G.Production R, g x.1 * N x.1 x.2 = ∑' R, g R * G.ruleMass N R := by
  rw [ENNReal.tsum_sigma']
  exact tsum_congr fun R => (ENNReal.tsum_mul_left (a := g R) (f := fun b => N R b))

/-- A weight of the references summed against a vector on productions is summed against its
counted inflows. -/
theorem tsum_sigma_mult_mul_eq (N : ∀ R, G.Production R → ℝ≥0∞) (g : V → ℝ≥0∞) :
    ∑' x : Σ R, G.Production R, (∑' S, (G.mult x.1 x.2 S : ℝ≥0∞) * g S) * N x.1 x.2 =
      ∑' S, g S * G.countInflow N S := by
  rw [ENNReal.tsum_sigma']
  simp_rw [← ENNReal.tsum_mul_right, countInflow, meanMatrix_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun T => ?_
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun S => tsum_congr fun q => by ring

/-- **Conservation summed against a rule weight**: for `N` conserving flow with root mass `𝟙_s`,
with rule masses `N(R)`, `Σ_R g(R) N(R) = g(s) + Σ_S g(S)·inflow(S)`. -/
theorem tsum_mul_ruleMass_eq [DecidableEq V] {s : V} {N : ∀ R, G.Production R → ℝ≥0∞}
    (hc : G.ConservesFlow N (Pi.single s 1)) (g : V → ℝ≥0∞) :
    ∑' R, g R * G.ruleMass N R = g s + ∑' S, g S * G.countInflow N S := by
  simp_rw [hc _, mul_add]
  rw [ENNReal.tsum_add, tsum_eq_single s fun R hR => by simp [hR]]
  simp

/-! ### The telescoping identity -/


/-- The weighted references of a production, in `[0, ∞]`, read as a finite real sum. -/
theorem toReal_tsum_mult_mul (R : V) (p : G.Production R) (g : V → ℝ≥0∞)
    (hg : ∀ S, g S ≠ ⊤) :
    (∑' S, (G.mult R p S : ℝ≥0∞) * g S).toReal =
      (G.mult R p).sum fun S c => (c : ℝ) * (g S).toReal := by
  rw [tsum_eq_sum (s := (G.mult R p).support) fun S hS => by
    rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero, zero_mul],
    ENNReal.toReal_sum fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hg S),
    Finsupp.sum]
  simp [ENNReal.toReal_mul]

/-- **The telescoping identity of the refusal certificate**, as a convergent series: for `N`
conserving flow with root mass `𝟙_s` and of finite total, `π` bounded and every
`Σ_p a_i(p) N(p)` convergent, `Σ_p r(p) N(p)` converges to `Σ_i ζ_i Σ_p a_i(p) N(p) + π(s)`. -/
theorem hasSum_refusalReducedCost_mul [DecidableEq V] {s : V} {N : ∀ R, G.Production R → ℝ≥0∞}
    (hc : G.ConservesFlow N (Pi.single s 1)) (htot : ∑' R, G.ruleMass N R ≠ ⊤) {k : ℕ}
    (a : Fin k → ∀ R, G.Production R → ℝ)
    (ha : ∀ i, Summable fun x : Σ R, G.Production R => a i x.1 x.2 * (N x.1 x.2).toReal)
    (ζ : Fin k → ℝ) (π : V → ℝ) {B : ℝ} (hπ : ∀ R, |π R| ≤ B) :
    HasSum (fun x : Σ R, G.Production R =>
        G.refusalReducedCost a ζ π x.1 x.2 * (N x.1 x.2).toReal)
      (∑ i, ζ i * ∑' x : Σ R, G.Production R, a i x.1 x.2 * (N x.1 x.2).toReal + π s) := by
  set πp : V → ℝ≥0∞ := fun R => ENNReal.ofReal (π R) with hπp
  set πm : V → ℝ≥0∞ := fun R => ENNReal.ofReal (-π R) with hπm
  have hpt : ∀ R, πp R ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hmt : ∀ R, πm R ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hpB : ∀ R, πp R ≤ ENNReal.ofReal B := fun R =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hπ R))
  have hmB : ∀ R, πm R ≤ ENNReal.ofReal B := fun R =>
    ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hπ R))
  -- finiteness of the four sums
  have hfinL : ∀ g : V → ℝ≥0∞, (∀ R, g R ≤ ENNReal.ofReal B) →
      ∑' R, g R * G.ruleMass N R ≠ ⊤ := fun g hg =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htot)
      (by rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum fun R => by gcongr; exact hg R)
  have hfinI : ∀ g : V → ℝ≥0∞, (∀ R, g R ≤ ENNReal.ofReal B) →
      ∑' S, g S * G.countInflow N S ≠ ⊤ := fun g hg =>
    ne_top_of_le_ne_top (hfinL g hg) (by rw [tsum_mul_ruleMass_eq hc]; exact le_add_self)
  -- the two halves of the drift `π(R) − Σ_S c_p(S) π(S)`
  set P : (Σ R, G.Production R) → ℝ≥0∞ :=
    fun x => πp x.1 + ∑' S, (G.mult x.1 x.2 S : ℝ≥0∞) * πm S with hP
  set M : (Σ R, G.Production R) → ℝ≥0∞ :=
    fun x => πm x.1 + ∑' S, (G.mult x.1 x.2 S : ℝ≥0∞) * πp S with hM
  have hPN : ∑' x, P x * N x.1 x.2 =
      πp s + ∑' S, πp S * G.countInflow N S + ∑' S, πm S * G.countInflow N S := by
    simp only [hP, add_mul]
    rw [ENNReal.tsum_add, tsum_sigma_mul_eq, tsum_sigma_mult_mul_eq, tsum_mul_ruleMass_eq hc]
  have hMN : ∑' x, M x * N x.1 x.2 =
      πm s + ∑' S, πm S * G.countInflow N S + ∑' S, πp S * G.countInflow N S := by
    simp only [hM, add_mul]
    rw [ENNReal.tsum_add, tsum_sigma_mul_eq, tsum_sigma_mult_mul_eq, tsum_mul_ruleMass_eq hc]
  have hPfin : ∑' x, P x * N x.1 x.2 ≠ ⊤ := by
    rw [hPN]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hpt s, hfinI _ hpB⟩, hfinI _ hmB⟩
  have hMfin : ∑' x, M x * N x.1 x.2 ≠ ⊤ := by
    rw [hMN]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hmt s, hfinI _ hmB⟩, hfinI _ hpB⟩
  have hPne : ∀ x, P x * N x.1 x.2 ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hPfin (ENNReal.le_tsum x)
  have hMne : ∀ x, M x * N x.1 x.2 ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hMfin (ENNReal.le_tsum x)
  -- the drift is `P − M` in real values
  have hdrift : ∀ x : Σ R, G.Production R,
      π x.1 - ((G.mult x.1 x.2).sum fun S c => (c : ℝ) * π S) = (P x).toReal - (M x).toReal := by
    intro x
    have hsum : ∀ g : V → ℝ≥0∞, (∀ S, g S ≠ ⊤) → (∑' S, (G.mult x.1 x.2 S : ℝ≥0∞) * g S) ≠ ⊤ :=
      fun g hg => by
        rw [tsum_eq_sum (s := (G.mult x.1 x.2).support) fun S hS => by
          rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero, zero_mul]]
        exact ENNReal.sum_ne_top.2 fun S _ =>
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hg S)
    simp only [hP, hM]
    rw [ENNReal.toReal_add (hpt _) (hsum _ hmt), ENNReal.toReal_add (hmt _) (hsum _ hpt),
      toReal_tsum_mult_mul _ _ _ hmt, toReal_tsum_mult_mul _ _ _ hpt]
    have hπS : ∀ S, π S = (πp S).toReal - (πm S).toReal := fun S =>
      (ENNReal.toReal_ofReal_sub_toReal_ofReal_neg (π S)).symm
    have hsplit : ((G.mult x.1 x.2).sum fun S c => (c : ℝ) * π S) =
        ((G.mult x.1 x.2).sum fun S c => (c : ℝ) * (πp S).toReal) -
          ((G.mult x.1 x.2).sum fun S c => (c : ℝ) * (πm S).toReal) := by
      simp only [Finsupp.sum, ← Finset.sum_sub_distrib, hπS, mul_sub]
    rw [hsplit, hπS x.1]
    ring
  have hsumP : Summable fun x : Σ R, G.Production R => (P x).toReal * (N x.1 x.2).toReal := by
    simp_rw [← ENNReal.toReal_mul]
    exact ENNReal.summable_toReal hPfin
  have hsumM : Summable fun x : Σ R, G.Production R => (M x).toReal * (N x.1 x.2).toReal := by
    simp_rw [← ENNReal.toReal_mul]
    exact ENNReal.summable_toReal hMfin
  have hsumA : Summable fun x : Σ R, G.Production R =>
      (∑ i, ζ i * a i x.1 x.2) * (N x.1 x.2).toReal := by
    simp_rw [Finset.sum_mul, mul_assoc]
    exact summable_sum fun i _ => (ha i).mul_left (ζ i)
  -- assemble
  have hsplitr : ∀ x : Σ R, G.Production R,
      G.refusalReducedCost a ζ π x.1 x.2 * (N x.1 x.2).toReal =
        (∑ i, ζ i * a i x.1 x.2) * (N x.1 x.2).toReal +
          ((P x).toReal * (N x.1 x.2).toReal - (M x).toReal * (N x.1 x.2).toReal) := by
    intro x
    rw [refusalReducedCost, ← sub_mul, ← hdrift x]
    ring
  rw [show (fun x : Σ R, G.Production R =>
      G.refusalReducedCost a ζ π x.1 x.2 * (N x.1 x.2).toReal) = _ from funext hsplitr]
  convert hsumA.hasSum.add (hsumP.hasSum.sub hsumM.hasSum) using 1
  simp_rw [← ENNReal.toReal_mul]
  rw [← ENNReal.tsum_toReal_eq hPne, ← ENNReal.tsum_toReal_eq hMne, hPN, hMN]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum fun i _ => (ha i).mul_left (ζ i)]
  simp_rw [tsum_mul_left]
  have hA := hfinI πp hpB
  have hBm := hfinI πm hmB
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hpt s, hA⟩) hBm,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hmt s, hBm⟩) hA,
    ENNReal.toReal_add (hpt s) hA, ENNReal.toReal_add (hmt s) hBm]
  have := ENNReal.toReal_ofReal_sub_toReal_ofReal_neg (π s)
  simp only [hπp, hπm] at this ⊢
  linarith

/-- **The telescoping identity of the refusal certificate**: for `N` conserving flow with root
mass `𝟙_s` and of finite total, `π` bounded and every `Σ_p a_i(p) N(p)` convergent,
`Σ_p r(p) N(p) = Σ_i ζ_i Σ_p a_i(p) N(p) + π(s)`. -/
theorem tsum_refusalReducedCost_mul [DecidableEq V] {s : V} {N : ∀ R, G.Production R → ℝ≥0∞}
    (hc : G.ConservesFlow N (Pi.single s 1)) (htot : ∑' R, G.ruleMass N R ≠ ⊤) {k : ℕ}
    (a : Fin k → ∀ R, G.Production R → ℝ)
    (ha : ∀ i, Summable fun x : Σ R, G.Production R => a i x.1 x.2 * (N x.1 x.2).toReal)
    (ζ : Fin k → ℝ) (π : V → ℝ) {B : ℝ} (hπ : ∀ R, |π R| ≤ B) :
    ∑' x : Σ R, G.Production R, G.refusalReducedCost a ζ π x.1 x.2 * (N x.1 x.2).toReal =
      ∑ i, ζ i * ∑' x : Σ R, G.Production R, a i x.1 x.2 * (N x.1 x.2).toReal + π s :=
  (hasSum_refusalReducedCost_mul hc htot a ha ζ π hπ).tsum_eq

/-! ### Soundness -/

/-- **Under the conditions the reduced-cost sum is at most the value**: for `N` conserving flow with
root mass `𝟙_s`, of finite total and meeting the conditions, `ζ ≥ 0` and `π` bounded,
`Σ_p r(p) N(p) ≤ Σ_i ζ_i a_{i,0} + π(s)`. -/
theorem tsum_refusalReducedCost_mul_le_refusalValue [DecidableEq V] {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hc : G.ConservesFlow N (Pi.single s 1))
    (htot : ∑' R, G.ruleMass N R ≠ ⊤) {k : ℕ} {a : Fin k → ∀ R, G.Production R → ℝ}
    {abar : Fin k → ℝ} (hmeet : G.MeetsCountConditions a abar N) {ζ : Fin k → ℝ}
    (hζ : ∀ i, 0 ≤ ζ i) (π : V → ℝ) {B : ℝ} (hπ : ∀ R, |π R| ≤ B) :
    ∑' x : Σ R, G.Production R, G.refusalReducedCost a ζ π x.1 x.2 * (N x.1 x.2).toReal ≤
      Skeleton.refusalValue abar ζ π s := by
  rw [tsum_refusalReducedCost_mul hc htot a (fun i => (hmeet.2 i).1) ζ π hπ, Skeleton.refusalValue]
  exact add_le_add_left
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmeet.2 i).2 (hζ i)) _

/-- **The refusal certificate is sound for bounded potentials at finite total**: a vector that
conserves flow with root mass `𝟙_s`, has finite total and is positive on every production does
not meet count conditions that have a refusal certificate with bounded `π`. -/
theorem not_meetsCountConditions_of_isRefusalCertificate [DecidableEq V] {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hc : G.ConservesFlow N (Pi.single s 1))
    (htot : ∑' R, G.ruleMass N R ≠ ⊤) (hpos : ∀ R (p : G.Production R), N R p ≠ 0) {k : ℕ}
    {a : Fin k → ∀ R, G.Production R → ℝ} {abar : Fin k → ℝ} {ζ : Fin k → ℝ} {π : V → ℝ}
    (hcert : G.IsRefusalCertificate a abar s ζ π) {B : ℝ} (hπ : ∀ R, |π R| ≤ B) :
    ¬ G.MeetsCountConditions a abar N := by
  intro hmeet
  obtain ⟨hζ, hr, hval⟩ := hcert
  have hle := tsum_refusalReducedCost_mul_le_refusalValue hc htot hmeet hζ π hπ
  have hfin : ∀ R (p : G.Production R), N R p ≠ ⊤ := fun R p =>
    ne_top_of_le_ne_top htot ((ENNReal.le_tsum p).trans (ENNReal.le_tsum (f := G.ruleMass N) R))
  have hnn : ∀ x : Σ R, G.Production R,
      0 ≤ G.refusalReducedCost a ζ π x.1 x.2 * (N x.1 x.2).toReal := fun x =>
    mul_nonneg (hr _ _) ENNReal.toReal_nonneg
  rcases hval with hneg | ⟨hle0, R, p, hrp⟩
  · exact absurd (hle.trans_lt hneg) (not_lt.2 (tsum_nonneg hnn))
  · have hsum := (hasSum_refusalReducedCost_mul hc htot a (fun i => (hmeet.2 i).1) ζ π
      hπ).summable
    have hpos' : 0 < G.refusalReducedCost a ζ π R p * (N R p).toReal :=
      mul_pos hrp (ENNReal.toReal_pos (hpos R p) (hfin R p))
    have := hsum.le_tsum ⟨R, p⟩ (fun j _ => hnn j)
    linarith

/-- **Soundness at a law of finite expected size**: if a law has finite expected size from `s`
and positive expected uses at every production, its expected uses do not meet count conditions
that have a refusal certificate with bounded `π`. -/
theorem not_meetsCountConditions_treeLawExpectedUses (Q : G.ProperLaw) {s : V}
    (hsize : G.expectedSize Q.rows s ≠ ⊤)
    (hpos : ∀ R (p : G.Production R), G.treeLawExpectedUses Q.rows s R p ≠ 0) {k : ℕ}
    {a : Fin k → ∀ R, G.Production R → ℝ} {abar : Fin k → ℝ} {ζ : Fin k → ℝ} {π : V → ℝ}
    (hcert : G.IsRefusalCertificate a abar s ζ π) {B : ℝ} (hπ : ∀ R, |π R| ≤ B) :
    ¬ G.MeetsCountConditions a abar (G.treeLawExpectedUses Q.rows s) := by
  classical
  have hc : G.ConservesFlow (G.treeLawExpectedUses Q.rows s) (Pi.single s 1) :=
    (conservesFlow_mul_rows_iff Q (G.treeLawVisitation Q.rows s) s).2
        (treeLawVisitation_eq_single_add _ _)
  have htot : ∑' R, G.ruleMass (G.treeLawExpectedUses Q.rows s) R ≠ ⊤ := by
    have h := funext (ruleMass_expectedUses Q (G.treeLawVisitation Q.rows s))
    change ∑' R, G.ruleMass (fun R p => G.treeLawVisitation Q.rows s R * Q.rows R p) R ≠ ⊤
    rw [h]
    rw [expectedSize, potential_eq_tsum_treeLawVisitation_mul] at hsize
    simpa using hsize
  exact not_meetsCountConditions_of_isRefusalCertificate hc htot hpos hcert hπ

end CountableSkeleton

end PricedGrammars

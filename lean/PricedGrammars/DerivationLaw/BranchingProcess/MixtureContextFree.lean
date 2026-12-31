/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.MixtureSiblingDependence
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ConditionedImport

/-!
# Which arithmetic mixtures of two pricings are derivation laws of proper rows

Take two proper, strictly positive, subcritical row assignments `P`, `Q` on a skeleton
preconditioned at `s`, and `λ ∈ (0,1)`. The arithmetic mixture `λ μ_P + (1-λ) μ_Q` of their
derivation laws from `s` is the derivation law of a proper assignment iff (a) no production has two
reference occurrences at rules of `D*` (the rules where the rows differ and the rules reaching one)
and (b) there is a positive `κ` on `D*` with `κ s = 1` when `s ∈ D*`, and
`κ S = κ R · P(p|R)/Q(p|R)` whenever a production `p` of `R ∈ D*` references `S ∈ D*`. Neither
condition mentions `λ`.

## Main definitions

* `Skeleton.ReachesDiffer`, `Skeleton.NoTwoDiffering`, `Skeleton.IsPosteriorFactor` — `D*` and the
  criteria (a) and (b).
* `Skeleton.mixAssignment` — the assignment `(λκP + (1-λ)Q)/(λκ + 1 - λ)` on `D*`, `P` elsewhere.
* `Skeleton.mixtureLaw` — the mixture of the two derivation laws from `s`.
* `Skeleton.Ctx` — contexts with a hole.

## Main results

* `Skeleton.mixAssignment_spec` — under (a) and (b), `mixAssignment` is proper, strictly positive,
  subcritical, and its derivation law from `s` is the mixture.
* `Skeleton.noTwoDiffering_and_posteriorFactor_of_mixture_eq` — necessity of (a) and (b).
* `Skeleton.mixture_isDerivationLaw_iff` — the equivalence.
* `Skeleton.eq_mixAssignment_of_mixture_eq` — uniqueness of the producing assignment.

* `Skeleton.mixAssignment_apply_eq_varpi` — the rows of `mixAssignment` at a rule of `D*` are
  `ϖ_R P + (1 − ϖ_R) Q` with `ϖ_R = λκ(R)/(λκ(R) + 1 − λ)`; off `D*` they are those of `P`.
* `Skeleton.mixAssignment_apply_of_not_reachesDiffer` — off `D*` the rows are common, `P = Q`, and
  `mixAssignment` has them.

## Modeling decisions

* "Preconditioned at `s`" is `IsPreconditioned s`: every rule is reachable from `s`.
* The mixture rows are compared with the library's common-denominator form of `mixAssignment`.
* "Derivation law of a proper assignment" is `derivationMeasure A hA s` for a proper `A`.
* Criterion (a) counts the references `Σ S, Fin (mult R p S)` of the production, so multiplicity is
  counted.

## Scope

The skeleton is assumed preconditioned at `s` (every rule reachable),
which the necessity and uniqueness directions use; sufficiency does not. Rules unreachable from `s`
are not treated. The criteria are read at all of `D*`, not only inside the reach of `s`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Contexts with a hole -/

/-- A context from `R` with a hole at `T`: a chain of productions from `R` down to `T`, every
other reference occurrence along the chain completed by a derivation (the entry at the chosen
reference is ignored). -/
inductive Ctx (G : Skeleton V) (R : V) : V → Type _
  | here : Ctx G R R
  | up {T : V} (c : Ctx G R T) (q : G.Production T) (x : Σ S : V, Fin (G.mult T q S))
      (ch : ∀ y : Σ S : V, Fin (G.mult T q S), G.Derivation y.1) : Ctx G R x.1

namespace Ctx

/-- Filling the hole of a context with a derivation. -/
def fill : ∀ {R T : V}, Ctx G R T → G.Derivation T → G.Derivation R
  | _, _, .here, σ => σ
  | _, _, .up c q x ch, σ => c.fill (.node q (fun S j => Function.update ch x σ ⟨S, j⟩))

/-- The product of the rows over the nodes of a context off its hole. -/
def prob (Q : G.ProdFun) : ∀ {R T : V}, Ctx G R T → ℝ
  | _, _, .here => 1
  | _, _, .up (T := T) c q x ch =>
      c.prob Q * (Q T q * ∏ y ∈ Finset.univ.erase x, (ch y).prob Q)

end Ctx

lemma prob_node_update (Q : G.ProdFun) {T : V} (q : G.Production T)
    (x : Σ S : V, Fin (G.mult T q S)) (ch : ∀ y : Σ S : V, Fin (G.mult T q S), G.Derivation y.1)
    (σ : G.Derivation x.1) :
    (Derivation.node q (fun S j => Function.update ch x σ ⟨S, j⟩)).prob Q =
      (Q T q * ∏ y ∈ Finset.univ.erase x, (ch y).prob Q) * σ.prob Q := by
  rw [Derivation.prob_node]
  have : ∏ c : Σ S : V, Fin (G.mult T q S), (Function.update ch x σ c).prob Q =
      σ.prob Q * ∏ y ∈ Finset.univ.erase x, (ch y).prob Q := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun y hy => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [show (∏ c : Σ S : V, Fin (G.mult T q S), ((fun S j => Function.update ch x σ ⟨S, j⟩)
      c.1 c.2).prob Q) = _ from this]
  ring

lemma Ctx.prob_fill (Q : G.ProdFun) {R T : V} (c : Ctx G R T) (σ : G.Derivation T) :
    (c.fill σ).prob Q = c.prob Q * σ.prob Q := by
  induction c with
  | here => simp [Ctx.fill, Ctx.prob]
  | up c q x ch ih =>
      rw [Ctx.fill, ih, prob_node_update, Ctx.prob]
      ring

/-! ### The two criteria and the mixing assignment -/

/-- The rows of `P` and `Q` differ at the rule `R`. -/
def RowsDiffer (P Q : G.ProdFun) (R : V) : Prop := ∃ p : G.Production R, P R p ≠ Q R p

/-- `R` lies in `D*`: it is a rule where the rows of `P` and `Q` differ, or reaches one. -/
def ReachesDiffer (P Q : G.ProdFun) (R : V) : Prop := ∃ T, G.Reach R T ∧ RowsDiffer P Q T

/-- Criterion (a): no production has two references, counted with multiplicity, to rules of `D*`
(the rules where the rows of `P` and `Q` differ, and those reaching one). -/
def NoTwoDiffering (P Q : G.ProdFun) : Prop :=
  ∀ (R : V) (p : G.Production R) (x y : Σ S : V, Fin (G.mult R p S)),
    ReachesDiffer P Q x.1 → ReachesDiffer P Q y.1 → x = y

/-- Criterion (b): a positive function `κ` on `D*` (the rules where the rows of `P` and `Q` differ,
and those reaching one) with `κ s = 1` when `s ∈ D*`, and `κ S = κ R · P(p|R)/Q(p|R)` whenever a
production `p` of `R ∈ D*` references `S ∈ D*`. -/
def IsPosteriorFactor (P Q : G.ProdFun) (s : V) (κ : V → ℝ) : Prop :=
  (∀ R, ReachesDiffer P Q R → 0 < κ R) ∧ (ReachesDiffer P Q s → κ s = 1) ∧
    ∀ (R : V) (p : G.Production R) (S : V), ReachesDiffer P Q R → ReachesDiffer P Q S →
      G.mult R p S ≠ 0 → κ S = κ R * (P R p / Q R p)

open Classical in
/-- The assignment the criteria produce: `(λκ P + (1-λ) Q)/(λκ + 1 - λ)` on `D*` (the rules where
the rows of `P` and `Q` differ, and those reaching one), and `P` elsewhere. JUNK VALUE: `0` at a
rule of `D*` with `λκ + 1 - λ = 0`. -/
noncomputable def mixAssignment (P Q : G.ProdFun) (lam : ℝ) (κ : V → ℝ) : G.ProdFun :=
  fun R p => if ReachesDiffer P Q R then
    (lam * κ R * P R p + (1 - lam) * Q R p) / (lam * κ R + (1 - lam)) else P R p

/-- The arithmetic mixture of the derivation laws from `s` of two proper assignments. Inherits the
junk value of `Skeleton.derivationMeasure`: an assignment that is not subcritical enters with the
zero measure. The weights are `lam` and `1 − lam`; JUNK VALUE: a negative weight is read as `0`. -/
noncomputable def mixtureLaw (P Q : G.ProdFun) (hPp : G.IsProperLaw P) (hQp : G.IsProperLaw Q)
    (s : V) (lam : ℝ) : Measure (G.Derivation s) :=
  ENNReal.ofReal lam • G.derivationMeasure P hPp s +
    ENNReal.ofReal (1 - lam) • G.derivationMeasure Q hQp s

/-! ### Reach and equal rows -/

omit [DecidableEq V] in
lemma reach_of_mult_of_reach {R S T : V} (p : G.Production R) (hm : G.mult R p S ≠ 0)
    (h : G.Reach S T) : G.Reach R T := by
  induction h with
  | refl => exact .step .refl p trivial hm
  | step _ q hq hm' ih => exact .step ih q hq hm'

omit [DecidableEq V] in
lemma reachesDiffer_of_mult {P Q : G.ProdFun} {R S : V} (p : G.Production R)
    (hm : G.mult R p S ≠ 0) (h : ReachesDiffer P Q S) : ReachesDiffer P Q R := by
  obtain ⟨T, hT, hd⟩ := h
  exact ⟨T, reach_of_mult_of_reach p hm hT, hd⟩

omit [DecidableEq V] in
/-- Two assignments agreeing at every rule outside `D*` (the rules where the rows of `P` and `Q`
differ, and those reaching one) give equal likelihoods to a derivation from a rule outside `D*`. -/
lemma prob_congr_of_not_reachesDiffer {P Q : G.ProdFun} {F F' : G.ProdFun}
    (h : ∀ T, ¬ ReachesDiffer P Q T → ∀ q : G.Production T, F T q = F' T q) :
    ∀ {R : V}, ¬ ReachesDiffer P Q R → ∀ τ : G.Derivation R, τ.prob F = τ.prob F'
  | R, hR, .node p ch => by
      rw [Derivation.prob_node, Derivation.prob_node, h R hR p]
      congr 1
      refine Finset.prod_congr rfl fun c _ => ?_
      exact prob_congr_of_not_reachesDiffer h
        (fun hc => hR (reachesDiffer_of_mult p c.2.pos.ne' hc)) _

omit [DecidableEq V] in
lemma rows_eq_of_not_reachesDiffer {P Q : G.ProdFun} {T : V} (hT : ¬ ReachesDiffer P Q T)
    (q : G.Production T) : P T q = Q T q := by
  by_contra hne
  exact hT ⟨T, .refl, q, hne⟩

omit [DecidableEq V] in
/-- Off `D*` (the rules where the rows of `P` and `Q` differ, and those reaching one) the producing
assignment has the rows of `P`. -/
lemma mixAssignment_apply_of_not {P Q : G.ProdFun} {lam : ℝ} {κ : V → ℝ} {T : V}
    (hT : ¬ ReachesDiffer P Q T) (q : G.Production T) :
    mixAssignment P Q lam κ T q = P T q := by
  unfold mixAssignment
  rw [if_neg hT]

omit [DecidableEq V] in
/-- On `D*` (the rules where the rows of `P` and `Q` differ, and those reaching one) the producing
assignment's subtree law is the posterior mixture. Here `P` and `Q` are strictly positive,
`0 < λ < 1`, no production has two references to rules of `D*`, and `κ` is a posterior factor for
`P`, `Q` and `s`. -/
lemma prob_mixAssignment_mul {P Q : G.ProdFun} (hPpos : G.IsPositiveLaw P)
    (hQpos : G.IsPositiveLaw Q) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {s : V}
    (ha : NoTwoDiffering P Q) {κ : V → ℝ} (hb : IsPosteriorFactor P Q s κ) :
    ∀ {R : V}, ReachesDiffer P Q R → ∀ τ : G.Derivation R,
      τ.prob (mixAssignment P Q lam κ) * (lam * κ R + (1 - lam)) =
        lam * κ R * τ.prob P + (1 - lam) * τ.prob Q
  | R, hR, .node p ch => by
      classical
      have hl0 := hlam.1
      have hl1 := hlam.2
      have hκR := hb.1 R hR
      have hDR : 0 < lam * κ R + (1 - lam) := by nlinarith
      have hAR : mixAssignment P Q lam κ R p =
          (lam * κ R * P R p + (1 - lam) * Q R p) / (lam * κ R + (1 - lam)) := by
        unfold mixAssignment
        rw [if_pos hR]
      have hoff : ∀ c : Σ S : V, Fin (G.mult R p S), ¬ ReachesDiffer P Q c.1 →
          (ch c.1 c.2).prob (mixAssignment P Q lam κ) = (ch c.1 c.2).prob P ∧
          (ch c.1 c.2).prob P = (ch c.1 c.2).prob Q := fun c hc =>
        ⟨prob_congr_of_not_reachesDiffer (fun T hT q => mixAssignment_apply_of_not hT q) hc _,
          prob_congr_of_not_reachesDiffer (fun T hT q => rows_eq_of_not_reachesDiffer hT q) hc _⟩
      rw [Derivation.prob_node, Derivation.prob_node, Derivation.prob_node, hAR]
      by_cases hx : ∃ x : Σ S : V, Fin (G.mult R p S), ReachesDiffer P Q x.1
      · obtain ⟨x, hxD⟩ := hx
        have hother : ∀ c ∈ Finset.univ.erase x, ¬ ReachesDiffer P Q c.1 := fun c hc hcD =>
          Finset.ne_of_mem_erase hc (ha R p c x hcD hxD)
        have hXA : ∏ c ∈ Finset.univ.erase x, (ch c.1 c.2).prob (mixAssignment P Q lam κ) =
            ∏ c ∈ Finset.univ.erase x, (ch c.1 c.2).prob P :=
          Finset.prod_congr rfl fun c hc => (hoff c (hother c hc)).1
        have hXQ : ∏ c ∈ Finset.univ.erase x, (ch c.1 c.2).prob P =
            ∏ c ∈ Finset.univ.erase x, (ch c.1 c.2).prob Q :=
          Finset.prod_congr rfl fun c hc => (hoff c (hother c hc)).2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
          ← Finset.mul_prod_erase Finset.univ (fun c : Σ S : V, Fin (G.mult R p S) =>
            (ch c.1 c.2).prob P) (Finset.mem_univ x),
          ← Finset.mul_prod_erase Finset.univ (fun c : Σ S : V, Fin (G.mult R p S) =>
            (ch c.1 c.2).prob Q) (Finset.mem_univ x), hXA, ← hXQ]
        have ih := prob_mixAssignment_mul hPpos hQpos hlam ha hb hxD (ch x.1 x.2)
        have hκS := hb.2.2 R p x.1 hR hxD x.2.pos.ne'
        have hκSpos := hb.1 x.1 hxD
        have hDS : 0 < lam * κ x.1 + (1 - lam) := by nlinarith
        have hQp := hQpos R p
        set X := ∏ c ∈ Finset.univ.erase x, (ch c.1 c.2).prob P
        set a := (ch x.1 x.2).prob (mixAssignment P Q lam κ)
        have ha' : a = (lam * κ x.1 * (ch x.1 x.2).prob P + (1 - lam) * (ch x.1 x.2).prob Q) /
            (lam * κ x.1 + (1 - lam)) := by
          rw [eq_div_iff hDS.ne']; exact ih
        rw [ha']
        obtain ⟨t, ht⟩ : ∃ t, t = P R p / Q R p := ⟨_, rfl⟩
        have hP : P R p = t * Q R p := by rw [ht]; field_simp
        rw [← ht] at hκS
        rw [hκS] at hDS ⊢
        rw [hP]
        have hNR : lam * κ R * (t * Q R p) + (1 - lam) * Q R p =
            Q R p * (lam * (κ R * t) + (1 - lam)) := by ring
        rw [hNR]
        generalize hDd : lam * (κ R * t) + (1 - lam) = D at hDS ⊢
        generalize hDR' : lam * κ R + (1 - lam) = DR at hDR ⊢
        have hD0 : D ≠ 0 := hDS.ne'
        have hDR0 : DR ≠ 0 := hDR.ne'
        field_simp
      · push Not at hx
        have hXA : ∏ c : Σ S : V, Fin (G.mult R p S),
            (ch c.1 c.2).prob (mixAssignment P Q lam κ) =
            ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob P :=
          Finset.prod_congr rfl fun c _ => (hoff c (hx c)).1
        have hXQ : ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob P =
            ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob Q :=
          Finset.prod_congr rfl fun c _ => (hoff c (hx c)).2
        rw [hXA, ← hXQ]
        field_simp

/-! ### Sufficiency: the producing assignment -/

omit [DecidableEq V] in
lemma mixAssignment_properLaw {P Q : G.ProdFun} (hPp : G.IsProperLaw P) (hQp : G.IsProperLaw Q)
    (hPpos : G.IsPositiveLaw P) (hQpos : G.IsPositiveLaw Q) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {s : V} {κ : V → ℝ} (hb : IsPosteriorFactor P Q s κ) :
    G.IsProperLaw (mixAssignment P Q lam κ) ∧ G.IsPositiveLaw (mixAssignment P Q lam κ) := by
  have hl0 := hlam.1
  have hl1 := hlam.2
  have hpos : G.IsPositiveLaw (mixAssignment P Q lam κ) := by
    intro R p
    unfold mixAssignment
    by_cases hR : ReachesDiffer P Q R
    · rw [if_pos hR]
      have := hb.1 R hR
      have := hPpos R p
      have := hQpos R p
      positivity
    · rw [if_neg hR]; exact hPpos R p
  refine ⟨⟨fun R p => (hpos R p).le, fun R => ?_⟩, hpos⟩
  unfold mixAssignment
  by_cases hR : ReachesDiffer P Q R
  · simp only [if_pos hR]
    have hD : 0 < lam * κ R + (1 - lam) := by have := hb.1 R hR; nlinarith
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hPp.2 R,
      hQp.2 R, div_eq_one_iff_eq hD.ne']
    ring
  · simp only [if_neg hR]; exact hPp.2 R

omit [DecidableEq V] in
lemma exists_theta_prob_mixAssignment {P Q : G.ProdFun} (hPpos : G.IsPositiveLaw P)
    (hQpos : G.IsPositiveLaw Q) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {s : V}
    (ha : NoTwoDiffering P Q) {κ : V → ℝ} (hb : IsPosteriorFactor P Q s κ) (T : V) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ τ : G.Derivation T,
      τ.prob (mixAssignment P Q lam κ) = θ * τ.prob P + (1 - θ) * τ.prob Q := by
  have hl0 := hlam.1
  have hl1 := hlam.2
  by_cases hT : ReachesDiffer P Q T
  · have hκ := hb.1 T hT
    have hD : 0 < lam * κ T + (1 - lam) := by nlinarith
    refine ⟨lam * κ T / (lam * κ T + (1 - lam)), by positivity, ?_, fun τ => ?_⟩
    · rw [div_le_one hD]; linarith
    · have h := prob_mixAssignment_mul hPpos hQpos hlam ha hb hT τ
      have : 1 - lam * κ T / (lam * κ T + (1 - lam)) = (1 - lam) / (lam * κ T + (1 - lam)) := by
        field_simp; ring
      rw [this, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h, mul_div_assoc,
        div_self hD.ne', mul_one]
  · refine ⟨1, zero_le_one, le_rfl, fun τ => ?_⟩
    rw [prob_congr_of_not_reachesDiffer (F' := P) (fun T hT q => mixAssignment_apply_of_not hT q)
      hT τ]
    ring

lemma isSubcriticalLaw_mixAssignment {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hQp : G.IsProperLaw Q) (hPpos : G.IsPositiveLaw P) (hQpos : G.IsPositiveLaw Q)
    (hPsub : G.IsSubcriticalLaw P) (hQsub : G.IsSubcriticalLaw Q) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {s : V} (ha : NoTwoDiffering P Q) {κ : V → ℝ}
    (hb : IsPosteriorFactor P Q s κ) : G.IsSubcriticalLaw (mixAssignment P Q lam κ) := by
  have hApp := mixAssignment_properLaw hPp hQp hPpos hQpos hlam hb
  refine isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top hApp.1 (fun T => ?_) (fun T => ?_)
  · obtain ⟨θ, h0, h1, h⟩ := exists_theta_prob_mixAssignment hPpos hQpos hlam ha hb T
    have hP := tsum_ofReal_prob_eq_one hPp hPsub T
    have hQ := tsum_ofReal_prob_eq_one hQp hQsub T
    have hτ : ∀ τ : G.Derivation T, ENNReal.ofReal (τ.prob (mixAssignment P Q lam κ)) =
        ENNReal.ofReal θ * ENNReal.ofReal (τ.prob P) +
          ENNReal.ofReal (1 - θ) * ENNReal.ofReal (τ.prob Q) := fun τ => by
      rw [h τ, ENNReal.ofReal_add (mul_nonneg h0 (Derivation.prob_nonneg hPp.1 τ))
        (mul_nonneg (by linarith) (Derivation.prob_nonneg hQp.1 τ)),
        ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (by linarith)]
    simp_rw [hτ]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hP, hQ, mul_one, mul_one,
      ← ENNReal.ofReal_add h0 (by linarith)]
    simp
  · obtain ⟨θ, h0, h1, h⟩ := exists_theta_prob_mixAssignment hPpos hQpos hlam ha hb T
    have hle : ∀ τ : G.Derivation T, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob (mixAssignment P Q lam κ)) ≤
          (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob P) +
            (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) := fun τ => by
      rw [← mul_add]
      refine mul_le_mul_right ?_ _
      rw [h τ, ← ENNReal.ofReal_add (Derivation.prob_nonneg hPp.1 τ)
        (Derivation.prob_nonneg hQp.1 τ)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Derivation.prob_nonneg hPp.1 τ
      have := Derivation.prob_nonneg hQp.1 τ
      nlinarith
    refine ne_top_of_le_ne_top ?_ ((ENNReal.tsum_le_tsum hle).trans_eq ENNReal.tsum_add)
    exact ENNReal.add_ne_top.mpr ⟨tsum_nodeCount_mul_ofReal_prob_ne_top hPp hPsub T,
      tsum_nodeCount_mul_ofReal_prob_ne_top hQp hQsub T⟩

/-! ### Uniqueness -/

/-- Equal derivation laws from `s` force equal rows at every rule that `B` visits from `s`, when `B`
is subcritical and the derivation law of `A` is subcritical. Here `A` and `B` are proper. -/
lemma rows_eq_of_measure_eq_of_ne_zero {A B : G.ProdFun} (hA : G.IsProperLaw A)
    (hB : G.IsProperLaw B) (hBsub : G.IsSubcriticalLaw B) {s : V}
    (hLA : DerivationLaw.IsSubcritical (G.rowsLaw A hA))
    (h : G.derivationMeasure A hA s = G.derivationMeasure B hB s) {R : V}
    (hR : (0 : ℝ) < G.expectedVisits B hB s R) (p : G.Production R) : A R p = B R p := by
  have hN : G.expectedVisits B hB s R =
      Matrix.neumannSolve (G.meanMatrix B).transpose (Pi.single s 1) R :=
    congrFun (VisitationNeumann.expectedVisits_eq_neumannSolve G hB hBsub s) R
  set N := Matrix.neumannSolve (G.meanMatrix B).transpose (Pi.single s 1) R with hNdef
  have hv : ∫⁻ τ, (τ.visitCount R : ℝ≥0∞) ∂G.derivationMeasure A hA s = ENNReal.ofReal N := by
    rw [h, VisitationNeumann.lintegral_visitCount_eq_ofReal G hB hBsub s R]
  have hu : ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.derivationMeasure A hA s =
      ENNReal.ofReal (N * B R p) := by
    rw [h, VisitationNeumann.lintegral_useCount_eq_ofReal G hB hBsub s p]
  have hAv : ∫⁻ τ, (τ.visitCount R : ℝ≥0∞) ∂G.derivationMeasure A hA s =
      PMF.expect (DerivationLaw.derivPMF (G.rowsLaw A hA) hLA s)
        (fun w => DerivationLaw.derivVisits G w R) := by
    rw [G.derivationMeasure_of_isSubcritical A hA s hLA,
      show (fun τ : G.Derivation s => ((τ.visitCount R : ℕ) : ℝ≥0∞))
        = fun τ => DerivationLaw.derivVisits G τ R from
          funext fun τ => VisitationNeumann.visitCount_cast R τ,
      PMF.lintegral_toMeasure]
  have hAu : ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.derivationMeasure A hA s =
      PMF.expect (DerivationLaw.derivPMF (G.rowsLaw A hA) hLA s)
        (fun w => DerivationLaw.derivProductionCount G p w) := by
    rw [G.derivationMeasure_of_isSubcritical A hA s hLA,
      show (fun τ : G.Derivation s => ((τ.useCount ⟨R, p⟩ : ℕ) : ℝ≥0∞))
        = fun τ => DerivationLaw.derivProductionCount G p τ from
          funext fun τ => VisitationNeumann.useCount_cast p τ,
      PMF.lintegral_toMeasure]
  have hedge : (G.rowsLaw A hA).productionLaw R p = ENNReal.ofReal (A R p) := by
    rw [Skeleton.rowsLaw_eq_ofAssignment G hA]
    exact DerivationLaw.productionLaw_ofAssignment p
  rw [hAu, DerivationLaw.expect_derivProductionCount _ hLA p s, ← hAv, hv, hedge] at hu
  have hNpos : 0 < N := hN ▸ hR
  rw [ENNReal.ofReal_mul hNpos.le] at hu
  have := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hNpos).ne' ENNReal.ofReal_ne_top).1 hu
  exact (ENNReal.ofReal_eq_ofReal_iff (hA.1 R p) (hB.1 R p)).1 this

/-! ### The theorems -/

/-- **The producing assignment**: `mixAssignment P Q λ κ` is proper, strictly positive, subcritical,
and its derivation law from `s` is the mixture, with weights `λ` and `1 − λ`, of the derivation laws
of `P` and `Q`. Here `P` and `Q` are proper, strictly positive and subcritical, `0 < λ < 1`, no
production has two references to rules of `D*` (the rules where the rows of `P` and `Q` differ, and
those reaching one), and `κ` is a posterior factor: positive on `D*`, `1` at `s` when `s ∈ D*`, with
`κ S = κ R · P(p|R)/Q(p|R)` whenever a production `p` of `R ∈ D*` references `S ∈ D*`. -/
theorem mixAssignment_spec {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (ha : NoTwoDiffering P Q) {κ : V → ℝ} (hb : IsPosteriorFactor P Q s κ) :
    ∃ hA : G.IsProperLaw (mixAssignment P Q lam κ),
      G.IsPositiveLaw (mixAssignment P Q lam κ) ∧ G.IsSubcriticalLaw (mixAssignment P Q lam κ) ∧
        mixtureLaw P Q hPp hQp s lam = G.derivationMeasure (mixAssignment P Q lam κ) hA s := by
  obtain ⟨hAp, hApos⟩ := mixAssignment_properLaw hPp hQp hPpos hQpos hlam hb
  have hAsub := isSubcriticalLaw_mixAssignment hPp hQp hPpos hQpos hPsub hQsub hlam ha hb
  refine ⟨hAp, hApos, hAsub, ?_⟩
  refine Measure.ext_iff_singleton.mpr fun τ => ?_
  have hpt : τ.prob (mixAssignment P Q lam κ) = lam * τ.prob P + (1 - lam) * τ.prob Q := by
    by_cases hs : ReachesDiffer P Q s
    · have h := prob_mixAssignment_mul hPpos hQpos hlam ha hb hs τ
      rw [hb.2.1 hs] at h
      simpa using h
    · rw [prob_congr_of_not_reachesDiffer (F' := P)
        (fun T hT q => mixAssignment_apply_of_not hT q) hs τ,
        ← prob_congr_of_not_reachesDiffer (F := P) (F' := Q)
        (fun T hT q => rows_eq_of_not_reachesDiffer hT q) hs τ]
      ring
  have hP0 := Derivation.prob_nonneg hPp.1 τ
  have hQ0 := Derivation.prob_nonneg hQp.1 τ
  unfold mixtureLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    RootConditioning.derivationMeasure_singleton G hPp hPsub,
    RootConditioning.derivationMeasure_singleton G hQp hQsub,
    RootConditioning.derivationMeasure_singleton G hAp hAsub, hpt,
    ENNReal.ofReal_add (mul_nonneg hlam.1.le hP0) (mul_nonneg (by linarith [hlam.2]) hQ0),
    ENNReal.ofReal_mul hlam.1.le, ENNReal.ofReal_mul (by linarith [hlam.2])]

/-- **Uniqueness**: under (a) and (b), any proper assignment whose derivation law from `s` is the
mixture is `mixAssignment` (so the answer does not depend on `λ` beyond the formula). Here `G` is
preconditioned at `s`, `P` and `Q` are proper, strictly positive and subcritical, `0 < λ < 1` and
`κ` is a posterior factor of `P` and `Q`. No production has two references to rules at or above a
rule where `P` and `Q` differ. -/
theorem eq_mixAssignment_of_mixture_eq {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hpre : G.IsPreconditioned s) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (ha : NoTwoDiffering P Q) {κ : V → ℝ} (hb : IsPosteriorFactor P Q s κ)
    {A : G.ProdFun} (hA : G.IsProperLaw A)
    (h : mixtureLaw P Q hPp hQp s lam = G.derivationMeasure A hA s) :
    A = mixAssignment P Q lam κ := by
  obtain ⟨hB, hBpos, hBsub, hmix⟩ := mixAssignment_spec hPp hPpos hPsub hQp hQpos hQsub hlam ha hb
  have hAB : G.derivationMeasure A hA s = G.derivationMeasure _ hB s := h.symm.trans hmix
  have hprob := isProbabilityMeasure_derivationMeasure hB hBsub s
  have hLA : DerivationLaw.IsSubcritical (G.rowsLaw A hA) :=
    isSubcritical_rowsLaw_of_ne_zero (A := Set.univ) (by
      rw [hAB]; simp)
  funext R p
  exact rows_eq_of_measure_eq_of_ne_zero hA hB hBsub hLA hAB
    (DivergenceRigidity.expectedVisits_pos_of_reach hB hBpos hBsub (hpre R)) p

/-! ### Necessity -/

lemma Ctx.prob_pos {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {R T : V} (c : Ctx G R T) :
    0 < c.prob Q := by
  induction c with
  | here => simp [Ctx.prob]
  | up c q x ch ih =>
      rw [Ctx.prob]
      refine mul_pos ih (mul_pos (hQ _ q) (Finset.prod_pos fun y _ => ?_))
      exact RootConditioning.prob_pos hQ (ch y)

lemma Ctx.prob_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R T : V} (c : Ctx G R T) :
    0 ≤ c.prob Q := by
  induction c with
  | here => simp [Ctx.prob]
  | up c q x ch ih =>
      rw [Ctx.prob]
      exact mul_nonneg ih (mul_nonneg (hQ.1 _ q)
        (Finset.prod_nonneg fun y _ => Derivation.prob_nonneg hQ.1 (ch y)))

omit [DecidableEq V] in
/-- With a derivation from every rule, every reachable rule has a context from the start. -/
lemma exists_ctx (hne : ∀ T : V, Nonempty (G.Derivation T)) {s R : V} (h : G.Reach s R) :
    Nonempty (Ctx G s R) := by
  induction h with
  | refl => exact ⟨.here⟩
  | @step T' T _ q _ hm ih =>
      obtain ⟨c⟩ := ih
      exact ⟨.up c q ⟨T, ⟨0, Nat.pos_of_ne_zero hm⟩⟩ (fun y => (hne y.1).some)⟩

lemma tsum_ofReal_prob_of_isSubcritical {A : G.ProdFun} (hA : G.IsProperLaw A)
    (hL : DerivationLaw.IsSubcritical (G.rowsLaw A hA)) (T : V) :
    ∑' τ : G.Derivation T, ENNReal.ofReal (τ.prob A) = 1 := by
  have := (DerivationLaw.derivPMF (G.rowsLaw A hA) hL T).tsum_coe
  simp_rw [DerivationLaw.derivPMF_apply, weight_rowsLaw] at this
  exact this

lemma ratio_unique {a b a' b' pA pP pQ : ℝ} (ha : 0 < a) (hd : pP ≠ pQ)
    (h1 : (a + b) * pA = a * pP + b * pQ) (h2 : (a' + b') * pA = a' * pP + b' * pQ) :
    a * b' = a' * b := by
  have hu : pA - pQ ≠ 0 := by
    intro hu
    have : a * (pP - pQ) = 0 := by linear_combination (a + b) * hu - h1
    rcases mul_eq_zero.1 this with h | h
    · exact ha.ne' h
    · exact hd (sub_eq_zero.1 h)
  have : (a * b' - a' * b) * (pA - pQ) = 0 := by
    linear_combination a * h2 - a' * h1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hu

/-- **Necessity of (a) and (b)**: a mixture that is a derivation law of proper rows satisfies the
sibling-independence criterion and has a posterior factor. Here `G` is preconditioned at `s`, `P`
and `Q` are proper, strictly positive and subcritical, and the mixing weight `λ` satisfies `0 < λ <
1`. -/
theorem noTwoDiffering_and_posteriorFactor_of_mixture_eq {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hpre : G.IsPreconditioned s) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {A : G.ProdFun} (hA : G.IsProperLaw A)
    (h : mixtureLaw P Q hPp hQp s lam = G.derivationMeasure A hA s) :
    NoTwoDiffering P Q ∧ ∃ κ : V → ℝ, IsPosteriorFactor P Q s κ := by
  classical
  have hl0 := hlam.1
  have hl1 : 0 < 1 - lam := by linarith [hlam.2]
  have hDP := isDrawnRows_of_laws hPp hPpos hPsub
  have hDQ := isDrawnRows_of_laws hQp hQpos hQsub
  have ha : NoTwoDiffering P Q := by
    intro R p x y hx hy
    by_contra hxy
    obtain ⟨Tx, hTx, qx, hqx⟩ := hx
    obtain ⟨Ty, hTy, qy, hqy⟩ := hy
    exact mixture_ne_derivationMeasure P Q hDP hDQ hPp hQp s lam hlam R
      (G.mem_reachSet.2 (hpre R)) p y x (Ne.symm hxy)
      ⟨Ty, G.mem_reachSet.2 hTy, qy, hqy⟩ ⟨Tx, G.mem_reachSet.2 hTx, qx, hqx⟩ A hA h.symm.symm
  have hprobP := isProbabilityMeasure_derivationMeasure hPp hPsub s
  have hprobQ := isProbabilityMeasure_derivationMeasure hQp hQsub s
  have hne : ∀ T : V, Nonempty (G.Derivation T) := fun T => by
    rcases isEmpty_or_nonempty (G.Derivation T) with hE | hE
    · exfalso
      have := isProbabilityMeasure_derivationMeasure hPp hPsub T
      have := measure_univ (μ := G.derivationMeasure P hPp T)
      rw [Set.univ_eq_empty_iff.mpr hE, measure_empty] at this
      exact zero_ne_one this
    · exact hE
  have hLA : DerivationLaw.IsSubcritical (G.rowsLaw A hA) :=
    isSubcritical_rowsLaw_of_ne_zero (A := Set.univ) (by
      rw [← h]
      unfold mixtureLaw
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hl0.le hl1.le]
      simp)
  have hpt : ∀ τ : G.Derivation s,
      τ.prob A = lam * τ.prob P + (1 - lam) * τ.prob Q := fun τ => by
    have h1 : G.derivationMeasure A hA s {τ} = ENNReal.ofReal (τ.prob A) := by
      rw [G.derivationMeasure_of_isSubcritical A hA s hLA, PMF.toMeasure_apply_singleton _ _
        (MeasurableSet.singleton τ), DerivationLaw.derivPMF_apply, weight_rowsLaw]
    have h2 : mixtureLaw P Q hPp hQp s lam {τ} =
        ENNReal.ofReal (lam * τ.prob P + (1 - lam) * τ.prob Q) := by
      have hP0 := Derivation.prob_nonneg hPp.1 τ
      have hQ0 := Derivation.prob_nonneg hQp.1 τ
      unfold mixtureLaw
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        RootConditioning.derivationMeasure_singleton G hPp hPsub,
        RootConditioning.derivationMeasure_singleton G hQp hQsub,
        ENNReal.ofReal_add (mul_nonneg hl0.le hP0) (mul_nonneg hl1.le hQ0),
        ENNReal.ofReal_mul hl0.le, ENNReal.ofReal_mul hl1.le]
    rw [h, h1] at h2
    exact (ENNReal.ofReal_eq_ofReal_iff (Derivation.prob_nonneg hA.1 τ)
      (add_nonneg (mul_nonneg hl0.le (Derivation.prob_nonneg hPp.1 τ))
        (mul_nonneg hl1.le (Derivation.prob_nonneg hQp.1 τ)))).1 h2
  have hctx : ∀ {R : V} (c : Ctx G s R) (σ : G.Derivation R),
      c.prob A * σ.prob A =
        lam * (c.prob P * σ.prob P) + (1 - lam) * (c.prob Q * σ.prob Q) :=
    fun c σ => by
      have := hpt (c.fill σ)
      rwa [Ctx.prob_fill, Ctx.prob_fill, Ctx.prob_fill] at this
  have hmass : ∀ {R : V} (c : Ctx G s R),
      c.prob A = lam * c.prob P + (1 - lam) * c.prob Q := fun {R} c => by
    have hA0 := Ctx.prob_nonneg hA c
    have hP0 := Ctx.prob_nonneg hPp c
    have hQ0 := Ctx.prob_nonneg hQp c
    have hpt' : ∀ σ : G.Derivation R, ENNReal.ofReal (c.prob A) *
        ENNReal.ofReal (σ.prob A) = ENNReal.ofReal (lam * c.prob P) *
          ENNReal.ofReal (σ.prob P) + ENNReal.ofReal ((1 - lam) * c.prob Q) *
            ENNReal.ofReal (σ.prob Q) := fun σ => by
      have hPσ := Derivation.prob_nonneg hPp.1 σ
      have hQσ := Derivation.prob_nonneg hQp.1 σ
      rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (mul_nonneg hl0.le hP0),
        ← ENNReal.ofReal_mul (mul_nonneg hl1.le hQ0), ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg hl0.le hP0) hPσ) (mul_nonneg (mul_nonneg hl1.le hQ0) hQσ)]
      congr 1
      rw [hctx c σ]; ring
    have := congrArg (fun f : G.Derivation R → ℝ≥0∞ => ∑' σ, f σ) (funext hpt')
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      tsum_ofReal_prob_of_isSubcritical hA hLA R, tsum_ofReal_prob_eq_one hPp hPsub R,
      tsum_ofReal_prob_eq_one hQp hQsub R, mul_one, mul_one, mul_one,
      ← ENNReal.ofReal_add (mul_nonneg hl0.le hP0) (mul_nonneg hl1.le hQ0)] at this
    exact (ENNReal.ofReal_eq_ofReal_iff hA0
      (add_nonneg (mul_nonneg hl0.le hP0) (mul_nonneg hl1.le hQ0))).1 this
  have hratio : ∀ {R : V}, ReachesDiffer P Q R → ∀ (c c' : Ctx G s R),
      c.prob P * c'.prob Q = c'.prob P * c.prob Q := fun {R} hR c c' => by
    obtain ⟨T, hT, qT, hqT⟩ := hR
    obtain ⟨σ, hσ⟩ := exists_derivationMeasure_singleton_ne hPp hPpos hPsub hQp hQsub
      (S := R) ⟨T, G.mem_reachSet.2 hT, qT, hqT⟩
    rw [RootConditioning.derivationMeasure_singleton G hPp hPsub,
      RootConditioning.derivationMeasure_singleton G hQp hQsub] at hσ
    have hd : σ.prob P ≠ σ.prob Q := fun e => hσ (by rw [e])
    have h1 := hctx c σ
    have h2 := hctx c' σ
    rw [hmass c] at h1
    rw [hmass c'] at h2
    have hk := ratio_unique (a := lam * c.prob P) (b := (1 - lam) * c.prob Q)
      (a' := lam * c'.prob P) (b' := (1 - lam) * c'.prob Q) (pA := σ.prob A)
      (pP := σ.prob P) (pQ := σ.prob Q)
      (mul_pos hl0 (Ctx.prob_pos hPpos c)) hd (by linear_combination h1)
      (by linear_combination h2)
    have : lam * (1 - lam) * (c.prob P * c'.prob Q - c'.prob P * c.prob Q) = 0 := by
      linear_combination hk
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (mul_pos hl0 hl1).ne'
    · linarith
  let ctxOf : ∀ R : V, Ctx G s R := fun R => (exists_ctx hne (hpre R)).some
  refine ⟨ha, fun R => (ctxOf R).prob P / (ctxOf R).prob Q, ?_, ?_, ?_⟩
  · intro R _
    exact div_pos (Ctx.prob_pos hPpos _) (Ctx.prob_pos hQpos _)
  · intro hs
    have := hratio hs (ctxOf s) .here
    simp only [Ctx.prob, mul_one, one_mul] at this
    simp only
    rw [div_eq_one_iff_eq (Ctx.prob_pos hQpos _).ne']
    simpa using this
  · intro R p S hR hS hm
    let x : Σ S' : V, Fin (G.mult R p S') := ⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩
    let ch : ∀ y : Σ S' : V, Fin (G.mult R p S'), G.Derivation y.1 := fun y => (hne y.1).some
    let c' : Ctx G s S := Ctx.up (ctxOf R) p x ch
    have hκ := hratio hS (ctxOf S) c'
    have hprod : ∏ y ∈ Finset.univ.erase x, (ch y).prob P =
        ∏ y ∈ Finset.univ.erase x, (ch y).prob Q :=
      Finset.prod_congr rfl fun y hy =>
        prob_congr_of_not_reachesDiffer (F := P) (F' := Q)
          (fun T hT q => rows_eq_of_not_reachesDiffer hT q)
          (fun hD => Finset.ne_of_mem_erase hy (ha R p y x hD hS)) (ch y)
    have hprodpos : 0 < ∏ y ∈ Finset.univ.erase x, (ch y).prob Q :=
      Finset.prod_pos fun y _ => RootConditioning.prob_pos hQpos (ch y)
    have hwP : c'.prob P =
        (ctxOf R).prob P * (P R p * ∏ y ∈ Finset.univ.erase x, (ch y).prob Q) := by
      simp only [c', Ctx.prob, hprod]
    have hwQ : c'.prob Q =
        (ctxOf R).prob Q * (Q R p * ∏ y ∈ Finset.univ.erase x, (ch y).prob Q) := by
      simp only [c', Ctx.prob]
    rw [hwP, hwQ] at hκ
    have h1 := (Ctx.prob_pos hQpos (ctxOf S)).ne'
    have h2 := (Ctx.prob_pos hQpos (ctxOf R)).ne'
    have h3 := (hQpos R p).ne'
    change (ctxOf S).prob P / (ctxOf S).prob Q =
      (ctxOf R).prob P / (ctxOf R).prob Q * (P R p / Q R p)
    rw [div_mul_div_comm, div_eq_div_iff h1 (mul_ne_zero h2 h3)]
    apply mul_right_cancel₀ hprodpos.ne'
    linear_combination hκ

/-- **Which mixtures are context-free.** On a skeleton preconditioned at `s`, for proper, strictly
positive, subcritical `P`, `Q` and `λ ∈ (0,1)`, the mixture of their derivation laws from `s` is the
derivation law of a proper assignment iff no production has two references to rules of `D*` (the
rules where the rows of `P` and `Q` differ, and those reaching one) and there is a posterior factor:
a `κ`, positive on `D*`, `1` at `s` when `s ∈ D*`, with `κ S = κ R · P(p|R)/Q(p|R)` whenever a
production `p` of `R ∈ D*` references `S ∈ D*`. -/
theorem mixture_isDerivationLaw_iff {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hpre : G.IsPreconditioned s) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ (A : G.ProdFun) (hA : G.IsProperLaw A),
        mixtureLaw P Q hPp hQp s lam = G.derivationMeasure A hA s) ↔
      NoTwoDiffering P Q ∧ ∃ κ : V → ℝ, IsPosteriorFactor P Q s κ := by
  refine ⟨fun ⟨A, hA, h⟩ => noTwoDiffering_and_posteriorFactor_of_mixture_eq hPp hPpos hPsub hQp
    hQpos hQsub hpre hlam hA h, fun ⟨ha, κ, hb⟩ => ?_⟩
  obtain ⟨hA, -, -, h⟩ := mixAssignment_spec hPp hPpos hPsub hQp hQpos hQsub hlam ha hb
  exact ⟨_, hA, h⟩

omit [DecidableEq V] in
/-- **The rows of `mixAssignment` as a mixture.** For `λ ∈ (0,1)` and `κ(R) > 0`: at a rule `R` of
`D*` (the rules where the rows of `P` and `Q` differ, and those reaching one) the row is
`ϖ_R P(p|R) + (1 − ϖ_R) Q(p|R)` with `ϖ_R = λκ(R)/(λκ(R) + 1 − λ)`, and off `D*` it is `P(p|R)`,
which equals `Q(p|R)` there. -/
theorem mixAssignment_apply_eq_varpi {P Q : G.ProdFun} {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {κ : V → ℝ} {R : V} (hκ : 0 < κ R) (p : G.Production R) :
    (ReachesDiffer P Q R → mixAssignment P Q lam κ R p =
      (lam * κ R / (lam * κ R + (1 - lam))) * P R p +
        (1 - lam * κ R / (lam * κ R + (1 - lam))) * Q R p) ∧
    (¬ ReachesDiffer P Q R → mixAssignment P Q lam κ R p = P R p ∧ P R p = Q R p) := by
  obtain ⟨h0, h1⟩ := hlam
  have hd : 0 < lam * κ R + (1 - lam) := by nlinarith [mul_pos h0 hκ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [mixAssignment, if_pos h]
    field_simp
    ring
  · refine ⟨by simp only [mixAssignment, if_neg h], ?_⟩
    by_contra hne
    exact h ⟨R, .refl, p, hne⟩

omit [DecidableEq V] in
/-- **Off `D*`, the set of the rules where the rows of `P` and `Q` differ and of those reaching one,
the rows are common and `mixAssignment` has them.** At a rule `R` with `¬ ReachesDiffer P Q R`:
`mixAssignment P Q lam κ R p = P R p` and `P R p = Q R p`. -/
theorem mixAssignment_apply_of_not_reachesDiffer {P Q : G.ProdFun} {lam : ℝ} {κ : V → ℝ}
    {R : V} (h : ¬ ReachesDiffer P Q R) (p : G.Production R) :
    mixAssignment P Q lam κ R p = P R p ∧ P R p = Q R p := by
  refine ⟨mixAssignment_apply_of_not h p, ?_⟩
  by_contra hne
  exact h ⟨R, .refl, p, hne⟩

end Skeleton

end PricedGrammars

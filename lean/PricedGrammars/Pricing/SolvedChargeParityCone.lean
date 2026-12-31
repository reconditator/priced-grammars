/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Skeleton.ReferenceComponents
import Mathlib.Algebra.Order.Star.Real

/-!
# Complex solutions of a component's pricing equations when one rule lies on every cycle

Take a set `C` of rules and a rule `R₀ ∈ C` such that the references among `C ∖ {R₀}` contain no
cycle. At a positive charge `γ` and positive shares `m`, a complex vector `x` that is real and
positive off `C` and solves the pricing equations `x_S · ∑ₚ m_p / (γ_p + ∑_T c_p(T) x_T) = n_S` at
every `S ∈ C` (a production whose production charge is `0` adds nothing to the sum) is real on `C`.
The proof rotates a closed convex cone: if `Im x_{R₀} > 0`, then along the acyclic order every value
on `C ∖ {R₀}` lies in the cone spanned by `1` and `x_{R₀}`, every production charge at `R₀` has
argument strictly below that of `x_{R₀}`, and `x_{R₀}/γ_p` has positive imaginary part, which no
solution can have.

## Main definitions

* `PricedGrammars.Skeleton.OffRule` — the references among `C ∖ {R₀}`.
* `PricedGrammars.Skeleton.IsComponentSolution` — a complex vector that is real and positive off `C`
  and solves the pricing equations on `C`.

## Main results

* `PricedGrammars.Skeleton.im_eq_zero_of_component_solution` — the statement above.

## Modeling decisions

* The cone is `{z : 0 ≤ Im z ∧ Im (z · conj x₀) ≤ 0}`, so no argument is ever taken.
* No claim is made about positivity of `x` on `C`; only `Im = 0` is concluded.

## Scope

* The data are real and positive; nothing is said at rational data or about embeddings here.

## Tags

pricing equation, complex solution, cone, one rule on every cycle
-/

@[expose] public section

open scoped ComplexConjugate

namespace PricedGrammars

namespace Skeleton

/-- The cone `{z : 0 ≤ Im z, Im (z · conj x₀) ≤ 0}`: the arguments between `0` and that of `x₀` when
`Im x₀ > 0`. -/
def ConeK (x₀ z : ℂ) : Prop := 0 ≤ z.im ∧ (z * conj x₀).im ≤ 0

/-- The mirror image of `ConeK x₀` under complex conjugation. -/
def ConeKMirror (x₀ w : ℂ) : Prop := w.im ≤ 0 ∧ 0 ≤ (w * x₀).im

theorem ConeK.zero (x₀ : ℂ) : ConeK x₀ 0 := by simp [ConeK]

theorem ConeK.add {x₀ z w : ℂ} (hz : ConeK x₀ z) (hw : ConeK x₀ w) : ConeK x₀ (z + w) := by
  refine ⟨by simp; linarith [hz.1, hw.1], ?_⟩
  have := hz.2; have := hw.2
  simp only [add_mul, Complex.add_im]; linarith

theorem ConeK.smul {x₀ z : ℂ} (hz : ConeK x₀ z) {r : ℝ} (hr : 0 ≤ r) : ConeK x₀ ((r : ℂ) * z) := by
  refine ⟨by simpa using mul_nonneg hr hz.1, ?_⟩
  rw [mul_assoc]
  simpa using mul_nonpos_of_nonneg_of_nonpos hr hz.2

theorem ConeK.sum {ι : Type*} {x₀ : ℂ} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, ConeK x₀ (f i)) :
    ConeK x₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ConeK.zero x₀
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem ConeK.self {x₀ : ℂ} (h : 0 ≤ x₀.im) : ConeK x₀ x₀ := by
  refine ⟨h, ?_⟩
  simp [Complex.mul_im]; nlinarith

theorem ConeK.ofReal {x₀ : ℂ} (h : 0 < x₀.im) {r : ℝ} (hr : 0 ≤ r) : ConeK x₀ (r : ℂ) := by
  refine ⟨by simp, ?_⟩
  simp [Complex.mul_im]; nlinarith

theorem ConeKMirror.zero (x₀ : ℂ) : ConeKMirror x₀ 0 := by simp [ConeKMirror]

theorem ConeKMirror.add {x₀ z w : ℂ} (hz : ConeKMirror x₀ z) (hw : ConeKMirror x₀ w) : ConeKMirror
    x₀ (z + w) := by
  refine ⟨by simp; linarith [hz.1, hw.1], ?_⟩
  have := hz.2; have := hw.2
  simp only [add_mul, Complex.add_im]; linarith

theorem ConeKMirror.smul {x₀ z : ℂ} (hz : ConeKMirror x₀ z) {r : ℝ} (hr : 0 ≤ r) :
    ConeKMirror x₀ ((r : ℂ) * z) := by
  refine ⟨by simpa using mul_nonpos_of_nonneg_of_nonpos hr hz.1, ?_⟩
  rw [mul_assoc]
  simpa using mul_nonneg hr hz.2

theorem ConeKMirror.sum {ι : Type*} {x₀ : ℂ} (s : Finset ι) {f : ι → ℂ}
    (h : ∀ i ∈ s, ConeKMirror x₀ (f i)) : ConeKMirror x₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ConeKMirror.zero x₀
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem ConeK.inv {x₀ z : ℂ} (hz : ConeK x₀ z) : ConeKMirror x₀ z⁻¹ := by
  have hn : 0 ≤ (Complex.normSq z)⁻¹ := inv_nonneg.2 (Complex.normSq_nonneg z)
  have e : z⁻¹ = ((Complex.normSq z)⁻¹ : ℝ) * conj z := by
    rw [Complex.inv_def]; simp [mul_comm]
  have h1 := hz.1; have h2 := hz.2
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h2
  rw [e]
  refine ⟨?_, ?_⟩
  · simp only [Complex.ofReal_inv, Complex.mul_im, Complex.inv_re, Complex.ofReal_re,
      Complex.normSq_ofReal, div_self_mul_self', Complex.conj_im, mul_neg, Complex.inv_im,
      Complex.ofReal_im, neg_zero, zero_div, Complex.conj_re, zero_mul, add_zero,
      Left.neg_nonpos_iff]
    exact mul_nonneg hn h1
  · simp [Complex.mul_im]
    nlinarith [mul_nonneg hn (neg_nonneg.2 h2)]

theorem ConeKMirror.inv {x₀ w : ℂ} (hw : ConeKMirror x₀ w) : ConeK x₀ w⁻¹ := by
  have hn : 0 ≤ (Complex.normSq w)⁻¹ := inv_nonneg.2 (Complex.normSq_nonneg w)
  have e : w⁻¹ = ((Complex.normSq w)⁻¹ : ℝ) * conj w := by
    rw [Complex.inv_def]; simp [mul_comm]
  have h1 := hw.1; have h2 := hw.2
  simp only [Complex.mul_im] at h2
  rw [e]
  refine ⟨?_, ?_⟩
  · simp; nlinarith [mul_nonneg hn (neg_nonneg.2 h1)]
  · simp [Complex.mul_im]
    nlinarith [mul_nonneg hn h2]


variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The references **among `C ∖ {R₀}`**: `a` references `b`, both in `C` and different from `R₀`. -/
def OffRule (G : Skeleton V) (C : Finset V) (R₀ a b : V) : Prop :=
  Condensation.Refs G a b ∧ a ∈ C ∧ b ∈ C ∧ a ≠ R₀ ∧ b ≠ R₀

/-- The production charge `γ_p + ∑ₜ c_p(T) x_T` at a complex vector. -/
noncomputable def cprodCharge (γ : ∀ R, G.Production R → ℝ) (x : V → ℂ) {R : V}
    (p : G.Production R) : ℂ :=
  (γ R p : ℂ) + ∑ T, (G.mult R p T : ℂ) * x T

omit [DecidableEq V] in
theorem coneK_cprodCharge {γ : ∀ R, G.Production R → ℝ} {x₀ : ℂ} (hx₀ : 0 < x₀.im)
    {x : V → ℂ} {R : V} (p : G.Production R) (hγ : 0 ≤ γ R p)
    (hx : ∀ T, G.mult R p T ≠ 0 → ConeK x₀ (x T)) : ConeK x₀ (cprodCharge γ x p) := by
  refine (ConeK.ofReal hx₀ hγ).add (ConeK.sum _ fun T _ ↦ ?_)
  by_cases hT : G.mult R p T = 0
  · simpa [hT] using ConeK.zero x₀
  · simpa using (hx T hT).smul (r := (G.mult R p T : ℝ)) (by positivity)

/-- The imaginary part of `x₀ / (γ + z)` is positive when `Im x₀ > 0`, `γ > 0` is real and `z` lies
in the cone of `x₀`. -/
theorem im_div_pos {x₀ : ℂ} (hx₀ : 0 < x₀.im) {γp : ℝ} (hγp : 0 < γp) {z : ℂ}
    (hz : ConeK x₀ z) : 0 < (x₀ * ((γp : ℂ) + z)⁻¹).im := by
  set c : ℂ := (γp : ℂ) + z with hc
  have h1 : (c * conj x₀).im < 0 := by
    have := hz.2
    simp only [hc, add_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im] at this ⊢
    nlinarith
  have hne : c ≠ 0 := by
    rintro h0; rw [h0] at h1; simp at h1
  have hn : 0 < Complex.normSq c := Complex.normSq_pos.2 hne
  have e : x₀ * c⁻¹ = x₀ * conj c * ((Complex.normSq c)⁻¹ : ℝ) := by
    rw [Complex.inv_def]; push_cast; ring
  rw [e, Complex.im_mul_ofReal]
  refine mul_pos ?_ (inv_pos.2 hn)
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1 ⊢
  nlinarith

theorem ConeKMirror.sum_inv_mul {ι : Type*} {x₀ : ℂ} (s : Finset ι) {c : ι → ℂ} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i ∈ s, ConeK x₀ (c i)) :
    ConeKMirror x₀ (∑ i ∈ s, (w i : ℂ) * (c i)⁻¹) :=
  ConeKMirror.sum s fun i hi ↦ ((h i hi).inv).smul (hw i)


/-- A complex vector `x` that is a positive real at every rule off the set `C` of rules and **solves
the pricing equations on `C`**: `x_S · Σ_p m_p/γ_x(p) = n_S` at every rule `S` of `C`. Here `γ_x(p)`
is the production charge at `x` and `n_S` the production count of `S`; no sign of the charge `γ` or
the shares `m` is asked. JUNK VALUE: a production with `γ_x(p) = 0` adds nothing to the sum. -/
structure IsComponentSolution (G : Skeleton V) (γ m : ∀ R, G.Production R → ℝ) (C : Finset V)
    (x : V → ℂ) : Prop where
  /-- Off `C` the vector is a positive real. -/
  out : ∀ S ∉ C, ∃ r : ℝ, 0 < r ∧ x S = r
  /-- The pricing equation at every rule of `C`. -/
  eq : ∀ S ∈ C, x S * ∑ p, (m S p : ℂ) * (cprodCharge γ x p)⁻¹ = G.n S

omit [DecidableEq V] in
theorem IsComponentSolution.conj {γ m : ∀ R, G.Production R → ℝ} {C : Finset V} {x : V → ℂ}
    (h : IsComponentSolution G γ m C x) : IsComponentSolution G γ m C (fun S ↦ conj (x S)) := by
  refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨r, hr, e⟩ := h.out S hS
    exact ⟨r, hr, by simp [e]⟩
  · have := congrArg (starRingEnd ℂ) (h.eq S hS)
    simpa [cprodCharge, map_sum, map_mul] using this

section Core

variable {γ m : ∀ R, G.Production R → ℝ} {C : Finset V} {R₀ : V} {x : V → ℂ}

omit [DecidableEq V] in
theorem cone_induction (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hR₀ : R₀ ∈ C) (hacyc : ∀ S, ¬ Relation.TransGen (OffRule G C R₀) S S)
    (hx : IsComponentSolution G γ m C x) (h0 : 0 < (x R₀).im) :
    ∀ S ∈ C, ConeK (x R₀) (x S) := by
  have wf : WellFounded (fun T S ↦ Relation.TransGen (OffRule G C R₀) S T) := by
    have : IsTrans V (fun T S ↦ Relation.TransGen (OffRule G C R₀) S T) :=
      ⟨fun a b c hab hbc ↦ hbc.trans hab⟩
    have : Std.Irrefl (fun T S ↦ Relation.TransGen (OffRule G C R₀) S T) :=
      ⟨fun a h ↦ hacyc a h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  intro S
  induction S using wf.induction with
  | _ S ih =>
    intro hS
    by_cases hS0 : S = R₀
    · subst hS0; exact ConeK.self h0.le
    obtain ⟨hsum, hne⟩ : ConeKMirror (x R₀) (∑ p, (m S p : ℂ) * (cprodCharge γ x p)⁻¹) ∧
        (∑ p, (m S p : ℂ) * (cprodCharge γ x p)⁻¹) ≠ 0 := by
      refine ⟨ConeKMirror.sum_inv_mul _ (fun p ↦ (hm S p).le) fun p _ ↦ ?_, ?_⟩
      · refine coneK_cprodCharge h0 p (hγ S p).le fun T hT ↦ ?_
        by_cases hTC : T ∈ C
        · by_cases hT0 : T = R₀
          · subst hT0; exact ConeK.self h0.le
          · exact ih T (Relation.TransGen.single ⟨⟨p, hT⟩, hS, hTC, hS0, hT0⟩) hTC
        · obtain ⟨r, hr, e⟩ := hx.out T hTC
          rw [e]; exact ConeK.ofReal h0 hr.le
      · intro h; have := hx.eq S hS; rw [h, mul_zero] at this
        exact (Nat.cast_ne_zero.2 (G.n_ne_zero S)) this.symm
    have e : x S = (G.n S : ℂ) * (∑ p, (m S p : ℂ) * (cprodCharge γ x p)⁻¹)⁻¹ := by
      exact (eq_mul_inv_iff_mul_eq₀ hne).2 (hx.eq S hS)
    rw [e]
    simpa using (hsum.inv).smul (r := (G.n S : ℝ)) (by positivity)

omit [DecidableEq V] in
theorem false_of_pos_im_root (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hR₀ : R₀ ∈ C) (hacyc : ∀ S, ¬ Relation.TransGen (OffRule G C R₀) S S)
    (hx : IsComponentSolution G γ m C x) (h0 : 0 < (x R₀).im) : False := by
  have hK := cone_induction hγ hm hR₀ hacyc hx h0
  have hterm : ∀ p : G.Production R₀, 0 < ((m R₀ p : ℂ) * (x R₀ * (cprodCharge γ x p)⁻¹)).im := by
    intro p
    have hz : ConeK (x R₀) (∑ T, (G.mult R₀ p T : ℂ) * x T) := by
      refine ConeK.sum _ fun T _ ↦ ?_
      by_cases hT : G.mult R₀ p T = 0
      · simpa [hT] using ConeK.zero (x R₀)
      · have hxT : ConeK (x R₀) (x T) := by
          by_cases hTC : T ∈ C
          · exact hK T hTC
          · obtain ⟨r, hr, e⟩ := hx.out T hTC
            rw [e]; exact ConeK.ofReal h0 hr.le
        simpa using hxT.smul (r := (G.mult R₀ p T : ℝ)) (by positivity)
    rw [Complex.im_ofReal_mul]
    exact mul_pos (hm R₀ p) (im_div_pos h0 (hγ R₀ p) hz)
  have hsum : 0 < (∑ p, (m R₀ p : ℂ) * (x R₀ * (cprodCharge γ x p)⁻¹)).im := by
    rw [Complex.im_sum]
    exact Finset.sum_pos (fun p _ ↦ hterm p) Finset.univ_nonempty
  have e : x R₀ * ∑ p, (m R₀ p : ℂ) * (cprodCharge γ x p)⁻¹ =
      ∑ p, (m R₀ p : ℂ) * (x R₀ * (cprodCharge γ x p)⁻¹) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [← e, hx.eq R₀ hR₀] at hsum
  simp at hsum

omit [DecidableEq V] in
/-- **A complex solution of the pricing equations on a set `C` all of whose cycles pass through `R₀`
is real on `C`.** The vector is a positive real off `C`; the data are positive reals. Here `γ` is a
positive charge, `m` unnormalised shares and `R₀` a rule of `C`. -/
theorem im_eq_zero_of_component_solution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hR₀ : R₀ ∈ C)
    (hacyc : ∀ S, ¬ Relation.TransGen (OffRule G C R₀) S S)
    (hx : IsComponentSolution G γ m C x) : ∀ S ∈ C, (x S).im = 0 := by
  have h00 : (x R₀).im = 0 := by
    rcases lt_trichotomy (x R₀).im 0 with h | h | h
    · exfalso
      refine false_of_pos_im_root hγ hm hR₀ hacyc hx.conj ?_
      simpa using neg_pos.2 h
    · exact h
    · exact (false_of_pos_im_root hγ hm hR₀ hacyc hx h).elim
  have wf : WellFounded (fun T S ↦ Relation.TransGen (OffRule G C R₀) S T) := by
    have : IsTrans V (fun T S ↦ Relation.TransGen (OffRule G C R₀) S T) :=
      ⟨fun a b c hab hbc ↦ hbc.trans hab⟩
    have : Std.Irrefl (fun T S ↦ Relation.TransGen (OffRule G C R₀) S T) :=
      ⟨fun a h ↦ hacyc a h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ S, S ∈ C → conj (x S) = x S := by
    intro S
    induction S using wf.induction with
    | _ S ih =>
      intro hS
      by_cases hS0 : S = R₀
      · subst hS0; exact Complex.conj_eq_iff_im.2 h00
      have hreal : ∀ p : G.Production S, ∀ T, G.mult S p T ≠ 0 → conj (x T) = x T := by
        intro p T hT
        by_cases hTC : T ∈ C
        · by_cases hT0 : T = R₀
          · subst hT0; exact Complex.conj_eq_iff_im.2 h00
          · exact ih T (Relation.TransGen.single ⟨⟨p, hT⟩, hS, hTC, hS0, hT0⟩) hTC
        · obtain ⟨r, hr, e⟩ := hx.out T hTC
          simp [e]
      have hc : ∀ p : G.Production S, conj (cprodCharge γ x p) = cprodCharge γ x p := by
        intro p
        simp only [cprodCharge, map_add, map_sum, map_mul, Complex.conj_ofReal, map_natCast]
        refine congrArg _ (Finset.sum_congr rfl fun T _ ↦ ?_)
        by_cases hT : G.mult S p T = 0
        · simp [hT]
        · rw [hreal p T hT]
      have hs : conj (∑ p, (m S p : ℂ) * (cprodCharge γ x p)⁻¹) =
          ∑ p, (m S p : ℂ) * (cprodCharge γ x p)⁻¹ := by
        simp only [map_sum, map_mul, Complex.conj_ofReal, map_inv₀, hc]
      have hne : (∑ p, (m S p : ℂ) * (cprodCharge γ x p)⁻¹) ≠ 0 := by
        intro h; have := hx.eq S hS; rw [h, mul_zero] at this
        exact (Nat.cast_ne_zero.2 (G.n_ne_zero S)) this.symm
      have e : x S = (G.n S : ℂ) * (∑ p, (m S p : ℂ) * (cprodCharge γ x p)⁻¹)⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hne).2 (hx.eq S hS)
      rw [e]
      simp [map_inv₀, hs]
  exact fun S hS ↦ Complex.conj_eq_iff_im.1 (key S hS)

end Core

end Skeleton

end PricedGrammars

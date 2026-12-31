/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Visitation
import PricedGrammars.Classical.Analysis.ENNRealElementary

/-!
# The additive contract for signed statistics

Under the tree law of a proper law, a real statistic of the productions whose absolute values have a
finite expected total has an expected total, and it is the sum over the rules of the visitation
times the row mean.

## Main results

* `CountableSkeleton.additiveContract_treeLaw_real` — absolute convergence almost surely,
  integrability and the expected total.

## Modeling decisions

* The total over the tree is summed by generations; the visitation and the rows enter by their real
  values. A rule of infinite visitation has real value zero there, and by the hypothesis the
  statistic vanishes on its productions of positive probability.

## Scope

* The tree law of a proper law on a countable skeleton, whether or not the law finishes.

## Tags

countable skeleton, additive contract, tree law, visitation, Wald identity, signed statistic
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- **A signed sum as a difference**: for weights `w` and a real `f` with `Σ_i w_i·|f_i| < ∞`, the
real products are summable and `Σ_i w_i f_i` is the difference of the two unsigned sums. -/
theorem summable_and_tsum_toReal_mul_eq {ι : Type*} {w : ι → ℝ≥0∞} {f : ι → ℝ}
    (h : ∑' i, w i * ENNReal.ofReal |f i| ≠ ⊤) :
    (Summable fun i => (w i).toReal * f i) ∧
      ∑' i, (w i).toReal * f i = (∑' i, w i * ENNReal.ofReal (f i)).toReal -
        (∑' i, w i * ENNReal.ofReal (-f i)).toReal := by
  have hp : ∑' i, w i * ENNReal.ofReal (f i) ≠ ⊤ := ne_top_of_le_ne_top h
    (ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  have hn : ∑' i, w i * ENNReal.ofReal (-f i) ≠ ⊤ := ne_top_of_le_ne_top h
    (ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (neg_le_abs _)))
  have he : ∀ i, (w i).toReal * f i = (w i * ENNReal.ofReal (f i)).toReal -
      (w i * ENNReal.ofReal (-f i)).toReal := fun i => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub,
      ENNReal.toReal_ofReal_sub_toReal_ofReal_neg]
  have hsp := ENNReal.summable_toReal hp
  have hsn := ENNReal.summable_toReal hn
  refine ⟨(hsp.sub hsn).congr fun i => (he i).symm, ?_⟩
  rw [tsum_congr he, hsp.tsum_sub hsn, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hp),
    ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hn)]

/-- The total of a statistic over the tree is measurable. -/
theorem measurable_tsum_sum_generation [Countable V] (f : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    Measurable fun ω => ∑' n, ∑ u ∈ generation G.mult n s ω, f (typeAt s u) (markAt s ω u) :=
  Measurable.tsum fun n => (measurable_sum_generation measurableChildren_mult n s fun u =>
    (Measurable.of_discrete (f := f _)).comp
      ((measurable_markAt s u).mono (filtration.le _) le_rfl))

/-- **The additive contract for a signed statistic.** Let `Q` be a proper law, `s` a start and `f` a
real function of the productions with `Σ_R Gr_Q(s, R)·Σ_p Q(p|R)|f(p)| < ∞`. Then, under the tree
law from `s`, the sum of `f` over the nodes of the tree, by generations, converges absolutely almost
surely, it is integrable, and its mean is `Σ_R Gr_Q(s, R)·Σ_p Q(p|R) f(p)`, a sum that converges
absolutely over the rules. The law need not finish. -/
theorem additiveContract_treeLaw_real [Countable V] (Q : G.ProperLaw) (s : V)
    (f : ∀ R, G.Production R → ℝ)
    (h : ∑' R, G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * ENNReal.ofReal |f R p| ≠ ⊤) :
    (∀ᵐ ω ∂Q.productionArrayLaw,
      Summable fun n => ∑ u ∈ generation G.mult n s ω, |f (typeAt s u) (markAt s ω u)|) ∧
      Integrable (fun ω => ∑' n, ∑ u ∈ generation G.mult n s ω, f (typeAt s u) (markAt s ω u))
        Q.productionArrayLaw ∧
      (Summable fun R => (G.treeLawVisitation Q.rows s R).toReal *
        ∑' p, (Q.rows R p).toReal * f R p) ∧
      ∫ ω, ∑' n, ∑ u ∈ generation G.mult n s ω, f (typeAt s u) (markAt s ω u)
          ∂Q.productionArrayLaw =
        ∑' R, (G.treeLawVisitation Q.rows s R).toReal * ∑' p, (Q.rows R p).toReal * f R p := by
  -- the three unsigned totals
  set T : (∀ R, G.Production R → ℝ≥0∞) → _ → ℝ≥0∞ := fun g ω =>
    ∑' n, ∑ u ∈ generation G.mult n s ω, g (typeAt s u) (markAt s ω u) with hT
  set A : ∀ R, G.Production R → ℝ≥0∞ := fun R p => ENNReal.ofReal |f R p|
  set P : ∀ R, G.Production R → ℝ≥0∞ := fun R p => ENNReal.ofReal (f R p)
  set N : ∀ R, G.Production R → ℝ≥0∞ := fun R p => ENNReal.ofReal (-f R p)
  have hlin : ∀ g, ∫⁻ ω, T g ω ∂Q.productionArrayLaw =
      ∑' R, G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * g R p := fun g =>
    lintegral_tsum_sum_generation_eq_tsum_treeLawVisitation_mul Q g s
  have hmeas : ∀ g, Measurable (T g) := fun g => measurable_tsum_sum_generation g s
  have hPA : ∀ R p, P R p ≤ A R p := fun R p => ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hNA : ∀ R p, N R p ≤ A R p := fun R p => ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hmono : ∀ g, (∀ R p, g R p ≤ A R p) → ∫⁻ ω, T g ω ∂Q.productionArrayLaw ≠ ⊤ := by
    intro g hg
    refine ne_top_of_le_ne_top h ((hlin g).trans_le ?_)
    exact ENNReal.tsum_le_tsum fun R => mul_le_mul' le_rfl
      (ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (hg R p))
  have hAfin : ∀ᵐ ω ∂Q.productionArrayLaw, T A ω ≠ ⊤ :=
    (ae_lt_top (hmeas A) (hmono A fun _ _ => le_rfl)).mono fun _ => ne_of_lt
  -- the signed total as a difference
  have hsum : ∀ ω, T A ω ≠ ⊤ →
      (Summable fun n => ∑ u ∈ generation G.mult n s ω, |f (typeAt s u) (markAt s ω u)|) ∧
      ∑' n, ∑ u ∈ generation G.mult n s ω, f (typeAt s u) (markAt s ω u) =
        (T P ω).toReal - (T N ω).toReal := by
    intro ω hω
    have hreal : ∀ (g : ∀ R, G.Production R → ℝ) (n : ℕ),
        (∑ u ∈ generation G.mult n s ω, ENNReal.ofReal (g (typeAt s u) (markAt s ω u))).toReal =
          ∑ u ∈ generation G.mult n s ω, max (g (typeAt s u) (markAt s ω u)) 0 := fun g n => by
      rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
      exact Finset.sum_congr rfl fun u _ => ENNReal.toReal_ofReal'
    have hP : T P ω ≠ ⊤ := ne_top_of_le_ne_top hω (ENNReal.tsum_le_tsum fun n =>
      Finset.sum_le_sum fun u _ => hPA _ _)
    have hN : T N ω ≠ ⊤ := ne_top_of_le_ne_top hω (ENNReal.tsum_le_tsum fun n =>
      Finset.sum_le_sum fun u _ => hNA _ _)
    refine ⟨(ENNReal.summable_toReal hω).congr fun n => ?_, ?_⟩
    · rw [hreal fun R p => |f R p|]
      exact Finset.sum_congr rfl fun u _ => max_eq_left (abs_nonneg _)
    · have hsP := (ENNReal.summable_toReal hP).congr fun n => (hreal f n)
      have hsN := (ENNReal.summable_toReal hN).congr fun n => (hreal (fun R p => -f R p) n)
      have h1 : (T P ω).toReal = ∑' n, ∑ u ∈ generation G.mult n s ω,
          max (f (typeAt s u) (markAt s ω u)) 0 :=
        (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hP)).trans
          (tsum_congr fun n => hreal f n)
      have h2 : (T N ω).toReal = ∑' n, ∑ u ∈ generation G.mult n s ω,
          max (-f (typeAt s u) (markAt s ω u)) 0 :=
        (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hN)).trans
          (tsum_congr fun n => hreal (fun R p => -f R p) n)
      rw [h1, h2, ← hsP.tsum_sub hsN]
      refine tsum_congr fun n => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => (max_zero_sub_max_neg_zero_eq_self _).symm
  have hae : (fun ω => ∑' n, ∑ u ∈ generation G.mult n s ω, f (typeAt s u) (markAt s ω u))
      =ᵐ[Q.productionArrayLaw] fun ω => (T P ω).toReal - (T N ω).toReal :=
    hAfin.mono fun ω hω => (hsum ω hω).2
  have hiP : Integrable (fun ω => (T P ω).toReal) Q.productionArrayLaw :=
    integrable_toReal_of_lintegral_ne_top (hmeas P).aemeasurable (hmono P hPA)
  have hiN : Integrable (fun ω => (T N ω).toReal) Q.productionArrayLaw :=
    integrable_toReal_of_lintegral_ne_top (hmeas N).aemeasurable (hmono N hNA)
  -- the sum over the rules
  have hrow : ∀ R, (G.treeLawVisitation Q.rows s R).toReal * ∑' p, (Q.rows R p).toReal * f R p =
      (G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * P R p).toReal -
        (G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * N R p).toReal := by
    intro R
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub]
    by_cases h0 : G.treeLawVisitation Q.rows s R = 0
    · rw [h0, ENNReal.toReal_zero, zero_mul, zero_mul]
    · have hR : ∑' p, Q.rows R p * ENNReal.ofReal |f R p| ≠ ⊤ := fun ht =>
        ENNReal.ne_top_of_tsum_ne_top h R (by rw [ht, ENNReal.mul_top h0])
      rw [(summable_and_tsum_toReal_mul_eq hR).2]
  have hVP := hlin P ▸ hmono P hPA
  have hVN := hlin N ▸ hmono N hNA
  have hsP := ENNReal.summable_toReal hVP
  have hsN := ENNReal.summable_toReal hVN
  refine ⟨hAfin.mono fun ω hω => (hsum ω hω).1, (hiP.sub hiN).congr hae.symm,
    (hsP.sub hsN).congr fun R => (hrow R).symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub hiP hiN,
    integral_toReal (hmeas P).aemeasurable (ae_lt_top (hmeas P) (hmono P hPA)),
    integral_toReal (hmeas N).aemeasurable (ae_lt_top (hmeas N) (hmono N hNA)), hlin, hlin,
    tsum_congr hrow, hsP.tsum_sub hsN,
    ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hVP),
    ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hVN)]

end CountableSkeleton

end PricedGrammars

end

end

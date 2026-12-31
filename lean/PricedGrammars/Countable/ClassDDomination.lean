/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# Conditions of class D under domination and per-rule assembly

Two row functions `Q`, `Q'` on one countable skeleton with `mx Q(p|R) ≤ Q'(p|R)` at every
production, for a constant `mx > 0`: the rows of `Q'` carry at least the fraction `mx` of the rows
of `Q` (every convex mixture with coefficient `mx` on `Q` is such a `Q'`). Then the Doeblin
condition `(Dn)` passes from `Q` to `Q'` (with constant `mx^n c`), and so does a finishing floor
provided every production has boundedly many references; without boundedly many references per
production a finishing floor does not pass (a witness is in
`PricedGrammars.CountableSkeleton.MixingFloorWitness`). Boundedly many references per production are
a property of the skeleton and pass trivially. The rule-local forms, with a constant `c > 0` — a
terminal production of mass at least `c` at every rule, a production through a hub `o` of mass at
least `c` at every rule — give a finishing floor and a hub, and they pass to any row function whose
row at each rule is the row of `Q` or of `Q'` there (per-rule assembly).

## Main results

* `PricedGrammars.CountableSkeleton.smul_meanMatrix_le_of_dominates` — `mx M_Q ≤ M_{Q'}`.
* `PricedGrammars.CountableSkeleton.isDoeblin_of_dominates` — `(Dn)` for `M_Q` gives `(Dn)` for
  `M_{Q'}` with constant `mx^n c`; needs `mx ≠ 0`.
* `PricedGrammars.CountableSkeleton.exists_mul_heightMass_le_of_dominates`,
  `PricedGrammars.CountableSkeleton.hasFinishingFloor_of_dominates` — with at most `bd` references
  per production, `κ_n Q_R(height ≤ n) ≤ Q'_R(height ≤ n)` for some `κ_n > 0` independent of `R`, so
  a finishing floor of `Q` gives one of `Q'`; needs `0 < mx ≤ 1`.
* `PricedGrammars.CountableSkeleton.hasFinishingFloor_of_terminal`,
  `PricedGrammars.CountableSkeleton.isHub_of_hubProduction` — the rule-local forms give a
  finishing floor (at height one) and a hub (at `n = 1`).
* `PricedGrammars.CountableSkeleton.hasFinishingFloor_of_assembly`,
  `PricedGrammars.CountableSkeleton.isHub_of_assembly` — the rule-local forms survive per-rule
  assembly. Their general forms do not (`(Dn)`:
  `PricedGrammars.CountableSkeleton.DoeblinAssemblyWitness.doeblin_not_closed_under_assembly`;
  the finishing floor:
  `PricedGrammars.CountableSkeleton.MixingFloorWitness.not_hasFinishingFloor_assemblyLaw`).

## Modeling decisions

* **Domination, not mixing.** No mixed or assembled law is formed: the statements take two row
  functions related by `mx • Q ≤ Q'` (rowwise) or by "each row of `Q''` is a row of `Q` or of
  `Q'`". Every convex mixture `mx Q + (1 - mx) Q₂` dominates `mx Q`, so the mixture statement is
  the case `Q' = mx Q + (1 - mx) Q₂`, and only the component `Q` needs the condition.
* **Rule-local forms.** "A terminal production of mass at least `c`" is
  `∀ R, ∃ p, G.IsTerminal p ∧ c ≤ Q R p`; "a hub production" at `o` is
  `∀ R, ∃ p, G.mult R p o ≠ 0 ∧ c ≤ Q R p`.

## Scope

No statement is made about the convergence or the Perron vector of a mixture; T1 is not claimed to
pass to a mixture. The finishing floor needs boundedly many references per production.

## Tags

class D, Doeblin condition, finishing floor, mixture, assembly, hub
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Domination of the mean matrices**: `mx • Q ≤ Q'` rowwise gives `mx M_Q ≤ M_{Q'}`. -/
theorem smul_meanMatrix_le_of_dominates {Q Q' : ∀ R, G.Production R → ℝ≥0∞} {mx : ℝ≥0∞}
    (hdom : ∀ R p, mx * Q R p ≤ Q' R p) : mx • G.meanMatrix Q ≤ G.meanMatrix Q' := fun R S => by
  rw [NonnegKernel.smul_kernel_apply, meanMatrix_apply, meanMatrix_apply,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (hdom R p) _

/-- **The Doeblin condition passes under domination**: if `mx • Q ≤ Q'` rowwise with `mx ≠ 0` and
`M_Q` satisfies `(Dn)` with constant `c`, then `M_{Q'}` satisfies it with constant `mx^n c`. -/
theorem isDoeblin_of_dominates {Q Q' : ∀ R, G.Production R → ℝ≥0∞} {mx : ℝ≥0∞} (hmx : mx ≠ 0)
    (hdom : ∀ R p, mx * Q R p ≤ Q' R p) {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (G.meanMatrix Q).IsDoeblin n c 𝔡) :
    (G.meanMatrix Q').IsDoeblin n (mx ^ n * c) 𝔡 := by
  obtain ⟨h1, h0, hle⟩ := hD.smul hmx
  refine ⟨h1, h0, fun i j => (hle i j).trans ?_⟩
  exact NonnegKernel.pow_le_pow_of_le (smul_meanMatrix_le_of_dominates hdom) n i j

/-- A constant factor pulled out of the product over the references of a production. -/
theorem mult_prod_mul_pow (R : V) (p : G.Production R) (κ : ℝ≥0∞) (s : V → ℝ≥0∞) :
    (G.mult R p).prod (fun S k => (κ * s S) ^ k) =
      κ ^ G.refCount p * (G.mult R p).prod (fun S k => s S ^ k) := by
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

/-- **Height masses under domination, boundedly many references per production**: if `mx • Q ≤ Q'`
rowwise with `0 < mx ≤ 1` and every production has at most `bd` references, then for every `n` some
`0 < κ ≤ 1` has `κ Q_R(height ≤ n) ≤ Q'_R(height ≤ n)` at every rule. -/
theorem exists_mul_heightMass_le_of_dominates {Q Q' : ∀ R, G.Production R → ℝ≥0∞} {mx : ℝ≥0∞}
    (hmx : mx ≠ 0) (hmx1 : mx ≤ 1) (hdom : ∀ R p, mx * Q R p ≤ Q' R p) {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (n : ℕ) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≤ 1 ∧ ∀ R, κ * G.heightMass Q n R ≤ G.heightMass Q' n R := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, le_rfl, fun R => by simp [heightMass_eq_iterate]⟩
  | succ n ih =>
    obtain ⟨κ, hκ0, hκ1, hκ⟩ := ih
    refine ⟨mx * κ ^ bd, mul_ne_zero hmx (pow_ne_zero _ hκ0),
      (mul_le_mul' hmx1 (pow_le_one₀ bot_le hκ1)).trans (by rw [one_mul]), fun R => ?_⟩
    simp only [heightMass_eq_iterate] at hκ ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', generatingMap_apply,
      generatingMap_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    set h := (G.generatingMap Q)^[n] 0
    set h' := (G.generatingMap Q')^[n] 0
    have hprod : (G.mult R p).prod (fun S k => (κ * h S) ^ k) ≤
        (G.mult R p).prod (fun S k => h' S ^ k) := by
      simp only [Finsupp.prod]
      exact Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hκ S) _
    rw [mult_prod_mul_pow] at hprod
    have hpow : κ ^ bd ≤ κ ^ G.refCount p := pow_le_pow_right_of_le_one' hκ1 (hbd R p)
    calc mx * κ ^ bd * (Q R p * (G.mult R p).prod fun S k => h S ^ k)
        = (mx * Q R p) * (κ ^ bd * (G.mult R p).prod fun S k => h S ^ k) := by ring
      _ ≤ Q' R p * (κ ^ G.refCount p * (G.mult R p).prod fun S k => h S ^ k) :=
          mul_le_mul' (hdom R p) (mul_le_mul_left hpow _)
      _ ≤ Q' R p * (G.mult R p).prod (fun S k => h' S ^ k) := mul_le_mul_right hprod _

/-- **A finishing floor passes under domination with boundedly many references per production**: if
`mx • Q ≤ Q'` rowwise with `0 < mx ≤ 1`, every production has boundedly many references and `Q` has
a finishing floor, then so does `Q'`. -/
theorem hasFinishingFloor_of_dominates {Q Q' : ∀ R, G.Production R → ℝ≥0∞} {mx : ℝ≥0∞}
    (hmx : mx ≠ 0) (hmx1 : mx ≤ 1) (hdom : ∀ R p, mx * Q R p ≤ Q' R p)
    (hbd : G.HasBoundedRefs) (hT : G.HasFinishingFloor Q) : G.HasFinishingFloor Q' := by
  obtain ⟨bd, hbd⟩ := hbd
  obtain ⟨n, c, hc, hfl⟩ := hT
  obtain ⟨κ, hκ0, -, hκ⟩ := exists_mul_heightMass_le_of_dominates hmx hmx1 hdom hbd n
  exact ⟨n, κ * c, ENNReal.mul_pos hκ0 hc.ne', fun R =>
    (mul_le_mul_right (hfl R) _).trans (hκ R)⟩

/-- **A terminal production of mass at least `c > 0` at every rule gives a finishing floor** at
height one. -/
theorem hasFinishingFloor_of_terminal {Q : ∀ R, G.Production R → ℝ≥0∞} {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ R, ∃ p : G.Production R, G.IsTerminal p ∧ c ≤ Q R p) : G.HasFinishingFloor Q := by
  refine ⟨1, c, hc, fun R => ?_⟩
  obtain ⟨p, hp, hcp⟩ := h R
  rw [heightMass_eq_iterate, Function.iterate_one, generatingMap_apply]
  refine le_trans ?_ (ENNReal.le_tsum p)
  rw [show G.mult R p = 0 from hp, Finsupp.prod_zero_index, mul_one]
  exact hcp

/-- **A production through `o` of mass at least `c > 0` at every rule makes `o` a hub** with `n = 1`
and constant `c`. -/
theorem isHub_of_hubProduction {Q : ∀ R, G.Production R → ℝ≥0∞} {o : V} {c : ℝ≥0∞}
    (hc : 0 < c) (h : ∀ R, ∃ p : G.Production R, G.mult R p o ≠ 0 ∧ c ≤ Q R p) :
    G.IsHub Q 1 o c := by
  rw [IsHub, NonnegKernel.isDoeblin_pure_iff]
  refine ⟨le_rfl, hc, fun R => ?_⟩
  obtain ⟨p, hp, hcp⟩ := h R
  rw [pow_one, meanMatrix_apply]
  refine le_trans ?_ (ENNReal.le_tsum p)
  calc c = c * 1 := (mul_one c).symm
    _ ≤ Q R p * ((G.mult R p o : ℕ) : ℝ≥0∞) :=
        mul_le_mul' hcp (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp)

/-- **Per-rule assembly keeps the rule-local finishing floor**: if each row of `Q''` is the row of
`Q` or of `Q'` at that rule, and both have a terminal production of mass at least `c > 0` at every
rule, then `Q''` has a finishing floor. -/
theorem hasFinishingFloor_of_assembly {Q Q' Q'' : ∀ R, G.Production R → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : 0 < c) (h : ∀ R, ∃ p : G.Production R, G.IsTerminal p ∧ c ≤ Q R p)
    (h' : ∀ R, ∃ p : G.Production R, G.IsTerminal p ∧ c ≤ Q' R p)
    (hasm : ∀ R, Q'' R = Q R ∨ Q'' R = Q' R) : G.HasFinishingFloor Q'' :=
  hasFinishingFloor_of_terminal hc fun R => by
    rcases hasm R with hR | hR
    · rw [hR]; exact h R
    · rw [hR]; exact h' R

/-- **Per-rule assembly keeps the rule-local hub**: if each row of `Q''` is the row of `Q` or of
`Q'` at that rule, and both have a production through `o` of mass at least `c > 0` at every rule,
then `o` is a hub of `Q''` with `n = 1`. -/
theorem isHub_of_assembly {Q Q' Q'' : ∀ R, G.Production R → ℝ≥0∞} {o : V} {c : ℝ≥0∞}
    (hc : 0 < c) (h : ∀ R, ∃ p : G.Production R, G.mult R p o ≠ 0 ∧ c ≤ Q R p)
    (h' : ∀ R, ∃ p : G.Production R, G.mult R p o ≠ 0 ∧ c ≤ Q' R p)
    (hasm : ∀ R, Q'' R = Q R ∨ Q'' R = Q' R) : G.IsHub Q'' 1 o c :=
  isHub_of_hubProduction hc fun R => by
    rcases hasm R with hR | hR
    · rw [hR]; exact h R
    · rw [hR]; exact h' R

end CountableSkeleton

end PricedGrammars

end

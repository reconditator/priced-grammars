/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Analysis.HarmonicLoop
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.ThomsonEquality

/-!
# The solved charge at a loop

A production that references its own rule stands on both sides of the pricing equation of the rule.
Take one production `p` of `R` against the rest of its row, on a productive skeleton, at a positive
charge and a share vector. Let `ρ` be the total normalised share of the other productions of `R`,
`E` the harmonic mean of the solved charges through them, and `h` the charge through `p` without its
references to `R`. With `c` references of `p` to `R` the pricing equation is

`1/Γ̄(R) = (1 − ρ)/(h + c·Γ̄(R)) + ρ/E`,

a quadratic equation for `Γ̄(R)` when `c ≥ 1`. Let `ρ → 0`, with `E` and `h` tending to positive
limits. Then the solved charge grows like `√(hE/ρ)` for `c = 1` and like `E/ρ` for `c ≥ 2`. The
probability of the rest of the row under the pricing output is `ρ·Γ̄(R)/E`; it tends to zero in the
first case and to `(c − 1)/c` in the second.

## Main definitions

* `Skeleton.restShare`, `Skeleton.restCharge`, `Skeleton.loopCharge` — at a production `p` of `R`:
  the share `ρ` of the rest of the row, its charge `E`, and the charge `h` of the loop.

## Main results

On a productive skeleton, at a positive charge, at a share vector and at a rule `R` with a
production other than `p`:

* `Skeleton.IsShareVector.loop_equation` — the equation above.
* `Skeleton.IsShareVector.chargedLfp_eq_of_linear_loop`,
  `Skeleton.IsShareVector.chargedLfp_eq_of_branching_loop` — the solved charge as the root of a
  quadratic equation, for `c = 1` and for `c ≥ 1`.
* `Skeleton.IsShareVector.chargedLfp_bounds_of_linear_loop` — for `c = 1` it is between a quarter of
  and twice `max(E, min(E/ρ, √(hE/ρ)))`.
* `Skeleton.IsShareVector.chargedLfp_bounds_of_branching_loop` — for `c ≥ 1` it is between
  `((c − 1)/c)·(E/ρ)` and `E/ρ`.
* `Skeleton.tendsto_restShare_mul_chargedLfp_of_branching_loop` — for `c ≥ 2`, `ρ·Γ̄(R)` tends to
  `((c − 1)/c)·E₀` as `ρ → 0`, if `E` tends to `E₀` and `h` has a limit.
* `Skeleton.tendsto_chargedLfp_sub_sqrt_of_linear_loop` — for `c = 1`, `Γ̄(R) − √(hE/ρ)` tends to
  half the difference of the limits of `E` and `h` as `ρ → 0`, if these limits are positive.
* `Skeleton.PricedGrammar.one_sub_output_eq` — the probability `1 − P(p|R)` of the productions other
  than `p` is `ρ·Γ̄(R)/E`.
* `Skeleton.PricedGrammar.tendsto_one_sub_output_of_branching_loop` — for `c ≥ 2` this probability
  tends to `(c − 1)/c` as `ρ → 0`, if `E` tends to a positive limit and `h` to a limit.
* `Skeleton.PricedGrammar.tendsto_one_sub_output_div_sqrt_of_linear_loop` — for `c = 1` it is
  asymptotic to `√(ρh/E)` as `ρ → 0` (the quotient tends to one), if `E` and `h` tend to positive
  limits.

## Modeling decisions

* The other productions may lead back to `R`, directly or through other rules; then `E` depends on
  the solved charge of `R` itself, and the statements are equations that this charge satisfies.
* Removing the references to `R` from a production is `Function.update _ R 0` on its multiplicities.
* The limits are along any filter, the charges and the shares depending on the parameter; the charge
  of the rest and the loop charge are asked to have limits.

## Scope

* One production of one rule at a time.

## Tags

solved charge, loop, harmonic mean, quadratic equation, pricing output
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### One production against the others -/

/-- On a productive skeleton a production that references its own rule is not the only one of the
rule. -/
lemma exists_ne_of_mult_self_ne_zero (hG : G.Productive) {R : V} {p : G.Production R}
    (hp : G.mult R p R ≠ 0) : ∃ q, q ≠ p := by
  by_contra hcon
  push Not at hcon
  have : ∀ S, G.IsProductive S → S ≠ R := by
    intro S hS
    induction hS with
    | @step S q _ ih =>
      rintro rfl
      rw [hcon q] at ih
      exact ih S hp rfl
  exact this R (hG R) rfl

open Classical in
/-- **The share of the rest of the row** at a production `p`: the total normalised share of the
other productions of its rule. -/
noncomputable def restShare (m : G.ProdFun) {R : V} (p : G.Production R) : ℝ :=
  ∑ q : {q // q ≠ p}, m R q / G.n R

open Classical in
/-- **The charge of the rest of the row** at a production `p`: the harmonic mean, at the normalised
shares, of the solved charges through the other productions of its rule. JUNK VALUE: `0` when `p` is
the only production. -/
noncomputable def restCharge (γ m : G.ProdFun) {R : V} (p : G.Production R) : ℝ :=
  restShare m p / ∑ q : {q // q ≠ p}, m R q / G.n R *
    (G.prodCharge γ (G.chargedLfp γ m) q.1)⁻¹

open Classical in
/-- **The loop charge** at a production `p` of `R`: the charge through `p` without its references to
`R`. -/
noncomputable def loopCharge (γ m : G.ProdFun) {R : V} (p : G.Production R) : ℝ :=
  γ R p + ∑ S, (Function.update (G.mult R p) R 0 S : ℝ) * G.chargedLfp γ m S

/-- The share of the rest of the row and the normalised share of the production add to one, at a
share vector. -/
lemma IsShareVector.share_add_restShare {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (p : G.Production R) : m R p / G.n R + restShare m p = 1 := by
  classical
  have h := Fintype.sum_eq_add_sum_subtype_ne (fun q => m R q / G.n R) p
  rw [← Finset.sum_div, hm.2 R, div_self (Nat.cast_ne_zero.2 (G.n_ne_zero R))] at h
  rw [restShare, h]

/-- The charge through a production is its loop charge plus `c` times the solved charge of the rule,
`c` the number of its references to the rule. -/
lemma prodCharge_eq_loopCharge_add (γ m : G.ProdFun) {R : V} (p : G.Production R) :
    G.prodCharge γ (G.chargedLfp γ m) p =
      loopCharge γ m p + G.mult R p R * G.chargedLfp γ m R := by
  classical
  rw [prodCharge, loopCharge, add_assoc, ← Finset.add_sum_erase _ _ (Finset.mem_univ R),
    ← Finset.add_sum_erase (a := R) (f := fun S =>
      (Function.update (G.mult R p) R 0 S : ℝ) * G.chargedLfp γ m S) _ (Finset.mem_univ R)]
  have h : ∑ S ∈ Finset.univ.erase R, (Function.update (G.mult R p) R 0 S : ℝ) *
      G.chargedLfp γ m S = ∑ S ∈ Finset.univ.erase R, (G.mult R p S : ℝ) * G.chargedLfp γ m S :=
    Finset.sum_congr rfl fun S hS => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hS)]
  rw [h, Function.update_self, Nat.cast_zero, zero_mul, zero_add]
  ring

section Equation

variable (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
  (hm : G.IsShareVector m) {R : V} {p : G.Production R} (hp : ∃ q, q ≠ p)

include hm hp in
/-- The share of the rest of the row at a production `p`, the total normalised share of the other
productions of its rule, is positive when there is another production, at a share vector. -/
lemma IsShareVector.restShare_pos : 0 < restShare m p := by
  classical
  obtain ⟨q, hq⟩ := hp
  exact Finset.sum_pos (fun q _ => div_pos (hm.1 R q) (Nat.cast_pos.2 (G.n_pos R)))
    ⟨⟨q, hq⟩, Finset.mem_univ _⟩

include hm in
/-- At a share vector the share of the rest is less than one. -/
lemma IsShareVector.restShare_lt_one : restShare m p < 1 := by
  linarith [hm.share_add_restShare p, div_pos (hm.1 R p) (Nat.cast_pos.2 (G.n_pos R))]

include hG hγ hm

/-- On a productive skeleton, at a positive charge and a share vector, the loop charge is positive.
-/
lemma IsShareVector.loopCharge_pos : 0 < loopCharge γ m p :=
  add_pos_of_pos_of_nonneg (hγ R p) (Finset.sum_nonneg fun S _ =>
    mul_nonneg (Nat.cast_nonneg _) (chargedLfp_pos hG hγ hm.1 S).le)

include hp

/-- The charge `E` of the rest of the row is positive, and so is the quotient `ρ/E` of its share `ρ`
by its charge. Here the skeleton is productive, the charge positive, the shares a share vector and
the production not the only one of its rule. -/
lemma IsShareVector.sum_rest_pos : 0 < restShare m p / restCharge γ m p ∧ 0 < restCharge γ m p := by
  classical
  have h1 := hm.restShare_pos hp
  obtain ⟨q, hq⟩ := hp
  have h2 : 0 < ∑ q : {q // q ≠ p}, m R q / G.n R *
      (G.prodCharge γ (G.chargedLfp γ m) q.1)⁻¹ :=
    Finset.sum_pos (fun q _ => mul_pos (div_pos (hm.1 R q) (Nat.cast_pos.2 (G.n_pos R))) (inv_pos.2
      (prodCharge_pos_of_pos_charge hγ (fun S => (chargedLfp_pos hG hγ hm.1 S).le) q.1)))
      ⟨⟨q, hq⟩, Finset.mem_univ _⟩
  have h3 : 0 < restCharge γ m p := div_pos h1 h2
  exact ⟨div_pos h1 h3, h3⟩

/-- **The equation of one production against the others.** On a productive skeleton, at a positive
charge and a share vector, let `p` be a production of `R` that is not the only one, with `c`
references to `R`. Then `1/Γ̄(R) = (1 − ρ)/(h + c·Γ̄(R)) + ρ/E`, for the solved charge `Γ̄(R)` of
`R`, the share `ρ` and the charge `E` of the rest of the row and the loop charge `h` at `p`. -/
theorem IsShareVector.loop_equation : (G.chargedLfp γ m R)⁻¹ =
    (1 - restShare m p) * (loopCharge γ m p + G.mult R p R * G.chargedLfp γ m R)⁻¹ +
      restShare m p * (restCharge γ m p)⁻¹ := by
  classical
  rw [← hm.sum_div_mul_inv_prodCharge hG hγ R, Fintype.sum_eq_add_sum_subtype_ne _ p,
    ← prodCharge_eq_loopCharge_add, ← hm.share_add_restShare p, add_sub_cancel_right,
    restCharge, inv_div, mul_div_cancel₀ _ (hm.restShare_pos hp).ne']

/-- **The solved charge at a loop with one reference to its rule.** On a productive skeleton, at a
positive charge and a share vector, let `p` be a production of `R` that is not the only one, with
one reference to `R`. The solved charge `Γ̄(R)` of `R` is the greater root of a quadratic equation
whose coefficients are formed from the share `ρ` and the charge `E` of the rest of the row and the
loop charge `h`. -/
theorem IsShareVector.chargedLfp_eq_of_linear_loop (hc : G.mult R p R = 1) :
    G.chargedLfp γ m R = ((restCharge γ m p - loopCharge γ m p) +
      √((restCharge γ m p - loopCharge γ m p) ^ 2 +
        4 * (loopCharge γ m p * restCharge γ m p / restShare m p))) / 2 :=
  HarmonicLoop.eq_root_of_linear (hm.restShare_pos hp) (hm.sum_rest_pos hG hγ hp).2
    (hm.loopCharge_pos hG hγ) (chargedLfp_pos hG hγ hm.1 R) (by
      simpa [hc] using hm.loop_equation hG hγ hp)

/-- **The solved charge at a loop with `c ≥ 1` references to its rule.** On a productive skeleton,
at a positive charge and a share vector, let `p` be a production of `R` that is not the only one,
with `c ≥ 1` references to `R`. The solved charge `Γ̄(R)` of `R` is the greater root of a quadratic
equation whose coefficients are formed from `c`, the share `ρ` and the charge `E` of the rest of the
row and the loop charge `h`. -/
theorem IsShareVector.chargedLfp_eq_of_branching_loop (hc : 1 ≤ G.mult R p R) :
    G.chargedLfp γ m R = ((restCharge γ m p * (G.mult R p R - 1 + restShare m p) -
        restShare m p * loopCharge γ m p) +
      √((restCharge γ m p * (G.mult R p R - 1 + restShare m p) -
          restShare m p * loopCharge γ m p) ^ 2 +
        4 * (G.mult R p R * restShare m p) * (loopCharge γ m p * restCharge γ m p))) /
      (2 * (G.mult R p R * restShare m p)) :=
  HarmonicLoop.eq_root_of_branching (hm.restShare_pos hp) (hm.sum_rest_pos hG hγ hp).2
    (hm.loopCharge_pos hG hγ) (by exact_mod_cast hc) (chargedLfp_pos hG hγ hm.1 R)
    (hm.loop_equation hG hγ hp)

/-- **The size of the solved charge at a loop with one reference to its rule.** On a productive
skeleton, at a positive charge and a share vector, let `p` be a production of `R` that is not the
only one, with one reference to `R`. For the share `ρ` and the charge `E` of the rest of the row and
the loop charge `h` the solved charge is between a quarter of and twice `max(E, min(E/ρ, √(hE/ρ)))`.
-/
theorem IsShareVector.chargedLfp_bounds_of_linear_loop (hc : G.mult R p R = 1) :
    max (restCharge γ m p) (min (restCharge γ m p / restShare m p)
        √(loopCharge γ m p * restCharge γ m p / restShare m p)) / 4 ≤ G.chargedLfp γ m R ∧
      G.chargedLfp γ m R ≤ 2 * max (restCharge γ m p) (min (restCharge γ m p / restShare m p)
        √(loopCharge γ m p * restCharge γ m p / restShare m p)) := by
  have h := hm.loop_equation hG hγ hp
  rw [hc, Nat.cast_one, one_mul] at h
  exact ⟨HarmonicLoop.max_div_four_le (hm.restShare_pos hp) hm.restShare_lt_one
    (hm.sum_rest_pos hG hγ hp).2
    (hm.loopCharge_pos hG hγ) (chargedLfp_pos hG hγ hm.1 R) h,
    HarmonicLoop.le_two_mul_max (hm.restShare_pos hp) hm.restShare_lt_one
      (hm.sum_rest_pos hG hγ hp).2 (hm.loopCharge_pos hG hγ) (chargedLfp_pos hG hγ hm.1 R) h⟩

/-- **The size of the solved charge at a loop with `c ≥ 1` references to its rule.** On a productive
skeleton, at a positive charge and a share vector, let `p` be a production of `R` that is not the
only one, with `c ≥ 1` references to `R`. The solved charge of `R` is between `((c − 1)/c)·(E/ρ)`
and `E/ρ`, for the share `ρ` and the charge `E` of the rest of the row. For `c ≥ 2` the loop charge
does not enter the size. -/
theorem IsShareVector.chargedLfp_bounds_of_branching_loop (hc : 1 ≤ G.mult R p R) :
    ((G.mult R p R : ℝ) - 1) / G.mult R p R * (restCharge γ m p / restShare m p) ≤
        G.chargedLfp γ m R ∧
      G.chargedLfp γ m R ≤ restCharge γ m p / restShare m p :=
  ⟨HarmonicLoop.mul_div_le_of_branching (hm.restShare_pos hp) (hm.sum_rest_pos hG hγ hp).2
    (hm.loopCharge_pos hG hγ) (by exact_mod_cast hc) (chargedLfp_pos hG hγ hm.1 R)
    (hm.loop_equation hG hγ hp),
  HarmonicLoop.le_div (hm.restShare_pos hp) hm.restShare_lt_one.le (hm.sum_rest_pos hG hγ hp).2
    (hm.loopCharge_pos hG hγ) (Nat.cast_nonneg _) (chargedLfp_pos hG hγ hm.1 R)
    (hm.loop_equation hG hγ hp)⟩

end Equation

/-- **The limit constant at a loop with `c ≥ 2` references to its rule.** On a productive skeleton
let share vectors at positive charges have, at a production `p` with `c ≥ 2` references to its rule
`R` and not the only one of `R`, a share `ρ` of the rest of the row that tends to zero, and let the
charge of the rest tend to `E₀` and the loop charge to a limit. Then `ρ·Γ̄(R)` tends to
`((c − 1)/c)·E₀`; `E₀` may be zero. -/
theorem tendsto_restShare_mul_chargedLfp_of_branching_loop (hG : G.Productive) {ι : Type*}
    {l : Filter ι} {γ m : ι → G.ProdFun} (hγ : ∀ i, G.IsPositiveCharge (γ i))
    (hm : ∀ i, G.IsShareVector (m i)) {R : V} {p : G.Production R} (hp : ∃ q, q ≠ p)
    (hc : 2 ≤ G.mult R p R) {E₀ h₀ : ℝ}
    (hρ0 : Tendsto (fun i => restShare (m i) p) l (𝓝 0))
    (hE0 : Tendsto (fun i => restCharge (γ i) (m i) p) l (𝓝 E₀))
    (hh0 : Tendsto (fun i => loopCharge (γ i) (m i) p) l (𝓝 h₀)) :
    Tendsto (fun i => restShare (m i) p * G.chargedLfp (γ i) (m i) R) l
      (𝓝 (((G.mult R p R : ℝ) - 1) / G.mult R p R * E₀)) :=
  HarmonicLoop.tendsto_mul_of_branching (by exact_mod_cast hc)
    (fun i => (hm i).restShare_pos hp) (fun i => ((hm i).sum_rest_pos hG (hγ i) hp).2)
    (fun i => (hm i).loopCharge_pos hG (hγ i)) (fun i => chargedLfp_pos hG (hγ i) (hm i).1 R)
    (fun i => (hm i).loop_equation hG (hγ i) hp) hρ0 hE0 hh0

/-- **The solved charge at a loop with one reference to its rule, to the second term.** On a
productive skeleton let share vectors at positive charges have, at a production `p` with one
reference to its rule `R` and not the only one of `R`, a share `ρ` of the rest of the row that tends
to zero, and let the charge `E` of the rest and the loop charge `h` tend to positive limits. Then
`Γ̄(R) − √(hE/ρ)` tends to half the difference of the limits of `E` and `h`. -/
theorem tendsto_chargedLfp_sub_sqrt_of_linear_loop (hG : G.Productive) {ι : Type*} {l : Filter ι}
    {γ m : ι → G.ProdFun} (hγ : ∀ i, G.IsPositiveCharge (γ i)) (hm : ∀ i, G.IsShareVector (m i))
    {R : V} {p : G.Production R} (hp : ∃ q, q ≠ p) (hc : G.mult R p R = 1) {E₀ h₀ : ℝ}
    (hρ0 : Tendsto (fun i => restShare (m i) p) l (𝓝 0))
    (hE0 : Tendsto (fun i => restCharge (γ i) (m i) p) l (𝓝 E₀)) (hE₀ : 0 < E₀)
    (hh0 : Tendsto (fun i => loopCharge (γ i) (m i) p) l (𝓝 h₀)) (hh₀ : 0 < h₀) :
    Tendsto (fun i => G.chargedLfp (γ i) (m i) R -
      √(loopCharge (γ i) (m i) p * restCharge (γ i) (m i) p / restShare (m i) p)) l
      (𝓝 ((E₀ - h₀) / 2)) :=
  HarmonicLoop.tendsto_sub_sqrt_of_linear (fun i => (hm i).restShare_pos hp)
    (fun i => ((hm i).sum_rest_pos hG (hγ i) hp).2) (fun i => (hm i).loopCharge_pos hG (hγ i))
    (fun i => chargedLfp_pos hG (hγ i) (hm i).1 R)
    (fun i => by simpa [hc] using (hm i).loop_equation hG (hγ i) hp) hρ0 hE0 hE₀ hh0 hh₀

/-! ### The probability of the other productions -/

section Leave

variable (hG : G.Productive) {R : V} {p : G.Production R}

include hG

/-- **The probability of the other productions of a rule.** On a productive skeleton, at a priced
grammar and at a production `p` of `R` that is not the only one of its rule:
`1 − P(p|R) = ρ·Γ̄(R)/E`, for the share `ρ` and the charge `E` of the rest of the row at `p`. -/
theorem PricedGrammar.one_sub_output_eq (P : G.PricedGrammar) (hp : ∃ q, q ≠ p) :
    1 - P.output R p = restShare P.shares p * G.chargedLfp P.charge P.shares R /
      restCharge P.charge P.shares p := by
  have hm := P.isShareVector
  have hγ : G.IsPositiveCharge P.charge := P.charge_pos
  have h := hm.loop_equation hG hγ hp
  have hΓ := (chargedLfp_pos hG hγ hm.1 R).ne'
  have h1 : P.output R p = (1 - restShare P.shares p) * (loopCharge P.charge P.shares p +
      G.mult R p R * G.chargedLfp P.charge P.shares R)⁻¹ * G.chargedLfp P.charge P.shares R := by
    rw [← prodCharge_eq_loopCharge_add, ← hm.share_add_restShare p, add_sub_cancel_right,
      ChargedLfp.chargedLfp_eq_solvedCharge G P, PricedGrammar.output,
      pricingOutput_apply]
    ring
  have h2 : (G.chargedLfp P.charge P.shares R)⁻¹ * G.chargedLfp P.charge P.shares R = 1 :=
    inv_mul_cancel₀ hΓ
  rw [h, add_mul, ← h1] at h2
  rw [← h2, add_sub_cancel_left, div_eq_mul_inv]
  ring

variable {ι : Type*} {l : Filter ι} {P : ι → G.PricedGrammar} {E₀ h₀ : ℝ}

/-- **The other productions beside a loop with several references to its rule.** On a productive
skeleton, at priced grammars whose rest of the row at `p` has a share tending to zero, with the
charge of the rest and the loop charge tending to `E₀ > 0` and `h₀`, the probability of the
productions other than `p` tends to `(c − 1)/c`, for the `c ≥ 2` references of `p` to its rule. -/
theorem PricedGrammar.tendsto_one_sub_output_of_branching_loop (hc : 2 ≤ G.mult R p R)
    (hρ0 : Tendsto (fun i => restShare (P i).shares p) l (𝓝 0))
    (hE0 : Tendsto (fun i => restCharge (P i).charge (P i).shares p) l (𝓝 E₀)) (hE₀ : 0 < E₀)
    (hh0 : Tendsto (fun i => loopCharge (P i).charge (P i).shares p) l (𝓝 h₀)) :
    Tendsto (fun i => 1 - (P i).output R p) l
      (𝓝 (((G.mult R p R : ℝ) - 1) / G.mult R p R)) := by
  have hp := exists_ne_of_mult_self_ne_zero hG (by omega : G.mult R p R ≠ 0)
  have hm := fun i => (P i).isShareVector
  have hγ : ∀ i, G.IsPositiveCharge (P i).charge := fun i => (P i).charge_pos
  refine (HarmonicLoop.tendsto_rest_of_branching (by exact_mod_cast hc)
    (fun i => (hm i).restShare_pos hp) (fun i => ((hm i).sum_rest_pos hG (hγ i) hp).2)
    (fun i => (hm i).loopCharge_pos hG (hγ i)) (fun i => chargedLfp_pos hG (hγ i) (hm i).1 R)
    (fun i => (hm i).loop_equation hG (hγ i) hp) hρ0 hE0 hE₀ hh0).congr fun i => ?_
  exact ((P i).one_sub_output_eq hG hp).symm

/-- **The other productions beside a loop with one reference to its rule.** On a productive
skeleton, at priced grammars whose rest of the row at `p` has a share `ρ` tending to zero, with the
charge `E` of the rest and the loop charge `h` tending to positive limits, the probability of the
productions other than `p` is asymptotic to `√(ρh/E)`. -/
theorem PricedGrammar.tendsto_one_sub_output_div_sqrt_of_linear_loop (hc : G.mult R p R = 1)
    (hρ0 : Tendsto (fun i => restShare (P i).shares p) l (𝓝 0))
    (hE0 : Tendsto (fun i => restCharge (P i).charge (P i).shares p) l (𝓝 E₀)) (hE₀ : 0 < E₀)
    (hh0 : Tendsto (fun i => loopCharge (P i).charge (P i).shares p) l (𝓝 h₀)) (hh₀ : 0 < h₀) :
    Tendsto (fun i => (1 - (P i).output R p) / √(restShare (P i).shares p *
      loopCharge (P i).charge (P i).shares p / restCharge (P i).charge (P i).shares p)) l
      (𝓝 1) := by
  have hp := exists_ne_of_mult_self_ne_zero hG (by omega : G.mult R p R ≠ 0)
  have hm := fun i => (P i).isShareVector
  have hγ : ∀ i, G.IsPositiveCharge (P i).charge := fun i => (P i).charge_pos
  refine (HarmonicLoop.tendsto_rest_div_sqrt_of_linear
    (fun i => (hm i).restShare_pos hp) (fun i => ((hm i).sum_rest_pos hG (hγ i) hp).2)
    (fun i => (hm i).loopCharge_pos hG (hγ i)) (fun i => chargedLfp_pos hG (hγ i) (hm i).1 R)
    (fun i => by simpa [hc] using (hm i).loop_equation hG (hγ i) hp)
    hρ0 hE0 hE₀ hh0 hh₀).congr fun i => ?_
  rw [(P i).one_sub_output_eq hG hp]

end Leave

end Skeleton

end PricedGrammars

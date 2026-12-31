/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness

/-!
# Two rescalings of the pass/stop chain: how the solved charges correspond

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at equal shares, with the charge `1` on the stop and
`c^{−n}` on the pass, has no charge floor at `c > 2`. Two other pricings of the same chain have one.
Form (i) has the charges `(1, c)` and the unnormalised shares `(c^{−n}/2, c/2)`; form (ii) has the
charges `(1, c^{−n}κ_{n+1})` and the unnormalised shares `(1/(2κ_n), κ_{n+1}/(2κ_n))`, with
`κ_n = (c^n(c − 2) + 1)/(c − 1)`. The maps `x_n ↦ c^n x_n` and `x_n ↦ κ_n x_n` carry the solved
charges of the first pricing one to one onto those of form (i) and of form (ii).

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.isSolvedCharge_rescaled_iff`,
  `CountableSkeleton.SolvedChargeContinuumWitness.isSolvedCharge_floor_iff` — `x` is a solved charge
  of the chain exactly when its rescaling is one of form (i), of form (ii).
* `CountableSkeleton.SolvedChargeContinuumWitness.image_isSolvedCharge_rescaled_eq`,
  `CountableSkeleton.SolvedChargeContinuumWitness.image_isSolvedCharge_floor_eq` — the
  rescaled solved charges are all the solved charges of the form.
* `CountableSkeleton.SolvedChargeContinuumWitness.floorCharge_true_mem_Icc` — the pass charge
  of form (ii) is `(c(c − 2) + c^{−n})/(c − 1)`, between `c(c − 2)/(c − 1)` and
  `(c(c − 2) + 1)/(c − 1)`.

## Modeling decisions

* The chain is `passChain 1`; the forms are the charges and shares
  `rescaledCharge`, `rescaledShares`, `floorCharge` and `floorShares`.
* A solved charge is a fixed point of the charged operator in `[0, ∞]`, finite and positive at every
  rule; the factors `c^n` and `κ_n` are real numbers read in `[0, ∞]`.

## Scope

* The pass production makes one reference, and every result is at `c > 2`. Only the solved charges
  are carried; fixed points with a value `0` or `∞` are not compared.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-- **The solved charges of form (i)** are those of the chain, `x_n` multiplied by `c^n`. Form (i)
has the charges `(1, c)` and the shares `(c^{−n}/2, c/2)`. Here `c > 2`, and the chain
`R_n → a | ⟨R_{n+1}⟩` has the charge `1` on the stop, `c^{−n}` on the pass of `R_n` and equal
shares. -/
theorem isSolvedCharge_rescaled_iff (hc : 2 < c) (x : ℕ → ℝ≥0∞) :
    (passChain 1).IsSolvedCharge (passCharge c) halfShares x ↔
      (passChain 1).IsSolvedCharge (rescaledCharge c) (rescaledShares c)
        (fun n => ENNReal.ofReal ((c : ℝ) ^ n) * x n) := by
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  have hr : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.mpr hc0
  exact isSolvedCharge_iff_passStop_rescale (k := fun _ b => 1 * b.toNat) (by simp)
    (passCharge_pos hc0) halfShares_pos_ne_top (by simp) (rescaledCharge_pos hc)
    (rescaledShares_pos_ne_top hc) (κ := fun n => (c : ℝ) ^ n) (fun n => by positivity)
    (fun n t ht => passStopStep_rescaled hc n ht) x

/-- **The solved charges of form (ii)** are those of the chain, `x_n` multiplied by `κ_n`, where
`κ_n = (c^n(c − 2) + 1)/(c − 1)`. Form (ii) has the charges `(1, c^{−n}κ_{n+1})` and the shares
`(1/(2κ_n), κ_{n+1}/(2κ_n))`. Here `c > 2`, and the chain `R_n → a | ⟨R_{n+1}⟩` has the charge `1`
on the stop, `c^{−n}` on the pass of `R_n` and equal shares. -/
theorem isSolvedCharge_floor_iff (hc : 2 < c) (x : ℕ → ℝ≥0∞) :
    (passChain 1).IsSolvedCharge (passCharge c) halfShares x ↔
      (passChain 1).IsSolvedCharge (floorCharge c) (floorShares c)
        (fun n => ENNReal.ofReal (kappa c n) * x n) := by
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  exact isSolvedCharge_iff_passStop_rescale (k := fun _ b => 1 * b.toNat) (by simp)
    (passCharge_pos hc0) halfShares_pos_ne_top (by simp) (floorCharge_pos hc)
    (floorShares_pos_ne_top hc) (kappa_pos hc) (fun n t ht => passStopStep_floor hc n ht) x

/-- Let the factors `κ_n` be positive, and let `x ∈ A` exactly when the rescaled vector
`n ↦ κ_n·x_n` lies in `B`. Then the image of `A` under this rescaling is `B`. -/
private theorem image_mul_eq {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) {A B : Set (ℕ → ℝ≥0∞)}
    (h : ∀ x, x ∈ A ↔ (fun n => ENNReal.ofReal (κ n) * x n) ∈ B) :
    (fun (x : ℕ → ℝ≥0∞) n => ENNReal.ofReal (κ n) * x n) '' A = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).mp hx
  · intro hy
    have e : (fun n => ENNReal.ofReal (κ n) * (y n / ENNReal.ofReal (κ n))) = y := funext fun n =>
      ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hκ n)).ne' ENNReal.ofReal_ne_top
    exact ⟨fun n => y n / ENNReal.ofReal (κ n), (h _).mpr (by rw [e]; exact hy), e⟩

/-- **Every solved charge of form (i) is a rescaled one**, `x_n` multiplied by `c^n`. Form (i) has
the charges `(1, c)` and the shares `(c^{−n}/2, c/2)`. Here `c > 2`, and the chain
`R_n → a | ⟨R_{n+1}⟩` has the charge `1` on the stop, `c^{−n}` on the pass of `R_n` and equal
shares. -/
theorem image_isSolvedCharge_rescaled_eq (hc : 2 < c) :
    (fun (x : ℕ → ℝ≥0∞) n => ENNReal.ofReal ((c : ℝ) ^ n) * x n) ''
        {x | (passChain 1).IsSolvedCharge (passCharge c) halfShares x} =
      {y | (passChain 1).IsSolvedCharge (rescaledCharge c) (rescaledShares c) y} := by
  have hr : (0 : ℝ) < c := by exact_mod_cast lt_trans (by norm_num : (0 : ℝ≥0) < 2) hc
  exact image_mul_eq (fun n => pow_pos hr n) (isSolvedCharge_rescaled_iff hc)

/-- **Every solved charge of form (ii) is a rescaled one**, `x_n` multiplied by
`κ_n = (c^n(c − 2) + 1)/(c − 1)`. Form (ii) has the charges `(1, c^{−n}κ_{n+1})` and the shares
`(1/(2κ_n), κ_{n+1}/(2κ_n))`. Here `c > 2`, and the chain `R_n → a | ⟨R_{n+1}⟩` has the charge `1`
on the stop, `c^{−n}` on the pass of `R_n` and equal shares. -/
theorem image_isSolvedCharge_floor_eq (hc : 2 < c) :
    (fun (x : ℕ → ℝ≥0∞) n => ENNReal.ofReal (kappa c n) * x n) ''
        {x | (passChain 1).IsSolvedCharge (passCharge c) halfShares x} =
      {y | (passChain 1).IsSolvedCharge (floorCharge c) (floorShares c) y} :=
  image_mul_eq (kappa_pos hc) (isSolvedCharge_floor_iff hc)

/-- **The pass charge of form (ii)**, at `c > 2`: `(c(c − 2) + c^{−n})/(c − 1)`, which lies between
`c(c − 2)/(c − 1)` and `(c(c − 2) + 1)/(c − 1)`. -/
theorem floorCharge_true_mem_Icc (hc : 2 < c) (n : ℕ) :
    (floorCharge c n true : ℝ) = ((c : ℝ) * (c - 2) + ((c : ℝ)⁻¹) ^ n) / (c - 1) ∧
      (floorCharge c n true : ℝ) ∈
        Set.Icc ((c : ℝ) * (c - 2) / (c - 1)) (((c : ℝ) * (c - 2) + 1) / (c - 1)) := by
  have hr : (2 : ℝ) < c := by exact_mod_cast hc
  have h0 : (0 : ℝ) < c := by linarith
  have h1 : (0 : ℝ) < c - 1 := by linarith
  have hk := kappa_pos hc (n + 1)
  have e : (floorCharge c n true : ℝ) = ((c : ℝ) * (c - 2) + ((c : ℝ)⁻¹) ^ n) / (c - 1) := by
    rw [← inv_pow_mul_kappa_succ hc n]
    simp only [floorCharge, if_true]
    exact Real.coe_toNNReal _ (by positivity)
  refine ⟨e, ?_⟩
  rw [e, Set.mem_Icc]
  constructor
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h1.le
  · exact div_le_div_of_nonneg_right
      (add_le_add_right (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))) _) h1.le

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars

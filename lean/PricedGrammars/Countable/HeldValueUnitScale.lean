/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.HeldValueLimit

/-!
# Held values tending to infinity, at share scale at most one

Freeze the rules of a set `F` at one value `n` and price the rest. As `n` grows the least fixed
points increase, and at share scale at most one their limit is the least fixed point with the value
`∞` held on `F`. The proof compares reciprocals: at share scale at most one the reciprocal at the
held value `n` exceeds the reciprocal at the held value `∞` by at most `1/n`. No floor of the charge
or of the shares is needed.

## Main results

* `CountableSkeleton.iSup_lfp_layerPhiAtShares_natCast_of_shareScale_le_one` — the supremum of the
  least fixed points over the held values `n` is the one at the held value `∞`, at share scale at
  most one at every rule.
* `CountableSkeleton.tendsto_lfp_layerPhiAtShares_natCast_of_shareScale_le_one` — the same as a
  limit at each rule.
* `ENNReal.inv_sum_le_inv_sum_add` — a gap of reciprocals does not grow through a sum
  `g + Σ c_i a_i` with nonzero natural numbers `c_i`.

## Modeling decisions

* The operator with held values is `CountableSkeleton.layerPhiAtShares`. Shares and charges are any,
  zero shares included, as long as the shares of every rule sum to at most one.

## Scope

* Above share scale one the statement can fail;
  `CountableSkeleton.HeldValueShareScaleWitness.heldValues_not_tendsto_ruleTruncation` is an
  example.

## Tags

layer operator, held value, least fixed point, share scale, truncation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A gap of reciprocals does not grow through a sum**: if `1/a_i ≤ 1/b_i + ε` at every `i`, then
`1/(g + Σ c_i a_i) ≤ 1/(g + Σ c_i b_i) + ε` for nonzero natural numbers `c_i`. -/
theorem _root_.ENNReal.inv_sum_le_inv_sum_add {ι : Type*} (s : Finset ι) (c : ι → ℕ) (g : ℝ≥0)
    {a b : ι → ℝ≥0∞} {ε : ℝ≥0∞} (hc : ∀ i ∈ s, c i ≠ 0)
    (h : ∀ i, (a i)⁻¹ ≤ (b i)⁻¹ + ε) :
    ((g : ℝ≥0∞) + ∑ i ∈ s, (c i : ℝ≥0∞) * a i)⁻¹ ≤
      ((g : ℝ≥0∞) + ∑ i ∈ s, (c i : ℝ≥0∞) * b i)⁻¹ + ε := by
  classical
  rcases eq_or_ne ε ⊤ with rfl | hε
  · simp
  have hone : ∀ i ∈ s, ∀ x : ℝ≥0∞, x ≤ c i * x := fun i hi x =>
    le_mul_of_one_le_left' (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hc i hi))
  have hle : ∀ i ∈ s, ∀ y : ι → ℝ≥0∞, y i ≤ (g : ℝ≥0∞) + ∑ i ∈ s, (c i : ℝ≥0∞) * y i :=
    fun i hi y => ((hone i hi _).trans (Finset.single_le_sum
      (f := fun i => (c i : ℝ≥0∞) * y i) (fun _ _ => zero_le) hi)).trans le_add_self
  set A := (g : ℝ≥0∞) + ∑ i ∈ s, (c i : ℝ≥0∞) * a i with hA
  set B := (g : ℝ≥0∞) + ∑ i ∈ s, (c i : ℝ≥0∞) * b i with hB
  by_cases hBt : B = ⊤
  · have : ∃ i ∈ s, b i = ⊤ := by
      by_contra hne
      push Not at hne
      refine hBt.not_lt ?_
      rw [hB]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.sum_lt_top.2 fun i hi =>
        ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lt_top_iff_ne_top.2 (hne i hi))⟩
    obtain ⟨i, hi, hbi⟩ := this
    have h1 := h i
    rw [hbi, ENNReal.inv_top, zero_add] at h1
    rw [hBt, ENNReal.inv_top, zero_add]
    exact (ENNReal.inv_le_inv.2 (hle i hi a)).trans h1
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.inv_top]; exact zero_le
  have hbt : ∀ i ∈ s, b i ≠ ⊤ := fun i hi => ne_top_of_le_ne_top hBt (hle i hi b)
  have hat : ∀ i ∈ s, a i ≠ ⊤ := fun i hi => ne_top_of_le_ne_top hAt (hle i hi a)
  have hterm : ∀ i ∈ s, b i ≤ a i + ε * (a i * b i) := fun i hi => by
    rcases eq_or_ne (a i) 0 with h0 | h0
    · have h1 := h i
      rw [h0, ENNReal.inv_zero, top_le_iff, ENNReal.add_eq_top] at h1
      rw [ENNReal.inv_eq_top.1 (h1.resolve_right hε)]
      exact zero_le
    rcases eq_or_ne (b i) 0 with hb0 | hb0
    · rw [hb0]; exact zero_le
    calc b i = (a i)⁻¹ * (a i * b i) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (hat i hi), one_mul]
      _ ≤ ((b i)⁻¹ + ε) * (a i * b i) := by gcongr; exact h i
      _ = a i + ε * (a i * b i) := by
          rw [add_mul, mul_left_comm, ENNReal.inv_mul_cancel hb0 (hbt i hi), mul_one]
  have hkey : B ≤ A + ε * (A * B) := by
    have h1 : ∑ i ∈ s, (c i : ℝ≥0∞) * b i ≤
        ∑ i ∈ s, (c i : ℝ≥0∞) * a i + ε * ∑ i ∈ s, (c i * a i) * B := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      calc (c i : ℝ≥0∞) * b i ≤ c i * (a i + ε * (a i * b i)) := by gcongr; exact hterm i hi
        _ = c i * a i + ε * (c i * a i * b i) := by ring
        _ ≤ _ := by gcongr; exact hle i hi b
    calc B ≤ (g : ℝ≥0∞) + (∑ i ∈ s, (c i : ℝ≥0∞) * a i + ε * ∑ i ∈ s, (c i * a i) * B) := by
          rw [hB]; gcongr
      _ ≤ A + ε * (A * B) := by
          rw [← add_assoc, ← Finset.sum_mul]
          gcongr
          exact le_add_self
  rcases eq_or_ne A 0 with h0 | h0
  · rw [h0, zero_mul, mul_zero, add_zero, nonpos_iff_eq_zero] at hkey
    rw [hkey, ENNReal.inv_zero, top_add]; exact le_top
  rcases eq_or_ne B 0 with hB0 | hB0
  · rw [hB0, ENNReal.inv_zero, top_add]; exact le_top
  calc A⁻¹ = A⁻¹ * B⁻¹ * B := by rw [mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, mul_one]
    _ ≤ A⁻¹ * B⁻¹ * (A + ε * (A * B)) := by gcongr
    _ = B⁻¹ * (A⁻¹ * A) + ε * ((A⁻¹ * A) * (B⁻¹ * B)) := by ring
    _ = B⁻¹ + ε := by
      rw [ENNReal.inv_mul_cancel h0 hAt, ENNReal.inv_mul_cancel hB0 hBt, mul_one, mul_one, mul_one]

/-- **The supremum over `n` of the least fixed points at the held values `n` is the one at the held
value `∞`**, at share scale at most one, with no floor. -/
theorem iSup_lfp_layerPhiAtShares_natCast_of_shareScale_le_one {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≤ 1) (F : Set V) :
    ⨆ n : ℕ, OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => (n : ℝ≥0∞)) =
      OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => ⊤) := by
  classical
  set T : ℕ → V → ℝ≥0∞ := fun n => OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => (n : ℝ≥0∞))
  refine le_antisymm (iSup_le fun n => OrderHom.lfp.monotone fun x =>
    layerPhiAtShares_mono_heldValue γ m F (fun _ => le_top) x) ?_
  -- the least fixed point at `⊤` is below `(1/T n − 1/n)⁻¹` off the frozen rules
  have hz : ∀ n : ℕ, OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => ⊤) ≤
      F.piecewise (fun _ => ⊤) fun S => ((T n S)⁻¹ - (n : ℝ≥0∞)⁻¹)⁻¹ := fun n => by
    refine OrderHom.lfp_le _ fun R => ?_
    set z := F.piecewise (fun _ => (⊤ : ℝ≥0∞)) fun S => ((T n S)⁻¹ - (n : ℝ≥0∞)⁻¹)⁻¹ with hzdef
    set w := F.piecewise (fun _ => (n : ℝ≥0∞)) (T n) with hwdef
    change F.piecewise (fun _ => ⊤) (G.chargedPhiAtShares γ m (F.piecewise (fun _ => ⊤) z)) R ≤ z R
    have hzz : F.piecewise (fun _ => (⊤ : ℝ≥0∞)) z = z := by
      funext S
      by_cases hS : S ∈ F
      · rw [hzdef, Set.piecewise_eq_of_mem _ _ _ hS, Set.piecewise_eq_of_mem _ _ _ hS]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
    rw [hzz]
    by_cases hR : R ∈ F
    · rw [hzdef, Set.piecewise_eq_of_mem _ _ _ hR, Set.piecewise_eq_of_mem _ _ _ hR]
    rw [Set.piecewise_eq_of_notMem _ _ _ hR, hzdef, Set.piecewise_eq_of_notMem _ _ _ hR, ← hzdef,
      chargedPhiAtShares_apply, ENNReal.inv_le_inv, tsub_le_iff_right]
    have hTR : (T n R)⁻¹ = ∑' p, m R p / G.prodCharge γ w p := by
      have h : T n = G.layerPhiAtShares γ m F (fun _ => (n : ℝ≥0∞)) (T n) :=
        (OrderHom.map_lfp _).symm
      have h2 := congrFun h R
      change T n R = F.piecewise (fun _ => (n : ℝ≥0∞)) (G.chargedPhiAtShares γ m w) R at h2
      rw [Set.piecewise_eq_of_notMem _ _ _ hR, chargedPhiAtShares_apply] at h2
      rw [h2, inv_inv]
    have hwz : ∀ S, (w S)⁻¹ ≤ (z S)⁻¹ + (n : ℝ≥0∞)⁻¹ := fun S => by
      by_cases hS : S ∈ F
      · rw [hwdef, hzdef, Set.piecewise_eq_of_mem _ _ _ hS, Set.piecewise_eq_of_mem _ _ _ hS]
        exact le_add_self
      · rw [hwdef, hzdef, Set.piecewise_eq_of_notMem _ _ _ hS,
          Set.piecewise_eq_of_notMem _ _ _ hS, inv_inv]
        exact le_tsub_add
    rw [hTR]
    calc ∑' p, m R p / G.prodCharge γ w p
        ≤ ∑' p, (m R p / G.prodCharge γ z p + m R p * (n : ℝ≥0∞)⁻¹) :=
          ENNReal.tsum_le_tsum fun p => by
            rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
            gcongr
            exact ENNReal.inv_sum_le_inv_sum_add _ (fun S => G.mult R p S) (γ R p)
              (fun S hS => Finsupp.mem_support_iff.1 hS) hwz
      _ = ∑' p, m R p / G.prodCharge γ z p + G.shareScale m R * (n : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, shareScale_apply]
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_left zero_le (hms R)
  intro R
  by_cases hR : R ∈ F
  · simp only [iSup_apply, T, lfp_layerPhiAtShares_const_apply_of_mem _ _ _ hR]
    exact ENNReal.iSup_natCast.ge
  rw [← ENNReal.inv_le_inv]
  have hstep : ∀ n : ℕ, ((⨆ n, T n) R)⁻¹ ≤
      (OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => ⊤) R)⁻¹ + (n : ℝ≥0∞)⁻¹ := fun n => by
    have h := hz n R
    rw [Set.piecewise_eq_of_notMem _ _ _ hR, ENNReal.le_inv_iff_le_inv, tsub_le_iff_right] at h
    refine le_trans (ENNReal.inv_le_inv.2 ?_) h
    rw [iSup_apply]
    exact le_iSup (fun n => T n R) n
  have hlim : Tendsto (fun n : ℕ => (OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => ⊤) R)⁻¹ +
      (n : ℝ≥0∞)⁻¹) atTop (𝓝 ((OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => ⊤) R)⁻¹ + 0)) :=
    ENNReal.tendsto_inv_nat_nhds_zero.const_add _
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hstep

/-- **The least fixed point at the held value `n` tends to the one at the held value `∞`** at every
rule, at share scale at most one, with no floor. -/
theorem tendsto_lfp_layerPhiAtShares_natCast_of_shareScale_le_one
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hms : ∀ R, G.shareScale m R ≤ 1) (F : Set V) (R : V) :
    Tendsto (fun n : ℕ => OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => (n : ℝ≥0∞)) R) atTop
      (𝓝 (OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => ⊤) R)) := by
  rw [← iSup_lfp_layerPhiAtShares_natCast_of_shareScale_le_one hms F, iSup_apply]
  exact tendsto_atTop_iSup fun a b hab => OrderHom.lfp.monotone (fun x =>
    layerPhiAtShares_mono_heldValue γ m F (fun _ => Nat.cast_le.mpr hab) x) R

end CountableSkeleton

end PricedGrammars

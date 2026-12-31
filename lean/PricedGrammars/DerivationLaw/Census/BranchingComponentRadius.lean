/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# At a branching component the size transform is finite at its radius of convergence

Write `Z^x_R = Σ_τ x^{|τ|}·Q(τ)` for the size transform of the derivations from a rule `R` under
strictly positive rows `Q` on a productive skeleton. When the component of `R` is branching (some
production of some rule of the component keeps two references inside it), the root split at that
production and the references that lead back give `Z^y_S ≥ c·(Z^y_S)²` at that rule `S`, with one
constant `c > 0` for every `y` bounded away from zero. So `Z^y_S ≤ 1/c` wherever it is finite, and
the bound passes to the end of the interval of convergence: a branching component never has an
infinite transform at the radius where its transform stops being finite. Read the other way, a
component whose transform is finite below `x` and infinite at `x` is not branching.

## Main results

* `BranchingGap.exists_mul_sizeTransform_le_of_reach` — on a productive skeleton, if `R` reaches
  `S`, one constant `c > 0` has `c·Z^y_S ≤ Z^y_R` at every `y ≥ y₀ > 0`.
* `BranchingGap.exists_mul_sq_sizeTransform_le_of_isBranchingComponent` — on a productive skeleton,
  in a branching component one constant `c > 0` has `c·(Z^y_R)² ≤ Z^y_R` at every `y ≥ y₀ > 0`.
* `BranchingGap.sizeTransform_ne_top_of_forall_lt` — on a productive skeleton, if the component of
  `R` is branching and `Z^y_R` is finite at every `0 < y < x`, then `Z^x_R` is finite.
* `BranchingGap.not_isBranchingComponent_of_sizeWall_eq` — on a productive skeleton, at the radius
  of convergence `x` of the transform from `s`, a rule reached from `s` whose transform at `x` is
  infinite does not lie in a branching component.
* `BranchingGap.isLinearComponent_of_sizeWall_eq` — there, the component of a rule reached from `s`
  with infinite transform, where the transform is finite at every rule the component refers to
  outside itself, is linear.

## Modeling decisions

* The transform is `BranchingGap.sizeTransform`, in `[0, ∞]`; the constants are in `[0, ∞]` and
  nonzero.
* The rows are strictly positive (`0 < Q(p|R)` at every production); they need not sum to one.

## Scope

A one-sided statement: nothing is said of the transform at the radius at a linear component. The
constants are not computed.

## Tags

size transform, radius of convergence, branching component, generating function
-/

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace BranchingGap

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- **One factor of a product of powers.** If the vector `Y₀` vanishes nowhere and the exponent
`c(S)` is nonzero, there is a nonzero constant `a` with `a · Y(S) ≤ Π_T Y(T)^{c(T)}` for every
`Y ≥ Y₀`. -/
theorem exists_mul_le_prod_pow {Y₀ : V → ℝ≥0∞} (hY₀ : ∀ S, Y₀ S ≠ 0) {c : V → ℕ}
    {S : V} (hS : c S ≠ 0) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ ∀ Y : V → ℝ≥0∞, (∀ T, Y₀ T ≤ Y T) → a * Y S ≤ ∏ T, Y T ^ c T := by
  classical
  refine ⟨Y₀ S ^ (c S - 1) * ∏ T ∈ Finset.univ.erase S, Y₀ T ^ c T,
    mul_ne_zero (pow_ne_zero _ (hY₀ S))
      (Finset.prod_ne_zero_iff.2 fun T _ => pow_ne_zero _ (hY₀ T)), fun Y hY => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ S),
    ← pow_sub_one_mul hS (Y S)]
  calc Y₀ S ^ (c S - 1) * (∏ T ∈ Finset.univ.erase S, Y₀ T ^ c T) * Y S
      ≤ Y S ^ (c S - 1) * (∏ T ∈ Finset.univ.erase S, Y T ^ c T) * Y S := by
        gcongr with T _
        · exact hY S
        · exact hY T
    _ = _ := by ring

/-- **A rule's transform is at least a multiple of every reached rule's**, with one constant for
every argument at least `y₀ > 0`. Here `G` is productive and `Q` strictly positive. -/
theorem exists_mul_sizeTransform_le_of_reach (hG : G.Productive) (hQ : G.IsPositiveLaw Q) {y₀ : ℝ}
    (hy₀ : 0 < y₀) {R S : V} (h : G.Reach R S) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ y : ℝ, y₀ ≤ y → c * sizeTransform G Q y S ≤ sizeTransform G Q y R := by
  classical
  induction h with
  | refl => exact ⟨1, one_ne_zero, fun y _ => (one_mul _).le⟩
  | @step S T _ p _ hm ih =>
    obtain ⟨c, hc, hcS⟩ := ih
    obtain ⟨a, ha, haT⟩ := exists_mul_le_prod_pow
      (fun U => (sizeTransform_pos hG hQ hy₀ U).ne') (c := G.mult S p) hm
    refine ⟨c * (ENNReal.ofReal y₀ * ENNReal.ofReal (Q S p) * a),
      mul_ne_zero hc (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 hy₀).ne'
        (ENNReal.ofReal_pos.2 (hQ S p)).ne') ha), fun y hy => ?_⟩
    refine le_trans ?_ (hcS y hy)
    rw [mul_assoc, mul_assoc]
    gcongr
    refine le_trans ?_ (mul_prod_le_sizeTransform (fun R q => (hQ R q).le) y p)
    gcongr
    exact haT _ fun U => sizeTransform_mono G Q hy U

/-- **Two factors of a product of powers.** If `Y₀` vanishes nowhere and the exponents `c` on the
set `C` add up to at least two, there are `A`, `B` in `C` and a nonzero constant `a` with
`a · Y(A) · Y(B) ≤ Π_T Y(T)^{c(T)}` for every `Y ≥ Y₀`. -/
theorem exists_mul_mul_le_prod_pow {Y₀ : V → ℝ≥0∞} (hY₀ : ∀ S, Y₀ S ≠ 0) {c : V → ℕ}
    {C : Finset V} (hc : 2 ≤ ∑ S ∈ C, c S) :
    ∃ A ∈ C, ∃ B ∈ C, ∃ a : ℝ≥0∞, a ≠ 0 ∧ ∀ Y : V → ℝ≥0∞, (∀ T, Y₀ T ≤ Y T) →
      a * (Y A * Y B) ≤ ∏ T, Y T ^ c T := by
  classical
  obtain ⟨A, hA, hcA⟩ : ∃ A ∈ C, c A ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hc
    omega
  set c' : V → ℕ := fun T => if T = A then c A - 1 else c T
  have hsum : ∑ S ∈ C, c S = 1 + ∑ S ∈ C, c' S := by
    rw [← Finset.add_sum_erase C c hA, ← Finset.add_sum_erase C c' hA,
      Finset.sum_congr rfl fun T hT => show c T = c' T from
        (if_neg (Finset.ne_of_mem_erase hT)).symm]
    simp only [c', if_pos]
    omega
  obtain ⟨B, hB, hcB⟩ : ∃ B ∈ C, c' B ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hsum
    omega
  obtain ⟨a, ha, haB⟩ := exists_mul_le_prod_pow hY₀ hcB
  refine ⟨A, hA, B, hB, a, ha, fun Y hY => ?_⟩
  have hsplit : ∏ T, Y T ^ c T = Y A * ∏ T, Y T ^ c' T := by
    rw [← Finset.mul_prod_erase Finset.univ (fun T => Y T ^ c T) (Finset.mem_univ A),
      ← Finset.mul_prod_erase Finset.univ (fun T => Y T ^ c' T) (Finset.mem_univ A),
      Finset.prod_congr rfl fun T hT => show Y T ^ c T = Y T ^ c' T by
        rw [show c' T = c T from if_neg (Finset.ne_of_mem_erase hT)], ← mul_assoc]
    simp only [c', if_pos]
    rw [mul_pow_sub_one hcA]
  rw [hsplit, mul_left_comm]
  exact mul_le_mul_right (haB Y hY) _

/-- **In a branching component the transform dominates its square**: one constant `c > 0` has
`c·(Z^y_R)² ≤ Z^y_R` at every `y ≥ y₀ > 0`. Here `G` is productive and `Q` strictly positive. -/
theorem exists_mul_sq_sizeTransform_le_of_isBranchingComponent [DecidableEq V]
    (hG : G.Productive) (hQ : G.IsPositiveLaw Q) {R : V}
    (hR : Condensation.IsBranchingComponent G R) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ y : ℝ, y₀ ≤ y →
      c * (sizeTransform G Q y R * sizeTransform G Q y R) ≤ sizeTransform G Q y R := by
  obtain ⟨S, hS, p, hp⟩ := hR
  obtain ⟨A, hA, B, hB, a, ha, haAB⟩ := exists_mul_mul_le_prod_pow
    (fun U => (sizeTransform_pos hG hQ hy₀ U).ne') hp
  have hSR := (Condensation.mem_component_iff_reach_and_reach G).1 hS
  have hback : ∀ T ∈ Condensation.component G S, G.Reach T R := fun T hT =>
    ((Condensation.mem_component_iff_reach_and_reach G).1 hT).2.trans hSR.2
  obtain ⟨cR, hcR, hRS⟩ := exists_mul_sizeTransform_le_of_reach hG hQ hy₀ hSR.1
  obtain ⟨cA, hcA, hAR⟩ := exists_mul_sizeTransform_le_of_reach hG hQ hy₀ (hback A hA)
  obtain ⟨cB, hcB, hBR⟩ := exists_mul_sizeTransform_le_of_reach hG hQ hy₀ (hback B hB)
  refine ⟨cR * (ENNReal.ofReal y₀ * ENNReal.ofReal (Q S p) * a) * (cA * cB),
    mul_ne_zero (mul_ne_zero hcR (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 hy₀).ne'
      (ENNReal.ofReal_pos.2 (hQ S p)).ne') ha)) (mul_ne_zero hcA hcB), fun y hy => ?_⟩
  calc cR * (ENNReal.ofReal y₀ * ENNReal.ofReal (Q S p) * a) * (cA * cB) *
        (sizeTransform G Q y R * sizeTransform G Q y R)
      = cR * (ENNReal.ofReal y₀ * ENNReal.ofReal (Q S p) *
          (a * ((cA * sizeTransform G Q y R) * (cB * sizeTransform G Q y R)))) := by ring
    _ ≤ cR * (ENNReal.ofReal y * ENNReal.ofReal (Q S p) *
          (a * (sizeTransform G Q y A * sizeTransform G Q y B))) := by
        gcongr
        · exact hAR y hy
        · exact hBR y hy
    _ ≤ cR * (ENNReal.ofReal y * ENNReal.ofReal (Q S p) *
          ∏ T, sizeTransform G Q y T ^ G.mult S p T) := by
        gcongr
        exact haAB _ fun U => sizeTransform_mono G Q hy U
    _ ≤ cR * sizeTransform G Q y S := by
        gcongr
        exact mul_prod_le_sizeTransform (fun R q => (hQ R q).le) y p
    _ ≤ sizeTransform G Q y R := hRS y hy

/-- **A bound below `x` passes to `x`**: a bound on `Z^y_R` at every `y₀ ≤ y < x`, with `y₀ < x`,
holds at `x`. -/
theorem sizeTransform_le_of_forall_lt {x : ℝ} {R : V} {b : ℝ≥0∞} {y₀ : ℝ} (hy₀ : y₀ < x)
    (h : ∀ y : ℝ, y₀ ≤ y → y < x → sizeTransform G Q y R ≤ b) : sizeTransform G Q x R ≤ b := by
  refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
  have hcont : Continuous fun y : ℝ => ∑ τ ∈ F, ENNReal.ofReal y ^ DerivationLaw.nodeCount τ *
      ENNReal.ofReal (τ.prob Q) := by
    refine continuous_finsetSum F fun τ _ => ?_
    exact ENNReal.continuous_mul_const ENNReal.ofReal_ne_top |>.comp
      ((ENNReal.continuous_pow _).comp ENNReal.continuous_ofReal)
  refine le_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x)))
    ?_
  filter_upwards [Ico_mem_nhdsLT hy₀] with y hy
  exact (ENNReal.sum_le_tsum F).trans (h y hy.1 hy.2)

/-- **At a branching component the transform is finite at the end of its interval of
convergence.** On a productive skeleton under strictly positive rows, if the component of `R` is
branching and `Z^y_R` is finite at every `0 < y < x`, then `Z^x_R` is finite. -/
theorem sizeTransform_ne_top_of_forall_lt [DecidableEq V] (hG : G.Productive)
    (hQ : G.IsPositiveLaw Q) {R : V}
    (hR : Condensation.IsBranchingComponent G R) {x : ℝ} (hx : 0 < x)
    (h : ∀ y : ℝ, 0 < y → y < x → sizeTransform G Q y R ≠ ⊤) : sizeTransform G Q x R ≠ ⊤ := by
  obtain ⟨c, hc, hcR⟩ :=
    exists_mul_sq_sizeTransform_le_of_isBranchingComponent hG hQ hR (half_pos hx)
  refine ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 hc)
    (sizeTransform_le_of_forall_lt (half_lt_self hx) fun y hy hyx => ?_)
  have hy0 : 0 < y := (half_pos hx).trans_le hy
  have hZ := h y hy0 hyx
  have hZ0 := (sizeTransform_pos hG hQ hy0 R).ne'
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  have h1 := hcR y hy
  rw [← mul_assoc] at h1
  exact (ENNReal.mul_le_mul_iff_left hZ0 hZ).1 (by rwa [one_mul])

/-- **Where the transform is infinite at the radius the component is not branching.** On a
productive skeleton under strictly positive rows, let `x` be the radius of convergence of the
transform from `s`. A rule reached from `s` whose transform at `x` is infinite does not lie in a
branching component. -/
theorem not_isBranchingComponent_of_sizeWall_eq [DecidableEq V] (hG : G.Productive)
    (hQ : G.IsPositiveLaw Q)
    {s R : V} (hsR : G.Reach s R) {x : ℝ} (hx : 0 < x) (hW : G.sizeWall Q s = ENNReal.ofReal x)
    (hR : sizeTransform G Q x R = ⊤) : ¬ Condensation.IsBranchingComponent G R := by
  refine fun hbr => sizeTransform_ne_top_of_forall_lt hG hQ hbr hx (fun y hy hyx => ?_) hR
  have hs : sizeTransform G Q y s ≠ ⊤ := sizeTransform_ne_top_of_lt_sizeWall
    (by rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hx).2 hyx)
  obtain ⟨c, hc, hcs⟩ := exists_mul_sizeTransform_le_of_reach hG hQ hy hsR
  intro htop
  have h1 := hcs y le_rfl
  rw [htop, ENNReal.mul_top hc] at h1
  exact hs (top_le_iff.1 h1)

/-- **The component where the transform first diverges is linear.** On a productive skeleton under
strictly positive rows, let `x` be the radius of convergence of the transform from `s`, and let `R`
be reached from `s`, with infinite transform at `x`, while the transform at `x` is finite at every
rule that a rule of its component refers to outside the component. Then the component of `R` is
linear: it is cyclic and every production keeps at most one reference inside it. -/
theorem isLinearComponent_of_sizeWall_eq [DecidableEq V] (hG : G.Productive)
    (hQ : G.IsPositiveLaw Q) {s R : V} (hsR : G.Reach s R) {x : ℝ} (hx : 0 < x)
    (hW : G.sizeWall Q s = ENNReal.ofReal x) (hR : sizeTransform G Q x R = ⊤)
    (hbelow : ∀ S ∈ Condensation.component G R, ∀ T, Condensation.Refs G S T →
      T ∉ Condensation.component G R → sizeTransform G Q x T ≠ ⊤) :
    Condensation.IsLinearComponent G R := by
  refine ⟨fun ha => ?_, fun S hS p => ?_⟩
  · refine absurd hR ?_
    rw [sizeTransform_node (fun R q => (hQ R q).le) x R]
    refine ENNReal.sum_ne_top.2 fun p _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.prod_ne_top fun T _ => ?_)
    by_cases hm : G.mult R p T = 0
    · rw [hm, pow_zero]
      exact ENNReal.one_ne_top
    · refine ENNReal.pow_ne_top (hbelow R (Condensation.mem_component_self G R) T ⟨p, hm⟩ ?_)
      rw [ha.1, Finset.mem_singleton]
      rintro rfl
      exact ha.2 ⟨p, hm⟩
  · by_contra hlt
    exact not_isBranchingComponent_of_sizeWall_eq hG hQ hsR hx hW hR ⟨S, hS, p, by omega⟩

end BranchingGap

end PricedGrammars

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
import PricedGrammars.ChargedOperator.ProductionChargePositive

/-!
# Brackets for the charged operator at shares

Work at a general charge `γ` and general unnormalised shares `m`, with the operator
`Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` (`Skeleton.chargedPhiAtShares`). The order theory a
solver of `Φ_{γ,m}` relies on — the comparison of sub- and supersolutions, the invariance of both
predicates along the scheduled iteration, convergence from either side under a fair schedule, the
one-evaluation checks that produce super- and subsolutions, and the productivity a supersolution
at subnormalised shares forces — is proved where the operator and its solve objects are
built. This file packages it into the statements a solver calls, and compares the fixed points
at two charges on a set of rules closed under references.

## Main results

* `supersolution_bracket`, `subsolution_bracket` — at a positive charge and positive unnormalised
  shares, a supersolution lies above and a subsolution below the fixed point, and along every
  schedule every state of the iteration from either keeps its predicate and its side of the fixed
  point.
* `startChecks` — the one-evaluation checks together: the starts a solver may take, on a productive
  skeleton at a positive charge and positive unnormalised shares.
* `bracket_tendsto` — the two-sided bracket and its convergence: at a positive charge and positive
  unnormalised shares, along one fair schedule the iterations from a subsolution and a supersolution
  satisfy `x_t ≤ Γ̄ ≤ y_t` at every step and both converge to the fixed point `Γ̄`.
* `smul_le_of_isNonnegFixedPoint_of_refClosed`,
  `le_smul_of_isNonnegFixedPoint_of_refClosed` — on any skeleton, at positive unnormalised
  shares and positive charges `c₀`, `c`, on a set of rules closed under references: if `a·c₀ ≤ c` on
  the set's productions (`a > 0`) then `a·w₀ ≤ w` there; if `c ≤ b·c₀` there and `c ≤ C·c₀`
  everywhere (`0 < b ≤ C`) then `w ≤ b·w₀` there, for fixed points `w₀` at `c₀` and `w` at `c`.

## Modeling decisions

* **Hypotheses are the ones the arguments use.** The brackets and the convergence hold on every
  skeleton; `startChecks` assumes some rule has a production and
  productivity (the structural bound is defined through witness productions).
* **The bracket is packaged, not re-proved.** Each field is an order fact of the operator
  applied to the fixed point given as a hypothesis; nothing is established here that is not
  already available at the operator.
* **The reference-closed comparison is proved by a bracket.** The scaled fixed point at `c₀`,
  cut off to zero (lower comparison) or raised to `C·w₀` (upper comparison) outside the set, is a
  sub- or supersolution at `c`; the comparison of sub- and supersolutions then gives the bound.
  The upper comparison needs the global bound `c ≤ C·c₀` for the rules outside the set.

## Scope

* No existence of a fixed point is proved here: every statement that compares with a fixed point
  takes it as a hypothesis, and the comparison makes it the only one.
* No rate of convergence and no stopping rule are treated; the width `y_t − x_t` of a bracket is
  not estimated.
* Positivity of the charge is used throughout (for positivity of production charges and for the
  floor of the transport); zero in place of the charge on a production is not covered.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace PricedGrammars

namespace ChargedSolveBracket

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Packaged statements -/

section Brackets

variable {γ m : ∀ R, G.Production R → ℝ}

/-- **The upper bracket.** At a positive charge and positive unnormalised shares, a supersolution
`y` lies above the fixed point `Γ`, and along every schedule every state of the iteration from `y`
is a supersolution lying above `Γ`. -/
theorem supersolution_bracket [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {y : V
        → ℝ}
    (hy : G.IsSupersolution γ m y) :
    Γ ≤ y ∧ ∀ (U : ℕ → Finset V) (t : ℕ),
      G.IsSupersolution γ m (G.chargedIter γ m U y t) ∧ Γ ≤ G.chargedIter γ m U y t :=
  ⟨le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution hy, fun U t =>
    ⟨isSupersolution_chargedIter hγ hm hy U t,
      le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution
        (isSupersolution_chargedIter hγ hm hy U t)⟩⟩

/-- **The lower bracket.** At a positive charge and positive unnormalised shares, a subsolution `x`
lies below the fixed point `Γ`, and along every schedule every state of the iteration from `x` is a
subsolution lying below `Γ`. -/
theorem subsolution_bracket [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V
        → ℝ}
    (hx : G.IsSubsolution γ m x) :
    x ≤ Γ ∧ ∀ (U : ℕ → Finset V) (t : ℕ),
      G.IsSubsolution γ m (G.chargedIter γ m U x t) ∧ G.chargedIter γ m U x t ≤ Γ :=
  ⟨le_of_isSubsolution_of_isSupersolution hγ hm hx hΓ.isSupersolution, fun U t =>
    ⟨isSubsolution_chargedIter hγ hm hx U t,
      le_of_isSubsolution_of_isSupersolution hγ hm (isSubsolution_chargedIter hγ hm hx U t)
        hΓ.isSupersolution⟩⟩

/-- **The one-evaluation checks, together.** On a productive skeleton, at a positive charge and
positive unnormalised shares: the structural bound, `a·Γ` for a fixed point `Γ` and `a ≥ 1`, a fixed
point at a larger charge, `a·y` for `a > 0` and a supersolution `y` at `a⁻¹·γ`, and the minimum of
two supersolutions are supersolutions; `0`, the constant least charge at a share vector, and a fixed
point at a smaller positive charge are subsolutions. -/
theorem startChecks [Nonempty ((R : V) × G.Production R)]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    G.IsSupersolution γ m (G.structuralBound γ m) ∧
    (∀ Γ, G.IsNonnegFixedPoint γ m Γ → ∀ a : ℝ, 1 ≤ a → G.IsSupersolution γ m (a • Γ)) ∧
    (∀ γ' : ∀ R, G.Production R → ℝ, γ ≤ γ' →
      ∀ Γ', G.IsNonnegFixedPoint γ' m Γ' → G.IsSupersolution γ m Γ') ∧
    (∀ a : ℝ, 0 < a → ∀ y, G.IsSupersolution (a⁻¹ • γ) m y → G.IsSupersolution γ m (a • y)) ∧
    (∀ y y', G.IsSupersolution γ m y → G.IsSupersolution γ m y' →
      G.IsSupersolution γ m (y ⊓ y')) ∧
    G.IsSubsolution γ m 0 ∧
    (G.IsShareVector m → G.IsSubsolution γ m (fun _ => G.leastCharge γ)) ∧
    (∀ γ'' : ∀ R, G.Production R → ℝ, G.IsPositiveCharge γ'' → γ'' ≤ γ →
      ∀ Γ'', G.IsNonnegFixedPoint γ'' m Γ'' → G.IsSubsolution γ m Γ'') :=
  ⟨isSupersolution_structuralBound hG hγ hm,
    fun _ hΓ _ ha => isSupersolution_smul_of_one_le hγ hm hΓ.isSupersolution ha,
    fun _ hle _ hΓ' => isSupersolution_of_charge_le hγ hm hle hΓ'.isSupersolution,
    fun _ ha _ hy => isSupersolution_smul_of_inv_smul ha hy,
    fun _ _ hy hy' => isSupersolution_inf hγ hm hy hy',
    isSubsolution_zero hγ.nonneg fun R p => (hm R p).le,
    fun hsv => isSubsolution_const_leastCharge hγ hm
      (IsShareSubnormalized.of_isShareNormalized hsv.2),
    fun _ hγ'' hle _ hΓ'' => isSubsolution_of_charge_le hγ'' hm hle hΓ''.isSubsolution⟩

/-- **The two-sided bracket and its convergence.** At a positive charge and positive
unnormalised shares, along one fair schedule, the iterations from a subsolution `x` and a
supersolution `y` satisfy `x_t ≤ Γ ≤ y_t` at every step and both converge to the fixed point `Γ`. -/
theorem bracket_tendsto [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {U : ℕ → Finset V} (hU : IsFair U)
    {x y : V → ℝ} (hx : G.IsSubsolution γ m x) (hy : G.IsSupersolution γ m y) :
    (∀ t, G.chargedIter γ m U x t ≤ Γ ∧ Γ ≤ G.chargedIter γ m U y t) ∧
    Tendsto (G.chargedIter γ m U x) atTop (𝓝 Γ) ∧
    Tendsto (G.chargedIter γ m U y) atTop (𝓝 Γ) :=
  ⟨fun t => ⟨((subsolution_bracket hγ hm hΓ hx).2 U t).2,
      ((supersolution_bracket hγ hm hΓ hy).2 U t).2⟩,
    tendsto_chargedIter_of_isSubsolution hγ hm hΓ hU hx,
    tendsto_chargedIter_of_isSupersolution hγ hm hΓ hU hy⟩

end Brackets

/-! ### Comparison on a reference-closed set of rules -/

/-- **A lower comparison on a reference-closed set of rules.** If the charge `c` is at least
`a·c₀` (`a > 0`) on the productions of a set of rules closed under references, then on that set
every fixed point at `c` is at least `a` times every fixed point at `c₀`, at positive charges and
positive unnormalised shares. -/
theorem smul_le_of_isNonnegFixedPoint_of_refClosed {c₀ c m : G.ProdFun} {Γ₀ Γ : V → ℝ}
    (hm : G.IsUnnormalizedShares m) (hc₀ : G.IsPositiveCharge c₀) (hc : G.IsPositiveCharge c)
    (hΓ₀ : G.IsNonnegFixedPoint c₀ m Γ₀) (hΓ : G.IsNonnegFixedPoint c m Γ)
    {T : V → Prop} (hT : ∀ (R : V) (p : G.Production R) (S : V), T R → G.mult R p S ≠ 0 → T S)
    {a : ℝ} (ha : 0 < a) (hle : ∀ R, T R → ∀ p : G.Production R, a * c₀ R p ≤ c R p) :
    ∀ R, T R → a * Γ₀ R ≤ Γ R := by
  classical
  let y : V → ℝ := fun R => if T R then a * Γ₀ R else 0
  have hy0 : ∀ R, 0 ≤ y R := fun R => by
    by_cases hTR : T R
    · simp only [y, if_pos hTR]; exact mul_nonneg ha.le (hΓ₀.1 R)
    · simp only [y, if_neg hTR]; exact le_rfl
  have hnn : ∀ R, 0 ≤ G.chargedPhiAtShares c m y R :=
    chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hc R p).le) hy0
  have hac₀ : G.IsPositiveCharge (a • c₀) := fun R p => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos ha (hc₀ R p)
  have hsub : G.IsSubsolution c m y := by
    refine ⟨hy0, fun R => ?_⟩
    by_cases hTR : T R
    · have hyR : y R = a * Γ₀ R := if_pos hTR
      have hpay : ∀ p : G.Production R, G.prodCharge (a • c₀) (a • Γ₀) p = G.prodCharge (a • c₀) y p
          := by
        intro p
        simp only [prodCharge]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : G.mult R p S = 0
        · simp [hS]
        · simp only [y, if_pos (hT R p S hTR hS), Pi.smul_apply, smul_eq_mul]
      calc y R = a * Γ₀ R := hyR
        _ = G.chargedPhiAtShares (a • c₀) m (a • Γ₀) R := by
            rw [chargedPhiAtShares_smul, hΓ₀.2 R]
        _ = G.chargedPhiAtShares (a • c₀) m y R :=
            ChargedLayer.chargedPhiAtShares_congr_of_prodCharge hpay
        _ ≤ G.chargedPhiAtShares c m y R :=
            DiversityEnclosure.chargedPhiAtShares_le_chargedPhiAtShares_of_charge_le_at hm
              (fun p => by simpa only [Pi.smul_apply, smul_eq_mul] using hle R hTR p)
              (fun p => prodCharge_pos_of_pos_charge hac₀ hy0 p)
    · rw [show y R = 0 from if_neg hTR]
      exact hnn R
  intro R hTR
  have h := le_of_isSubsolution_of_isSupersolution hc hm hsub hΓ.isSupersolution R
  simpa only [y, if_pos hTR] using h

/-- **An upper comparison on a reference-closed set of rules.** If the charge `c` is at most
`b·c₀` on the productions of a set of rules closed under references and at most `C·c₀`
everywhere, with `0 < b ≤ C`, then on that set every fixed point at `c` is at most `b` times every
fixed point at `c₀`, at positive charges and positive unnormalised shares. -/
theorem le_smul_of_isNonnegFixedPoint_of_refClosed {c₀ c m : G.ProdFun} {Γ₀ Γ : V → ℝ}
    (hm : G.IsUnnormalizedShares m) (hc : G.IsPositiveCharge c)
    (hΓ₀ : G.IsNonnegFixedPoint c₀ m Γ₀) (hΓ : G.IsNonnegFixedPoint c m Γ)
    {T : V → Prop} (hT : ∀ (R : V) (p : G.Production R) (S : V), T R → G.mult R p S ≠ 0 → T S)
    {b C : ℝ} (hb : 0 < b) (hbC : b ≤ C) (hle : ∀ R, T R → ∀ p : G.Production R, c R p ≤ b * c₀ R p)
    (hleC : ∀ (R : V) (p : G.Production R), c R p ≤ C * c₀ R p) :
    ∀ R, T R → Γ R ≤ b * Γ₀ R := by
  classical
  have hC : 0 < C := lt_of_lt_of_le hb hbC
  let z : V → ℝ := fun R => if T R then b * Γ₀ R else C * Γ₀ R
  have hz0 : ∀ R, 0 ≤ z R := fun R => by
    by_cases hTR : T R
    · simp only [z, if_pos hTR]; exact mul_nonneg hb.le (hΓ₀.1 R)
    · simp only [z, if_neg hTR]; exact mul_nonneg hC.le (hΓ₀.1 R)
  have hzC : ∀ S, z S ≤ (C • Γ₀) S := fun S => by
    by_cases hTS : T S
    · simp only [z, if_pos hTS, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hbC (hΓ₀.1 S)
    · simp only [z, if_neg hTS, Pi.smul_apply, smul_eq_mul, le_refl]
  have hpos : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge c z p := fun R p =>
    prodCharge_pos_of_pos_charge hc hz0 p
  have hsup : G.IsSupersolution c m z := by
    refine ⟨hz0, fun R => ?_⟩
    by_cases hTR : T R
    · have hpay : ∀ p : G.Production R, G.prodCharge (b • c₀) z p = G.prodCharge (b • c₀) (b • Γ₀) p
          := by
        intro p
        simp only [prodCharge]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : G.mult R p S = 0
        · simp [hS]
        · simp only [z, if_pos (hT R p S hTR hS), Pi.smul_apply, smul_eq_mul]
      calc G.chargedPhiAtShares c m z R ≤ G.chargedPhiAtShares (b • c₀) m z R :=
            DiversityEnclosure.chargedPhiAtShares_le_chargedPhiAtShares_of_charge_le_at hm
              (fun p => by simpa only [Pi.smul_apply, smul_eq_mul] using hle R hTR p)
              (fun p => hpos R p)
        _ = G.chargedPhiAtShares (b • c₀) m (b • Γ₀) R :=
            ChargedLayer.chargedPhiAtShares_congr_of_prodCharge hpay
        _ = z R := by
            rw [chargedPhiAtShares_smul, hΓ₀.2 R]
            simp only [z, if_pos hTR]
    · have hCc : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge (C • c₀) z p := fun R p =>
        lt_of_lt_of_le (hpos R p) (prodCharge_le_prodCharge
          (fun R p => by simpa only [Pi.smul_apply, smul_eq_mul] using hleC R p)
          (fun _ => le_rfl) p)
      calc G.chargedPhiAtShares c m z R ≤ G.chargedPhiAtShares (C • c₀) m z R :=
            DiversityEnclosure.chargedPhiAtShares_le_chargedPhiAtShares_of_charge_le_at hm
              (fun p => by simpa only [Pi.smul_apply, smul_eq_mul] using hleC R p)
              (fun p => hpos R p)
        _ ≤ G.chargedPhiAtShares (C • c₀) m (C • Γ₀) R :=
            chargedPhiAtShares_mono hm hzC hCc R
        _ = z R := by
            rw [chargedPhiAtShares_smul, hΓ₀.2 R]
            simp only [z, if_neg hTR]
  intro R hTR
  have h := le_of_isSubsolution_of_isSupersolution hc hm hΓ.isSubsolution hsup R
  simpa only [z, if_pos hTR] using h

end ChargedSolveBracket

end PricedGrammars

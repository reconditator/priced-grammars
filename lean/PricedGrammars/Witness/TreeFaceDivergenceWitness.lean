/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Pricing.ShareGauge
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ClosedFaceLimits

/-!
# Witnesses on A → ⟨A⟩⟨A⟩ | ε at the unit charge: the self-referencing face is not productive, and
  the achievable solved charges

Two witnesses on the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε` (`BranchingDivergence.treeSkeleton`) at the
unit charge.

* **The face.** The face of the share simplex that keeps only the doubling production is not
  productive: its restricted grammar has no terminating production. Along every
  sequence of share vectors whose terminal share tends to zero — on one rule of out-degree two,
  exactly the sequences converging to that face — the from-zero solves diverge.
* **The achievable solved charges.** The solved charge of `A` at the softmax shares
  of a logit vector takes exactly the values of the open half-line `(1, ∞)`.

## Main definitions

* `BranchingDivergence.doublingFace` — the closed share vector with share two on the doubling
  production and zero on the terminal one.

## Main results

### The self-referencing face

* `BranchingDivergence.not_productive_maskSub_doubling` — the face keeping only the doubling
  production gives a non-productive restricted grammar.
* `BranchingDivergence.tendsto_chargedLfp_atTop_of_tendsto_terminal` — the from-zero
  solves at the unit charge tend to infinity as the terminal share tends to zero.

### The moment range

* `BranchingDivergence.chargedPhiAtShares_unitCharge_apply` — the charged operator at the unit
  charge and any shares `m`: `2 / (m_ε + m_⟨A⟩⟨A⟩ / (1 + 2Γ̄))`.
* `BranchingDivergence.range_momentMap_unitCharge` — the range of the moment map at `A`, over all
  logits, is `Set.Ioi 1`.

## Modeling decisions

* **The face as a closed share vector.** The face is `BranchingDivergence.doublingFace`; its support
  mask keeps the doubling production only, and the divergence is the divergence above a
  non-productive face.
* **The moment range through the fixed point.** A value `Γ̄` is attained exactly when the terminal
  share `m_ε = (1 + Γ̄)/Γ̄²` lies in `(0, 2)`: the fixed-point equation
  `Γ̄·(m_ε + m_⟨A⟩⟨A⟩/(1 + 2Γ̄)) = 2` with `m_ε + m_⟨A⟩⟨A⟩ = 2` reduces to `m_ε·Γ̄² = 1 + Γ̄`.
  Existence of the logits is the range of the softmax; identification of the solved
  charge is the uniqueness of the nonnegative fixed point.

## Scope

* Both results are witnesses on one concrete skeleton at the unit charge: the productivity of the
  support mask of a boundary point cannot be dropped, and the moment range of a branching rule can
  be the open half-line `(1, ∞)` (`BranchingDivergence.range_momentMap_unitCharge`), with its lower
  end `1` not attained and no upper bound.

## Tags

witness, closed face, productivity, divergence, moment range, softmax, unit charge
-/

@[expose] public section
section DoublingFace

open Filter Topology

namespace PricedGrammars

namespace BranchingDivergence

open Skeleton

/-- Keeping only the production `A → ⟨A⟩⟨A⟩` keeps a production at every rule. -/
theorem isKeptSet_doubling : treeSkeleton.IsKeptSet fun _ => {true} :=
  fun _ => Finset.singleton_nonempty _

/-- **The doubling face is not productive**: keeping only the production `A → ⟨A⟩⟨A⟩` leaves a
grammar in which every derivation must branch again. -/
theorem not_productive_maskSub_doubling :
    ¬ (treeSkeleton.maskSub ⟨fun _ => {true}, isKeptSet_doubling⟩).Productive := by
  intro h
  have key : ∀ R,
      (treeSkeleton.maskSub ⟨fun _ => {true}, isKeptSet_doubling⟩).IsProductive R → False := by
    intro R hR
    induction hR with
    | @step R p _ ih =>
      obtain ⟨b, hb⟩ := p
      have hb' : b = true := Finset.mem_singleton.mp hb
      subst hb'
      exact ih () (by simp [maskSub, treeSkeleton])
  exact key () (h ())

/-- The doubling face as a closed share vector: share two on `A → ⟨A⟩⟨A⟩`, zero on `A → ε`. -/
def doublingFace : treeSkeleton.ProdFun := fun _ (p : Bool) => if p then 2 else 0

/-- The doubling face is a closed share vector of `A → ⟨A⟩⟨A⟩ | ε`. -/
theorem isClosedShare_doublingFace : treeSkeleton.IsClosedShare doublingFace := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases p <;> norm_num [doublingFace]
  · have hs : ∀ f : treeSkeleton.Production R → ℝ, ∑ p, f p = f true + f false :=
      fun f => Fintype.sum_bool f
    rw [treeSkeleton_n, hs]
    norm_num [doublingFace]

/-- The support mask of the doubling face keeps the doubling production of `A → ⟨A⟩⟨A⟩ | ε` only. -/
theorem supportMask_doublingFace : treeSkeleton.supportMask doublingFace = fun _ => {true} := by
  funext R
  ext p
  rw [mem_supportMask]
  cases p
  · simp only [doublingFace, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, false_iff]
    exact fun h => Bool.false_ne_true (Finset.mem_singleton.mp h)
  · simp only [doublingFace, ↓reduceIte, Nat.ofNat_pos, true_iff]
    exact Finset.mem_singleton_self _

/-- **Divergence at the doubling face.** Along any sequence of share vectors on `A → ⟨A⟩⟨A⟩ | ε`
whose terminal share tends to zero, the from-zero solves at the unit charge tend to
infinity. -/
theorem tendsto_chargedLfp_atTop_of_tendsto_terminal (m : ℕ → treeSkeleton.ProdFun)
    (hm : ∀ k, treeSkeleton.IsShareVector (m k))
    (h0 : Tendsto (fun k => m k () false) atTop (𝓝 0)) :
    Tendsto (fun k =>
        treeSkeleton.chargedLfp treeSkeleton.unitCharge (m k) ()) atTop atTop := by
  have hsum : ∀ k, m k () true = 2 - m k () false := by
    intro k
    have h := (hm k).2 ()
    have hs : ∀ f : treeSkeleton.Production () → ℝ, ∑ p, f p = f true + f false :=
      fun f => Fintype.sum_bool f
    rw [treeSkeleton_n, hs] at h
    push_cast at h
    linarith
  have htrue : Tendsto (fun k => m k () true) atTop (𝓝 2) := by
    simp_rw [hsum]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h0
  have hconv : Tendsto m atTop (𝓝 doublingFace) := by
    refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
    cases R
    cases p
    · simpa [doublingFace] using h0
    · simpa [doublingFace] using htrue
  have hnot : ¬ (treeSkeleton.maskSub isClosedShare_doublingFace.support).Productive := by
    rw [show isClosedShare_doublingFace.support = ⟨fun _ => {true}, isKeptSet_doubling⟩ from
      Subtype.ext supportMask_doublingFace]
    exact not_productive_maskSub_doubling
  have h := treeSkeleton.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub
    treeSkeleton_productive treeSkeleton.unitCharge (fun _ _ => one_pos)
    doublingFace isClosedShare_doublingFace (fun k => (hm k).1) hconv hnot
  simpa using h

end BranchingDivergence

end PricedGrammars

end DoublingFace

section MomentRange

open Filter Topology

namespace PricedGrammars

namespace BranchingDivergence

open Skeleton

/-- **The charged operator at the unit charge and any shares** on `A → ⟨A⟩⟨A⟩ | ε`:
`2 / (m_ε + m_⟨A⟩⟨A⟩ / (1 + 2W))` at the state `W`. -/
theorem chargedPhiAtShares_unitCharge_apply (m : treeSkeleton.ProdFun) (x : ℝ) :
    treeSkeleton.chargedPhiAtShares treeSkeleton.unitCharge m (fun _ => x) ()
      = 2 / (m () false + m () true * (1 + 2 * x)⁻¹) := by
  change (treeSkeleton.n () : ℝ) /
    ∑ p : Bool, m () p *
      (treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => x) (R := ()) p)⁻¹ = _
  rw [treeSkeleton_n, Fintype.sum_bool]
  simp only [prodCharge_eq, if_true, Bool.false_eq_true, if_false, inv_one, mul_one]
  norm_num
  ring

/-- The two shares of a share-normalised assignment on `A → ⟨A⟩⟨A⟩ | ε` sum to two. -/
theorem share_false_add_true {m : treeSkeleton.ProdFun} (hm : treeSkeleton.IsShareNormalized m) :
    m () false + m () true = 2 := by
  have h := hm ()
  have hs : ∀ f : treeSkeleton.Production () → ℝ, ∑ p, f p = f true + f false :=
    fun f => Fintype.sum_bool f
  rw [treeSkeleton_n, hs] at h
  push_cast at h
  linarith

/-- **The moment range of `A → ⟨A⟩⟨A⟩ | ε` at the unit charge**: the solved charge of `A`
at the softmax shares of a logit vector takes exactly the values in `(1, ∞)`. -/
theorem range_momentMap_unitCharge :
    Set.range (fun η : treeSkeleton.ProdFun => treeSkeleton.momentMap treeSkeleton.unitCharge η ())
      = Set.Ioi 1 := by
  have hγ : treeSkeleton.IsPositiveCharge treeSkeleton.unitCharge := fun _ _ => one_pos
  ext W
  constructor
  · rintro ⟨η, rfl⟩
    set m := treeSkeleton.softmaxShare η with hm
    have hpos : treeSkeleton.IsUnnormalizedShares m := treeSkeleton.softmaxShare_pos η
    have hsum := share_false_add_true (treeSkeleton.softmaxShare_isShareNormalized η)
    rw [← hm] at hsum
    have hfix :=
        ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hpos
      treeSkeleton_productive
    set Γ := treeSkeleton.chargedLfp treeSkeleton.unitCharge m with hΓ
    have hfun : (fun _ : Unit => Γ ()) = Γ := funext fun u => by cases u; rfl
    have h0 : 0 ≤ Γ () := hfix.1 ()
    have h2 := hfix.2 ()
    rw [← hfun, chargedPhiAtShares_unitCharge_apply] at h2
    have hf : 0 < m () false := hpos () false
    have ht : 0 < m () true := hpos () true
    have hA : (0 : ℝ) < 1 + 2 * Γ () := by linarith
    have hD : 0 < m () false + m () true * (1 + 2 * Γ ())⁻¹ := by positivity
    rw [div_eq_iff hD.ne'] at h2
    have key : m () false * Γ () ^ 2 = 1 + Γ () := by
      field_simp at h2
      nlinarith [h2]
    change 1 < Γ ()
    by_contra hle
    replace hle := not_lt.mp hle
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hle hle h0 zero_le_one) hf.le]
  · intro hW
    have hW1 : (1 : ℝ) < W := hW
    have hW0 : (0 : ℝ) < W := by linarith
    set a : ℝ := (1 + W) / W ^ 2 with ha
    have ha0 : 0 < a := by positivity
    have ha2 : a < 2 := by
      rw [ha, div_lt_iff₀ (by positivity)]
      nlinarith
    let m : treeSkeleton.ProdFun := fun _ (p : Bool) => if p then 2 - a else a
    have hmpos : ∀ R (p : treeSkeleton.Production R), 0 < m R p := by
      intro R p
      cases p
      · exact ha0
      · change 0 < 2 - a
        linarith
    have hmnorm : treeSkeleton.IsShareNormalized m := by
      intro R
      cases R
      have hs : ∀ f : treeSkeleton.Production () → ℝ, ∑ p, f p = f true + f false :=
        fun f => Fintype.sum_bool f
      rw [treeSkeleton_n, hs]
      change (2 - a) + a = _
      push_cast
      ring
    obtain ⟨η, hη⟩ := (treeSkeleton.exists_softmaxShare_eq_iff m).2 ⟨hmpos, hmnorm⟩
    refine ⟨η, ?_⟩
    have hfixW : treeSkeleton.IsNonnegFixedPoint treeSkeleton.unitCharge m (fun
        _ => W) := by
      refine ⟨fun _ => hW0.le, fun R => ?_⟩
      cases R
      rw [chargedPhiAtShares_unitCharge_apply]
      change 2 / (a + (2 - a) * (1 + 2 * W)⁻¹) = W
      have hA : (0 : ℝ) < 1 + 2 * W := by linarith
      have hD : 0 < a + (2 - a) * (1 + 2 * W)⁻¹ := by
        have : 0 < 2 - a := by linarith
        positivity
      rw [div_eq_iff hD.ne', ha]
      field_simp
      ring
    have hsolve :=
        ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
            hγ hmpos hfixW
    change treeSkeleton.chargedLfp treeSkeleton.unitCharge
        (treeSkeleton.softmaxShare η) () = W
    rw [hη, hsolve]

end BranchingDivergence

end PricedGrammars

end MomentRange

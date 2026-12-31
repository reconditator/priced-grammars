/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
public import PricedGrammars.Witness.CountableEnumeratedShareScaleWitness
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Witness.CountableLowerSemicomputableValueWitness

/-!
# Witness: every positive upper semicomputable real is a solved charge at one rule

On the rule `R → a_0 | a_1 | a_2 | …` with no references, presented by enumeration
(`EnumeratedShareScaleWitness.manyTerminals`), at the constant charge `c > 0`, the charged
operator does not depend on its argument: it is `c` divided by the share scale `w`. So the least
fixed point, a solved charge when `0 < w < ∞`, is `c / w`.

Given an upper semicomputable `y` with `0 < y < ∞` and a positive rational `c ≤ y`, the number
`w = c / y` lies in `(0, 1]` and is lower semicomputable. Strictly increasing rational
approximations `t_0 < t_1 < …` of `w` from below, computable from its codes, give the shares
`m_k = (t_{k+1} − t_k) + t_0 · 2^{-(k+1)}`: positive rationals named by computable codes, with sum
`w`. The least fixed point is then `c / w = y`.

Together with the upper bound for enumerated presentations, this shows that under a charge floor at
share scale at most one the values of the solved charge at a rule are exactly the positive upper
semicomputable reals. At the unit charge they are exactly the upper semicomputable reals that are at
least one: under a charge floor `c` the least fixed point is at least `c` divided by the share scale
at every rule (`div_shareScale_le_chargedLfp`).

## Main definitions

In the witness namespace `PricedGrammars.CountableSkeleton.UpperSemicomputableValueWitness`:

* `constCharge` — the constant charge on `R → a_0 | a_1 | …` read from a fraction code.
* `valueShares` — the shares `m_k` built from increasing reals `t`.
* `valueSharesCode` — the fraction codes of the shares built from codes of `t`.

## Main results

* `CountableSkeleton.div_shareScale_le_chargedLfp` — on every countable skeleton, at every charge
  and shares, where `c` is at most the charge of every production of a rule `R`, the least fixed
  point at `R` is at least `c` divided by the share scale at `R`.
* `chargedLfp_eq_div_shareScale` — on `R → a_0 | a_1 | …` at a constant charge `c ≠ 0`, the least
  fixed point is `c` divided by the share scale.
* `exists_chargedLfp_eq_of_isUpperSemicomputable` — for an upper semicomputable `y` with
  `0 < y < ∞` and a fraction code of a positive `c ≤ y`: shares that are a computable row,
  unnormalised, of share scale at most one, at which the least fixed point at the constant charge
  `c` (a computable row with a charge floor) is a solved charge with value `y`.
* `isUpperSemicomputable_iff_exists_chargedLfp_eq` — for `0 < y < ∞`: `y` is upper
  semicomputable iff it is the value at a rule of the least fixed point, a solved charge, of an
  enumerated presentation at a charge with a floor and unnormalised shares of share scale at
  most one, both computable rows. The upper bound is
  `CountableSkeleton.EnumeratedPresentation.isUpperSemicomputable_chargedLfp`.
* `isUpperSemicomputable_and_one_le_iff_exists_unitCharge` — the same at the unit charge, for
  `y < ∞`: the values are exactly the upper semicomputable `y` with `1 ≤ y`.

## Modeling decisions

* **One number as a family over `Unit`**, as `ENNReal.IsUpperSemicomputable` is stated for
  families; the presentations of the equivalences are families over `Unit`.
* **A rational constant charge.** The constant charge is read from a fraction code so that it is
  a computable row; any positive rational `c ≤ y` serves, and `c ≤ y` is what keeps the share
  scale `c / y` at most one.
* **Shares from increasing approximations.** The increments of the increasing approximations
  telescope to `w − t_0`; the added `t_0 · 2^{-(k+1)}` sums to `t_0` and makes every share
  positive.

## Scope

* The attaining grammar is a witness grammar: one rule with infinitely many productions and no
  references.
* At the unit charge under share scale at most one the finite values are the upper
  semicomputable `y` with `1 ≤ y` (`isUpperSemicomputable_and_one_le_iff_exists_unitCharge`); the
  values in `(0, 1)` need a constant charge below one.
* The statement with the floor given as a code and the share scale approximated from above,
  whose values are the computable reals, is not proved here.

## Tags

witness, countable skeleton, enumerated presentation, infinitely many productions, share scale,
upper semicomputable, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **The least fixed point is at least the floor over the share scale**: where `c` is at most the
charge of every production of `R`, `c / ms_R(m) ≤ Γ̄(R)`, on every countable skeleton. -/
theorem div_shareScale_le_chargedLfp {V : Type*} {G : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} (m : ∀ R, G.Production R → ℝ≥0∞) {R : V} {c : ℝ≥0}
    (hc : ∀ p, c ≤ γ R p) : (c : ℝ≥0∞) / G.shareScale m R ≤ G.chargedLfp γ m R := by
  refine le_trans ?_ (G.chargedPhiAtShares_zero_le_chargedLfp γ m R)
  rw [chargedPhiAtShares_zero_apply]
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rw [← ENNReal.inv_div (Or.inl ENNReal.coe_ne_top) (Or.inl (by simpa using hc0)), shareScale,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  simp_rw [← div_eq_mul_inv]
  exact ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p ↦
    ENNReal.div_le_div_left (ENNReal.coe_le_coe.mpr (hc p)) _)

namespace UpperSemicomputableValueWitness

open EnumeratedShareScaleWitness LowerSemicomputableValueWitness

/-- **At a constant charge the least fixed point is the charge over the share scale**: on
`R → a_0 | a_1 | …` at the charge `c ≠ 0` on every production, `Γ̄ = c / ms(m)`. -/
theorem chargedLfp_eq_div_shareScale {c : ℝ≥0} (hc : c ≠ 0)
    (m : ∀ R, manyTerminals.Production R → ℝ≥0∞) (R : Unit) :
    manyTerminals.chargedLfp (fun _ _ ↦ c) m R = c / manyTerminals.shareScale m R := by
  have hΦ : ∀ x, manyTerminals.chargedPhiAtShares (fun _ _ ↦ c) m x =
      fun R ↦ c / manyTerminals.shareScale m R := fun x ↦ by
    funext R
    have hp : ∀ k : manyTerminals.Production R,
        manyTerminals.prodCharge (fun _ _ ↦ c) x k = c := fun k ↦ by simp [prodCharge]
    rw [chargedPhiAtShares_apply, shareScale]
    simp_rw [hp]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv, ENNReal.inv_div (Or.inl ENNReal.coe_ne_top)
      (Or.inl (by simpa using hc))]
    exact div_eq_mul_inv _ _
  have h : manyTerminals.chargedLfp (fun _ _ ↦ c) m =
      fun R ↦ c / manyTerminals.shareScale m R := by
    rw [chargedLfp]
    refine le_antisymm (OrderHom.lfp_le _ (hΦ _).le) (OrderHom.le_lfp _ fun b hb ↦ ?_)
    exact (hΦ b).symm.le.trans hb
  rw [h]

/-- At a constant charge `c ≠ 0` and shares of finite positive share scale, the least fixed point
on `R → a_0 | a_1 | …` is a solved charge. -/
theorem isSolvedCharge_chargedLfp_const {c : ℝ≥0} (hc : c ≠ 0)
    {m : ∀ R, manyTerminals.Production R → ℝ≥0∞} (h0 : ∀ R, manyTerminals.shareScale m R ≠ 0)
    (ht : ∀ R, manyTerminals.shareScale m R ≠ ⊤) :
    manyTerminals.IsSolvedCharge (fun _ _ ↦ c) m (manyTerminals.chargedLfp (fun _ _ ↦ c) m) where
  pos R := by
    rw [chargedLfp_eq_div_shareScale hc]
    exact ENNReal.div_pos (by simpa using hc) (ht R)
  ne_top R := by
    rw [chargedLfp_eq_div_shareScale hc]
    exact ENNReal.div_ne_top ENNReal.coe_ne_top (h0 R)
  fixed := chargedPhiAtShares_chargedLfp _ _

/-- **The constant charge read from a fraction code** on `R → a_0 | a_1 | …`; it is zero when the
code names `∞`. -/
def constCharge (cq : FracCode) : ∀ R, manyTerminals.Production R → ℝ≥0 :=
  fun _ _ ↦ (ENNReal.ofFracCode cq).toNNReal

/-- The constant charge on `R → a_0 | a_1 | …` of a finite code is a computable row with a charge
floor when the code names a positive number. -/
theorem constCharge_spec {cq : FracCode} (hc0 : 0 < ENNReal.ofFracCode cq)
    (hct : ENNReal.ofFracCode cq ≠ ⊤) :
    manyTerminalsPresentation.IsComputableRow
        (fun _ R p ↦ (constCharge cq R p : ℝ≥0∞)) ∧
      manyTerminals.HasChargeFloor (constCharge cq) ∧ constCharge cq () 0 ≠ 0 := by
  have hne : (ENNReal.ofFracCode cq).toNNReal ≠ 0 := by
    simpa [ENNReal.toNNReal_eq_zero_iff, hct] using hc0.ne'
  refine ⟨⟨fun _ _ ↦ cq, (Computable.const _).to₂, fun _ _ _ ↦ ?_⟩,
    ⟨_, pos_iff_ne_zero.mpr hne, fun _ _ ↦ le_rfl⟩, hne⟩
  simp [constCharge, ENNReal.coe_toNNReal hct]

/-- **The shares on `R → a_0 | a_1 | …` built from increasing reals** `t`:
`m_k = (t_{k+1} − t_k) + t_0 · 2^{-(k+1)}`. -/
def valueShares (t : ℕ → ℝ≥0∞) : ∀ R, manyTerminals.Production R → ℝ≥0∞ :=
  fun _ k ↦ (t (k + 1) - t k) + t 0 * 2⁻¹ ^ (k + 1)

/-- **The codes of the shares** built from codes `tc` of the increasing reals. -/
def valueSharesCode (tc : ℕ → FracCode) (k : ℕ) : FracCode :=
  FracCode.add (FracCode.sub (tc (k + 1)) (tc k))
    (FracCode.mul (tc 0) (FracCode.pow (some (1, 1)) (k + 1)))

/-- The share scale of the shares on `R → a_0 | a_1 | …` built from monotone `t` is the supremum of
`t`. -/
theorem shareScale_valueShares {t : ℕ → ℝ≥0∞} (ht : Monotone t) (R : Unit) :
    manyTerminals.shareScale (valueShares t) R = ⨆ n, t n := by
  change ∑' k, ((t (k + 1) - t k) + t 0 * 2⁻¹ ^ (k + 1)) = ⨆ n, t n
  rw [ENNReal.tsum_add]
  have hg : ∑' k : ℕ, t 0 * 2⁻¹ ^ (k + 1) = t 0 := by
    simp_rw [pow_succ, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  rw [hg, ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_add]
  refine iSup_congr fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, add_tsub_cancel_of_le (ht n.le_succ)]

/-- **Every positive upper semicomputable real is a solved charge at one rule.** For `y`
upper semicomputable with `0 < y < ∞` and a fraction code naming `c` with `0 < c ≤ y`, there
are shares on `R → a_0 | a_1 | …`, a computable row of its enumerated presentation, unnormalised
and of share scale at most one, at which the least fixed point at the constant charge `c` is a
solved charge with value `y`; the charge is a computable row with a charge floor. -/
theorem exists_chargedLfp_eq_of_isUpperSemicomputable {y : ℝ≥0∞} (hyt : y ≠ ⊤)
    (hy : ENNReal.IsUpperSemicomputable fun _ : Unit ↦ y) {cq : FracCode}
    (hc0 : 0 < ENNReal.ofFracCode cq) (hcy : ENNReal.ofFracCode cq ≤ y) :
    ∃ m : ∀ R, manyTerminals.Production R → ℝ≥0∞,
      manyTerminalsPresentation.IsComputableRow (fun _ ↦ m) ∧
      manyTerminals.IsUnnormalizedShares m ∧ (∀ R, manyTerminals.shareScale m R ≤ 1) ∧
      manyTerminalsPresentation.IsComputableRow
        (fun _ R p ↦ (constCharge cq R p : ℝ≥0∞)) ∧
      manyTerminals.HasChargeFloor (constCharge cq) ∧
      manyTerminals.IsSolvedCharge (constCharge cq) m
        (manyTerminals.chargedLfp (constCharge cq) m) ∧
      manyTerminals.chargedLfp (constCharge cq) m () = y := by
  have hct : ENNReal.ofFracCode cq ≠ ⊤ := ne_top_of_le_ne_top hyt hcy
  have hy0 : y ≠ 0 := (hc0.trans_le hcy).ne'
  obtain ⟨hrowc, hfl, hc⟩ := constCharge_spec hc0 hct
  set w := ENNReal.ofFracCode cq * y⁻¹ with hw
  obtain ⟨d, hd, hval⟩ := hy.inv.ofFracCode_mul (q := fun _ ↦ cq) (Computable.const _)
  have hw0 : 0 < w := ENNReal.mul_pos hc0.ne' (ENNReal.inv_ne_zero.mpr hyt)
  have hwt : w ≠ ⊤ := ENNReal.mul_ne_top hct (ENNReal.inv_ne_top.mpr hy0)
  have hw1 : w ≤ 1 := by
    calc w ≤ y * y⁻¹ := by rw [hw]; gcongr
      _ = 1 := ENNReal.mul_inv_cancel hy0 hyt
  obtain ⟨p, hp0, hpw⟩ := ENNReal.exists_ofFracCode_some_btwn hw0
  obtain ⟨T, hTn, hT0, hT, -, hsup⟩ := exists_real_increasingCode hwt (hval ()) hp0 hpw
  set t : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (T n) with htdef
  have htm : Monotone t := fun _ _ h ↦ ENNReal.ofReal_le_ofReal (hT.monotone h)
  have hss : ∀ R, manyTerminals.shareScale (valueShares t) R = w := fun R ↦
    (shareScale_valueShares htm R).trans hsup
  have hcw : (constCharge cq () 0 : ℝ≥0∞) / w = y := by
    rw [constCharge, ENNReal.coe_toNNReal hct, hw, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hc0.ne') (Or.inl hct), inv_inv, mul_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel hc0.ne' hct, one_mul]
  refine ⟨valueShares t, ⟨fun _ Rk ↦ valueSharesCode
      (fun n ↦ increasingCode (some p) (d ()) n) Rk.2, ?_, fun _ _ k ↦ ?_⟩,
    fun _ k ↦ ⟨?_, ?_⟩, fun R ↦ (hss R).le.trans hw1, hrowc, hfl, ?_, ?_⟩
  · have hT2 := computable₂_increasingCode (some p) hd
    have h2 : Computable fun x : Unit × Unit × ℕ ↦ x.2.2 := Computable.snd.comp Computable.snd
    exact (FracCode.primrec₂_add.to_comp.comp
      (FracCode.primrec₂_sub.to_comp.comp
        (hT2.comp (Computable.const ()) (Computable.succ.comp h2))
        (hT2.comp (Computable.const ()) h2))
      (FracCode.primrec₂_mul.to_comp.comp (hT2.comp (Computable.const ()) (Computable.const 0))
        (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
          (Computable.succ.comp h2)))).to₂
  · change valueShares t () k = ENNReal.ofFracCode
      (valueSharesCode (fun n ↦ increasingCode (some p) (d ()) n) k)
    rw [valueSharesCode, ENNReal.ofFracCode_add, ENNReal.ofFracCode_sub, ENNReal.ofFracCode_mul,
      ENNReal.ofFracCode_pow_half, hTn, hTn, hTn]
    rfl
  · exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hT0).ne'
      (ENNReal.pow_pos (by simp) _).ne').trans_le le_add_self
  · exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top tsub_le_self,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)⟩
  · exact isSolvedCharge_chargedLfp_const hc (fun R ↦ hss R ▸ hw0.ne') (fun R ↦ hss R ▸ hwt)
  · rw [show constCharge cq = fun _ _ ↦ constCharge cq () 0 from rfl,
      chargedLfp_eq_div_shareScale hc, hss, hcw]

/-- **On enumerated presentations under a charge floor at share scale at most one, the values of
the solved charge at a rule are exactly the positive upper semicomputable reals.** For
`0 < y < ∞`: `y` is upper semicomputable iff there are an enumerated presentation of a countable
skeleton, a charge with a floor and unnormalised shares of share scale at most one, both
computable rows, and a rule at which the least fixed point, a solved charge, takes the value `y`.
The upper bound is `EnumeratedPresentation.isUpperSemicomputable_chargedLfp`; the attaining
grammar is `R → a_0 | a_1 | …`. -/
theorem isUpperSemicomputable_iff_exists_chargedLfp_eq {y : ℝ≥0∞} (hy0 : 0 < y) (hyt : y ≠ ⊤) :
    ENNReal.IsUpperSemicomputable (fun _ : Unit ↦ y) ↔
      ∃ (V : Type) (_ : Primcodable V) (G : Unit → CountableSkeleton.{0, 0} V)
        (E : EnumeratedPresentation G) (γ : ∀ a R, (G a).Production R → ℝ≥0)
        (m : ∀ a R, (G a).Production R → ℝ≥0∞),
        E.IsComputableRow (fun a R p ↦ (γ a R p : ℝ≥0∞)) ∧ E.IsComputableRow m ∧
        (G ()).IsUnnormalizedShares (m ()) ∧ (G ()).HasChargeFloor (γ ()) ∧
        (∀ R, (G ()).shareScale (m ()) R ≤ 1) ∧
        (G ()).IsSolvedCharge (γ ()) (m ()) ((G ()).chargedLfp (γ ()) (m ())) ∧
        ∃ R, (G ()).chargedLfp (γ ()) (m ()) R = y := by
  constructor
  · intro hy
    obtain ⟨p, hp0, hpy⟩ := ENNReal.exists_ofFracCode_some_btwn hy0
    obtain ⟨m, hm, hun, hms, hrow, hfl, hsol, hval⟩ :=
      exists_chargedLfp_eq_of_isUpperSemicomputable hyt hy hp0 hpy.le
    exact ⟨Unit, inferInstance, fun _ ↦ manyTerminals, manyTerminalsPresentation,
      fun _ ↦ constCharge (some p), fun _ ↦ m, hrow, hm, hun, hfl, hms, hsol, (), hval⟩
  · rintro ⟨V, _, G, E, γ, m, hγ, hm, hun, hfl, hms, -, R, hR⟩
    have h := E.isUpperSemicomputable_chargedLfp hγ hm (fun a ↦ by cases a; exact hun)
      (fun a ↦ by cases a; exact hfl) (fun a ↦ by cases a; exact hms)
    obtain ⟨c, hc, hv⟩ := h.comp (f := fun _ : Unit ↦ ((), R)) (Computable.const _)
    exact ⟨c, hc, fun i ↦ by rw [← hR]; exact hv i⟩

/-- **At the unit charge, the values are exactly the upper semicomputable reals at least one.**
For `y < ∞`: `y` is upper semicomputable with `1 ≤ y` iff there are an enumerated presentation
of a countable skeleton and unnormalised shares of share scale at most one, a computable row,
and a rule at which the least fixed point at the unit charge, a solved charge, takes the value
`y`. Below one no value is attained: the least fixed point is at least one over the share
scale. -/
theorem isUpperSemicomputable_and_one_le_iff_exists_unitCharge {y : ℝ≥0∞} (hyt : y ≠ ⊤) :
    (ENNReal.IsUpperSemicomputable (fun _ : Unit ↦ y) ∧ 1 ≤ y) ↔
      ∃ (V : Type) (_ : Primcodable V) (G : Unit → CountableSkeleton.{0, 0} V)
        (E : EnumeratedPresentation G) (m : ∀ a R, (G a).Production R → ℝ≥0∞),
        E.IsComputableRow m ∧ (G ()).IsUnnormalizedShares (m ()) ∧
        (∀ R, (G ()).shareScale (m ()) R ≤ 1) ∧
        (G ()).IsSolvedCharge (G ()).unitCharge (m ())
          ((G ()).chargedLfp (G ()).unitCharge (m ())) ∧
        ∃ R, (G ()).chargedLfp (G ()).unitCharge (m ()) R = y := by
  constructor
  · rintro ⟨hy, hy1⟩
    obtain ⟨m, hm, hun, hms, -, -, hsol, hval⟩ :=
      exists_chargedLfp_eq_of_isUpperSemicomputable (cq := FracCode.ofNat 1) hyt hy
        (by simp [ENNReal.ofFracCode_ofNat]) (by simpa [ENNReal.ofFracCode_ofNat] using hy1)
    have hu : constCharge (FracCode.ofNat 1) = manyTerminals.unitCharge := by
      funext R k
      simp [constCharge, ENNReal.ofFracCode_ofNat, unitCharge]
    rw [hu] at hsol hval
    exact ⟨Unit, inferInstance, fun _ ↦ manyTerminals, manyTerminalsPresentation, fun _ ↦ m,
      hm, hun, hms, hsol, (), hval⟩
  · rintro ⟨V, _, G, E, m, hm, hun, hms, -, R, hR⟩
    have hγ : E.IsComputableRow fun a R p ↦ ((G a).unitCharge R p : ℝ≥0∞) :=
      ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun _ _ _ ↦ by
        simp [unitCharge, ENNReal.ofFracCode_ofNat]⟩
    have h := E.isUpperSemicomputable_chargedLfp hγ hm (fun a ↦ by cases a; exact hun)
      (fun a ↦ hasChargeFloor_unitCharge) (fun a ↦ by cases a; exact hms)
    obtain ⟨c, hc, hv⟩ := h.comp (f := fun _ : Unit ↦ ((), R)) (Computable.const _)
    refine ⟨⟨c, hc, fun i ↦ by rw [← hR]; exact hv i⟩, ?_⟩
    rw [← hR]
    refine le_trans ?_ (div_shareScale_le_chargedLfp (m ()) (c := 1) fun _ ↦ le_rfl)
    rw [ENNReal.coe_one, one_div]
    exact ENNReal.one_le_inv.mpr (hms R)

end UpperSemicomputableValueWitness

end CountableSkeleton

end PricedGrammars

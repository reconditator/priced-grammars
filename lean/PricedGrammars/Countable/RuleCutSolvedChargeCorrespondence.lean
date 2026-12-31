/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ResidualBoundSolvedCharge
public import PricedGrammars.Countable.RuleCut
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.PricingMap

/-!
# The rule cut: solved charges of the two grammars paired by agreement at infinity

On a countable skeleton, at a charge `γ` and unnormalised shares `m`, a kept set `A(R)` at every
rule cuts the productions outside it: the cut grammar prices every rule at the kept shares
`m^A` (`CountableSkeleton.keptShares`). At a vector `x` positive and finite at a rule `R`, write
`c_x(R) = Σ_{p ∉ A(R)} P_x(p|R)` for the pricing output, at the full shares, of the cut
productions. One identity links the two charged operators:
`1/Φ_m(x)(R) = 1/Φ_{m^A}(x)(R) + c_x(R)/x(R)`.

Where `c` is small along the grammar, at a solved charge, the solved charges of the grammar and of
the cut grammar correspond. From a solved charge `y` of the cut grammar: if `θ = e^σ` with
`σ(R) ≥ log(1 + c_y(R)) + σ(S)` at every rule `S` referred to from `R` (and
`σ(R) ≥ log(1 + c_y(R))`), a solved charge `x` of the grammar satisfies `y ≤ θ·x` and `x ≤ y`, and
at a positive charge, when `θ → 1` along the rules, it is the only one agreeing with `y` at
infinity. The mirror runs from a solved charge `x` of the grammar, with `−log(1 − c_x)` in place of
`log(1 + c_y)`, to a solved charge `y` of the cut grammar with `x ≤ y ≤ θ·x`. At a positive charge
agreement at infinity pairs at most one solved charge of either grammar with one of the other, and
the pairing preserves and reflects the order.

## Main definitions

* `CountableSkeleton.IsLowerCutOutputBound` — `θ` bounds `1 + c_y` and dies along references:
  `1 + c_y(R) ≤ θ(R)` and `(1 + c_y(R))·θ(S) ≤ θ(R)` for every rule `S` that `R` refers to.
* `CountableSkeleton.IsUpperCutOutputBound` — `θ` bounds `1/(1 − c_x)` and dies along
  references: `1 ≤ θ(R)·(1 − c_x(R))` and `θ(S) ≤ θ(R)·(1 − c_x(R))`.

## Main results

* `CountableSkeleton.inv_chargedPhiAtShares_eq_keptShares_add` — the identity
  `1/Φ_m(x)(R) = 1/Φ_{m^A}(x)(R) + c_x(R)/x(R)` at a rule where `x` is positive and finite; any
  shares, any charge.
* `CountableSkeleton.chargedPhiAtShares_apply_eq_div_tsum_pricingOutput` — at any shares,
  `Φ_m(x)(R) = x(R)/Σ_p P_x(p|R)` where `x(R)` is positive and finite.
* `CountableSkeleton.mul_le_of_eventually_mul_le_of_share`,
  `CountableSkeleton.IsSolvedCharge.eq_of_agreeAtInfinity_of_share` — the comparison at infinity
  at shares that may vanish or be infinite, given at every rule one production of positive charge
  and positive finite share; this covers the kept shares.
* `CountableSkeleton.existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerCutOutputBound` — at a
  positive charge and unnormalised shares, from a solved charge `y` of the cut grammar with a finite
  bound `θ` of `1 + c_y` dying along references and tending to one along the rules: exactly one
  solved charge `x` of the grammar agrees with `y` at infinity, and `y ≤ θ·x`, `x ≤ y`.
  `CountableSkeleton.exists_isSolvedCharge_of_isLowerCutOutputBound` gives the existence and the
  bracket with no hypothesis on the charge and without `θ → 1`.
* `CountableSkeleton.existsUnique_isSolvedCharge_keptShares_of_isUpperCutOutputBound` — the mirror:
  at a positive charge and unnormalised shares, from a solved charge `x` of the grammar with a
  finite bound `θ` of `1/(1 − c_x)` dying along references and tending to one along the rules,
  exactly one solved charge `y` of the cut grammar agrees with `x` at infinity, and `x ≤ y ≤ θ·x`.
  `CountableSkeleton.exists_isSolvedCharge_keptShares_of_isUpperCutOutputBound` gives the existence
  and the bracket.
* `CountableSkeleton.IsSolvedCharge.le_of_agreeAtInfinity_keptShares` — at a positive charge, a
  solved charge of the grammar lies below every solved charge of the cut grammar agreeing with it at
  infinity.
* `CountableSkeleton.le_iff_le_of_agreeAtInfinity_keptShares`,
  `CountableSkeleton.eq_iff_eq_of_agreeAtInfinity_keptShares` — at a positive charge, for two pairs
  of solved charges agreeing at infinity, `x ≤ x'` exactly when `y ≤ y'`, and `x = x'` exactly when
  `y = y'`.

## Modeling decisions

* The cut grammar is the library's rule cut: the same skeleton at the kept shares `m^A`, zero
  off `A(R)`; its solved charges are `IsSolvedCharge γ (keptShares m A)`. A solved charge of the
  cut grammar keeps a production at every rule (`IsSolvedCharge.keptShares_nonempty`), so no
  hypothesis asks for it.
* The quantity `c_x(R)` is the series `Σ_p (A(R))ᶜ.indicator (P_x(·|R)) p` of the pricing output
  at the full shares. At a solved charge of the grammar it is the probability of the cut
  productions under the pricing output; at a solved charge of the cut grammar it is the same
  series read at that vector, with `Σ_p P_y(p|R) = 1 + c_y(R)`.
* The hypothesis is read at a solved charge, not on the grammar: the two predicates take the
  vector at which `c` is read. With `θ = e^σ` they say that `σ` is a bound, dying along
  references, of `log(1 + c_y)` and of `−log(1 − c_x)`; on a skeleton in layers a tail sum of
  the largest such term per layer is one. They are written multiplicatively in `[0, ∞]`.
* "`σ → 0` along the rules" is `Tendsto θ Filter.cofinite (𝓝 1)`; agreement at infinity is
  `AgreeAtInfinity`.

## Scope

* No criterion on the grammar is claimed: the hypotheses are on a solved charge already in hand,
  and this module produces no solved charge at which they hold.
* That the partner of a solved charge satisfying one hypothesis satisfies the other is not proved
  here; the correspondence is stated through agreement at infinity: the partners are given by
  `CountableSkeleton.existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerCutOutputBound` and
  `CountableSkeleton.existsUnique_isSolvedCharge_keptShares_of_isUpperCutOutputBound`, and the order
  and the equality are carried by `CountableSkeleton.le_iff_le_of_agreeAtInfinity_keptShares` and
  `CountableSkeleton.eq_iff_eq_of_agreeAtInfinity_keptShares`.
* When the cut productions are those that cross a split of the rules in two, the cut grammar is
  two grammars side by side; the description of its solved charges as all pairs is not proved
  here.
* Existence in the first direction asks nothing of the charge
  (`CountableSkeleton.exists_isSolvedCharge_of_isLowerCutOutputBound`); uniqueness and the order
  statements are stated at a positive charge.

## Tags

countable skeleton, rule cut, kept shares, pricing output, solved charge, agree at infinity,
comparison at infinity
-/

@[expose] public section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

/-- If `u` agrees with `v` and `u'` with `v'` at infinity and `u ≤ u'`, then for every `a < 1`
the comparison `a·v ≤ v'` holds outside a finite set of rules. -/
theorem eventually_mul_le_of_agreeAtInfinity_of_le {V : Type*} {u v u' v' : V → ℝ≥0∞}
    (h : AgreeAtInfinity u v) (h' : AgreeAtInfinity u' v') (hle : u ≤ u') (a : ℝ≥0∞)
    (ha : a < 1) : ∀ᶠ R in Filter.cofinite, a * v R ≤ v' R := by
  lift a to ℝ≥0 using (ha.trans ENNReal.one_lt_top).ne
  have ha' : a < 1 := by exact_mod_cast ha
  have hb : ((NNReal.sqrt a : ℝ≥0) : ℝ≥0∞) < 1 := by
    exact_mod_cast (by simpa using NNReal.sqrt_lt_sqrt.mpr ha' : NNReal.sqrt a < 1)
  have hab : (a : ℝ≥0∞) = (NNReal.sqrt a : ℝ≥0∞) * (NNReal.sqrt a : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, NNReal.mul_self_sqrt]
  filter_upwards [h _ hb, h' _ hb] with R h1 h2
  rw [hab, mul_assoc]
  exact (mul_le_mul_right (h1.2.trans (hle R)) _).trans h2.1

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-! ### The charged operator read through the pricing output -/

/-- The pricing output at the kept shares is the pricing output at the shares on the kept
productions and zero off them. -/
theorem pricingOutput_keptShares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (x : V → ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G.pricingOutput γ (G.keptShares m A) x R p = (A R).indicator (G.pricingOutput γ m x R) p := by
  by_cases hp : p ∈ A R
  · simp [pricingOutput_apply, keptShares_apply, hp]
  · simp [pricingOutput_apply, keptShares_apply, hp]

/-- **The charged operator through its pricing output**: at any shares and charge, at a rule
where `x` is positive and finite, `Φ_m(x)(R) = x(R)/Σ_p P_x(p|R)`. -/
theorem chargedPhiAtShares_apply_eq_div_tsum_pricingOutput (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} {R : V} (h0 : x R ≠ 0) (ht : x R ≠ ⊤) :
    G.chargedPhiAtShares γ m x R = x R / ∑' p, G.pricingOutput γ m x R p := by
  have hs : ∑' p, G.pricingOutput γ m x R p = x R * (G.chargedPhiAtShares γ m x R)⁻¹ := by
    rw [chargedPhiAtShares_apply, inv_inv, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [pricingOutput_apply, mul_comm (m R p), mul_div_assoc]
  rw [hs, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), inv_inv, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- The pricing output at a rule splits into its part on the kept productions, which is the
pricing output at the kept shares, and its part on the cut productions. -/
theorem tsum_pricingOutput_eq_keptShares_add (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (x : V → ℝ≥0∞) (R : V) :
    ∑' p, G.pricingOutput γ m x R p =
      ∑' p, G.pricingOutput γ (G.keptShares m A) x R p +
        ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p := by
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun p => ?_
  rw [pricingOutput_keptShares, Set.indicator_self_add_compl_apply]

/-- **The identity of the rule cut**: at any shares and charge, at a rule where `x` is positive
and finite, `1/Φ_m(x)(R) = 1/Φ_{m^A}(x)(R) + c_x(R)/x(R)`, with `c_x(R)` the pricing output of
the cut productions at the full shares. -/
theorem inv_chargedPhiAtShares_eq_keptShares_add (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) {x : V → ℝ≥0∞} {R : V}
    (h0 : x R ≠ 0) (ht : x R ≠ ⊤) :
    (G.chargedPhiAtShares γ m x R)⁻¹ = (G.chargedPhiAtShares γ (G.keptShares m A) x R)⁻¹ +
      (∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p) / x R := by
  rw [chargedPhiAtShares_apply_eq_div_tsum_pricingOutput γ m h0 ht,
    chargedPhiAtShares_apply_eq_div_tsum_pricingOutput γ _ h0 ht,
    ENNReal.inv_div (Or.inr ht) (Or.inr h0), ENNReal.inv_div (Or.inr ht) (Or.inr h0),
    tsum_pricingOutput_eq_keptShares_add γ m A x R, ENNReal.add_div]

/-- **A solved charge of the cut grammar keeps a production at every rule**: at a rule whose kept
set is empty the charged operator at the kept shares is `∞`. -/
theorem IsSolvedCharge.keptShares_nonempty {A : ∀ R, Set (G.Production R)} {y : V → ℝ≥0∞}
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (R : V) : (A R).Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  have h := congrFun hy.fixed R
  rw [chargedPhiAtShares_apply] at h
  simp only [keptShares_apply, hA, Set.indicator_empty, ENNReal.zero_div,
    tsum_zero, ENNReal.inv_zero] at h
  exact hy.ne_top R h.symm

/-! ### The comparison at infinity at shares that may vanish -/

/-- **Strict scaling at one production**: for `C > 1`, `x` finite at every rule and
`Φ_m(x)(T) > 0`, if a production `q` of `T` has positive charge and a positive finite share, then
`Φ_m(C·x)(T) < C·Φ_m(x)(T)`; no hypothesis on the other shares. -/
theorem chargedPhiAtShares_smul_lt_of_share {x : V → ℝ≥0∞} (hx : ∀ S, x S ≠ ⊤) {C : ℝ≥0}
    (hC : 1 < C) {T : V} {q : G.Production T} (hγq : 0 < γ T q) (hmq : 0 < m T q)
    (hmqt : m T q ≠ ⊤) (hpos : 0 < G.chargedPhiAtShares γ m x T) :
    G.chargedPhiAtShares γ m ((C : ℝ≥0∞) • x) T < C * G.chargedPhiAtShares γ m x T := by
  have e := congrFun (chargedPhiAtShares_smul γ m (zero_lt_one.trans hC) x) T
  rw [Pi.smul_apply, smul_eq_mul] at e
  have hfin : ∑' r, m T r / G.prodCharge (C • γ) ((C : ℝ≥0∞) • x) r ≠ ⊤ := by
    intro htop
    rw [chargedPhiAtShares_apply, htop, ENNReal.inv_top] at e
    exact (mul_ne_zero (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans hC).ne') hpos.ne') e.symm
  rw [← e, chargedPhiAtShares_apply, chargedPhiAtShares_apply, ENNReal.inv_lt_inv]
  have hB : ∀ r : G.Production T, ∑ S ∈ (G.mult T r).support,
      (G.mult T r S : ℝ≥0∞) * ((C : ℝ≥0∞) • x) S ≠ ⊤ := fun r =>
    ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (by simpa [Pi.smul_apply] using ENNReal.mul_ne_top ENNReal.coe_ne_top (hx S))
  refine ENNReal.tsum_lt_tsum (i := q) hfin (fun r => ?_) ?_
  · refine ENNReal.div_le_div_left (add_le_add (ENNReal.coe_le_coe.mpr ?_) le_rfl) _
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le hC.le
  · simp only [div_eq_mul_inv]
    refine ENNReal.mul_lt_mul_right hmq.ne' hmqt (ENNReal.inv_lt_inv.mpr ?_)
    refine ENNReal.add_lt_add_right (hB q) (ENNReal.coe_lt_coe.mpr ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact lt_mul_of_one_lt_left hγq hC

/-- **Scaling down**: for `b ≤ 1`, `b·Φ_m(u)(R) ≤ Φ_m(b·u)(R)`; no hypothesis on the shares or
the charge. -/
theorem mul_chargedPhiAtShares_le_smul (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≤ 1) (u : V → ℝ≥0∞) (R : V) :
    b * G.chargedPhiAtShares γ m u R ≤ G.chargedPhiAtShares γ m (b • u) R := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have hb0' : 0 < b := pos_iff_ne_zero.mpr (by exact_mod_cast hb0)
  have hb1 : b ≤ 1 := by exact_mod_cast hb
  have h1 := congrFun (chargedPhiAtShares_smul γ m hb0' u) R
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [← h1]
  exact chargedPhiAtShares_mono_charge (fun R p => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le hb1) m _ R

/-- At a factor `0 < b < 1` and a vector finite at every rule, `b·Φ_m(y)(R) < Φ_m(b·y)(R)` at a
rule with a production of positive charge and positive finite share where `Φ_m(b·y)` is
positive. -/
theorem mul_chargedPhiAtShares_lt_smul_of_share {y : V → ℝ≥0∞} (hy : ∀ S, y S ≠ ⊤)
    {b : ℝ≥0∞} (hb0 : b ≠ 0) (hb1 : b < 1) {R : V} {q : G.Production R} (hγq : 0 < γ R q)
    (hmq : 0 < m R q) (hmqt : m R q ≠ ⊤) (hpos : 0 < G.chargedPhiAtShares γ m (b • y) R) :
    b * G.chargedPhiAtShares γ m y R < G.chargedPhiAtShares γ m (b • y) R := by
  have hbt : b ≠ ⊤ := (hb1.trans ENNReal.one_lt_top).ne
  set C : ℝ≥0 := b⁻¹.toNNReal with hC
  have hCe : (C : ℝ≥0∞) = b⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hb0)
  have hC1 : 1 < C := by
    rw [← ENNReal.coe_lt_coe, hCe, ENNReal.coe_one]
    exact ENNReal.one_lt_inv.mpr hb1
  have hby : ∀ S, (b • y) S ≠ ⊤ := fun S ↦ ENNReal.mul_ne_top hbt (hy S)
  have key := chargedPhiAtShares_smul_lt_of_share hby hC1 hγq hmq hmqt hpos
  have hCy : (C : ℝ≥0∞) • b • y = y := by
    rw [hCe, smul_smul, ENNReal.inv_mul_cancel hb0 hbt, one_smul]
  rw [hCy, hCe] at key
  rw [mul_comm]
  rwa [← ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl hbt), ENNReal.div_eq_inv_mul]

/-- **Comparison at infinity at shares that may vanish.** Let `u` be a subsolution finite at
every rule and `v` a supersolution positive at every rule, at shares with, at every rule, one
production of positive charge and positive finite share. If `a·u ≤ v` (with `a ≤ 1`) at every
rule outside a finite set, then `a·u ≤ v` at every rule. -/
theorem mul_le_of_eventually_mul_le_of_share
    (hq : ∀ R, ∃ q : G.Production R, 0 < γ R q ∧ 0 < m R q ∧ m R q ≠ ⊤) {u v : V → ℝ≥0∞}
    (hu : G.IsSubsolution γ m u) (hut : ∀ R, u R ≠ ⊤) (hv : G.IsSupersolution γ m v)
    (hv0 : ∀ R, v R ≠ 0) {a : ℝ≥0∞} (ha : a ≤ 1)
    (h : ∀ᶠ R in Filter.cofinite, a * u R ≤ v R) : ∀ R, a * u R ≤ v R := by
  classical
  have hfin : {R | ¬ a * u R ≤ v R}.Finite := Filter.eventually_cofinite.mp h
  set F : Finset V := hfin.toFinset
  have hF : ∀ R, R ∉ F → a * u R ≤ v R := fun R hR ↦ by
    simpa [F, Set.Finite.mem_toFinset] using hR
  set I : ℝ≥0∞ := F.inf fun R ↦ v R / u R with hI
  set b : ℝ≥0∞ := min a I with hb
  have hbv : b • u ≤ v := by
    intro R
    by_cases hR : R ∈ F
    · exact ENNReal.mul_le_of_le_div ((min_le_right _ _).trans (Finset.inf_le hR))
    · exact (mul_le_mul' (min_le_left a I) le_rfl).trans (hF R hR)
  rcases eq_or_lt_of_le (min_le_left a I) with hba | hba
  · intro R
    have h7 : b * u R ≤ v R := hbv R
    rwa [hb, hba] at h7
  exfalso
  have hIa : I < a := by
    rcases min_lt_iff.mp hba with h' | h'
    · exact absurd h' (lt_irrefl _)
    · exact h'
  have hbI : b = I := min_eq_right hIa.le
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hI, hFe, Finset.inf_empty] at hIa
    exact not_top_lt hIa
  obtain ⟨R, -, hR⟩ := Finset.exists_mem_eq_inf F hFne fun R ↦ v R / u R
  have hb1 : b < 1 := hbI ▸ hIa.trans_le ha
  have hbR : b = v R / u R := hbI.trans hR
  have huR0 : u R ≠ 0 := by
    intro h0
    rw [h0, ENNReal.div_zero (hv0 R)] at hbR
    exact (hbR ▸ hb1).not_ge le_top
  have hb0 : b ≠ 0 := by
    rw [hbR]
    exact (ENNReal.div_pos (hv0 R) (hut R)).ne'
  have hbuR : b * u R = v R := by
    rw [hbR]
    exact ENNReal.div_mul_cancel huR0 (hut R)
  have hlow : b * u R ≤ G.chargedPhiAtShares γ m (b • u) R :=
    (mul_le_mul' le_rfl (hu R)).trans (mul_chargedPhiAtShares_le_smul γ m hb1.le u R)
  have hpos : 0 < G.chargedPhiAtShares γ m (b • u) R :=
    lt_of_lt_of_le (by rw [hbuR]; exact pos_iff_ne_zero.mpr (hv0 R)) hlow
  obtain ⟨q, hγq, hmq, hmqt⟩ := hq R
  have hstrict := mul_chargedPhiAtShares_lt_smul_of_share hut hb0 hb1 hγq hmq hmqt hpos
  have : v R < v R :=
    calc v R = b * u R := hbuR.symm
      _ ≤ b * G.chargedPhiAtShares γ m u R := mul_le_mul' le_rfl (hu R)
      _ < G.chargedPhiAtShares γ m (b • u) R := hstrict
      _ ≤ G.chargedPhiAtShares γ m v R := (G.chargedPhiAtShares γ m).monotone hbv R
      _ ≤ v R := hv R
  exact lt_irrefl _ this

/-- If for every `a < 1` the comparison `a·u ≤ v` holds outside a finite set of rules, then `u ≤ v`:
at shares with, at every rule, one production of positive charge and positive finite share, for a
finite subsolution `u` and a supersolution `v` positive at every rule. -/
theorem le_of_forall_eventually_mul_le_of_share
    (hq : ∀ R, ∃ q : G.Production R, 0 < γ R q ∧ 0 < m R q ∧ m R q ≠ ⊤) {u v : V → ℝ≥0∞}
    (hu : G.IsSubsolution γ m u) (hut : ∀ R, u R ≠ ⊤) (hv : G.IsSupersolution γ m v)
    (hv0 : ∀ R, v R ≠ 0) (h : ∀ a : ℝ≥0∞, a < 1 → ∀ᶠ R in Filter.cofinite, a * u R ≤ v R) :
    u ≤ v := fun R ↦
  ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦
    mul_le_of_eventually_mul_le_of_share hq hu hut hv hv0 ha.le (h a ha) R

/-- **Two solved charges that agree at infinity are equal**, at shares with, at every rule, one
production of positive charge and positive finite share. -/
theorem IsSolvedCharge.eq_of_agreeAtInfinity_of_share
    (hq : ∀ R, ∃ q : G.Production R, 0 < γ R q ∧ 0 < m R q ∧ m R q ≠ ⊤) {x y : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hy : G.IsSolvedCharge γ m y) (h : AgreeAtInfinity x y) :
    x = y :=
  le_antisymm
    (le_of_forall_eventually_mul_le_of_share hq hx.fixed.ge hx.ne_top hy.fixed.le
      (fun R ↦ (hy.pos R).ne') fun a ha ↦ (h a ha).mono fun _ hR ↦ hR.1)
    (le_of_forall_eventually_mul_le_of_share hq hy.fixed.ge hy.ne_top hx.fixed.le
      (fun R ↦ (hx.pos R).ne') fun a ha ↦ (h a ha).mono fun _ hR ↦ hR.2)

/-- At a positive charge and unnormalised shares every rule has a production of positive charge
and positive finite share. -/
theorem exists_share_of_isPositiveCharge (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) :
    ∃ q : G.Production R, 0 < γ R q ∧ 0 < m R q ∧ m R q ≠ ⊤ :=
  let ⟨q⟩ := G.nonempty R
  ⟨q, hγ R q, (hm R q).1, (hm R q).2⟩

/-- At a positive charge and unnormalised shares, the kept shares of a solved charge of the cut
grammar have, at every rule, a production of positive charge and positive finite share. -/
theorem IsSolvedCharge.exists_share_keptShares (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {A : ∀ R, Set (G.Production R)} {y : V → ℝ≥0∞}
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (R : V) :
    ∃ q : G.Production R, 0 < γ R q ∧ 0 < G.keptShares m A R q ∧ G.keptShares m A R q ≠ ⊤ := by
  obtain ⟨q, hqA⟩ := hy.keptShares_nonempty R
  refine ⟨q, hγ R q, ?_, ?_⟩
  · rw [keptShares_apply, Set.indicator_of_mem hqA]
    exact (hm R q).1
  · rw [keptShares_apply, Set.indicator_of_mem hqA]
    exact (hm R q).2

/-! ### The solved charges of the two grammars against each other's operator -/

/-- A solved charge of the cut grammar is a supersolution of the grammar. -/
theorem IsSolvedCharge.isSupersolution_of_keptShares {A : ∀ R, Set (G.Production R)}
    {y : V → ℝ≥0∞} (hy : G.IsSolvedCharge γ (G.keptShares m A) y) : G.IsSupersolution γ m y :=
  (chargedPhiAtShares_anti_shares γ (fun R p ↦ keptShares_le m A R p) y).trans_eq hy.fixed

/-- A solved charge of the grammar is a subsolution of the cut grammar. -/
theorem IsSolvedCharge.isSubsolution_keptShares {A : ∀ R, Set (G.Production R)}
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) : G.IsSubsolution γ (G.keptShares m A) x :=
  hx.fixed.ge.trans (chargedPhiAtShares_anti_shares γ (fun R p ↦ keptShares_le m A R p) x)

/-! ### The bounds of the cut productions' output -/

variable (G) in
/-- `θ` is **a bound of `1 + c_y` that dies along references**, read at a vector `y`, where
`c_y(R) = Σ_{p ∉ A(R)} P_y(p|R)` is the pricing output of the cut productions at the full shares:
with `θ = e^σ`, at every rule `R`, `log(1 + c_y(R)) ≤ σ(R)` and `log(1 + c_y(R)) + σ(S) ≤ σ(R)`
for every rule `S` that `R` refers to, written multiplicatively. -/
def IsLowerCutOutputBound (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (A : ∀ R, Set (G.Production R)) (y θ : V → ℝ≥0∞) : Prop :=
  ∀ R, 1 + ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p ≤ θ R ∧
    ∀ S, G.Refs R S → (1 + ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p) * θ S ≤ θ R

variable (G) in
/-- `θ` is **a bound of `1/(1 − c_x)` that dies along references**, read at a vector `x`, where
`c_x(R) = Σ_{p ∉ A(R)} P_x(p|R)` is the pricing output of the cut productions: with `θ = e^σ`, at
every rule `R`, `−log(1 − c_x(R)) ≤ σ(R)` and `−log(1 − c_x(R)) + σ(S) ≤ σ(R)` for every rule `S`
that `R` refers to, written multiplicatively. -/
def IsUpperCutOutputBound (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (A : ∀ R, Set (G.Production R)) (x θ : V → ℝ≥0∞) : Prop :=
  ∀ R, 1 ≤ θ R * (1 - ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p) ∧
    ∀ S, G.Refs R S → θ S ≤ θ R * (1 - ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p)

/-- At a solved charge `y` of the cut grammar, a bound of `1 + c_y` that is finite at every rule and
dies along references is a lower residual bound of `y` for the grammar's charged operator. -/
theorem IsSolvedCharge.isLowerResidualBound_of_isLowerCutOutputBound
    {A : ∀ R, Set (G.Production R)} {y θ : V → ℝ≥0∞}
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (hθt : ∀ R, θ R ≠ ⊤)
    (h : G.IsLowerCutOutputBound γ m A y θ) : G.IsLowerResidualBound γ m y θ := by
  intro R
  set c := ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p
  have h0 := (hy.pos R).ne'
  have ht := hy.ne_top R
  have hD : ∑' p, G.pricingOutput γ m y R p = 1 + c := by
    rw [tsum_pricingOutput_eq_keptShares_add γ m A y R,
      tsum_pricingOutput (hy.pos R) ht (congrFun hy.fixed R)]
  have hDt : 1 + c ≠ ⊤ := ne_top_of_le_ne_top (hθt R) (h R).1
  have hD0 : 1 + c ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hy' : y R = (1 + c) * G.chargedPhiAtShares γ m y R := by
    rw [chargedPhiAtShares_apply_eq_div_tsum_pricingOutput γ m h0 ht, hD,
      ENNReal.mul_div_cancel hD0 hDt]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · calc y R = (1 + c) * G.chargedPhiAtShares γ m y R := hy'
      _ ≤ θ R * G.chargedPhiAtShares γ m y R := mul_le_mul' (h R).1 le_rfl
  · calc θ S * y R = ((1 + c) * θ S) * G.chargedPhiAtShares γ m y R := by
          rw [hy']; ring
      _ ≤ θ R * G.chargedPhiAtShares γ m y R := mul_le_mul' ((h R).2 S hS) le_rfl

/-- At a solved charge `x` of the grammar, a bound of `1/(1 − c_x)` that dies along references is
an upper residual bound of `x` for the cut grammar's charged operator. -/
theorem IsSolvedCharge.isUpperResidualBound_keptShares_of_isUpperCutOutputBound
    {A : ∀ R, Set (G.Production R)} {x θ : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (h : G.IsUpperCutOutputBound γ m A x θ) :
    G.IsUpperResidualBound γ (G.keptShares m A) x θ := by
  intro R
  set c := ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p
  set k := ∑' p, G.pricingOutput γ (G.keptShares m A) x R p
  have h0 := (hx.pos R).ne'
  have ht := hx.ne_top R
  have hkc : k + c = 1 := by
    rw [← tsum_pricingOutput_eq_keptShares_add γ m A x R]
    exact tsum_pricingOutput (hx.pos R) ht (congrFun hx.fixed R)
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hkc ▸ le_add_self)
  have hkt : k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hkc ▸ le_self_add)
  have hk : k = 1 - c := ENNReal.eq_sub_of_add_eq hc hkc
  have h1 : 1 ≤ θ R * k := by rw [hk]; exact (h R).1
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at h1
    exact absurd h1 (by simp)
  have hΦ : G.chargedPhiAtShares γ (G.keptShares m A) x R = x R / k :=
    chargedPhiAtShares_apply_eq_div_tsum_pricingOutput γ _ h0 ht
  rw [hΦ]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · rw [ENNReal.div_le_iff hk0 hkt]
    calc x R = 1 * x R := (one_mul _).symm
      _ ≤ (θ R * k) * x R := mul_le_mul' h1 le_rfl
      _ = θ R * x R * k := by ring
  · have h2 : θ S ≤ θ R * k := by rw [hk]; exact (h R).2 S hS
    rw [← mul_div_assoc, ENNReal.div_le_iff hk0 hkt]
    calc θ S * x R ≤ (θ R * k) * x R := mul_le_mul' h2 le_rfl
      _ = θ R * x R * k := by ring

/-! ### From a solved charge of the cut grammar to one of the grammar -/

/-- **From the cut grammar to the grammar, existence**: at unnormalised shares, if `y` is a solved
charge of the cut grammar and `θ`, finite at every rule, is a bound of `1 + c_y` that dies along
references, then a solved charge `x` of the grammar satisfies `y ≤ θ·x` and `x ≤ y`. No hypothesis
on the charge. -/
theorem exists_isSolvedCharge_of_isLowerCutOutputBound (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Set (G.Production R)} {y θ : V → ℝ≥0∞}
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (hθt : ∀ R, θ R ≠ ⊤)
    (h : G.IsLowerCutOutputBound γ m A y θ) :
    ∃ x, G.IsSolvedCharge γ m x ∧ (∀ R, y R ≤ θ R * x R) ∧ x ≤ y :=
  exists_isSolvedCharge_of_isLowerResidualBound hm (fun R ↦ (hy.pos R).ne') hy.ne_top hθt
    hy.isSupersolution_of_keptShares (hy.isLowerResidualBound_of_isLowerCutOutputBound hθt h)

/-- **From the cut grammar to the grammar**: at a positive charge and unnormalised shares, let `y`
be a solved charge of the cut grammar and `θ`, finite at every rule and tending to one along the
rules, a bound of `1 + c_y` that dies along references. Then exactly one solved charge `x` of the
grammar agrees with `y` at infinity, and `y ≤ θ·x`, `x ≤ y`. -/
theorem existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerCutOutputBound
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Set (G.Production R)} {y θ : V → ℝ≥0∞}
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (hθt : ∀ R, θ R ≠ ⊤)
    (h : G.IsLowerCutOutputBound γ m A y θ) (hθ : Tendsto θ Filter.cofinite (𝓝 1)) :
    ∃ x, (G.IsSolvedCharge γ m x ∧ AgreeAtInfinity x y ∧ (∀ R, y R ≤ θ R * x R) ∧ x ≤ y) ∧
      ∀ x', G.IsSolvedCharge γ m x' → AgreeAtInfinity x' y → x' = x :=
  existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerResidualBound hγ hm
    (fun R ↦ (hy.pos R).ne') hy.ne_top hθt hy.isSupersolution_of_keptShares
    (hy.isLowerResidualBound_of_isLowerCutOutputBound hθt h) hθ

/-! ### From a solved charge of the grammar to one of the cut grammar -/

/-- **From the grammar to the cut grammar, existence**: if `x` is a solved charge of the grammar
and `θ`, finite at every rule, is a bound of `1/(1 − c_x)` that dies along references, then a
solved charge `y` of the cut grammar satisfies `x ≤ y ≤ θ·x`. No hypothesis on the charge or the
shares. -/
theorem exists_isSolvedCharge_keptShares_of_isUpperCutOutputBound
    {A : ∀ R, Set (G.Production R)} {x θ : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hθt : ∀ R, θ R ≠ ⊤) (h : G.IsUpperCutOutputBound γ m A x θ) :
    ∃ y, G.IsSolvedCharge γ (G.keptShares m A) y ∧ x ≤ y ∧ ∀ R, y R ≤ θ R * x R :=
  exists_isSolvedCharge_of_isUpperResidualBound (fun R ↦ (hx.pos R).ne') hx.ne_top hθt
    hx.isSubsolution_keptShares (hx.isUpperResidualBound_keptShares_of_isUpperCutOutputBound h)

/-- **From the grammar to the cut grammar**: at a positive charge and unnormalised shares, let `x`
be a solved charge of the grammar and `θ`, finite at every rule and tending to one along the
rules, a bound of `1/(1 − c_x)` that dies along references. Then exactly one solved charge `y` of
the cut grammar agrees with `x` at infinity, and `x ≤ y ≤ θ·x`. -/
theorem existsUnique_isSolvedCharge_keptShares_of_isUpperCutOutputBound
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Set (G.Production R)} {x θ : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hθt : ∀ R, θ R ≠ ⊤) (h : G.IsUpperCutOutputBound γ m A x θ)
    (hθ : Tendsto θ Filter.cofinite (𝓝 1)) :
    ∃ y, (G.IsSolvedCharge γ (G.keptShares m A) y ∧ AgreeAtInfinity y x ∧ x ≤ y ∧
        ∀ R, y R ≤ θ R * x R) ∧
      ∀ y', G.IsSolvedCharge γ (G.keptShares m A) y' → AgreeAtInfinity y' x → y' = y := by
  obtain ⟨y, hy, hxy, hyθ⟩ := exists_isSolvedCharge_keptShares_of_isUpperCutOutputBound hx hθt h
  have hθ1 : ∀ R, 1 ≤ θ R := fun R ↦
    (h R).1.trans (mul_le_mul' le_rfl tsub_le_self) |>.trans_eq (mul_one _)
  have hag : AgreeAtInfinity y x :=
    agreeAtInfinity_of_le_mul hθ (fun R ↦ (hxy R).trans (le_mul_of_one_le_left zero_le (hθ1 R)))
      hyθ
  exact ⟨y, ⟨hy, hag, hxy, hyθ⟩, fun y' hy' h' ↦
    hy'.eq_of_agreeAtInfinity_of_share (hy'.exists_share_keptShares hγ hm) hy (h'.trans hag.symm)⟩

/-! ### The pairing by agreement at infinity -/

/-- **A solved charge of the grammar is at most its partner**: at a positive charge and unnormalised
shares, if a solved charge `x` of the grammar and a solved charge `y` of the cut grammar agree at
infinity, then `x ≤ y`. -/
theorem IsSolvedCharge.le_of_agreeAtInfinity_keptShares (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {A : ∀ R, Set (G.Production R)} {x y : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hy : G.IsSolvedCharge γ (G.keptShares m A) y)
    (h : AgreeAtInfinity x y) : x ≤ y :=
  le_of_forall_eventually_mul_le_of_share (exists_share_of_isPositiveCharge hγ hm) hx.fixed.ge
    hx.ne_top hy.isSupersolution_of_keptShares (fun R ↦ (hy.pos R).ne')
    fun a ha ↦ (h a ha).mono fun _ hR ↦ hR.1

/-- **The pairing preserves and reflects the order**: at a positive charge and unnormalised
shares, if solved charges `x`, `x'` of the grammar agree at infinity with solved charges `y`, `y'`
of the cut grammar, then `x ≤ x'` exactly when `y ≤ y'`. -/
theorem le_iff_le_of_agreeAtInfinity_keptShares (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {A : ∀ R, Set (G.Production R)} {x x' y y' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x')
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y)
    (hy' : G.IsSolvedCharge γ (G.keptShares m A) y') (h : AgreeAtInfinity x y)
    (h' : AgreeAtInfinity x' y') : x ≤ x' ↔ y ≤ y' :=
  ⟨fun hle ↦ le_of_forall_eventually_mul_le_of_share (hy.exists_share_keptShares hγ hm)
      hy.fixed.ge hy.ne_top hy'.fixed.le (fun R ↦ (hy'.pos R).ne')
      (eventually_mul_le_of_agreeAtInfinity_of_le h h' hle),
    fun hle ↦ le_of_forall_eventually_mul_le_of_share (exists_share_of_isPositiveCharge hγ hm)
      hx.fixed.ge hx.ne_top hx'.fixed.le (fun R ↦ (hx'.pos R).ne')
      (eventually_mul_le_of_agreeAtInfinity_of_le h.symm h'.symm hle)⟩

/-- **The pairing is one to one**: at a positive charge and unnormalised shares, if solved
charges `x`, `x'` of the grammar agree at infinity with solved charges `y`, `y'` of the cut
grammar, then `x = x'` exactly when `y = y'`. -/
theorem eq_iff_eq_of_agreeAtInfinity_keptShares (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {A : ∀ R, Set (G.Production R)} {x x' y y' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x')
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y)
    (hy' : G.IsSolvedCharge γ (G.keptShares m A) y') (h : AgreeAtInfinity x y)
    (h' : AgreeAtInfinity x' y') : x = x' ↔ y = y' := by
  constructor
  · rintro rfl
    exact le_antisymm ((le_iff_le_of_agreeAtInfinity_keptShares hγ hm hx hx hy hy' h h').1 le_rfl)
      ((le_iff_le_of_agreeAtInfinity_keptShares hγ hm hx hx hy' hy h' h).1 le_rfl)
  · rintro rfl
    exact le_antisymm ((le_iff_le_of_agreeAtInfinity_keptShares hγ hm hx hx' hy hy h h').2 le_rfl)
      ((le_iff_le_of_agreeAtInfinity_keptShares hγ hm hx' hx hy hy h' h).2 le_rfl)

end CountableSkeleton

end PricedGrammars

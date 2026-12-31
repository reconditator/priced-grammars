/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Charge.ComponentSupplied.DiversityExits
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Exits and stays of the Diversity pricing at one level: exit balancing, and why stays are not
  ratio-priced

Fix a productive skeleton, a strictly positive export vector `pool` and a share vector
`m`. The Diversity rows at `(pool, m)` price a production `p` of a rule `R` at
`m_p Γ̄_{pool,m}(R) / (n_R Γ̄_{pool,m}(p))`. This module reads that formula at the two kinds of
production.

* **Exits balance.** At an exit the production charge of the production is its charge, so two
  exits stand in the ratio of their shares times the ratio of what stands below them.
* **Stays fall short.** At a stay the stay gain `g(p) = ln(Γ̄_{pool,m}(p)/γ_pool(p))` is strictly
  positive, so the row per unit of what stands below is strictly short of the exit value.
* **Stays cannot be ratio-priced.** On a rule `R` with exactly two productions, an exit `p` that
  does not reference `R` and a stay `q` that references `R` itself `k ≥ 2` times, a proper row
  pricing the stay at `B ≥ 1` times the exit gives the stay probability `B/(B+1)`, so the diagonal
  entry of the mean matrix at `R` is `kB/(B+1) ≥ 1`. The pricing output of every positive charge and
  share vector is subcritical, and a diagonal entry of a nonnegative matrix is at most its spectral
  radius, so no pricing output has that ratio.
* **The ceiling between two stays.** Between two stays of one rule with the same in-component
  continuation `I`, the Diversity ratio is the share ratio times `B₁(1 + B₂I)/(B₂(1 + B₁I))`, where
  `Bᵢ` is the export factor `below` of the stay. This is below `(1 + B₂I)/(B₂I)` times the share
  ratio whatever `B₁` is, and it is the share ratio when the two `below` values agree.

## Main results

Exits and the stay gain (productive, any positive export vector, any share vector):

* `Skeleton.diversityProdCharge_eq_charge_of_isExit` — at an exit the production
  charge is the charge: `Γ̄_{pool,m}(p) = γ_pool(p)`.
* `Skeleton.diversityRows_eq_of_isExit` — at an exit the row is
  `m_p Γ̄_{pool,m}(R) below(p) / n_R`.
* `Skeleton.diversityRows_div_diversityRows_of_isExit` — two exits stand in the ratio
  `(m_p / m_p') · below(p) / below(p')`.
* `Skeleton.stayGain_nonneg`, `Skeleton.stayGain_pos_of_isStay` — the stay gain is
  nonnegative, and strictly positive at a stay.
* `Skeleton.diversityRows_div_below_eq`, `Skeleton.diversityRows_div_below_lt_of_isStay`
  — the row per unit of what stands below is `(m_p Γ̄_{pool,m}(R)/n_R) · e^{-g(p)}` at every
  production, strictly short of `m_p Γ̄_{pool,m}(R)/n_R` at a stay.
* `Skeleton.diversityProdCharge_pos`,
  `Skeleton.charge_lt_diversityProdCharge_of_isStay` — production
  charges are positive, and exceed the charge strictly at a stay.
* `Skeleton.diversityRows_div_eq_below_div_iff` — two exits are priced in the ratio of
  what stands below them iff their shares are equal.
* `Skeleton.diversityRows_div_congr_of_share_eq` — the exit ratio reads no share but the
  two exits' own.
* `Skeleton.diversity_exitBalancing` — at a share vector, in one statement: the charge and the row
  at an exit, the exit ratio, the row per unit of what stands below and its shortfall at a stay, the
  equal-share criterion, and that the exit ratio reads no other share.

Exits at the Diversity export vector (productive):

* `Skeleton.diversityBase_rows_div_of_isExit` — at the Diversity base two exits stand in
  the ratio of the products `∏_S eff_D(S)^{c_p(S)}` of the base law's derivation diversities.
* `Skeleton.diversityRows_div_of_isExit_eq_share_mul_prod` — at the Diversity export vector
  `diversityExportVector` and any unnormalised shares `m`, the same ratio times `m_p / m_{p'}`.
* `Skeleton.diversityRows_div_eq_drawn_iff` — at that export vector and unnormalised shares `m`
  equal on the exits, two exits are priced in the ratio of the cut law's own diversity products iff
  `∏_S (eff_m(S)/eff_D(S))^{c_p(S) − c_{p'}(S)} = 1`, `eff_m` the diversities of the cut law and
  `eff_D` those of the base law.

Stays:

* `Skeleton.meanMatrix_self_eq_of_stay_div_exit` — on a two-production rule (exit not
  referencing the rule, stay referencing it `k ≥ 2` times), every proper row with stay/exit ratio
  `B ≥ 1` has diagonal mean entry `kB/(B+1)`, which is at least one.
* `Skeleton.chart_stay_div_exit_ne` — on the same rule, at every positive charge and share
  vector of a productive skeleton, the chart's stay/exit ratio is not `B`.
* `Skeleton.diversityRows_div_of_isStay_of_inSum_eq` — for two stays with equal in-component
  sums `I` and export factors `B₁, B₂`, at a productive skeleton, a positive
  export vector and positive unnormalised shares `m`: the Diversity row ratio equals
  `(m₁/m₂)·B₁(1 + B₂I)/(B₂(1 + B₁I))`, is strictly below `(m₁/m₂)(1 + B₂I)/(B₂I)`, and equals the
  share ratio when `B₁ = B₂`.

## Modeling decisions

* **Pricing coordinates throughout.** Every row is the pricing output of the solved
  charges; the statements are identities between that output, the solved charges and the charges.
  No probability row is formed otherwise or edited.
* **General export vector, general shares.** The exit identities of the production
  charge and the row need no hypothesis at all; the ratio, stay and share statements use only
  the positivity of the solved charges on a productive skeleton.
* **Rows in the obstruction.** A row is an assignment `Q : G.ProdFun`; "proper" is
  `Skeleton.IsProperLaw` (nonnegative, summing to one at every rule). The
  mean matrix is `Skeleton.meanMatrix` and subcriticality is a spectral radius below one
  (`Skeleton.IsSubcriticalLaw`). The pricing outputs are the charts `G.chart γ m` of the
  skeleton at a positive charge and a share vector; any skeleton qualifies, the cut skeleton of the
  Diversity pricing included.
* **The two-production rule.** "Exactly two productions" is two distinct productions exhausting
  `G.Production R`; that the exit does not reference `R` is `G.mult R p R = 0`. The obstruction uses
  nothing about the export factors of the two productions; the ratio `B` is any real number at
  least one.
* **The ceiling.** `I` is `Condensation.inSum` at the Diversity solved charges
  `G.diversityChargedLfp pool m`, and the charge of a production is the inverse of its export
  factor (`Condensation.charge`), so the solved charge through a stay is `1/B + I`.

## Scope

* This is the one-level algebra of the row formula at exits and stays. For a general `pool`
  nothing here is about whether it is reproduced by the export map, nor about several levels at
  once; only the three results at the Diversity export vector read the formula through derivation
  diversities.
* The obstruction is about one rule with exactly two productions, the exit not returning to the
  rule; with more productions, or when both productions return to the rule, nothing is claimed.
* The ceiling compares two STAYS whose in-component sums are equal; stays with different
  in-component sums are not covered. The strict bound uses that a stay's in-component sum is
  positive, which holds at positive unnormalised shares on a productive skeleton with
  a positive export vector.

## Tags

diversity, exit, stay, share vector, row ratio, spectral radius, subcritical, ceiling
-/

@[expose] public section
section ExitBalancing

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **At an exit the production charge is the charge**, at every export vector
and shares. -/
theorem diversityProdCharge_eq_charge_of_isExit (pool : V → ℝ) (m : G.ProdFun) {R : V}
    {p : G.Production R} (hp : Condensation.IsExit G R p) :
    G.diversityProdCharge pool m R p = Condensation.charge G pool R p :=
  (G.diversityProdCharge_eq_baseProdCharge pool m R p).trans
    (Condensation.baseProdCharge_exit_eq_charge G pool hp _)

/-- **The exit row formula** `P(p|R) = m_p Γ̄_{pool,m}(R) below(p) / n_R`, at every export vector
and shares. -/
theorem diversityRows_eq_of_isExit (pool : V → ℝ) (m : G.ProdFun) {R : V}
    {p : G.Production R} (hp : Condensation.IsExit G R p) :
    G.diversityRows pool m R p =
      m R p * G.diversityChargedLfp pool m R * Condensation.below G pool R p / G.n R := by
  rw [diversityRows_apply, G.diversityProdCharge_eq_charge_of_isExit pool m hp,
    Condensation.charge, div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
  ring

/-- The Diversity production charges are strictly positive on a productive
skeleton, at a strictly positive export vector and positive unnormalised shares. -/
theorem diversityProdCharge_pos (hG : G.Productive) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (R : V)
    (p : G.Production R) : 0 < G.diversityProdCharge pool m R p := by
  obtain ⟨-, hW⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm
  rw [diversityProdCharge_eq_charge_add_inSum]
  exact add_pos_of_pos_of_nonneg (Condensation.charge_pos G pool hpool R p)
    (Condensation.inSum_nonneg G (fun S => (hW S).le) R p)

/-- **At a stay the production charge strictly exceeds the charge**: the in-component continuation
references a rule of positive solved charge. Here `G` is productive, `m` is a vector of unnormalised
shares and `pool` is strictly positive. -/
theorem charge_lt_diversityProdCharge_of_isStay (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    {R : V} {p : G.Production R} (hp : Condensation.IsStay G R p) :
    Condensation.charge G pool R p < G.diversityProdCharge pool m R p := by
  obtain ⟨-, hW⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm
  obtain ⟨S, hS, hne⟩ := hp
  have hpos : 0 < ∑ T ∈ Condensation.component G R,
      (G.mult R p T : ℝ) * G.diversityChargedLfp pool m T :=
    Finset.sum_pos' (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hW T).le)
      ⟨S, hS, mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (hW S)⟩
  rw [diversityProdCharge_eq_baseProdCharge, Condensation.baseProdCharge]
  exact lt_add_of_pos_right _ hpos

/-- **The stay gain is nonnegative.** Here `G` is productive, `m` is a vector of unnormalised shares
and `pool` is strictly positive. -/
theorem stayGain_nonneg (hG : G.Productive) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (R : V)
    (p : G.Production R) : 0 ≤ G.stayGain pool m R p := by
  obtain ⟨-, hW⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm
  have hc := Condensation.charge_pos G pool hpool R p
  rw [stayGain_apply]
  refine Real.log_nonneg ((one_le_div hc).mpr ?_)
  rw [diversityProdCharge_eq_charge_add_inSum]
  exact le_add_of_nonneg_right (Condensation.inSum_nonneg G (fun S => (hW S).le) R p)

/-- **The stay gain is strictly positive at a stay.** Here `G` is productive, `m` is a vector of
unnormalised shares and `pool` is strictly positive. -/
theorem stayGain_pos_of_isStay (hG : G.Productive) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) {R : V}
    {p : G.Production R} (hp : Condensation.IsStay G R p) : 0 < G.stayGain pool m R p := by
  have hc := Condensation.charge_pos G pool hpool R p
  rw [stayGain_apply]
  exact Real.log_pos ((one_lt_div hc).mpr
    (G.charge_lt_diversityProdCharge_of_isStay hG hpool hm hp))

/-- **The row per unit of what stands below, at any production**: `P(p|R)/below(p) = (m_p
Γ̄_{pool,m}(R)/n_R) · e^{-g(p)}`. Here `G` is productive, `m` is a vector of unnormalised shares and
`pool` is strictly positive. -/
theorem diversityRows_div_below_eq (hG : G.Productive) {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (R : V)
    (p : G.Production R) :
    G.diversityRows pool m R p / Condensation.below G pool R p =
      (m R p * G.diversityChargedLfp pool m R / G.n R) * Real.exp (-G.stayGain pool m R p) := by
  have hw := G.diversityProdCharge_pos hG hpool hm R p
  have hc := Condensation.charge_pos G pool hpool R p
  have hb := Condensation.below_pos G pool hpool R p
  rw [stayGain_apply, Real.exp_neg, Real.exp_log (div_pos hw hc), diversityRows_apply,
    Condensation.charge]
  field_simp

/-- **The stay shortfall**: at a stay, `P(p|R)/below(p) < m_p Γ̄_{pool,m}(R)/n_R`. Here `G` is
productive, `m` is a vector of unnormalised shares and `pool` is strictly positive. -/
theorem diversityRows_div_below_lt_of_isStay (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    {R : V} {p : G.Production R} (hp : Condensation.IsStay G R p) :
    G.diversityRows pool m R p / Condensation.below G pool R p <
      m R p * G.diversityChargedLfp pool m R / G.n R := by
  obtain ⟨-, hW⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have ha : 0 < m R p * G.diversityChargedLfp pool m R / G.n R :=
    div_pos (mul_pos (hm R p) (hW R)) hn
  rw [G.diversityRows_div_below_eq hG hpool hm R p]
  refine mul_lt_of_lt_one_right ha ?_
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (G.stayGain_pos_of_isStay hG hpool hm hp))

/-- **The exit ratio carries the share ratio**: `P(p|R)/P(p'|R) = (m_p/m_p') · below(p)/below(p')`
for two exits. Here `G` is productive, `pool` is strictly positive and `m` is a vector of
unnormalised shares. -/
theorem diversityRows_div_diversityRows_of_isExit (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    {R : V} {p p' : G.Production R} (hp : Condensation.IsExit G R p)
    (hp' : Condensation.IsExit G R p') :
    G.diversityRows pool m R p / G.diversityRows pool m R p' =
      (m R p / m R p') * (Condensation.below G pool R p / Condensation.below G pool R p') := by
  obtain ⟨-, hW⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  have hWR := (hW R).ne'
  have hm' := (hm R p').ne'
  have hb' := (Condensation.below_pos G pool hpool R p').ne'
  rw [G.diversityRows_eq_of_isExit pool m hp, G.diversityRows_eq_of_isExit pool m hp']
  field_simp

/-- **Two exits are priced in the ratio of what stands below them iff their shares are equal.** Here
`G` is productive, `m` is a vector of unnormalised shares and `pool` is strictly positive. -/
theorem diversityRows_div_eq_below_div_iff (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    {R : V} {p p' : G.Production R} (hp : Condensation.IsExit G R p)
    (hp' : Condensation.IsExit G R p') :
    G.diversityRows pool m R p / G.diversityRows pool m R p' =
        Condensation.below G pool R p / Condensation.below G pool R p' ↔ m R p = m R p' := by
  have hm' := (hm R p').ne'
  have hq : Condensation.below G pool R p / Condensation.below G pool R p' ≠ 0 :=
    (div_pos (Condensation.below_pos G pool hpool R p)
      (Condensation.below_pos G pool hpool R p')).ne'
  rw [G.diversityRows_div_diversityRows_of_isExit hG hpool hm hp hp',
    mul_eq_right₀ hq, div_eq_one_iff_eq hm']

/-- **The exit ratio reads no share but the two exits' own**: any unnormalised shares agreeing with
`m` at the two exits give the same exit ratio. Here `G` is productive, `pool` is strictly positive
and `m` is itself a vector of unnormalised shares. -/
theorem diversityRows_div_congr_of_share_eq (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m m' : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    (hm' : G.IsUnnormalizedShares m') {R : V} {p p' : G.Production R} (hp : Condensation.IsExit G R
        p)
    (hp' : Condensation.IsExit G R p') (h : m' R p = m R p) (h' : m' R p' = m R p') :
    G.diversityRows pool m' R p / G.diversityRows pool m' R p' =
      G.diversityRows pool m R p / G.diversityRows pool m R p' := by
  rw [G.diversityRows_div_diversityRows_of_isExit hG hpool hm' hp hp',
    G.diversityRows_div_diversityRows_of_isExit hG hpool hm hp hp', h, h']

/-- **Exit balancing at one level, at every share vector.** On a productive skeleton,
at a strictly positive export vector and a share vector `m`, at every rule `R`: an exit is priced at
its charge and at `m_p Γ̄_{pool,m}(R) below(p)/n_R`, two exits stand in the ratio
`(m_p/m_p')·below(p)/below(p')`; a stay has `P(p|R)/below(p) = (m_p Γ̄_{pool,m}(R)/n_R)·e^{-g(p)}`,
strictly below `m_p Γ̄_{pool,m}(R)/n_R`; two exits are priced in the ratio of what stands below them
iff their shares agree; and the exit ratio does not move under any share vector agreeing with `m` at
the two exits. -/
theorem diversity_exitBalancing (hG : G.Productive) (pool : V → ℝ)
    (hpool : ∀ S, 0 < pool S) (m : G.ProdFun) (hm : G.IsShareVector m) (R : V) :
    (∀ p : G.Production R, Condensation.IsExit G R p →
      G.diversityProdCharge pool m R p = Condensation.charge G pool R p ∧
      G.diversityRows pool m R p =
        m R p * G.diversityChargedLfp pool m R * Condensation.below G pool R p / G.n R) ∧
    (∀ p p' : G.Production R, Condensation.IsExit G R p → Condensation.IsExit G R p' →
      G.diversityRows pool m R p / G.diversityRows pool m R p' =
        (m R p / m R p') * (Condensation.below G pool R p / Condensation.below G pool R p')) ∧
    (∀ p : G.Production R, Condensation.IsStay G R p →
      G.diversityRows pool m R p / Condensation.below G pool R p =
        (m R p * G.diversityChargedLfp pool m R / G.n R) * Real.exp (-G.stayGain pool m R p) ∧
      G.diversityRows pool m R p / Condensation.below G pool R p <
        m R p * G.diversityChargedLfp pool m R / G.n R) ∧
    (∀ p p' : G.Production R, Condensation.IsExit G R p → Condensation.IsExit G R p' →
      (G.diversityRows pool m R p / G.diversityRows pool m R p' =
          Condensation.below G pool R p / Condensation.below G pool R p' ↔ m R p = m R p')) ∧
    ∀ m' : G.ProdFun, G.IsShareVector m' → ∀ p p' : G.Production R, Condensation.IsExit G R p →
      Condensation.IsExit G R p' → m' R p = m R p → m' R p' = m R p' →
      G.diversityRows pool m' R p / G.diversityRows pool m' R p' =
        G.diversityRows pool m R p / G.diversityRows pool m R p' :=
  ⟨fun _ hp => ⟨G.diversityProdCharge_eq_charge_of_isExit pool m hp,
      G.diversityRows_eq_of_isExit pool m hp⟩,
    fun _ _ hp hp' => G.diversityRows_div_diversityRows_of_isExit hG hpool hm.1 hp hp',
    fun p hp => ⟨G.diversityRows_div_below_eq hG hpool hm.1 R p,
      G.diversityRows_div_below_lt_of_isStay hG hpool hm.1 hp⟩,
    fun _ _ hp hp' => G.diversityRows_div_eq_below_div_iff hG hpool hm.1 hp hp',
    fun _ hm' _ _ hp hp' h h' =>
      G.diversityRows_div_congr_of_share_eq hG hpool hm.1 hm'.1 hp hp' h h'⟩

open scoped BigOperators in
/-- **Exit balancing at the base, at every rule**: two exits `p, p'` of `R` stand in the ratio `∏_S
eff_D(S)^{c_p(S)} / ∏_S eff_D(S)^{c_{p'}(S)}`, with `eff_D` the diversity of the base law. Here `G`
is productive. -/
theorem diversityBase_rows_div_of_isExit {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (hG : G.Productive) {R : V}
    {p p' : G.Production R} (hp : PricedGrammars.Condensation.IsExit G R p)
    (hp' : PricedGrammars.Condensation.IsExit G R p') : G.diversityBase.rows R p /
    G.diversityBase.rows R p' = (∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p S) /
    ∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p' S := by
  have hF : ∀ S, 0 < G.diversityExportVector S :=
    (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).1
  rw [G.derivationDiversity_diversityBase_rows, diversityBase_rows,
    G.diversityRows_div_diversityRows_of_isExit hG hF isShareVector_equalShares.1 hp hp',
    Skeleton.below_eq_prod_of_isExit G _ hp, Skeleton.below_eq_prod_of_isExit G _ hp']
  change (1 / 1 : ℝ) * _ = _
  rw [div_one, one_mul]

open scoped BigOperators in
/-- **Exit balancing at the frozen export vector, at any unnormalised shares `m`**: two exits `p,
p'` of `R` stand in the ratio `(m_p / m_{p'}) · ∏_S eff_D(S)^{c_p(S)} / ∏_S eff_D(S)^{c_{p'}(S)}`,
with `eff_D` the diversity of the base law. Here `G` is productive. -/
theorem diversityRows_div_of_isExit_eq_share_mul_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) {R : V} {p p' : G.Production R}
    (hp : PricedGrammars.Condensation.IsExit G R p)
    (hp' : PricedGrammars.Condensation.IsExit G R p') : G.diversityRows G.diversityExportVector m
        R
    p / G.diversityRows G.diversityExportVector m R p' = m R p / m R p' * ((∏ S,
        G.derivationDiversity
    G.diversityBase.rows S ^ G.mult R p S) / ∏ S, G.derivationDiversity G.diversityBase.rows S ^
    G.mult R p' S) := by
  have hF : ∀ S, 0 < G.diversityExportVector S :=
    (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).1
  rw [G.derivationDiversity_diversityBase_rows,
    G.diversityRows_div_diversityRows_of_isExit hG hF hm hp hp',
    Skeleton.below_eq_prod_of_isExit G _ hp, Skeleton.below_eq_prod_of_isExit G _ hp']

open scoped BigOperators in
/-- **The cut law's own diversities at equal exit shares**: at the frozen export vector and
unnormalised shares `m` equal on the exits of `R`, two exits are priced in the ratio of the products
of the cut law's own diversities iff `∏_S (eff_m(S)/eff_D(S))^{c_p(S) − c_{p'}(S)} = 1`, with
`eff_m` the cut law's own diversities and `eff_D` those of the base law. Here `G` is productive. -/
theorem diversityRows_div_eq_drawn_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) {R : V} {p p' : G.Production R}
    (hp : PricedGrammars.Condensation.IsExit G R p)
    (hp' : PricedGrammars.Condensation.IsExit G R p')
    (heq : ∀ (q q' : G.Production R), PricedGrammars.Condensation.IsExit G R q →
      PricedGrammars.Condensation.IsExit G R q' → m R q = m R q') :
    G.diversityRows G.diversityExportVector m R p / G.diversityRows G.diversityExportVector m R p'
        = (∏ S,
    G.derivationDiversity (G.diversityRows G.diversityExportVector m) S ^ G.mult R p S) / ∏ S,
    G.derivationDiversity (G.diversityRows G.diversityExportVector m) S ^ G.mult R p' S ↔ ∏ S,
    (G.derivationDiversity (G.diversityRows G.diversityExportVector m) S / G.derivationDiversity
    G.diversityBase.rows S) ^ ((↑(G.mult R p S) : ℤ) - (↑(G.mult R p' S) : ℤ)) = (1 : ℝ) := by
  rw [G.diversityRows_div_of_isExit_eq_share_mul_prod hG hm hp hp', heq p p' hp hp',
    div_self (hm R p').ne', one_mul]
  exact Finset.prod_pow_div_eq_iff_prod_zpow_eq_one
    (fun S => by rw [derivationDiversity_eq]; exact Real.exp_pos _)
    (fun S => by rw [derivationDiversity_eq]; exact Real.exp_pos _) _ _

end Skeleton

end PricedGrammars

end ExitBalancing

noncomputable section StayConcession

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **A stay priced at a ratio `B ≥ 1` to the exit puts the diagonal mean entry at `kB/(B+1)`.**
At a rule with exactly two productions, an exit `p` not referencing the rule and a stay `q`
referencing it `k ≥ 2` times, a proper row with `Q(q)/Q(p) = B` has mean-matrix diagonal entry
`kB/(B+1)` at the rule, and this is at least one. -/
theorem meanMatrix_self_eq_of_stay_div_exit {R : V} {p q : G.Production R} (hpq : p ≠ q)
    (hall : ∀ r : G.Production R, r = p ∨ r = q) (hpR : G.mult R p R = 0) {k : ℕ} (hk : 2 ≤ k)
    (hmult : G.mult R q R = k) {B : ℝ} (hB : 1 ≤ B) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hratio : Q R q / Q R p = B) :
    G.meanMatrix Q R R = k * B / (B + 1) ∧ 1 ≤ k * B / (B + 1) := by
  have hsum2 : ∀ f : G.Production R → ℝ, ∑ r, f r = f p + f q := fun f =>
    Fintype.sum_eq_add p q hpq fun r hr => ((hall r).elim hr.1 hr.2).elim
  have hnorm : Q R p + Q R q = 1 := by rw [← hsum2]; exact hQ.2 R
  have hp0 : Q R p ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hratio
    linarith
  have hq : Q R q = B * Q R p := by rw [← hratio]; field_simp
  have hB1 : B + 1 ≠ 0 := by linarith
  have hQp : Q R p = 1 / (B + 1) := by
    field_simp
    linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · rw [meanMatrix_apply, hsum2, hpR, hmult, hq, hQp]
    push_cast
    field_simp
    ring
  · rw [le_div_iff₀ (by linarith)]
    nlinarith

/-- **No pricing output prices the stay at the ratio `B ≥ 1`.** On a productive skeleton,
at a rule with exactly two productions, an exit `p` not referencing the rule and a stay `q`
referencing it `k ≥ 2` times, the chart of every positive charge and share vector has
`chart(q)/chart(p) ≠ B`: that ratio would put a diagonal mean entry at one or more, against
subcriticality. -/
theorem chart_stay_div_exit_ne (hG : G.Productive) {R : V} {p q : G.Production R}
    (hpq : p ≠ q) (hall : ∀ r : G.Production R, r = p ∨ r = q) (hpR : G.mult R p R = 0) {k : ℕ}
    (hk : 2 ≤ k) (hmult : G.mult R q R = k) {B : ℝ} (hB : 1 ≤ B) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    G.chart γ m R q / G.chart γ m R p ≠ B := by
  classical
  intro hratio
  obtain ⟨hprop, -, hsub⟩ := ChargedChartBijection.chart_mem hG hγ hm
  have hdiag := (G.meanMatrix_self_eq_of_stay_div_exit hpq hall hpR hk hmult hB hprop
    hratio).2
  rw [← (G.meanMatrix_self_eq_of_stay_div_exit hpq hall hpR hk hmult hB hprop hratio).1]
    at hdiag
  have hle := Matrix.le_spectralRadius_apply_diag (G.meanMatrix_nonneg hprop.1) R
  have hlt : ENNReal.ofReal (G.meanMatrix (G.chart γ m) R R) < 1 := lt_of_le_of_lt hle hsub
  rw [ENNReal.ofReal_lt_one] at hlt
  linarith

variable [DecidableEq V]

/-- **The ceiling between two stays.** On a productive skeleton, at a positive
export vector and positive unnormalised shares `m`, two stays `p₁, p₂` of one rule with equal
in-component sums `I` at the Diversity solved charges and export factors `B₁, B₂` stand in the
Diversity ratio `(m₁/m₂)·B₁(1 + B₂I)/(B₂(1 + B₁I))`; this is strictly below `(m₁/m₂)(1 +
B₂I)/(B₂I)`, a bound not depending on `B₁`; and it is the share ratio when `B₁ = B₂`. -/
theorem diversityRows_div_of_isStay_of_inSum_eq (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) {R : V}
    {p₁ p₂ : G.Production R} (h₂ : Condensation.IsStay G R p₂) {I B₁ B₂ : ℝ}
    (hI₁ : Condensation.inSum G (G.diversityChargedLfp pool m) R p₁ = I)
    (hI₂ : Condensation.inSum G (G.diversityChargedLfp pool m) R p₂ = I)
    (hB₁ : Condensation.below G pool R p₁ = B₁) (hB₂ : Condensation.below G pool R p₂ = B₂) :
    G.diversityRows pool m R p₁ / G.diversityRows pool m R p₂ =
      (m R p₁ / m R p₂) * (B₁ * (1 + B₂ * I) / (B₂ * (1 + B₁ * I))) ∧
    G.diversityRows pool m R p₁ / G.diversityRows pool m R p₂ <
      (m R p₁ / m R p₂) * ((1 + B₂ * I) / (B₂ * I)) ∧
    (B₁ = B₂ → G.diversityRows pool m R p₁ / G.diversityRows pool m R p₂ = m R p₁ / m R p₂) := by
  have hW : 0 < G.diversityChargedLfp pool m R :=
    (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm).2 R
  have hn : (0 : ℝ) < G.n R := by
    have : 0 < G.n R := Fintype.card_pos_iff.mpr ⟨p₁⟩
    exact_mod_cast this
  have hb₁ : 0 < B₁ := hB₁ ▸ Condensation.below_pos G pool hpool R p₁
  have hb₂ : 0 < B₂ := hB₂ ▸ Condensation.below_pos G pool hpool R p₂
  have hm₁ := hm R p₁
  have hm₂ := hm R p₂
  have hΓ : ∀ (r : G.Production R) (b : ℝ), Condensation.below G pool R r = b →
      Condensation.inSum G (G.diversityChargedLfp pool m) R r = I →
      G.diversityProdCharge pool m R r = b⁻¹ + I := by
    intro r b hb hi
    rw [diversityProdCharge_eq_charge_add_inSum, ← hb, ← hi]
    rfl
  have hIpos : 0 < I := by
    have hlt := G.charge_lt_diversityProdCharge_of_isStay hG hpool hm h₂
    rw [diversityProdCharge_eq_charge_add_inSum] at hlt
    have : G.diversityInSum pool m R p₂ = I := hI₂
    linarith
  have hratio : G.diversityRows pool m R p₁ / G.diversityRows pool m R p₂ =
      (m R p₁ / m R p₂) * (B₁ * (1 + B₂ * I) / (B₂ * (1 + B₁ * I))) := by
    rw [diversityRows_apply, diversityRows_apply, hΓ p₁ B₁ hB₁ hI₁, hΓ p₂ B₂ hB₂ hI₂]
    have h1 : 0 < 1 + B₁ * I := by positivity
    have h2 : 0 < 1 + B₂ * I := by positivity
    field_simp
  refine ⟨hratio, ?_, fun h => ?_⟩
  · rw [hratio]
    apply mul_lt_mul_of_pos_left _ (div_pos hm₁ hm₂)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hb₁ hb₂, mul_pos (mul_pos hb₂ hb₂) hIpos, mul_pos hb₂ hIpos]
  · rw [hratio, h]
    have h2 : 0 < 1 + B₂ * I := by positivity
    rw [div_self (by positivity), mul_one]

end Skeleton

end PricedGrammars

end StayConcession

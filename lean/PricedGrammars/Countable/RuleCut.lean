/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The rule cut: keeping part of the productions of every rule, with and without rescaling the kept
shares

A kept set `A(R) ⊆ out(R)` at every rule keeps part of the productions of every rule. The *kept
shares* `m^A` are the shares `m_p` on the kept productions and `0` on the others: the charged
operator at the kept shares prices every rule by the harmonic mean over its kept productions alone,
at the full rule's shares (the shares are not rescaled to share scale one on the survivors). Along
an increasing family of kept sets `A_N` exhausting every rule's productions (keeping the first `N`
productions of each rule in an enumeration is one), the least fixed points at the kept shares
decrease, lie above `Γ̄_m` and converge to it under a charge floor at unnormalised shares of share
scale at most one, on a productive skeleton or not. Rescaling the kept shares by their share scale
`s_N(R)` gives fixed points below the unrescaled ones where every kept share scale is at most one
(`CountableSkeleton.chargedLfp_rescaled_le_keptShares`); they are not monotone in `N` (a one-rule
witness is in `PricedGrammars/Witness/CountableRuleCutWitness.lean`), and their convergence at a
share profile under a charge floor is proved in `PricedGrammars.Countable.RuleCutSandwich`. Two
lower bounds on them are proved here.

## Main definitions

* `CountableSkeleton.keptShares` — the kept shares `m^A`: `m_p` on `A(R)`, `0` elsewhere.

## Main results

* `CountableSkeleton.chargedPhiAtShares_anti_shares`,
  `CountableSkeleton.chargedLfp_anti_shares` — larger shares give a smaller charged operator
  and a smaller least fixed point; no hypothesis.
* `CountableSkeleton.antitone_chargedLfp_keptShares` — along an increasing family of kept
  sets the least fixed points at the kept shares decrease, and each lies above `Γ̄_m`.
* `CountableSkeleton.chargedPhiAtShares_iInf_chargedLfp_keptShares` — along an increasing
  family exhausting every rule's productions, the limit of those fixed points is a fixed point of
  `Φ_m`; no other hypothesis.
* `CountableSkeleton.tendsto_chargedLfp_keptShares_of_hasChargeFloor` — under a charge floor at
  unnormalised shares of share scale at most one, they converge to `Γ̄_m`; the skeleton need not be
  productive.
* `CountableSkeleton.smul_chargedPhiAtShares_le_rescaled` — if every kept share scale is at least
  `σ`, the charged operator at the rescaled kept shares is at least `σ·Φ_m`.
* `CountableSkeleton.smul_chargedLfp_le_of_smul_le` — under the positive rule floor (RF), at
  unnormalised shares, for `σ, κ ≤ 1`, if a charged operator at shares `m'` dominates `σ·Φ_m` and
  `κ(1 - σ)Γ̄_m ≤ σ(1 - κ)Φ_m(0)`, then `κΓ̄_m ≤ Γ̄_{m'}`.
* `CountableSkeleton.tendsto_shareScale_keptShares` — the kept share scales increase to the share
  scale at every rule; no other hypothesis.
* `CountableSkeleton.tendsto_rescaled_keptShares` — at unnormalised shares the rescaled kept shares
  converge to the shares divided by the share scale.
* `CountableSkeleton.tendsto_prodCharge` — the production charge is continuous along termwise
  convergent vectors.
* `CountableSkeleton.tendsto_pricingOutput_of_ne_top` — the pricing output is continuous at a
  production of positive charge and finite limit share whose rule has a finite limit value, the
  limit vector free to be `⊤` elsewhere.

## Modeling decisions

* **Kept shares are shares with zeros.** The kept shares are a share function on the same
  skeleton, zero off the kept sets; a zero share drops its production from the harmonic mean, so
  the charged operator at the kept shares is, by unfolding, the harmonic mean over the kept
  productions alone at their shares. The skeleton restricted to the kept productions is not built. A
  rule with no kept production prices at `⊤`.
* **Rescaling is a division of shares.** The rescaled kept shares are `m^A_p / s_A(R)`,
  `s_A(R) = Σ_{p ∈ A(R)} m_p` the kept share scale: a share profile on the kept productions where
  `0 < s_A(R) < ∞`. Shares are pricing coordinates; no probability row is altered.
* **Kept sets are arbitrary sets.** A family of kept sets is any family `A : ℕ → ∀ R, Set (out R)`,
  increasing in `N` and exhausting every rule's productions; finiteness of the kept sets is not
  used.
* **Without productivity.** The limit of the unrescaled fixed points is a fixed point of `Φ_m`
  above `Γ̄_m`; under a charge floor at unnormalised shares of share scale at most one the greatest
  fixed point is `Γ̄_m` on every skeleton
  (`CountableSkeleton.gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one`), which closes the
  limit.

## Scope

The convergence of the unrescaled fixed points is proved under a charge floor at share scale at most
one; without a charge floor the limit lies between the least and the greatest fixed point
(`PricedGrammars.Countable.RuleCutReadings`) and depends on the family of kept sets
(`PricedGrammars.Witness.CountableRuleCutFamilyWitness`). The convergence of the rescaled fixed
points and of their rows is not treated here: `smul_chargedPhiAtShares_le_rescaled` and
`smul_chargedLfp_le_of_smul_le` bound them from below. The rule truncation (whole rules removed) is
not treated.

## Tags

countable skeleton, rule cut, kept set, kept shares, production count kept, rescaled shares,
least fixed point, monotone limit, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

variable (G) in
/-- **The kept shares** `m^A`: the shares `m_p` on the kept productions `p ∈ A(R)` and `0` on the
others, at every rule. -/
def keptShares (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R => (A R).indicator (m R)

/-- Unfolding the kept shares. -/
theorem keptShares_apply (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R))
    (R : V) (p : G.Production R) : G.keptShares m A R p = (A R).indicator (m R) p := rfl

/-- The kept shares lie below the shares. -/
theorem keptShares_le (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (R : V)
    (p : G.Production R) : G.keptShares m A R p ≤ m R p :=
  Set.indicator_le_self _ _ p

/-- The kept shares grow with the kept sets. -/
theorem keptShares_mono (m : ∀ R, G.Production R → ℝ≥0∞) {A B : ∀ R, Set (G.Production R)}
    (hAB : ∀ R, A R ⊆ B R) (R : V) (p : G.Production R) :
    G.keptShares m A R p ≤ G.keptShares m B R p :=
  Set.indicator_le_indicator_of_subset (hAB R) (fun _ => zero_le) p

/-- The kept share scale is at most the share scale. -/
theorem shareScale_keptShares_le (m : ∀ R, G.Production R → ℝ≥0∞)
    (A : ∀ R, Set (G.Production R)) (R : V) :
    G.shareScale (G.keptShares m A) R ≤ G.shareScale m R :=
  ENNReal.tsum_le_tsum fun p => keptShares_le m A R p

/-! ### Comparison in the shares -/

/-- **Larger shares give a smaller charged operator**: `m ≤ m'` gives `Φ_{m'} ≤ Φ_m` at every
vector; no hypothesis. -/
theorem chargedPhiAtShares_anti_shares (γ : ∀ R, G.Production R → ℝ≥0)
    {m m' : ∀ R, G.Production R → ℝ≥0∞} (h : ∀ R p, m R p ≤ m' R p) (x : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ m' x ≤ G.chargedPhiAtShares γ m x := fun R =>
  ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_right (h R p) _)

/-- **Larger shares give a smaller least fixed point**: `m ≤ m'` gives `Γ̄_{m'} ≤ Γ̄_m`; no
hypothesis. -/
theorem chargedLfp_anti_shares (γ : ∀ R, G.Production R → ℝ≥0)
    {m m' : ∀ R, G.Production R → ℝ≥0∞} (h : ∀ R p, m R p ≤ m' R p) :
    G.chargedLfp γ m' ≤ G.chargedLfp γ m :=
  OrderHom.lfp.monotone fun x => chargedPhiAtShares_anti_shares γ h x

/-! ### The rule cut without rescaling -/

/-- **The fixed points at the kept shares decrease and lie above `Γ̄_m`**: along an increasing
family of kept sets, `Γ̄_m ≤ Γ̄_{m^{A_N'}} ≤ Γ̄_{m^{A_N}}` for `N ≤ N'`; no other hypothesis. -/
theorem antitone_chargedLfp_keptShares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) :
    Antitone (fun N => G.chargedLfp γ (G.keptShares m (A N))) ∧
      ∀ N, G.chargedLfp γ m ≤ G.chargedLfp γ (G.keptShares m (A N)) :=
  ⟨fun _ _ hNN' => chargedLfp_anti_shares γ (keptShares_mono m (hA _ _ hNN')),
    fun _ => chargedLfp_anti_shares γ (keptShares_le m _)⟩

/-- **The limit of the rule cut is a fixed point**: along an increasing family of kept sets that
exhausts every rule's productions, the decreasing limit `⨅ N, Γ̄_{m^{A_N}}` of the least fixed
points at the kept shares is a fixed point of `Φ_m`; no other hypothesis. -/
theorem chargedPhiAtShares_iInf_chargedLfp_keptShares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) :
    G.chargedPhiAtShares γ m (⨅ N, G.chargedLfp γ (G.keptShares m (A N))) =
      ⨅ N, G.chargedLfp γ (G.keptShares m (A N)) := by
  set Y := fun N => G.chargedLfp γ (G.keptShares m (A N)) with hYdef
  have hanti : Antitone Y := (antitone_chargedLfp_keptShares γ m hA).1
  have hfix : ∀ N, G.chargedPhiAtShares γ (G.keptShares m (A N)) (Y N) = Y N := fun N =>
    chargedPhiAtShares_chargedLfp γ _
  refine le_antisymm (le_iInf fun N => ?_) fun R => ?_
  · calc G.chargedPhiAtShares γ m (⨅ N, Y N) ≤ G.chargedPhiAtShares γ m (Y N) :=
          (G.chargedPhiAtShares γ m).monotone (iInf_le _ N)
      _ ≤ G.chargedPhiAtShares γ (G.keptShares m (A N)) (Y N) :=
          chargedPhiAtShares_anti_shares γ (keptShares_le m _) _
      _ = Y N := hfix N
  · -- the row series at the limit is the supremum of the row series at the cuts
    have hterm : ∀ p : G.Production R, m R p / G.prodCharge γ (⨅ N, Y N) p ≤
        ⨆ N, G.keptShares m (A N) R p / G.prodCharge γ (Y N) p := by
      intro p
      obtain ⟨Np, hNp⟩ := hex R p
      rw [prodCharge_iInf γ hanti p, div_eq_mul_inv, ENNReal.inv_iInf, ENNReal.mul_iSup]
      refine iSup_le fun N => le_iSup_of_le (max N Np) ?_
      rw [keptShares_apply, Set.indicator_of_mem (hA Np _ (le_max_right N Np) R hNp),
        div_eq_mul_inv]
      gcongr
      exact prodCharge_mono γ (hanti (le_max_left N Np)) p
    have hmono : ∀ p : G.Production R,
        Monotone fun N => G.keptShares m (A N) R p / G.prodCharge γ (Y N) p := fun p _ _ hNN' =>
      ENNReal.div_le_div (keptShares_mono m (hA _ _ hNN') R p)
        (prodCharge_mono γ (hanti hNN') p)
    have hsum : ∑' p, m R p / G.prodCharge γ (⨅ N, Y N) p ≤ ((⨅ N, Y N) R)⁻¹ := by
      calc ∑' p, m R p / G.prodCharge γ (⨅ N, Y N) p
          ≤ ∑' p, ⨆ N, G.keptShares m (A N) R p / G.prodCharge γ (Y N) p :=
            ENNReal.tsum_le_tsum hterm
        _ = ⨆ N, ∑' p, G.keptShares m (A N) R p / G.prodCharge γ (Y N) p :=
            ENNReal.tsum_iSup_of_monotone hmono
        _ = ⨆ N, (Y N R)⁻¹ := by
            refine iSup_congr fun N => ?_
            have h := congrFun (hfix N) R
            rw [chargedPhiAtShares_apply] at h
            rw [← h, inv_inv]
        _ = ((⨅ N, Y N) R)⁻¹ := by rw [iInf_apply, ENNReal.inv_iInf]
    rw [chargedPhiAtShares_apply]
    exact ENNReal.le_inv_iff_le_inv.mp hsum

/-- **The rule cut converges to the least fixed point on every countable skeleton**: under a
charge floor, at unnormalised shares of share scale at most one at every rule, along an increasing
family of kept sets exhausting every rule's productions, the least fixed points at the kept shares
decrease to `Γ̄_m` at every rule; the skeleton need not be productive. -/
theorem tendsto_chargedLfp_keptShares_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V) :
    Tendsto (fun N => G.chargedLfp γ (G.keptShares m (A N)) R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  set L := ⨅ N, G.chargedLfp γ (G.keptShares m (A N)) with hL
  have hfix := chargedPhiAtShares_iInf_chargedLfp_keptShares γ m hA hex
  have hlow : G.chargedLfp γ m ≤ L :=
    le_iInf fun N => (antitone_chargedLfp_keptShares γ m hA).2 N
  have hup : L ≤ G.chargedLfp γ m := (OrderHom.le_gfp _ hfix.ge).trans
    (gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one hm hfl hms).le
  rw [← le_antisymm hup hlow, hL, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ hNN' => (antitone_chargedLfp_keptShares γ m hA).1 hNN' R

/-! ### The rule cut with the kept shares rescaled to share scale one -/

/-- **Rescaling the kept shares dominates a multiple of the charged operator**: if every kept share
scale `s_A(R)` is at least `σ`, the charged operator at the rescaled kept shares `m^A_p / s_A(R)` is
at least `σ·Φ_m` at every vector; no other hypothesis. -/
theorem smul_chargedPhiAtShares_le_rescaled (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) {σ : ℝ≥0∞}
    (hσ : ∀ R, σ ≤ G.shareScale (G.keptShares m A) R) (x : V → ℝ≥0∞) :
    σ • G.chargedPhiAtShares γ m x ≤
      G.chargedPhiAtShares γ (fun R p => G.keptShares m A R p / G.shareScale (G.keptShares m A) R)
        x := by
  intro R
  set s := G.shareScale (G.keptShares m A) R
  set T := ∑' p, m R p / G.prodCharge γ x p
  have hle : ∑' p, G.keptShares m A R p / s / G.prodCharge γ x p ≤ s⁻¹ * T := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm (G.keptShares m A R p),
      mul_assoc]
    gcongr
    exact keptShares_le m A R p
  have hinv : s * T⁻¹ ≤ (s⁻¹ * T)⁻¹ := by
    by_cases h1 : s = 0
    · simp [h1]
    by_cases h2 : s = ⊤
    · simp [h2]
    rw [ENNReal.mul_inv (a := s⁻¹) (b := T) (Or.inl (ENNReal.inv_ne_zero.mpr h2))
      (Or.inl (ENNReal.inv_ne_top.mpr h1)), inv_inv]
  calc (σ • G.chargedPhiAtShares γ m x) R = σ * T⁻¹ := rfl
    _ ≤ s * T⁻¹ := by gcongr; exact hσ R
    _ ≤ (s⁻¹ * T)⁻¹ := hinv
    _ ≤ _ := by
        rw [chargedPhiAtShares_apply]
        exact ENNReal.inv_le_inv.mpr hle

/-- **A lower bound by concavity**: under the positive rule floor (RF) at unnormalised shares `m`,
if the charged operator at shares `m'` dominates `σ·Φ_m` at every vector, `σ ≤ 1`, `κ ≤ 1`, and `κ(1
- σ)·Γ̄_m(R) ≤ σ(1 - κ)·Φ_m(0)(R)` at every rule, then `κ·Γ̄_m ≤ Γ̄_{m'}`. -/
theorem smul_chargedLfp_le_of_smul_le {γ : ∀ R, G.Production R → ℝ≥0}
    {m m' : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) {σ κ : ℝ≥0∞} (hσ1 : σ ≤ 1) (hκ1 : κ ≤ 1)
    (hdom : ∀ x, σ • G.chargedPhiAtShares γ m x ≤ G.chargedPhiAtShares γ m' x)
    (hcond : ∀ R, κ * (1 - σ) * G.chargedLfp γ m R ≤
      σ * (1 - κ) * G.chargedPhiAtShares γ m 0 R) :
    κ • G.chargedLfp γ m ≤ G.chargedLfp γ m' := by
  set F := G.chargedPhiAtShares γ m'
  set Φ := G.chargedPhiAtShares γ m
  -- the iterates of `F` dominate `κ` times the iterates of `Φ`
  have hiter : ∀ n, κ • Φ^[n] 0 ≤ F^[n] 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro R
      have hconc := chargedPhiAtShares_smul_concave γ hm hκ1 (Φ^[n] 0) R
      have hle : Φ (Φ^[n] 0) R ≤ G.chargedLfp γ m R := by
        rw [← Function.iterate_succ_apply' Φ n 0]
        exact (iterate_zero_le_and_le_iterate_top γ m
          (chargedPhiAtShares_chargedLfp γ m) (n + 1)).1 R
      calc (κ • Φ (Φ^[n] 0)) R = κ * Φ (Φ^[n] 0) R := rfl
        _ = (σ * κ + κ * (1 - σ)) * Φ (Φ^[n] 0) R := by
            rw [mul_comm σ κ, ← mul_add, add_tsub_cancel_of_le hσ1, mul_one]
        _ ≤ σ * κ * Φ (Φ^[n] 0) R + κ * (1 - σ) * G.chargedLfp γ m R := by
            rw [add_mul]
            gcongr
        _ ≤ σ * κ * Φ (Φ^[n] 0) R + σ * (1 - κ) * Φ 0 R := add_le_add le_rfl (hcond R)
        _ = σ * (κ * Φ (Φ^[n] 0) R + (1 - κ) * Φ 0 R) := by ring
        _ ≤ σ * Φ (κ • Φ^[n] 0) R := by gcongr; exact hconc
        _ = (σ • Φ (κ • Φ^[n] 0)) R := rfl
        _ ≤ F (κ • Φ^[n] 0) R := hdom _ R
        _ ≤ F (F^[n] 0) R := F.monotone ih R
  have hlfp : ∀ n, F^[n] 0 ≤ G.chargedLfp γ m' := fun n =>
    (iterate_zero_le_and_le_iterate_top γ m' (chargedPhiAtShares_chargedLfp γ m') n).1
  intro R
  rw [chargedLfp_eq_iSup_iterate hRF, Pi.smul_apply, iSup_apply, smul_eq_mul,
    ENNReal.mul_iSup]
  exact iSup_le fun n => (hiter n R).trans (hlfp n R)

/-- **The kept share scales tend to the share scale** along an increasing family of kept sets
exhausting every rule's productions, at every rule, increasing; no other hypothesis. -/
theorem tendsto_shareScale_keptShares (m : ∀ R, G.Production R → ℝ≥0∞)
    {A : ℕ → ∀ R, Set (G.Production R)} (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R)
    (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V) :
    Tendsto (fun N => G.shareScale (G.keptShares m (A N)) R) atTop (𝓝 (G.shareScale m R)) := by
  have hmono : Monotone fun N => G.shareScale (G.keptShares m (A N)) R := fun _ _ hNN' =>
    ENNReal.tsum_le_tsum fun p => keptShares_mono m (hA _ _ hNN') R p
  have hsup : ⨆ N, G.shareScale (G.keptShares m (A N)) R = G.shareScale m R := by
    simp only [shareScale_apply]
    rw [← ENNReal.tsum_iSup_of_monotone fun p _ _ hNN' => keptShares_mono m (hA _ _ hNN') R p]
    refine tsum_congr fun p => le_antisymm (iSup_le fun N => keptShares_le m _ R p) ?_
    obtain ⟨N, hN⟩ := hex R p
    exact le_iSup_of_le N (by rw [keptShares_apply, Set.indicator_of_mem hN])
  rw [← hsup]
  exact tendsto_atTop_iSup hmono

/-! ### The pricing outputs of the rescaled rule cut -/

/-- **The production charge is continuous** along termwise convergent
vectors, along any filter; no other hypothesis. -/
theorem tendsto_prodCharge {ι : Type*} {l : Filter ι} (γ : ∀ R, G.Production R → ℝ≥0)
    {x : ι → V → ℝ≥0∞} {y : V → ℝ≥0∞} (hx : ∀ S, Tendsto (fun i => x i S) l (𝓝 (y S))) {R : V}
    (p : G.Production R) :
    Tendsto (fun i => G.prodCharge γ (x i) p) l (𝓝 (G.prodCharge γ y p)) := by
  simp only [prodCharge]
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ =>
    ENNReal.Tendsto.const_mul (hx S) (Or.inr (ENNReal.natCast_ne_top _)))

/-- **The pricing output is continuous at a rule of finite limit value**: at a production of
positive charge, along any filter, at a finite limit share, the pricing output converges wherever
the limit vector is finite at the production's own rule; at the other rules it may be `⊤`. -/
theorem tendsto_pricingOutput_of_ne_top {ι : Type*} {l : Filter ι} {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {mi : ι → ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    {xi : ι → V → ℝ≥0∞} {R : V} {p : G.Production R} (hγ : 0 < γ R p)
    (hmi : Tendsto (fun i => mi i R p) l (𝓝 (m R p))) (hm : m R p ≠ ⊤)
    (hxi : ∀ S, Tendsto (fun i => xi i S) l (𝓝 (x S))) (hx : x R ≠ ⊤) :
    Tendsto (fun i => G.pricingOutput γ (mi i) (xi i) R p) l (𝓝 (G.pricingOutput γ m x R p)) := by
  simp only [pricingOutput_apply]
  exact ENNReal.Tendsto.div (ENNReal.Tendsto.mul hmi (Or.inr hx) (hxi R) (Or.inr hm))
    (Or.inr (prodCharge_pos x hγ).ne') (tendsto_prodCharge γ hxi p)
    (Or.inr (ENNReal.mul_ne_top hm hx))

/-- **The rescaled kept shares converge to the shares divided by the share scale** along an
increasing family of kept sets exhausting every rule's productions, at unnormalised shares. -/
theorem tendsto_rescaled_keptShares {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (R : V)
    (p : G.Production R) :
    Tendsto (fun N => G.keptShares m (A N) R p / G.shareScale (G.keptShares m (A N)) R) atTop
      (𝓝 (m R p / G.shareScale m R)) := by
  obtain ⟨Np, hNp⟩ := hex R p
  have hnum : Tendsto (fun N => G.keptShares m (A N) R p) atTop (𝓝 (m R p)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop Np).mono fun N hN => by
      change m R p = G.keptShares m (A N) R p
      rw [keptShares_apply, Set.indicator_of_mem (hA Np N hN R hNp)])
  exact ENNReal.Tendsto.div hnum (Or.inl (hm R p).1.ne') (tendsto_shareScale_keptShares m hA hex R)
    (Or.inr (hm R p).2)

end CountableSkeleton

end PricedGrammars

end

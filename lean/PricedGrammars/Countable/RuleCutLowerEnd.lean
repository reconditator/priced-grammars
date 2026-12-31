/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCut
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The lower end of the rule cut

A kept set `A(R)` keeps part of the productions of every rule. The *lower end* of the rule cut at
`A` is the least fixed point of the charged operator on the skeleton with one more terminal
production per rule, the *tail stop*, which stands for the dropped tail: it carries the *tail stop's
charge* `g(R)` and the *tail share* `t_A(R) = Σ_{p ∉ A(R)} m_p`, the kept productions carrying their
shares. By unfolding, `1/Φ^low(x)(R) = Σ_{p ∈ A(R)} m_p/γ_x(p) + t_A(R)/g(R)`, the dropped tail
priced at the tail stop's charge. Where the tail stop's charge is at most the charge of every
dropped production the lower end lies below the least fixed point `Γ̄_m`; along an increasing family
of kept sets exhausting every rule's productions, with the tail stop's charges nondecreasing and
positive at the start, the lower ends increase to `Γ̄_m` at every rule under the positive rule floor
(RF) at shares of finite share scale.

## Main definitions

* `CountableSkeleton.withTailStop` — the skeleton with one more terminal production per rule.
* `CountableSkeleton.tailStopCharge` — the charge `γ` with the tail stop's charge `g(R)` on the
  tail stop.
* `CountableSkeleton.tailShare` — the tail share `t_A(R)`, the shares of the dropped productions.
* `CountableSkeleton.tailStopShares` — the kept shares with the tail share on the tail stop.
* `CountableSkeleton.ruleCutLowerEnd` — the lower end `L_{A,g}`: the least fixed point of the
  skeleton with a tail stop at the tail stop charge and shares.

## Main results

* `CountableSkeleton.withTailStop_chargedPhiAtShares_apply` — the operator with a tail stop is
  `(Σ_{p ∈ A(R)} m_p/γ_x(p) + t_A(R)/g(R))⁻¹`; no hypothesis.
* `CountableSkeleton.shareScale_keptShares_add_tailShare` — `s_A(R) + t_A(R) = ms(R)`; no
  hypothesis.
* `CountableSkeleton.ruleCutLowerEnd_le_chargedLfp` — `L_{A,g} ≤ Γ̄_m` where `g(R)` is at most the
  charge of every production outside `A(R)`; no other hypothesis.
* `CountableSkeleton.ruleCutLowerEnd_mono`, `CountableSkeleton.monotone_ruleCutLowerEnd` — the lower
  end grows with the kept sets and the tail stop's charges, the smaller tail stop's charge at most
  the charge of every production its kept set drops.
* `CountableSkeleton.tendsto_ruleCutLowerEnd` — at shares of finite share scale at every rule under
  (RF), along an increasing family of kept sets exhausting every rule's productions, with the tail
  stop's charges `g_N` nondecreasing in `N`, positive at `N = 0` and at most the charge of every
  production dropped at `N`, the lower ends converge to `Γ̄_m` at every rule; no productivity and no
  charge floor.
* `CountableSkeleton.monotone_tendsto_ruleCutLowerEnd` — the same at one tail stop's charge `g`
  positive and at most every charge of its rule, `0 < g(R) ≤ γ(p)` at every rule, where (RF)
  follows: increasing, below `Γ̄_m`, converging.
* `CountableSkeleton.shareScale_withTailStop_tailStopShares`,
  `CountableSkeleton.le_withTailStop_chargedPhiAtShares`,
  `CountableSkeleton.withTailStop_chargedPhiAtShares_mono`,
  `CountableSkeleton.withTailStop_chargedPhiAtShares_univ` — the operator with a tail stop: the tail
  stop shares have the share scale `ms(R)`; at share scale at most one and `g(R) ≤ γ(p)` on the row
  the operator lies above `g(R)`; it grows with the kept sets and the tail stop's charges, the
  smaller tail stop's charge at most the charge of every production its kept set drops; with every
  production kept it is the charged operator.
* `CountableSkeleton.exists_not_tendsto_ruleCutLowerEnd` — a witness: without (RF) at one rule the
  lower ends need not converge to `Γ̄_m` there, every other hypothesis of the convergence holding
  on a productive skeleton at a positive charge and a share profile.
* `CountableSkeleton.exists_not_tendsto_ruleCutLowerEnd_of_shareScale_eq_top` — a witness: at share
  scale `⊤` at one rule the lower ends need not converge to `Γ̄_m` there, every other hypothesis of
  the convergence, (RF) included, holding on a productive skeleton under a charge floor.

## Modeling decisions

* **The lower end is a least fixed point on a skeleton of the library.** The skeleton with a tail
  stop has the rules of `G`, so the lower end is a vector of `[0, ∞]^V` beside `Γ̄_m`, and every
  statement about `CountableSkeleton.chargedLfp` applies to it; the operator identity
  `CountableSkeleton.withTailStop_chargedPhiAtShares_apply` reads it as the harmonic mean over the
  kept productions with the tail at the tail stop's charge.
* **The tail stop shares have zeros.** They are zero off the kept sets, and the tail share is zero
  on a row kept whole, so statements that ask for unnormalised shares do not apply to the skeleton
  with a tail stop; none is used. A rule with no kept production and zero tail share prices at `⊤`.
* **The tail stop's charge is a function of the rule, and of `N` along a family.** The convergence
  asks for the tail stop's charge at `N` to be at most the charges of the productions dropped at `N`
  only; one tail stop's charge positive and at most every charge of its rule (`0 < g(R) ≤ γ(p)`) is
  its special case and gives (RF) at finite share scale.
* **Kept sets are arbitrary sets**, increasing in `N` and exhausting every rule's productions;
  finiteness of the kept sets is not used.

## Scope

The convergence of the lower end is proved under (RF) at shares of finite share scale at every rule;
(RF) is not implied by the tail stop's charges being at most the dropped charges and cannot be
dropped, as the witness `CountableSkeleton.exists_not_tendsto_ruleCutLowerEnd` shows, nor can the
finite share scale (`CountableSkeleton.exists_not_tendsto_ruleCutLowerEnd_of_shareScale_eq_top`). No
rate of convergence is given here. The comparison with the rescaled rule cut and the rule cut at the
kept shares is `CountableSkeleton.ruleCutLowerEnd_le_rescaled_le_keptShares`.

## Tags

countable skeleton, rule cut, kept set, tail share, tail stop, lower end, least fixed point,
monotone limit, (RF)
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The skeleton with one more terminal production per rule -/

variable (G) in
/-- **The skeleton with a tail stop**: the rules of `G`, the productions of `G` at every rule and
one more terminal production `none` at every rule, standing for the dropped tail of the rule. -/
def withTailStop : CountableSkeleton V where
  Production R := Option (G.Production R)
  countable _ := inferInstance
  nonempty _ := ⟨none⟩
  mult R o := o.elim 0 (G.mult R)

variable (G) in
/-- **The tail stop charge**: the charge `γ` on the productions of `G` and the tail stop's charge
`g R` on the tail stop production of the rule `R`. -/
def tailStopCharge (γ : ∀ R, G.Production R → ℝ≥0) (g : V → ℝ≥0) :
    ∀ R, G.withTailStop.Production R → ℝ≥0 :=
  fun R (o : Option (G.Production R)) => o.elim (g R) (γ R)

variable (G) in
/-- **The tail share** `t_A(R) = Σ_{p ∉ A(R)} m_p`: the share scale of the productions of the rule
`R` outside the kept set `A(R)`. -/
def tailShare (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (R : V) :
    ℝ≥0∞ :=
  ∑' p, (A R)ᶜ.indicator (m R) p

variable (G) in
/-- **The tail stop shares** of a kept set: the kept shares on the productions of `G` and the tail
share on the tail stop production. -/
def tailStopShares (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) :
    ∀ R, G.withTailStop.Production R → ℝ≥0∞ :=
  fun R (o : Option (G.Production R)) => o.elim (G.tailShare m A R) (G.keptShares m A R)

variable (G) in
/-- **The lower end of the rule cut** at the kept sets `A` and the tail stop's charge `g`: the least
fixed point of the skeleton with a tail stop at the tail stop charge and the tail stop shares, a
vector of `[0, ∞]^V`. -/
def ruleCutLowerEnd (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (A : ∀ R, Set (G.Production R)) (g : V → ℝ≥0) : V → ℝ≥0∞ :=
  G.withTailStop.chargedLfp (G.tailStopCharge γ g) (G.tailStopShares m A)

/-! ### The operator on the skeleton with a tail stop -/

/-- **The operator with a tail stop** is the harmonic mean over the kept productions with the tail
priced at the tail stop's charge: `1/Φ(x)(R) = Σ_{p ∈ A(R)} m_p/γ_x(p) + t_A(R)/g(R)`. -/
theorem withTailStop_chargedPhiAtShares_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (g : V → ℝ≥0)
    (x : V → ℝ≥0∞) (R : V) :
    G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m A) x R =
      (∑' p, G.keptShares m A R p / G.prodCharge γ x p + G.tailShare m A R / g R)⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine (ENNReal.tsum_option (α := G.Production R) _).trans ?_
  rw [add_comm]
  congr 1
  simp [tailStopShares, tailStopCharge, prodCharge, withTailStop]

/-- The reciprocal of the operator with a tail stop as one series over the productions of `G`:
`Σ_p (m^A_p/γ_x(p) + 1_{p ∉ A(R)} m_p/g(R))`. -/
theorem inv_withTailStop_chargedPhiAtShares_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (g : V → ℝ≥0)
    (x : V → ℝ≥0∞) (R : V) :
    (G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m A) x R)⁻¹ =
      ∑' p, (G.keptShares m A R p / G.prodCharge γ x p +
        (A R)ᶜ.indicator (m R) p / g R) := by
  rw [withTailStop_chargedPhiAtShares_apply, inv_inv, ENNReal.tsum_add, tailShare,
    div_eq_mul_inv (∑' p, _), ← ENNReal.tsum_mul_right]
  simp only [div_eq_mul_inv]

/-- **The kept share scale and the tail share add up to the share scale**:
`s_A(R) + t_A(R) = ms(R)` at every rule; no hypothesis. -/
theorem shareScale_keptShares_add_tailShare (m : ∀ R, G.Production R → ℝ≥0∞)
    (A : ∀ R, Set (G.Production R)) (R : V) :
    G.shareScale (G.keptShares m A) R + G.tailShare m A R = G.shareScale m R := by
  simp only [shareScale_apply, keptShares_apply, tailShare]
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun p => congrFun (Set.indicator_self_add_compl (A R) (m R)) p

/-! ### Below the least fixed point, increasing, converging -/

/-- **The lower end is at most the least fixed point** wherever the tail stop's charge is at most
the charge of every dropped production: `g(R) ≤ γ(p)` for `p ∉ A(R)` gives `L_A ≤ Γ̄_m`; no other
hypothesis. -/
theorem ruleCutLowerEnd_le_chargedLfp {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {A : ∀ R, Set (G.Production R)} {g : V → ℝ≥0}
    (hg : ∀ R p, p ∉ A R → g R ≤ γ R p) :
    G.ruleCutLowerEnd γ m A g ≤ G.chargedLfp γ m := by
  refine chargedLfp_le_of_isSupersolution fun R => ?_
  rw [withTailStop_chargedPhiAtShares_apply]
  conv_rhs => rw [← chargedPhiAtShares_chargedLfp γ m, chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr ?_
  have hsplit : ∀ p, m R p / G.prodCharge γ (G.chargedLfp γ m) p =
      G.keptShares m A R p / G.prodCharge γ (G.chargedLfp γ m) p +
        (A R)ᶜ.indicator (m R) p / G.prodCharge γ (G.chargedLfp γ m) p := by
    intro p
    rw [← ENNReal.add_div, keptShares_apply]
    exact congrArg (· / _) (congrFun (Set.indicator_self_add_compl (A R) (m R)) p).symm
  rw [tsum_congr hsplit, ENNReal.tsum_add]
  gcongr
  rw [tailShare, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p ∈ A R
  · simp [hp]
  · rw [Set.indicator_of_mem (Set.mem_compl hp), ← div_eq_mul_inv]
    exact ENNReal.div_le_div_left ((ENNReal.coe_le_coe.mpr (hg R p hp)).trans
      (le_prodCharge γ _ p)) _

/-- **The lower end grows with the kept sets and the tail stop's charges**: for `A ⊆ A'` and `g ≤
g'`, with `g` at most the charge of every production outside `A`, `L_{A,g} ≤ L_{A',g'}`. -/
theorem ruleCutLowerEnd_mono {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {A A' : ∀ R, Set (G.Production R)} {g g' : V → ℝ≥0}
    (hAA' : ∀ R, A R ⊆ A' R) (hgg' : g ≤ g') (hg : ∀ R p, p ∉ A R → g R ≤ γ R p) :
    G.ruleCutLowerEnd γ m A g ≤ G.ruleCutLowerEnd γ m A' g' := by
  refine OrderHom.lfp.monotone fun x R => ?_
  rw [← inv_inv (G.withTailStop.chargedPhiAtShares _ _ x R),
    ← inv_inv (G.withTailStop.chargedPhiAtShares _ (G.tailStopShares m A') x R),
    inv_withTailStop_chargedPhiAtShares_apply, inv_withTailStop_chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p => ?_)
  simp only [keptShares_apply]
  by_cases hp : p ∈ A R
  · simp [hp, hAA' R hp]
  · have hγ : (g R : ℝ≥0∞) ≤ G.prodCharge γ x p :=
      (ENNReal.coe_le_coe.mpr (hg R p hp)).trans (le_prodCharge γ _ p)
    by_cases hp' : p ∈ A' R
    · simpa [hp, hp'] using ENNReal.div_le_div_left hγ (m R p)
    · simpa [hp, hp'] using ENNReal.div_le_div_left (ENNReal.coe_le_coe.mpr (hgg' R)) (m R p)

/-- **The lower end increases** along an increasing family of kept sets and nondecreasing tail
stop's charges, each at most the charge of every production its kept set drops. -/
theorem monotone_ruleCutLowerEnd {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) {g : ℕ → V → ℝ≥0} (hgm : Monotone g)
    (hg : ∀ N R p, p ∉ A N R → g N R ≤ γ R p) :
    Monotone fun N => G.ruleCutLowerEnd γ m (A N) (g N) :=
  fun _ _ hNN' => ruleCutLowerEnd_mono (hA _ _ hNN') (hgm hNN') (hg _)

/-- **The lower end converges to the least fixed point**: on every countable skeleton, at shares of
finite share scale at every rule under the positive rule floor (RF), along an increasing family of
kept sets exhausting every rule's productions, with the tail stop's charges nondecreasing in `N`,
positive at `N = 0` and at most the charge of every dropped production, the lower ends converge to
`Γ̄_m` at every rule. -/
theorem tendsto_ruleCutLowerEnd {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≠ ⊤)
    (hRF : G.HasPositiveRuleFloor γ m) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R)
    {g : ℕ → V → ℝ≥0} (hgm : Monotone g) (hg0 : ∀ R, 0 < g 0 R)
    (hg : ∀ N R p, p ∉ A N R → g N R ≤ γ R p) (R : V) :
    Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) (g N) R) atTop (𝓝 (G.chargedLfp γ m R)) := by
  set L := fun N => G.ruleCutLowerEnd γ m (A N) (g N) with hLdef
  have hmono : Monotone L := monotone_ruleCutLowerEnd hA hgm hg
  have hle : ∀ N, L N ≤ G.chargedLfp γ m := fun N => ruleCutLowerEnd_le_chargedLfp (hg N)
  set Ls := ⨆ N, L N with hLs
  have hconv : ∀ S, Tendsto (fun N => L N S) atTop (𝓝 (Ls S)) := fun S => by
    rw [hLs, iSup_apply]
    exact tendsto_atTop_iSup fun _ _ h => hmono h S
  -- the increasing limit is a fixed point of `Φ_m`
  have hfix : G.chargedPhiAtShares γ m Ls = Ls := by
    funext S
    have hinv : Tendsto (fun N => (L N S)⁻¹) atTop (𝓝 (Ls S)⁻¹) := tendsto_inv_iff.2 (hconv S)
    have heq : ∀ N, (L N S)⁻¹ = ∑' p, (G.keptShares m (A N) S p / G.prodCharge γ (L N) p +
        (A N S)ᶜ.indicator (m S) p / g N S) := by
      intro N
      rw [← inv_withTailStop_chargedPhiAtShares_apply]
      congr 1
      exact (congrFun (chargedPhiAtShares_chargedLfp _ _) S).symm
    have hg0' : ((g 0 S : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hg0 S).ne'
    have hser : Tendsto (fun N => (L N S)⁻¹) atTop
        (𝓝 (∑' p, m S p / G.prodCharge γ Ls p)) := by
      simp only [heq]
      refine ENNReal.tendsto_tsum_of_dominated_convergence
        (b := fun p => m S p / γ S p + m S p / g 0 S) ?_ ?_ ?_
      · rw [ENNReal.tsum_add]
        refine ENNReal.add_ne_top.2 ⟨hRF S, ?_⟩
        simp only [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_ne_top (hms S) (ENNReal.inv_ne_top.2 hg0')
      · refine Eventually.of_forall fun N p => add_le_add ?_ ?_
        · exact ENNReal.div_le_div (keptShares_le _ _ _ _) (le_prodCharge γ _ p)
        · exact ENNReal.div_le_div (Set.indicator_le_self _ _ _)
            (ENNReal.coe_le_coe.mpr (hgm (Nat.zero_le N) S))
      · intro p
        obtain ⟨Np, hNp⟩ := hex S p
        have hmp : m S p ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top (hms S) p
        have hlim : Tendsto (fun N => m S p / G.prodCharge γ (L N) p) atTop
            (𝓝 (m S p / G.prodCharge γ Ls p)) := by
          simp only [div_eq_mul_inv]
          exact ENNReal.Tendsto.const_mul (tendsto_inv_iff.2 (tendsto_prodCharge γ hconv p))
            (Or.inr hmp)
        refine hlim.congr' ((eventually_ge_atTop Np).mono fun N hN => ?_)
        have hpN : p ∈ A N S := hA Np N hN S hNp
        simp [keptShares_apply, hpN]
    have h := tendsto_nhds_unique hinv hser
    rw [chargedPhiAtShares_apply, ← h, inv_inv]
  have hLsle : Ls ≤ G.chargedLfp γ m := iSup_le hle
  have hge : G.chargedLfp γ m ≤ Ls := chargedLfp_le_of_isSupersolution hfix.le
  rw [← le_antisymm hLsle hge]
  exact hconv R

/-- **The lower end at one tail stop's charge at most every charge of its rule**: on every countable
skeleton, at shares of finite share scale at every rule, with `0 < g(R) ≤ γ(p)` for every production
`p` of every rule `R`, along an increasing family of kept sets exhausting every rule's productions,
the lower ends increase, are at most `Γ̄_m` and converge to it at every rule. -/
theorem monotone_tendsto_ruleCutLowerEnd {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hms : ∀ R, G.shareScale m R ≠ ⊤)
    {g : V → ℝ≥0} (hg0 : ∀ R, 0 < g R) (hg : ∀ R p, g R ≤ γ R p)
    {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) :
    (Monotone fun N => G.ruleCutLowerEnd γ m (A N) g) ∧
      (∀ N, G.ruleCutLowerEnd γ m (A N) g ≤ G.chargedLfp γ m) ∧
      ∀ R, Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) g R) atTop
        (𝓝 (G.chargedLfp γ m R)) := by
  have hRF : G.HasPositiveRuleFloor γ m :=
    HasPerRuleChargeFloor.hasPositiveRuleFloor (fun R => ⟨g R, hg0 R, hg R⟩) hms
  refine ⟨monotone_ruleCutLowerEnd (g := fun _ => g) hA monotone_const fun _ R p _ => hg R p,
    fun _ => ruleCutLowerEnd_le_chargedLfp fun R p _ => hg R p, fun R => ?_⟩
  exact tendsto_ruleCutLowerEnd (g := fun _ => g) hms hRF hA hex monotone_const hg0
    (fun _ R p _ => hg R p) R

/-! ### A witness: the lower end without the positive rule floor (RF) -/

/-- **The positive rule floor (RF) cannot be dropped from the convergence of the lower end**: on a
productive countable skeleton at a positive charge and a share profile, with an increasing
exhausting family of kept sets and the tail stop's charges nondecreasing in `N`, positive at `N = 0`
and at most the charge of every dropped production, but without (RF) at one rule, the lower ends at
that rule stay `0` while the least fixed point there is at least `1`. The rules are `none` and `some
k`; `none` has the productions `k ↦ some k` of charge and share `2^{-(k+1)}`, every `some k` has
terminal productions of charge one, kept from `N > k` on, with the tail stop's charge `2^{-(k+1)}`.
-/
theorem exists_not_tendsto_ruleCutLowerEnd :
    ∃ (G : CountableSkeleton.{0, 0} (Option ℕ)) (γ : ∀ R, G.Production R → ℝ≥0)
      (m : ∀ R, G.Production R → ℝ≥0∞) (A : ℕ → ∀ R, Set (G.Production R))
      (g : ℕ → Option ℕ → ℝ≥0),
      G.Productive ∧ (∀ R p, 0 < γ R p) ∧ G.IsShareProfile m ∧ ¬ G.HasPositiveRuleFloor γ m ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      Monotone g ∧ (∀ R, 0 < g 0 R) ∧ (∀ N R p, p ∉ A N R → g N R ≤ γ R p) ∧
      (∀ N, G.ruleCutLowerEnd γ m (A N) (g N) none = 0) ∧ 1 ≤ G.chargedLfp γ m none ∧
      ¬ Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) (g N) none) atTop
        (𝓝 (G.chargedLfp γ m none)) := by
  let H : CountableSkeleton (Option ℕ) :=
    { Production := fun _ => ℕ
      countable := fun _ => inferInstance
      nonempty := fun _ => inferInstance
      mult := fun o k => o.elim (Finsupp.single (some k) 1) fun _ => 0 }
  let γ : ∀ R, H.Production R → ℝ≥0 := fun o k => o.elim (2⁻¹ ^ (k + 1)) fun _ => 1
  let m : ∀ R, H.Production R → ℝ≥0∞ := fun _ k => 2⁻¹ ^ (k + 1)
  let A : ℕ → ∀ R, Set (H.Production R) := fun N o => o.elim Set.univ fun j => {_k | j < N}
  let g : ℕ → Option ℕ → ℝ≥0 := fun _ o => o.elim 1 fun j => 2⁻¹ ^ (j + 1)
  have hgeo : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hpos : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ 0 := fun k => by simp
  have hfin : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := fun k => by simp
  have hpcN : ∀ (x : Option ℕ → ℝ≥0∞) (k : ℕ),
      H.prodCharge γ x (R := none) k = 2⁻¹ ^ (k + 1) + x (some k) := fun x k => by
    simp [prodCharge, H, γ, ← ENNReal.inv_pow]
  have hpcS : ∀ (x : Option ℕ → ℝ≥0∞) (j k : ℕ), H.prodCharge γ x (R := some j) k = 1 :=
    fun x j k => by simp [prodCharge, H, γ]
  -- the lower end vanishes at the rule `none`
  have hL0 : ∀ N, H.ruleCutLowerEnd γ m (A N) (g N) none = 0 := by
    intro N
    let y : Option ℕ → ℝ≥0∞ := fun o => o.elim 0 fun k => if k < N then 1 else 2⁻¹ ^ (k + 1)
    have hy : H.ruleCutLowerEnd γ m (A N) (g N) ≤ y := by
      refine chargedLfp_le_of_isSupersolution fun o => ?_
      rw [← inv_inv (H.withTailStop.chargedPhiAtShares _ _ y o),
        inv_withTailStop_chargedPhiAtShares_apply]
      cases o with
      | none =>
        suffices h : ∑' p, (H.keptShares m (A N) none p / H.prodCharge γ y p +
            (A N none)ᶜ.indicator (m none) p / g N none) = ⊤ by
          rw [h, ENNReal.inv_top]
          exact zero_le
        refine top_unique ?_
        calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, (2⁻¹ : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero
              (by simp)).symm
          _ ≤ ∑' k : ℕ, (H.keptShares m (A N) none (k + N) / H.prodCharge γ y (k + N) +
              (A N none)ᶜ.indicator (m none) (k + N) / g N none) := by
            refine ENNReal.tsum_le_tsum fun k => le_add_right ?_
            rw [hpcN]
            simp only [keptShares_apply, A, Option.elim, Set.indicator_univ, m, y,
              show ¬ (k + N < N) by omega, if_false]
            rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
          _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) _
      | some k =>
        by_cases hk : k < N
        · have hyk : y (some k) = 1 := by simp [y, hk]
          have hS : ∑' p, (H.keptShares m (A N) (some k) p / H.prodCharge γ y p) = 1 := by
            simp only [hpcS, div_one, keptShares_apply, A, Option.elim, hk, Set.ofPred_true,
              Set.indicator_univ, m]
            exact hgeo
          rw [hyk, ENNReal.inv_le_one, ENNReal.tsum_add, hS]
          exact le_self_add
        · have hyk : y (some k) = 2⁻¹ ^ (k + 1) := by simp [y, hk]
          have hT : ∑' p, (A N (some k))ᶜ.indicator (m (some k)) p / g N (some k) =
              (2⁻¹ ^ (k + 1))⁻¹ := by
            simp only [A, Option.elim, hk, Set.ofPred_false, Set.compl_empty, Set.indicator_univ,
              m, g, div_eq_mul_inv]
            rw [ENNReal.tsum_mul_right, hgeo, one_mul]
            push_cast
            rfl
          rw [hyk, ENNReal.inv_le_iff_inv_le, ENNReal.tsum_add, hT]
          exact le_add_left le_rfl
    exact le_antisymm ((hy none).trans_eq rfl) zero_le
  have hΓS : ∀ k, H.chargedLfp γ m (some k) = 1 := fun k => by
    have h := congrFun (chargedPhiAtShares_chargedLfp γ m) (some k)
    rw [chargedPhiAtShares_apply] at h
    simp only [hpcS, div_one, m] at h
    rw [hgeo, inv_one] at h
    exact h.symm
  have hΓ1 : 1 ≤ H.chargedLfp γ m none := by
    conv_rhs => rw [← chargedPhiAtShares_chargedLfp γ m]
    rw [chargedPhiAtShares_apply, ENNReal.one_le_inv]
    simp only [hpcN, hΓS]
    calc ∑' k : ℕ, m none k / (2⁻¹ ^ (k + 1) + 1) ≤ ∑' k : ℕ, m none k :=
          ENNReal.tsum_le_tsum fun k =>
            ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' le_add_self)
      _ = 1 := hgeo
  have hSprod : ∀ j, H.IsProductive (some j) := fun j =>
    .step (R := some j) (0 : ℕ) fun S h => by simp [H] at h
  refine ⟨H, γ, m, A, g, fun o => ?_, fun o p => ?_,
    ⟨fun _ p => ⟨pos_iff_ne_zero.2 (hpos p), hfin p⟩, fun _ => hgeo⟩, fun hRF => ?_,
    fun N N' hNN' o => ?_, fun o p => ?_, fun _ _ _ => le_rfl, fun o => ?_,
    fun N o p hp => ?_, hL0, hΓ1, fun h => ?_⟩
  · cases o with
    | none =>
      refine .step (R := none) (0 : ℕ) fun S h => ?_
      cases S with
      | none => simp [H] at h
      | some j => exact hSprod j
    | some j => exact hSprod j
  · cases o with
    | none => exact pow_pos (by norm_num) _
    | some _ => simp [γ]
  · refine hRF none (top_unique ?_)
    have h1 : ∀ k, m none k / (γ none k : ℝ≥0∞) = 1 := fun k => by
      simp only [m, γ, Option.elim]
      rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
      exact ENNReal.div_self (hpos k) (hfin k)
    rw [tsum_congr h1, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  · cases o with
    | none => exact subset_rfl
    | some j =>
      intro p hp
      simp only [A, Option.elim, Set.mem_ofPred_eq] at hp ⊢
      omega
  · cases o with
    | none => exact ⟨0, Set.mem_univ _⟩
    | some j => exact ⟨j + 1, by simp [A]⟩
  · cases o <;> simp [g]
  · cases o with
    | none => exact absurd (Set.mem_univ p) hp
    | some j =>
      simp only [g, γ, Option.elim]
      exact pow_le_one₀ (by simp) (by norm_num)
  · have h0 : Tendsto (fun N => H.ruleCutLowerEnd γ m (A N) (g N) none) atTop (𝓝 0) := by
      simp only [hL0]
      exact tendsto_const_nhds
    have := tendsto_nhds_unique h h0
    rw [this] at hΓ1
    exact absurd hΓ1 (by simp)

/-- **A finite share scale cannot be dropped from the convergence of the lower end**: on a
productive countable skeleton under a charge floor, at unnormalised shares of share scale `⊤` with
the positive rule floor (RF), along an increasing exhausting family of kept sets, with the tail
stop's charges nondecreasing in `N`, positive at `N = 0` and at most the charge of every
production, the lower ends stay `0` while the least fixed point is `1/2`. One rule with terminal
productions `k : ℕ` of charge `2^k` and share one, the kept sets the first `N` productions and the
tail stop's charge one: the tail share is `⊤` at every `N`. -/
theorem exists_not_tendsto_ruleCutLowerEnd_of_shareScale_eq_top :
    ∃ (G : CountableSkeleton.{0, 0} Unit) (γ : ∀ R, G.Production R → ℝ≥0)
      (m : ∀ R, G.Production R → ℝ≥0∞) (A : ℕ → ∀ R, Set (G.Production R))
      (g : ℕ → Unit → ℝ≥0),
      G.Productive ∧ G.HasChargeFloor γ ∧ G.IsUnnormalizedShares m ∧
      (∀ R, G.shareScale m R = ⊤) ∧ G.HasPositiveRuleFloor γ m ∧
      (∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) ∧ (∀ R p, ∃ N, p ∈ A N R) ∧
      Monotone g ∧ (∀ R, 0 < g 0 R) ∧ (∀ N R p, g N R ≤ γ R p) ∧
      (∀ N, G.ruleCutLowerEnd γ m (A N) (g N) () = 0) ∧ G.chargedLfp γ m () = 2⁻¹ ∧
      ¬ Tendsto (fun N => G.ruleCutLowerEnd γ m (A N) (g N) ()) atTop
        (𝓝 (G.chargedLfp γ m ())) := by
  let H : CountableSkeleton Unit :=
    { Production := fun _ => ℕ
      countable := fun _ => inferInstance
      nonempty := fun _ => inferInstance
      mult := fun _ _ => 0 }
  let γ : ∀ R, H.Production R → ℝ≥0 := fun _ k => 2 ^ k
  let m : ∀ R, H.Production R → ℝ≥0∞ := fun _ _ => 1
  let A : ℕ → ∀ R, Set (H.Production R) := fun N _ => {k | k < N}
  let g : ℕ → Unit → ℝ≥0 := fun _ _ => 1
  have hpc : ∀ (x : Unit → ℝ≥0∞) (k : ℕ), H.prodCharge γ x (R := ()) k = 2 ^ k :=
    fun x k => by simp [prodCharge, H, γ]
  -- the series of the shares over the charges is `2`
  have hser : ∑' k : ℕ, m () k / (2 : ℝ≥0∞) ^ k = 2 := by
    have h : ∀ k : ℕ, m () k / (2 : ℝ≥0∞) ^ k = 2⁻¹ ^ k := fun k => by
      simp only [m, one_div, ENNReal.inv_pow]
    rw [tsum_congr h, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  -- the tail share is `⊤` at every kept set
  have htail : ∀ N, H.tailShare m (A N) () = ⊤ := fun N => by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' k : ℕ, (A N ())ᶜ.indicator (m ()) (k + N) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [Set.indicator_of_mem (show k + N ∉ A N () from fun h => by
            have h' : k + N < N := h
            omega)]
      _ ≤ H.tailShare m (A N) () :=
          ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) _
  have hL0 : ∀ N, H.ruleCutLowerEnd γ m (A N) (g N) () = 0 := by
    intro N
    refine le_antisymm ((chargedLfp_le_of_isSupersolution (y := 0) fun R => ?_) ()) zero_le
    rw [withTailStop_chargedPhiAtShares_apply, htail]
    simp [g]
  have hΓ : H.chargedLfp γ m () = 2⁻¹ := by
    have hconst : ∀ x, H.chargedPhiAtShares γ m x = H.chargedPhiAtShares γ m 0 := fun x => by
      funext R
      simp only [chargedPhiAtShares_apply, hpc]
    rw [le_antisymm (chargedLfp_le_of_isSupersolution (hconst _).le)
      (chargedPhiAtShares_zero_le_chargedLfp γ m), chargedPhiAtShares_apply]
    simp only [hpc]
    rw [hser]
  refine ⟨H, γ, m, A, g, fun R => .step (R := R) (0 : ℕ) fun S h => by simp [H] at h,
    ⟨1, one_pos, fun _ k => one_le_pow₀ (by norm_num)⟩, fun _ _ => ⟨by simp [m], by simp [m]⟩,
    fun R => ?_, fun R => by
      have hcoe : ∀ k : ℕ, ((γ () k : ℝ≥0) : ℝ≥0∞) = 2 ^ k := fun k => by
        rw [show γ () k = (2 : ℝ≥0) ^ k from rfl, ENNReal.coe_pow, ENNReal.coe_ofNat]
      change ∑' k : ℕ, m () k / (γ () k : ℝ≥0∞) ≠ ⊤
      simp only [hcoe]
      rw [hser]
      exact ENNReal.ofNat_ne_top,
    fun N N' hNN' R k hk => lt_of_lt_of_le hk hNN', fun R k => ⟨k + 1, by simp [A]⟩,
    fun _ _ _ => le_rfl, fun _ => one_pos, fun N R k => one_le_pow₀ (by norm_num), hL0, hΓ,
    fun h => ?_⟩
  · rw [shareScale_apply]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · have h0 : Tendsto (fun N => H.ruleCutLowerEnd γ m (A N) (g N) ()) atTop (𝓝 0) := by
      simp only [hL0]
      exact tendsto_const_nhds
    have := tendsto_nhds_unique h h0
    rw [hΓ] at this
    exact absurd this (by simp)

/-- **The share scale of the tail stop shares is the share scale**: the kept shares and the tail
share at a rule add up to `ms(R)`; no hypothesis. -/
theorem shareScale_withTailStop_tailStopShares (m : ∀ R, G.Production R → ℝ≥0∞)
    (A : ∀ R, Set (G.Production R)) (R : V) :
    G.withTailStop.shareScale (G.tailStopShares m A) R = G.shareScale m R := by
  rw [shareScale_apply]
  refine (ENNReal.tsum_option (α := G.Production R) _).trans ?_
  rw [← shareScale_keptShares_add_tailShare m A R, add_comm]
  rfl

/-- **The operator with a tail stop lies above the tail stop's charge**: at shares of share scale at
most one at the rule `R`, with `g(R) ≤ γ(p)` for every production `p` of `R`, `g(R) ≤ Φ^{low}(x)(R)`
at every vector. -/
theorem le_withTailStop_chargedPhiAtShares {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {A : ∀ R, Set (G.Production R)} {g : V → ℝ≥0} {R : V}
    (hms : G.shareScale m R ≤ 1) (hg : ∀ p, g R ≤ γ R p) (x : V → ℝ≥0∞) :
    (g R : ℝ≥0∞) ≤
      G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m A) x R := by
  refine le_chargedPhiAtShares_of_forall_le _
    ((shareScale_withTailStop_tailStopShares m A R).trans_le hms) fun o => ?_
  refine le_trans ?_ (le_prodCharge _ x o)
  cases o with
  | none => exact le_rfl
  | some p => exact ENNReal.coe_le_coe.mpr (hg p)

/-- **The operator with a tail stop grows with the kept sets and the tail stop's charges**: for `A ⊆
A'` and `g ≤ g'`, with `g` at most the charge of every production outside `A`, the operator at `(A,
g)` is at most the operator at `(A', g')` at every vector. -/
theorem withTailStop_chargedPhiAtShares_mono {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {A A' : ∀ R, Set (G.Production R)} {g g' : V → ℝ≥0}
    (hAA' : ∀ R, A R ⊆ A' R) (hgg' : g ≤ g') (hg : ∀ R p, p ∉ A R → g R ≤ γ R p)
    (x : V → ℝ≥0∞) :
    G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g) (G.tailStopShares m A) x ≤
      G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g') (G.tailStopShares m A') x := by
  intro R
  rw [← inv_inv (G.withTailStop.chargedPhiAtShares _ _ x R),
    ← inv_inv (G.withTailStop.chargedPhiAtShares _ (G.tailStopShares m A') x R),
    inv_withTailStop_chargedPhiAtShares_apply, inv_withTailStop_chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p => ?_)
  simp only [keptShares_apply]
  by_cases hp : p ∈ A R
  · simp [hp, hAA' R hp]
  · have hγ : (g R : ℝ≥0∞) ≤ G.prodCharge γ x p :=
      (ENNReal.coe_le_coe.mpr (hg R p hp)).trans (le_prodCharge γ _ p)
    by_cases hp' : p ∈ A' R
    · simpa [hp, hp'] using ENNReal.div_le_div_left hγ (m R p)
    · simpa [hp, hp'] using ENNReal.div_le_div_left (ENNReal.coe_le_coe.mpr (hgg' R)) (m R p)

/-- **The operator with a tail stop at the full kept sets is the charged operator**: with every
production kept, the tail share is zero and `Φ^{low} = Φ_m` at every vector, whatever the tail
stop's charge. -/
theorem withTailStop_chargedPhiAtShares_univ (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (g : V → ℝ≥0) (x : V → ℝ≥0∞) :
    G.withTailStop.chargedPhiAtShares (G.tailStopCharge γ g)
        (G.tailStopShares m fun _ => Set.univ) x = G.chargedPhiAtShares γ m x := by
  funext R
  rw [withTailStop_chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  simp [tailShare, keptShares_apply]

end CountableSkeleton

end PricedGrammars

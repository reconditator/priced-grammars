/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.BottleneckCharge
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Census.ChargeCensusWall
import PricedGrammars.DerivationLaw.Census.CheapestDerivations

/-!
# Bottleneck bounds: the min–max iteration, the solved charge, steep charges, maximum entropy

For a real table `γ` on the productions, the bottleneck charge `bt_γ(R)` is the least dearest step
`min_τ max_{u ∈ τ} γ(p_u)` of a derivation from `R` (`Skeleton.bottleneckCharge`). This file proves
that the min–max system it solves is reached by iteration from `⊤` within `|V|` rounds, that, on a
productive skeleton, the bottleneck charge brackets the solved charge of every priced grammar up to
a factor that reads the skeleton and the shares only, and draws two consequences for steep charges
`e^{θa}`; it also shows that the maximum-entropy rows at a positive charge on a productive skeleton
concentrate on the cheapest productions.

## Main definitions

* `Skeleton.bottleneckStep` — the min–max step
  `y ↦ (T ↦ min_{p ∈ out(T)} max(γ(p), max_{S ∈ dest(p)} y(S)))` on `V → EReal`.

## Main results

* `Skeleton.tendsto_iterate_bottleneckStep` — on a skeleton, at every real table,
  the iterates of the min–max step from `⊤` converge to `bt_γ`; by
  `Skeleton.iterate_bottleneckStep_eq` they equal it from the `|V|`-th iterate on.
* `Skeleton.exists_height_le_card_dearestStep_eq` — on a skeleton, at a rule with
  `bt_γ(R) < ⊤`, a derivation of height at most `|V|` has dearest step `bt_γ(R)`.
* `Skeleton.PricedGrammar.bottleneckCharge_le_solvedCharge` — at every priced grammar on a
  skeleton, `bt_γ(R) ≤ Γ̄(R)`.
* `Skeleton.PricedGrammar.solvedCharge_le_mul_bottleneckCharge` — at every priced grammar on a
  productive skeleton,
  `Γ̄(R) ≤ (max_{R′} n_{R′} / min_p m_p)^{|V|}·N_G·bt_γ(R)` (`N_G = Skeleton.shallowNodeBound`).
* `Skeleton.PricedGrammar.output_le_bottleneckCharge_div` — under the same hypotheses,
  `P(p|R) ≤ (m_p/n_R)·(max_{R′} n_{R′} / min_{p′} m_{p′})^{|V|}·N_G·bt_γ(R)/bt_γ(p)`.
* `Skeleton.bottleneckCharge_comp_of_monotone` — a monotone transform of the table moves a real
  bottleneck charge by the same transform.
* `Skeleton.tendsto_log_chargedLfp_div` and `Skeleton.tendsto_chart_exp_atTop_zero` —
  on a productive skeleton, at real exponents `a` and a share vector `m`:
  `θ⁻¹·ln Γ̄_{e^{θa},m}(R) → bt_a(R)`, and `P_{e^{θa},m}(p|R) → 0` at every production with
  `bt_a(p) > bt_a(R)`, as `θ → ∞`.
* `Skeleton.exists_isCheapestProduction` — at a positive charge on a productive skeleton,
  every rule has a cheapest production.
* `Skeleton.tendsto_maxEntropyRows_atTop_zero` — at a positive charge on a productive skeleton,
  the maximum-entropy row `Q_θ(p|R) → 0` as `θ → ∞` at every production that is not cheapest.

## Modeling decisions

* **Values in `EReal`.** The min–max step and its iterates live in `V → EReal`, the iteration
  starting at the constant `⊤`; the bottleneck charge is real on a productive skeleton
  (`Skeleton.exists_bottleneckCharge_eq_coe`), and the real readings `EReal.toReal` used in
  the row bound are exact there.
* **The factor** `(max_{R′} n_{R′} / min_p m_p)^{|V|}·N_G` is written with `⨆` over the rules and
  `⨅` over all productions `⟨T, q⟩`, both in `ℝ`; at a rule of a skeleton both
  indices are nonempty and finite, and the factor is at least `1`
  (`Skeleton.PricedGrammar.one_le_iSup_n_div_iInf_shares`). It reads no charge.
* **Steep charges** are the charges `T q ↦ e^{θ·a(T, q)}`; at every `θ` they form, with a share
  vector `m`, a priced grammar whose solved charges are `Skeleton.chargedLfp`
  (`Skeleton.exists_pricedGrammar_exp`), and its output is `Skeleton.chart`. The exponents `a` are
  any real table.
* **Maximum-entropy rows** are `Skeleton.maxEntropyRows`, the rows of the named law of the
  weights `e^{−θγ}`; their junk value where the census is infinite plays no role, since the
  statement is about large `θ`, where every census is finite at a positive charge.

## Scope

The solved-charge bounds and the row bound assume a productive skeleton; the upper factor is not
claimed to be sharp. The steep-charge statements are limits as `θ → ∞`; the row statement covers
only productions with `bt_a(p) > bt_a(R)`, and nothing is claimed at ties. The maximum-entropy
statement assumes a positive charge and covers only the productions that are not cheapest; the limit
of the rows of the cheapest productions is not stated. No rate is stated.

## Tags

bottleneck charge, minimax, solved charge, steep charge, maximum entropy, cheapest derivation
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The min–max step and its iteration from `⊤` -/

/-- **The min–max step** at a real table `γ`:
`y ↦ (T ↦ min_{p ∈ out(T)} max(γ(p), max_{S ∈ dest(p)} y(S)))` on `V → EReal`, the map whose
fixed points are the solutions of the min–max system. -/
noncomputable def bottleneckStep (γ : G.ProdFun) (y : V → EReal) (T : V) : EReal :=
  ⨅ p : G.Production T, (γ T p : EReal) ⊔ ⨆ S, ⨆ (_ : G.mult T p S ≠ 0), y S

/-- The min–max step is monotone. -/
lemma monotone_bottleneckStep (γ : G.ProdFun) : Monotone (G.bottleneckStep γ) :=
  fun _ _ h _ => iInf_mono fun _ => sup_le_sup_left (iSup₂_mono fun S _ => h S) _

/-- On a skeleton the bottleneck charge is a fixed point of the min–max step. -/
lemma bottleneckStep_bottleneckCharge (γ : G.ProdFun) :
    G.bottleneckStep γ (G.bottleneckCharge γ) = G.bottleneckCharge γ :=
  funext fun R => ((isGreatest_bottleneckCharge γ).1 R).symm

/-- The min–max step at a rule lies below a finite level `t` exactly when some production has
value at most `t` and all its references lie at most `t`. -/
lemma bottleneckStep_le_iff (γ : G.ProdFun) (y : V → EReal) (T : V) {t : EReal} (ht : t ≠ ⊤) :
    G.bottleneckStep γ y T ≤ t ↔
      ∃ p : G.Production T, (γ T p : EReal) ≤ t ∧ ∀ S, G.mult T p S ≠ 0 → y S ≤ t := by
  constructor
  · intro h
    rw [bottleneckStep, ← Finset.inf_univ_eq_iInf, Finset.inf_le_iff (lt_top_iff_ne_top.2 ht)]
      at h
    obtain ⟨p, -, hp⟩ := h
    rw [sup_le_iff, iSup₂_le_iff] at hp
    exact ⟨p, hp⟩
  · rintro ⟨p, hp, hS⟩
    exact iInf_le_of_le p (sup_le hp (iSup₂_le hS))

/-- On a skeleton the bottleneck charge lies below every iterate of the min–max step
from `⊤`. -/
lemma bottleneckCharge_le_iterate (γ : G.ProdFun) (k : ℕ) :
    G.bottleneckCharge γ ≤ (G.bottleneckStep γ)^[k] ⊤ := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← bottleneckStep_bottleneckCharge γ]
    exact monotone_bottleneckStep γ ih

/-- The iterates of the min–max step from `⊤` decrease. -/
lemma antitone_iterate_bottleneckStep (γ : G.ProdFun) :
    Antitone fun k : ℕ => (G.bottleneckStep γ)^[k] ⊤ :=
  (monotone_bottleneckStep γ).antitone_iterate_of_map_le le_top

/-- On a skeleton, the `k`-th iterate of the min–max step from `⊤` lies below the
dearest step of every derivation of height at most `k`. -/
lemma iterate_bottleneckStep_le_dearestStep (γ : G.ProdFun) {R : V}
    (τ : G.Derivation R) {k : ℕ} (hk : DerivationLaw.height τ ≤ k) :
    (G.bottleneckStep γ)^[k] ⊤ R ≤ τ.dearestStep γ := by
  induction τ generalizing k with
  | @node R p ch ih =>
    cases k with
    | zero => exact absurd hk (DerivationLaw.height_node_ne_zero p ch)
    | succ k =>
      have hch := (DerivationLaw.height_node_le_succ p ch k).1 hk
      rw [Function.iterate_succ_apply', Derivation.dearestStep_node]
      refine iInf_le_of_le p (sup_le_sup_left (iSup₂_le fun S hS => ?_) _)
      have i : Fin (G.mult R p S) := ⟨0, Nat.pos_of_ne_zero hS⟩
      exact (ih S i (hch ⟨S, i⟩)).trans
        (Finset.le_sup (f := fun c : Σ S : V, Fin (G.mult R p S) => (ch c.1 c.2).dearestStep γ)
          (Finset.mem_univ ⟨S, i⟩))

/-- A finite value of the `k`-th iterate of the min–max step from `⊤` is reached by a derivation
of height at most `k`. -/
lemma exists_dearestStep_le_iterate_bottleneckStep (γ : G.ProdFun) (k : ℕ) {R : V}
    (h : (G.bottleneckStep γ)^[k] ⊤ R ≠ ⊤) :
    ∃ τ : G.Derivation R, DerivationLaw.height τ ≤ k ∧
      τ.dearestStep γ ≤ (G.bottleneckStep γ)^[k] ⊤ R := by
  induction k generalizing R with
  | zero => exact absurd rfl h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    obtain ⟨p, hp, hS⟩ := (bottleneckStep_le_iff γ _ R h).1 le_rfl
    have hex : ∀ S, G.mult R p S ≠ 0 → ∃ σ : G.Derivation S, DerivationLaw.height σ ≤ k ∧
        σ.dearestStep γ ≤ (G.bottleneckStep γ)^[k] ⊤ S := fun S hm =>
      ih (ne_top_of_le_ne_top h (hS S hm))
    choose σ hσ using hex
    refine ⟨Derivation.node p fun S i => σ S (Nat.pos_iff_ne_zero.1 i.pos), ?_, ?_⟩
    · exact (DerivationLaw.height_node_le_succ _ _ k).2 fun c => (hσ c.1 _).1
    · rw [Derivation.dearestStep_node]
      exact sup_le hp (Finset.sup_le fun c _ =>
        (hσ c.1 _).2.trans (hS c.1 (Nat.pos_iff_ne_zero.1 c.2.pos)))

open Classical in
/-- **The iteration settles within `|V|` rounds.** On a skeleton, the `|V|`-th
iterate of the min–max step from `⊤` lies below the bottleneck charge. -/
lemma iterate_card_bottleneckStep_le (γ : G.ProdFun) (R : V) :
    (G.bottleneckStep γ)^[Fintype.card V] ⊤ R ≤ G.bottleneckCharge γ R := by
  set t := G.bottleneckCharge γ R
  by_cases ht : t = ⊤
  · rw [ht]; exact le_top
  set F := G.bottleneckStep γ
  let D : ℕ → Finset V := fun k => Finset.univ.filter fun S => F^[k] ⊤ S ≤ t
  have hD : ∀ k S, S ∈ D k ↔ F^[k] ⊤ S ≤ t := fun k S => by simp [D]
  have hsucc : ∀ k S, S ∈ D (k + 1) ↔ ∃ p : G.Production S, (γ S p : EReal) ≤ t ∧
      ∀ S', G.mult S p S' ≠ 0 → S' ∈ D k := by
    intro k S
    rw [hD, Function.iterate_succ_apply', bottleneckStep_le_iff γ _ S ht]
    simp only [hD]
  have hmono : Monotone D := monotone_nat_of_le_succ fun k S hS => by
    rw [hD] at hS ⊢
    exact (antitone_iterate_bottleneckStep γ (Nat.le_succ k) S).trans hS
  have hcongr : ∀ j k, D j = D k → D (j + 1) = D (k + 1) := fun j k h => by
    ext S
    rw [hsucc, hsucc, h]
  have hstat : ∀ k, D (k + 1) = D k → ∀ j, D (k + j) = D k := fun k h j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc, hcongr _ _ ih, h]
  have hne : Nonempty (G.Derivation R) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact ht (iInf_of_empty _)
  obtain ⟨τ, hτ⟩ := G.exists_dearestStep_eq_bottleneckCharge γ (R := R)
  have hRh : R ∈ D (DerivationLaw.height τ) :=
    (hD _ _).2 ((iterate_bottleneckStep_le_dearestStep γ τ le_rfl).trans hτ.le)
  by_contra hR
  have hRn : R ∉ D (Fintype.card V) := fun h => hR ((hD _ _).1 h)
  have hstrict : ∀ k ≤ Fintype.card V, D k ⊂ D (k + 1) := by
    intro k hk
    refine Finset.ssubset_iff_subset_ne.2 ⟨hmono (Nat.le_succ k), fun heq => hRn ?_⟩
    have hk' : R ∈ D (k + DerivationLaw.height τ) := hmono (Nat.le_add_left _ _) hRh
    rw [hstat k heq.symm] at hk'
    exact hmono hk hk'
  have hcard : ∀ k ≤ Fintype.card V + 1, k ≤ (D k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact (ih (by omega)).trans_lt (Finset.card_lt_card (hstrict k (by omega)))
  have := (hcard _ le_rfl).trans (Finset.card_le_univ _)
  omega

/-- On a skeleton, every iterate of the min–max step from `⊤` of order at least
`|V|` is the bottleneck charge. -/
lemma iterate_bottleneckStep_eq (γ : G.ProdFun) {k : ℕ}
    (hk : Fintype.card V ≤ k) : (G.bottleneckStep γ)^[k] ⊤ = G.bottleneckCharge γ :=
  funext fun R => le_antisymm
    ((antitone_iterate_bottleneckStep γ hk R).trans (iterate_card_bottleneckStep_le γ R))
    (bottleneckCharge_le_iterate γ k R)

/-- **The iteration from `⊤` converges to the bottleneck charge**, on a skeleton:
it is constant from the `|V|`-th iterate on. -/
theorem tendsto_iterate_bottleneckStep (γ : G.ProdFun) (R : V) :
    Tendsto (fun k : ℕ => (G.bottleneckStep γ)^[k] ⊤ R) atTop (𝓝 (G.bottleneckCharge γ R)) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨Fintype.card V, fun _ hk =>
    (congrFun (iterate_bottleneckStep_eq γ hk) R).symm⟩)

/-- **A shallow derivation attains the bottleneck charge.** On a skeleton, at a rule
with a derivation, some derivation of height at most `|V|` has dearest step `bt_γ(R)`. -/
theorem exists_height_le_card_dearestStep_eq (γ : G.ProdFun) {R : V}
    (hR : G.bottleneckCharge γ R ≠ ⊤) :
    ∃ τ : G.Derivation R, DerivationLaw.height τ ≤ Fintype.card V ∧
      τ.dearestStep γ = G.bottleneckCharge γ R := by
  have h := iterate_card_bottleneckStep_le γ R
  obtain ⟨τ, hτh, hτ⟩ :=
    exists_dearestStep_le_iterate_bottleneckStep γ (Fintype.card V) (ne_top_of_le_ne_top hR h)
  exact ⟨τ, hτh, le_antisymm (hτ.trans h) (bottleneckCharge_le_dearestStep γ τ)⟩

/-! ### Comparison with a real function decreasing along a production -/

/-- **The bottleneck charge lies below a strictly descending real function.**
On a skeleton, if every rule `R` has a production `p` with `γ(p) ≤ y(R)` whose references all
have `y(S) < y(R)`, then `bt_γ(R) ≤ y(R)` at every rule. -/
theorem bottleneckCharge_le_of_forall_exists (γ : G.ProdFun) (y : V → ℝ)
    (hy : ∀ R, ∃ p : G.Production R, γ R p ≤ y R ∧ ∀ S, G.mult R p S ≠ 0 → y S < y R) (R : V) :
    G.bottleneckCharge γ R ≤ (y R : EReal) := by
  have : IsTrans V fun a b => y a < y b := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl fun a b : V => y a < y b := ⟨fun _ => lt_irrefl _⟩
  induction R using (Finite.wellFounded_of_trans_of_irrefl fun a b => y a < y b).induction with
  | _ R ih =>
    obtain ⟨p, hp, hS⟩ := hy R
    rw [bottleneckCharge_eq_iInf_prodBottleneckCharge γ]
    refine iInf_le_of_le p (sup_le (EReal.coe_le_coe_iff.2 hp) (iSup₂_le fun S hm => ?_))
    exact (ih S (hS S hm)).trans (EReal.coe_le_coe_iff.2 (hS S hm).le)

/-! ### The bottleneck bounds on the solved charge -/

namespace PricedGrammar

/-- **The bottleneck charge is a lower bound for the solved charge**: at every priced grammar on
a skeleton, `bt_γ(R) ≤ Γ̄(R)`. -/
theorem bottleneckCharge_le_solvedCharge (P : G.PricedGrammar) (R : V) :
    G.bottleneckCharge P.charge R ≤ (P.solvedCharge R : EReal) := by
  refine bottleneckCharge_le_of_forall_exists P.charge P.solvedCharge (fun R => ?_) R
  have : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
  obtain ⟨p, hp⟩ := Finite.exists_min fun q : G.Production R =>
    G.prodCharge P.charge P.solvedCharge q
  have hle : G.prodCharge P.charge P.solvedCharge p ≤ P.solvedCharge R := by
    rw [← P.chargedPhiAtShares_solvedCharge R]
    exact le_chargedPhiAtShares_of_le_prodCharge P.isShareVector
      (P.prodCharge_charge_solvedCharge_pos p) hp
  refine ⟨p, (charge_le_prodChargeFun_of_nonneg P.solvedCharge_nonneg p).trans hle,
    fun S hm => ?_⟩
  have := add_le_prodChargeFun_of_mult_ne_zero (γ := P.charge) P.solvedCharge_nonneg hm
  have hpos := P.charge_pos R p
  exact lt_of_lt_of_le (by linarith) (this.trans hle)

/-- **The solved charge against the accumulated charge of one derivation.** At a priced
grammar on a skeleton, if `K ≥ 1` bounds every ratio `n_R/m_q`, then
`Γ̄(R) ≤ K^{height(τ)}·Γ_γ(τ)` for every derivation `τ` from `R` of height `height(τ)`. -/
theorem solvedCharge_le_pow_height_mul_pathStat (P : G.PricedGrammar) {K : ℝ}
    (hK : ∀ (R : V) (q : G.Production R), (G.n R : ℝ) / P.shares R q ≤ K) (hK1 : 1 ≤ K)
    {R : V} (τ : G.Derivation R) :
    P.solvedCharge R ≤ K ^ DerivationLaw.height τ * τ.pathStat P.charge := by
  have hγ : ∀ T (q : G.Production T), 0 ≤ P.charge T q := fun T q => (P.charge_pos T q).le
  induction τ with
  | @node R p ch ih =>
    set h' := Finset.univ.sup fun c : Σ S : V, Fin (G.mult R p S) =>
      DerivationLaw.height (ch c.1 c.2)
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hchild : ∀ c : Σ S : V, Fin (G.mult R p S),
        P.solvedCharge c.1 ≤ K ^ h' * (ch c.1 c.2).pathStat P.charge := fun c =>
      (ih c.1 c.2).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hK1 (Finset.le_sup (f := fun c : Σ S : V, Fin (G.mult R p S) =>
          DerivationLaw.height (ch c.1 c.2)) (Finset.mem_univ c)))
        (ChargeStatistic.pathStat_nonneg hγ _))
    have hprod : G.prodChargeFun P.charge P.solvedCharge R p ≤
        K ^ h' * (Derivation.node p ch).pathStat P.charge := by
      rw [prodChargeFun_apply, Derivation.pathStat_node, mul_add,
        ← Finset.sum_sigma_eq_sum_nsmul (fun S => G.mult R p S) P.solvedCharge,
        Finset.mul_sum]
      refine add_le_add ?_ (Finset.sum_le_sum fun c _ => hchild c)
      exact le_mul_of_one_le_left (hγ R p) (one_le_pow₀ hK1)
    have hheight : DerivationLaw.height (Derivation.node p ch) = h' + 1 := by
      rw [DerivationLaw.height_node, add_comm]
    rw [hheight, pow_succ, mul_comm (K ^ h') K, mul_assoc, ← P.chargedPhiAtShares_solvedCharge R]
    refine (chargedPhiAtShares_le_div_mul_prodChargeFun P.isShareVector.1
      (fun _ q => P.prodCharge_charge_solvedCharge_pos q) p).trans ?_
    exact mul_le_mul (hK R p) hprod (prodCharge_charge_solvedCharge_pos P p).le hK0

/-- Every ratio `n_R/m_q` of a priced grammar is at most `max_{R′} n_{R′} / min_{p′} m_{p′}`. -/
lemma n_div_shares_le (P : G.PricedGrammar) {R : V} (q : G.Production R) :
    (G.n R : ℝ) / P.shares R q ≤
      (⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2 := by
  have : Nonempty ((T : V) × G.Production T) := ⟨⟨R, q⟩⟩
  obtain ⟨q₀, hq₀⟩ :=
    exists_eq_ciInf_of_finite (f := fun q : (T : V) × G.Production T => P.shares q.1 q.2)
  have hpos : 0 < ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2 :=
    hq₀ ▸ P.isShareVector.1 _ _
  have hn : (G.n R : ℝ) ≤ ⨆ T : V, (G.n T : ℝ) := le_ciSup (f := fun T : V => (G.n T : ℝ))
      (Set.finite_range _).bddAbove R
  exact div_le_div₀ ((Nat.cast_nonneg _).trans hn) hn hpos
    (ciInf_le (f := fun q : (T : V) × G.Production T => P.shares q.1 q.2)
      (Set.finite_range _).bddBelow ⟨R, q⟩)

/-- On a skeleton, `max_{R′} n_{R′} / min_{p′} m_{p′} ≥ 1` at every priced grammar
(the shares at a rule average `1`). -/
lemma one_le_iSup_n_div_iInf_shares (P : G.PricedGrammar) (R : V) :
    1 ≤ (⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2 := by
  have : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
  obtain ⟨p, -, hp⟩ : ∃ p ∈ (Finset.univ : Finset (G.Production R)), P.shares R p ≤ 1 := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [P.isShareVector.2 R]
    simp [n]
  have : Nonempty ((T : V) × G.Production T) := ⟨⟨R, p⟩⟩
  obtain ⟨q₀, hq₀⟩ :=
    exists_eq_ciInf_of_finite (f := fun q : (T : V) × G.Production T => P.shares q.1 q.2)
  have hpos : 0 < ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2 :=
    hq₀ ▸ P.isShareVector.1 _ _
  rw [one_le_div hpos]
  calc (⨅ q : (T : V) × G.Production T, P.shares q.1 q.2) ≤ P.shares R p :=
        ciInf_le (f := fun q : (T : V) × G.Production T => P.shares q.1 q.2)
          (Set.finite_range _).bddBelow ⟨R, p⟩
    _ ≤ 1 := hp
    _ ≤ G.n R := by exact_mod_cast G.n_pos R
    _ ≤ ⨆ T : V, (G.n T : ℝ) := le_ciSup (f := fun T : V => (G.n T : ℝ))
      (Set.finite_range _).bddAbove R

/-- **The bottleneck upper bound, in `ℝ`.** At a priced grammar of a productive skeleton,
`Γ̄(R) ≤ (max_{R′} n_{R′} / min_p m_p)^{|V|}·N_G·bt_γ(R)`, with `bt_γ(R)` read in `ℝ`. -/
theorem solvedCharge_le_mul_toReal_bottleneckCharge (P : G.PricedGrammar)
    (hprod : G.Productive) (R : V) :
    P.solvedCharge R ≤
      ((⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2) ^
        Fintype.card V * G.shallowNodeBound * (G.bottleneckCharge P.charge R).toReal := by
  set K := (⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2
  obtain ⟨q, hq⟩ := exists_bottleneckCharge_eq_coe hprod P.charge R
  have hb : 0 < P.charge q.1 q.2 := P.charge_pos _ _
  obtain ⟨τ, hτh, hτ⟩ := exists_height_le_card_dearestStep_eq P.charge (R := R)
    (by rw [hq]; exact EReal.coe_ne_top _)
  rw [hq, EReal.toReal_coe]
  have hK1 := one_le_iSup_n_div_iInf_shares P R
  have h1 := solvedCharge_le_pow_height_mul_pathStat P (fun _ q => n_div_shares_le P q) hK1 τ
  have huses : ∀ u ∈ τ.uses, P.charge u.1 u.2 ≤ P.charge q.1 q.2 := fun u hu => by
    have : (P.charge u.1 u.2 : EReal) ≤ τ.dearestStep P.charge := by
      rw [Derivation.dearestStep_eq_sup_uses]
      exact Multiset.le_sup (Multiset.mem_map_of_mem _ hu)
    rw [hτ, hq] at this
    exact EReal.coe_le_coe_iff.1 this
  have h2 := Derivation.pathStat_le_mul_nodeCount τ huses
  have h3 : (DerivationLaw.nodeCount τ : ℝ) ≤ G.shallowNodeBound := by
    exact_mod_cast nodeCount_le_shallowNodeBound τ hτh
  have hps := ChargeStatistic.pathStat_nonneg (fun T p => (P.charge_pos T p).le) τ
  calc P.solvedCharge R ≤ K ^ DerivationLaw.height τ * τ.pathStat P.charge := h1
    _ ≤ K ^ Fintype.card V * (P.charge q.1 q.2 * G.shallowNodeBound) :=
        mul_le_mul (pow_le_pow_right₀ hK1 hτh)
          (h2.trans (mul_le_mul_of_nonneg_left h3 hb.le)) hps (by positivity)
    _ = K ^ Fintype.card V * G.shallowNodeBound * P.charge q.1 q.2 := by ring

/-- **The bottleneck bounds on the solved charge.** At a priced grammar of a productive skeleton,
`Γ̄(R) ≤ (max_{R′} n_{R′} / min_p m_p)^{|V|}·N_G·bt_γ(R)`, read in `EReal`; the
factor reads the skeleton and the shares, never the charge. -/
theorem solvedCharge_le_mul_bottleneckCharge (P : G.PricedGrammar)
    (hprod : G.Productive) (R : V) :
    (P.solvedCharge R : EReal) ≤
      ((((⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2) ^
          Fintype.card V * G.shallowNodeBound : ℝ) : EReal) * G.bottleneckCharge P.charge R := by
  have h := solvedCharge_le_mul_toReal_bottleneckCharge P hprod R
  obtain ⟨q, hq⟩ := exists_bottleneckCharge_eq_coe hprod P.charge R
  rw [hq, EReal.toReal_coe] at h
  rw [hq, ← EReal.coe_mul]
  exact EReal.coe_le_coe_iff.2 h

/-- At a priced grammar on a skeleton, the bottleneck charge through a production is
at most the solved charge through it, `Γ̄(p)`. -/
theorem prodBottleneckCharge_le_prodSolvedCharge (P : G.PricedGrammar) {R : V}
    (p : G.Production R) :
    G.prodBottleneckCharge P.charge p ≤ (P.prodSolvedCharge R p : EReal) := by
  refine sup_le (EReal.coe_le_coe_iff.2 (charge_le_prodChargeFun_of_nonneg
    P.solvedCharge_nonneg p)) (iSup₂_le fun S hm => ?_)
  refine (bottleneckCharge_le_solvedCharge P S).trans (EReal.coe_le_coe_iff.2 ?_)
  have := add_le_prodChargeFun_of_mult_ne_zero (γ := P.charge) P.solvedCharge_nonneg hm
  have hpos := P.charge_pos R p
  exact le_trans (by linarith) this

/-- **The bottleneck bound on the rows.** At a priced grammar of a productive skeleton,
`P(p|R) ≤ (m_p/n_R)·(max_{R′} n_{R′} / min_{p′} m_{p′})^{|V|}·N_G·bt_γ(R)/bt_γ(p)`, the two
bottleneck charges read in `ℝ`. -/
theorem output_le_bottleneckCharge_div (P : G.PricedGrammar)
    (hprod : G.Productive) (R : V) (p : G.Production R) :
    P.output R p ≤ P.shares R p / (G.n R : ℝ) *
      ((⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2) ^
        Fintype.card V * G.shallowNodeBound * (G.bottleneckCharge P.charge R).toReal /
      (G.prodBottleneckCharge P.charge p).toReal := by
  have hlo : (P.charge R p : EReal) ≤ G.prodBottleneckCharge P.charge p := le_sup_left
  have hhi := prodBottleneckCharge_le_prodSolvedCharge P p
  set x := G.prodBottleneckCharge P.charge p
  have hx : x = (x.toReal : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo)).symm
  rw [hx] at hlo hhi
  have hxlo := EReal.coe_le_coe_iff.1 hlo
  have hxhi : x.toReal ≤ G.prodCharge P.charge P.solvedCharge p := EReal.coe_le_coe_iff.1 hhi
  have hxpos : 0 < x.toReal := (P.charge_pos R p).trans_le hxlo
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have hm := P.isShareVector.1 R p
  have hΓ := solvedCharge_le_mul_toReal_bottleneckCharge P hprod R
  rw [output_eq, pricingOutput_apply]
  calc P.shares R p * P.solvedCharge R / (G.n R * G.prodCharge P.charge P.solvedCharge p)
      ≤ P.shares R p * (((⨆ T : V, (G.n T : ℝ)) /
          ⨅ q : (T : V) × G.Production T, P.shares q.1 q.2) ^ Fintype.card V *
            G.shallowNodeBound * (G.bottleneckCharge P.charge R).toReal) /
          (G.n R * x.toReal) :=
        div_le_div₀ (mul_nonneg hm.le ((P.solvedCharge_nonneg R).trans hΓ))
          (mul_le_mul_of_nonneg_left hΓ hm.le) (mul_pos hn hxpos)
          (mul_le_mul_of_nonneg_left hxhi hn.le)
    _ = _ := by ring

end PricedGrammar

/-! ### Monotone transforms of the table and steep charges -/

/-- A monotone transform `f` of the table keeps a dearest step at most `t` at most `f(t)`. -/
lemma Derivation.dearestStep_comp_le {f : ℝ → ℝ} (hf : Monotone f) (γ : G.ProdFun) {t : ℝ}
    {R : V} (τ : G.Derivation R) (h : τ.dearestStep γ ≤ t) :
    τ.dearestStep (fun T q => f (γ T q)) ≤ (f t : EReal) := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.dearestStep_node, sup_le_iff, Finset.sup_le_iff] at h ⊢
    exact ⟨EReal.coe_le_coe_iff.2 (hf (EReal.coe_le_coe_iff.1 h.1)),
      fun c _ => ih c.1 c.2 (h.2 c (Finset.mem_univ c))⟩

/-- A monotone transform `f` of the table keeps a dearest step at least `t` at least `f(t)`. -/
lemma Derivation.le_dearestStep_comp {f : ℝ → ℝ} (hf : Monotone f) (γ : G.ProdFun) {t : ℝ}
    {R : V} (τ : G.Derivation R) (h : (t : EReal) ≤ τ.dearestStep γ) :
    (f t : EReal) ≤ τ.dearestStep (fun T q => f (γ T q)) := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.dearestStep_node] at h ⊢
    rcases le_sup_iff.1 h with h | h
    · exact le_sup_of_le_left (EReal.coe_le_coe_iff.2 (hf (EReal.coe_le_coe_iff.1 h)))
    · obtain ⟨c, -, hc⟩ := (Finset.le_sup_iff (EReal.bot_lt_coe t)).1 h
      exact le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ c) (ih c.1 c.2 hc))

/-- **The bottleneck charge commutes with a monotone transform of the table**: where
`bt_γ(R) = t` is real, `bt_{f∘γ}(R) = f(t)`. -/
theorem bottleneckCharge_comp_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (γ : G.ProdFun)
    {R : V} {t : ℝ} (ht : G.bottleneckCharge γ R = t) :
    G.bottleneckCharge (fun T q => f (γ T q)) R = (f t : EReal) := by
  have : Nonempty (G.Derivation R) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [bottleneckCharge_eq, iInf_of_empty] at ht
    exact EReal.coe_ne_top t ht.symm
  obtain ⟨τ, hτ⟩ := G.exists_dearestStep_eq_bottleneckCharge γ (R := R)
  exact le_antisymm ((bottleneckCharge_le_dearestStep _ τ).trans
      (τ.dearestStep_comp_le hf γ (hτ.trans ht).le))
    (le_iInf fun σ => σ.le_dearestStep_comp hf γ (ht ▸ bottleneckCharge_le_dearestStep γ σ))

/-- Through a production `p` whose bottleneck charge exceeds `bt_a(R) = t`, on a productive
skeleton: some real `s > t` has `f(s) ≤ bt_{f∘a}(p)` at every monotone `f`. -/
theorem exists_lt_le_prodBottleneckCharge_comp (hprod : G.Productive)
    (a : G.ProdFun) {R : V} {p : G.Production R} {t : ℝ} (ht : G.bottleneckCharge a R = t)
    (hlt : G.bottleneckCharge a R < G.prodBottleneckCharge a p) :
    ∃ s : ℝ, t < s ∧ ∀ f : ℝ → ℝ, Monotone f →
      (f s : EReal) ≤ G.prodBottleneckCharge (fun T q => f (a T q)) p := by
  rw [ht, prodBottleneckCharge, lt_sup_iff] at hlt
  rcases hlt with h | h
  · exact ⟨a R p, EReal.coe_lt_coe_iff.1 h, fun f _ => le_sup_left⟩
  · obtain ⟨S, hS⟩ := lt_iSup_iff.1 h
    obtain ⟨hm, hS⟩ := lt_iSup_iff.1 hS
    obtain ⟨q, hq⟩ := exists_bottleneckCharge_eq_coe hprod a S
    refine ⟨a q.1 q.2, EReal.coe_lt_coe_iff.1 (hq ▸ hS), fun f hf => le_sup_of_le_right ?_⟩
    refine le_iSup₂_of_le (f := fun S (_ : G.mult R p S ≠ 0) =>
      G.bottleneckCharge (fun T q => f (a T q)) S) S hm ?_
    rw [bottleneckCharge_comp_of_monotone hf a hq]

/-- The exponential charges `e^{θa}` at any real `θ` and a share vector form a priced grammar on a
productive skeleton, with solved charges `Γ̄_{e^{θa},m}`. -/
lemma exists_pricedGrammar_exp (hprod : G.Productive) (a m : G.ProdFun)
    (hm : G.IsShareVector m) (θ : ℝ) :
    ∃ P : G.PricedGrammar, P.charge = (fun T q => Real.exp (θ * a T q)) ∧ P.shares = m ∧
      P.solvedCharge = G.chargedLfp (fun T q => Real.exp (θ * a T q)) m :=
  ⟨⟨fun T q => Real.exp (θ * a T q), m, _, fun _ _ => Real.exp_pos _, hm,
    ChargedLfp.isNonnegFixedPoint_chargedLfp
      (fun _ _ => Real.exp_pos _) hm.1 hprod⟩, rfl, rfl, rfl⟩

/-- **Steep charges: the solved charge.** On a productive skeleton, at real
exponents `a` and a share vector `m`, `θ⁻¹·ln Γ̄_{e^{θa},m}(R) → bt_a(R)` as `θ → ∞`. -/
theorem tendsto_log_chargedLfp_div (hprod : G.Productive)
    (a m : G.ProdFun) (hm : G.IsShareVector m) (R : V) :
    Tendsto (fun θ : ℝ => ((Real.log (G.chargedLfp
        (fun T q => Real.exp (θ * a T q)) m R) / θ : ℝ) : EReal)) atTop
      (𝓝 (G.bottleneckCharge a R)) := by
  obtain ⟨q, hq⟩ := exists_bottleneckCharge_eq_coe hprod a R
  rw [hq]
  set t := a q.1 q.2
  set C := ((⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, m q.1 q.2) ^
    Fintype.card V * G.shallowNodeBound
  have key : ∀ θ : ℝ, 0 < θ →
      Real.exp (θ * t) ≤ G.chargedLfp (fun T q => Real.exp (θ * a T q)) m R ∧
      G.chargedLfp (fun T q => Real.exp (θ * a T q)) m R ≤ C * Real.exp (θ * t) := by
    intro θ hθ
    obtain ⟨P, hPc, hPs, hPe⟩ := exists_pricedGrammar_exp hprod a m hm θ
    have hf : Monotone fun x => Real.exp (θ * x) := fun x y h =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hθ.le)
    have hbt : G.bottleneckCharge P.charge R = (Real.exp (θ * t) : EReal) := by
      rw [hPc]; exact bottleneckCharge_comp_of_monotone hf a hq
    have h1 := P.bottleneckCharge_le_solvedCharge R
    have h2 := P.solvedCharge_le_mul_toReal_bottleneckCharge hprod R
    rw [hbt] at h1 h2
    rw [EReal.toReal_coe, hPs] at h2
    rw [hPe] at h1 h2
    exact ⟨EReal.coe_le_coe_iff.1 h1, h2⟩
  have hC : 1 ≤ C := by
    have h := key 1 one_pos
    exact (le_mul_iff_one_le_left (Real.exp_pos _)).1 (h.1.trans h.2)
  have hlim : Tendsto (fun θ : ℝ => Real.log (G.chargedLfp
      (fun T q => Real.exp (θ * a T q)) m R) / θ) atTop (𝓝 t) := by
    have hup : Tendsto (fun θ : ℝ => t + Real.log C / θ) atTop (𝓝 t) := by
      have h0 : Tendsto (fun θ : ℝ => Real.log C / θ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (tendsto_const_nhds (x := t)).add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => t) atTop (𝓝 t)) hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      rw [le_div_iff₀ hθ, mul_comm, ← Real.log_exp (θ * t)]
      exact Real.log_le_log (Real.exp_pos _) (key θ hθ).1
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      rw [div_le_iff₀ hθ, add_mul, div_mul_cancel₀ _ hθ.ne', mul_comm t θ, add_comm,
        ← Real.log_exp (θ * t), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log ((Real.exp_pos _).trans_le (key θ hθ).1) (key θ hθ).2
  exact (continuous_coe_real_ereal.tendsto t).comp hlim

/-- **Steep charges: the rows.** On a productive skeleton, at real exponents `a` and
a share vector `m`, the pricing output `P_{e^{θa},m}(p|R) → 0` as `θ → ∞` at every production
with `bt_a(p) > bt_a(R)`. -/
theorem tendsto_chart_exp_atTop_zero (hprod : G.Productive) (a m : G.ProdFun)
    (hm : G.IsShareVector m) {R : V} (p : G.Production R)
    (hp : G.bottleneckCharge a R < G.prodBottleneckCharge a p) :
    Tendsto (fun θ : ℝ => G.chart (fun T q => Real.exp (θ * a T q)) m R p) atTop (𝓝 0) := by
  obtain ⟨q, hq⟩ := exists_bottleneckCharge_eq_coe hprod a R
  set t := a q.1 q.2
  obtain ⟨s, hts, hs⟩ := exists_lt_le_prodBottleneckCharge_comp hprod a hq hp
  set C := ((⨆ T : V, (G.n T : ℝ)) / ⨅ q : (T : V) × G.Production T, m q.1 q.2) ^
    Fintype.card V * G.shallowNodeBound
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have key : ∀ θ : ℝ, 0 < θ →
      0 ≤ G.chart (fun T q => Real.exp (θ * a T q)) m R p ∧
      G.chart (fun T q => Real.exp (θ * a T q)) m R p ≤
        m R p / G.n R * C * Real.exp (-(θ * (s - t))) := by
    intro θ hθ
    obtain ⟨P, hPc, hPs, hPe⟩ := exists_pricedGrammar_exp hprod a m hm θ
    have hf : Monotone fun x => Real.exp (θ * x) := fun x y h =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hθ.le)
    have hbt : G.bottleneckCharge P.charge R = (Real.exp (θ * t) : EReal) := by
      rw [hPc]; exact bottleneckCharge_comp_of_monotone hf a hq
    have hΓ := P.solvedCharge_le_mul_toReal_bottleneckCharge hprod R
    rw [hbt, EReal.toReal_coe, hPs] at hΓ
    have hΓp := (hs _ hf).trans (hPc ▸ P.prodBottleneckCharge_le_prodSolvedCharge p)
    have hΓp' : Real.exp (θ * s) ≤ G.prodCharge P.charge P.solvedCharge p :=
      EReal.coe_le_coe_iff.1 hΓp
    have hchart : G.chart (fun T q => Real.exp (θ * a T q)) m R p = P.output R p := by
      rw [chart_eq, PricedGrammar.output_eq, hPc, hPs, hPe]
    rw [hchart]
    refine ⟨(P.output_pos R p).le, ?_⟩
    rw [PricedGrammar.output_eq, pricingOutput_apply, hPs]
    have hm0 := hm.1 R p
    calc m R p * P.solvedCharge R / (G.n R * G.prodCharge P.charge P.solvedCharge p)
        ≤ m R p * (C * Real.exp (θ * t)) / (G.n R * Real.exp (θ * s)) :=
          div_le_div₀ (mul_nonneg hm0.le ((P.solvedCharge_nonneg R).trans hΓ))
            (mul_le_mul_of_nonneg_left hΓ hm0.le)
            (by positivity) (mul_le_mul_of_nonneg_left hΓp' hn.le)
      _ = m R p / G.n R * C * Real.exp (-(θ * (s - t))) := by
          rw [show -(θ * (s - t)) = θ * t - θ * s by ring, Real.exp_sub]
          field_simp
  have hlim : Tendsto (fun θ : ℝ => m R p / G.n R * C * Real.exp (-(θ * (s - t)))) atTop
      (𝓝 0) := by
    have h : Tendsto (fun θ : ℝ => θ * (s - t)) atTop atTop :=
      tendsto_id.atTop_mul_const (sub_pos.2 hts)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (m R p / G.n R * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with θ hθ using (key θ hθ).1
  · filter_upwards [eventually_gt_atTop 0] with θ hθ using (key θ hθ).2

/-! ### The maximum-entropy rows against the least total -/

/-- **The census decays at least at the rate of the least accumulated charge.** At a nonnegative
function in place of the charge, from a finite census at `θ₀`, for every `θ ≥ θ₀`:
`Z^γ_θ(S) ≤ Z^γ_{θ₀}(S)·e^{−(θ − θ₀)·Γ_min(S)}`. -/
lemma toReal_chargeCensus_le_mul_exp {γ : G.ProdFun} (hγ : ∀ T (q : G.Production T), 0 ≤ γ T q)
    {θ₀ θ : ℝ} (hθ : θ₀ ≤ θ) {S : V} (hfin : G.chargeCensus γ θ₀ S ≠ ⊤) :
    (G.chargeCensus γ θ S).toReal ≤
      (G.chargeCensus γ θ₀ S).toReal * Real.exp (-((θ - θ₀) * G.minDerivationCharge γ S)) := by
  have hle : G.chargeCensus γ θ S ≤ G.chargeCensus γ θ₀ S *
      ENNReal.ofReal (Real.exp (-((θ - θ₀) * G.minDerivationCharge γ S))) := by
    rw [chargeCensus_eq, chargeCensus_eq, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := G.minDerivationCharge_le hγ τ
    nlinarith
  have hne : G.chargeCensus γ θ₀ S *
      ENNReal.ofReal (Real.exp (-((θ - θ₀) * G.minDerivationCharge γ S))) ≠ ⊤ :=
    ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hne hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **The census is at least the weight of a cheapest derivation**: at a positive charge on a
productive skeleton, `e^{−θ·Γ_min(R)} ≤ Z^γ_θ(R)` wherever the census is finite. -/
lemma exp_le_toReal_chargeCensus (hprod : G.Productive) {γ : G.ProdFun}
    (hγ : ∀ T (q : G.Production T), 0 < γ T q) (θ : ℝ) {R : V}
    (hfin : G.chargeCensus γ θ R ≠ ⊤) :
    Real.exp (-(θ * G.minDerivationCharge γ R)) ≤ (G.chargeCensus γ θ R).toReal := by
  obtain ⟨τ, hτ⟩ := exists_pathStat_eq_minDerivationCharge hprod hγ R
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ← hτ, chargeCensus_eq]
  exact ENNReal.le_tsum (f := fun τ : G.Derivation R =>
    ENNReal.ofReal (Real.exp (-(θ * τ.pathStat γ)))) τ

/-- **The maximum-entropy rows concentrate on the least total.** At a positive charge `a` on a
productive skeleton, the maximum-entropy row `Q_θ(p|R) → 0` as `θ → ∞` at every production `p`
that is not cheapest. -/
theorem tendsto_maxEntropyRows_atTop_zero (hprod : G.Productive) (a : G.ProdFun)
    (ha : G.IsPositiveCharge a) {R : V} (p : G.Production R)
    (hp : ¬ G.IsCheapestProduction a R p) :
    Tendsto (fun θ : ℝ => G.maxEntropyRows a θ R p) atTop (𝓝 0) := by
  have ha0 : ∀ T (q : G.Production T), 0 ≤ a T q := fun T q => (ha T q).le
  set Γm := G.minDerivationCharge a
  set δ := a R p + ∑ S, (G.mult R p S : ℝ) * Γm S - Γm R
  have hδ : 0 < δ :=
    sub_pos.2 (lt_of_le_of_ne (minDerivationCharge_le_prodCharge hprod ha p) hp)
  choose θS hθS0 hθS using fun S => exists_chargeCensus_ne_top (γ := a) ha S
  set θ₀ := ∑ S, θS S
  have hθ₀ : ∀ S, θS S ≤ θ₀ := fun S =>
    Finset.single_le_sum (f := θS) (fun T _ => hθS0 T) (Finset.mem_univ S)
  set c := fun S => (G.chargeCensus a (θS S) S).toReal
  set A := ∏ S, c S ^ G.mult R p S
  set E := ∑ S, (G.mult R p S : ℝ) * (θS S * Γm S)
  have hfin : ∀ θ, θ₀ ≤ θ → ∀ S, G.chargeCensus a θ S ≠ ⊤ := fun θ hθ S =>
    ne_top_of_le_ne_top (hθS S) (antitone_chargeCensus G ha0 S ((hθ₀ S).trans hθ))
  have key : ∀ θ, θ₀ ≤ θ → 0 ≤ G.maxEntropyRows a θ R p ∧
      G.maxEntropyRows a θ R p ≤ A * Real.exp E * Real.exp (-(θ * δ)) := by
    intro θ hθ
    rw [maxEntropyRows_eq, namedRows_apply]
    simp only [sizeTransform_expCharge]
    refine ⟨by positivity, ?_⟩
    have hden := exp_le_toReal_chargeCensus hprod ha θ (hfin θ hθ R)
    have hnum : ∏ S, (G.chargeCensus a θ S).toReal ^ G.mult R p S ≤
        ∏ S, (c S * Real.exp (-((θ - θS S) * Γm S))) ^ G.mult R p S :=
      Finset.prod_le_prod (fun S _ => by positivity) fun S _ =>
        pow_le_pow_left₀ ENNReal.toReal_nonneg
          (toReal_chargeCensus_le_mul_exp ha0 ((hθ₀ S).trans hθ) (hθS S)) _
    have hprodEq : ∏ S, (c S * Real.exp (-((θ - θS S) * Γm S))) ^ G.mult R p S =
        A * Real.exp (-(θ * ∑ S, (G.mult R p S : ℝ) * Γm S) + E) := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul, ← Real.exp_sum]
      congr 2
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    calc Real.exp (-(θ * a R p)) * (∏ S, (G.chargeCensus a θ S).toReal ^ G.mult R p S) /
          (G.chargeCensus a θ R).toReal
        ≤ Real.exp (-(θ * a R p)) * (A * Real.exp (-(θ * ∑ S, (G.mult R p S : ℝ) * Γm S) + E)) /
            Real.exp (-(θ * Γm R)) := by
          rw [← hprodEq]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le) (Real.exp_pos _) hden
      _ = A * Real.exp (-(θ * a R p) + (-(θ * ∑ S, (G.mult R p S : ℝ) * Γm S) + E) -
            -(θ * Γm R)) := by
          simp only [Real.exp_sub, Real.exp_add]
          ring
      _ = A * Real.exp E * Real.exp (-(θ * δ)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          simp only [δ]
          ring
  have hlim : Tendsto (fun θ : ℝ => A * Real.exp E * Real.exp (-(θ * δ))) atTop (𝓝 0) := by
    have h : Tendsto (fun θ : ℝ => θ * δ) atTop atTop := tendsto_id.atTop_mul_const hδ
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (A * Real.exp E)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop θ₀] with θ hθ using (key θ hθ).1
  · filter_upwards [eventually_ge_atTop θ₀] with θ hθ using (key θ hθ).2

/-- **Every rule has a cheapest production**: at a positive charge on a productive skeleton,
the root production of a cheapest derivation from `R` is cheapest. -/
theorem exists_isCheapestProduction (hprod : G.Productive) {γ : G.ProdFun}
    (hγ : ∀ T (q : G.Production T), 0 < γ T q) (R : V) :
    ∃ p : G.Production R, G.IsCheapestProduction γ R p := by
  obtain ⟨τ, hτ⟩ := exists_pathStat_eq_minDerivationCharge hprod hγ R
  have huses := (pathStat_eq_minDerivationCharge_iff hprod hγ τ).1 hτ
  cases τ with
  | node p ch =>
    refine ⟨p, (mem_cheapestMask G γ p).1 (huses ⟨R, p⟩ ?_)⟩
    rw [Derivation.uses_node]
    exact Multiset.mem_cons_self _ _

end Skeleton

end PricedGrammars

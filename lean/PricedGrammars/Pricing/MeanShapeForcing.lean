/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.MeanShape
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real

/-!
# Which mean shapes are harmonic: the forcing results

A mean shape `φ` averages a rule's production charges `γ_x(p)` under the weights
`φ(γ_x(p))` (`Skeleton.meanShapeOp` at equal shares). This file characterises the reciprocal
shapes `φ(u) = c/u`, whose operator is the harmonic one, among all shapes positive on the positive
reals, in two ways that quantify over every skeleton on a finite rule type in `Type`:

* every nonnegative fixed point, on every productive skeleton at every positive charge, gives equal
  contributions `Q_x(p|R)·γ_x(p)` within every rule iff `φ(u) = c/u`;
* the operator is monotone in the nonnegative state and bounded by `n_R` times the smallest
  production charge of each rule, on every skeleton at every positive charge, iff `φ(u) = c/u`.

## Main definitions

* `Skeleton.prodChargeGraph` — the skeleton on `n` rules where every rule has `n`
  productions and production `p` references rule `p` once; it realises every positive production
  charge vector of a rule as a charge plus a nonnegative state.
* `Skeleton.twoTerminalGraph` — one rule with two productions that reference nothing.

## Main results

* `Skeleton.meanShapeOp_mono_of_antitoneOn` — at a positive charge and positive
  unnormalised shares, a shape positive and nonincreasing on the positive reals with `u·φ(u)`
  nondecreasing there gives an operator monotone in the nonnegative state.
* `Skeleton.meanShape_equalContribution_forall_iff` — the first characterisation above.
* `Skeleton.twoTerminalGraph_meanShape_witness` — on the two-terminal rule at charges `a, b > 0`:
  admissibility at its rule, production charges `a` and `b` at every state, and a nonnegative fixed
  point of every equal-share mean-shape operator with a positive shape.
* `Skeleton.meanShape_mono_and_le_iff` — the second characterisation above.
* `Skeleton.meanShape_inv_one_add_witness` — `φ(u) = 1/(1+u)` is positive, its equal-share operator
  is monotone on every skeleton at every positive charge, it stays bounded when one production
  charge is bounded and the others grow, and it is not reciprocal: the `n·min` bound cannot be
  replaced by that boundedness.
* `Skeleton.exists_eq_div_of_shapeMean` — the scalar core: if the weighted production charge
  average over `Fin n` is monotone and at most `n` times every production charge, at every `n`, then
  `φ(u) = c/u` with `c > 0`.

## Modeling decisions

* "At every production count" quantifies over every finite rule type `V : Type`, every skeleton
  on it and every positive charge; the realising skeletons are `prodChargeGraph` (one rule
  per production charge) and `twoTerminalGraph`, witness grammars for the forward directions.
* The `n·min` bound is stated against every production `q` of the rule
  (`≤ n_R·γ_x(q)` for all `q`), which is the bound by `n_R` times the smallest production charge.
* Only values of `φ` at positive arguments matter; the production charges are positive at a positive
  charge and a nonnegative state.

## Scope

* The characterisations quantify over all skeletons in `Type`; nothing is claimed about the
  shapes that have either property on one fixed skeleton.
* The equal-contribution characterisation assumes fixed points; it does not construct them
  except on the two-terminal witness.
* Monotonicity alone does not force the reciprocal shape (`meanShape_inv_one_add_witness`); the
  forcing uses the `n·min` bound at production count `2` and monotonicity at every count.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **A monotonicity criterion for mean shapes.** At a positive charge and positive
unnormalised shares, if `φ` is positive and nonincreasing on the positive reals and `u·φ(u)` is
nondecreasing there, the mean-shape operator is monotone in the nonnegative state. -/
theorem meanShapeOp_mono_of_antitoneOn {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 0 < u → 0 < φ u)
    (hanti : AntitoneOn φ (Set.Ioi 0)) (hmono : MonotoneOn (fun u => u * φ u) (Set.Ioi 0))
    {x y : V → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    G.meanShapeOp γ m φ x ≤ G.meanShapeOp γ m φ y := by
  intro R
  have hux := G.prodChargeFun_pos_of_nonneg hγ hx R
  have huy := G.prodChargeFun_pos_of_nonneg hγ (hx.trans hxy) R
  have hle : ∀ p : G.Production R, G.prodCharge γ x p ≤ G.prodCharge γ y p := prodCharge_mono hxy
  obtain ⟨p⟩ : Nonempty (G.Production R) := Fintype.card_pos_iff.mp (G.n_pos R)
  rw [meanShapeOp_apply, meanShapeOp_apply]
  apply div_le_div₀
  · exact Finset.sum_nonneg fun q _ => (mul_pos (mul_pos (hm R q) (huy q)) (hφ _ (huy q))).le
  · refine Finset.sum_le_sum fun q _ => ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono (hux q) (huy q) (hle q)) (hm R q).le
  · exact Finset.sum_pos (fun q _ => mul_pos (hm R q) (hφ _ (huy q))) ⟨p, Finset.mem_univ _⟩
  · exact Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hanti (hux q) (huy q) (hle q)) (hm R q).le

/-- **The production charge skeleton on `n` rules**: every rule has `n` productions, and production
`p` references rule `p` once. At a state `x` the production charge of production `p` is
`γ(p) + x(p)`, so the production charges of one rule range over every vector the charge and a
nonnegative state can reach. -/
abbrev prodChargeGraph (n : ℕ) : Skeleton (Fin n) where
  Production := fun _ => Fin n
  eFin := fun _ => inferInstance
  nonempty := fun R => ⟨R⟩
  mult := fun _ p S => if S = p then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **Monotonicity on every skeleton reaches every production charge vector.** If the equal-share
mean-shape operator is monotone in the nonnegative state on every skeleton at every positive charge,
then the weighted production charge average `Σ v_i·φ(v_i) / Σ φ(v_i)` is monotone on positive
vectors over every `Fin n`. -/
theorem shapeMean_mono_of_forall {φ : ℝ → ℝ}
    (H : ∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ x y : V → ℝ, 0 ≤ x → x ≤ y →
          G.meanShapeOp γ G.equalShares φ x ≤ G.meanShapeOp γ G.equalShares φ y)
    (n : ℕ) (v w : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hvw : ∀ i, v i ≤ w i) :
    (∑ i, v i * φ (v i)) / ∑ i, φ (v i) ≤ (∑ i, w i * φ (w i)) / ∑ i, φ (w i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := H (Fin n) inferInstance (prodChargeGraph n) (fun _ p => v p / 2)
    (fun _ p => half_pos (hv p)) (fun S => v S / 2)
    (fun S => w S - v S / 2) (fun S => (half_pos (hv S)).le)
    (fun S => by linarith [hv S, hvw S]) ⟨0, hn⟩
  simp only [meanShapeOp_apply, prodCharge, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, equalShares, unitCharge,
    one_mul, add_halves, add_sub_cancel] at h
  exact h

/-- **The `n·min` bound on every skeleton reaches every production charge vector.** If the
equal-share mean-shape operator is bounded by `n_R` times every production charge at every
nonnegative state, on every skeleton at every positive charge, the same bound holds for the weighted
production charge average of every positive vector over `Fin n`. -/
theorem shapeMean_le_of_forall {φ : ℝ → ℝ}
    (H : ∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ x : V → ℝ, 0 ≤ x → ∀ R (q : G.Production R),
          G.meanShapeOp γ G.equalShares φ x R ≤ (G.n R : ℝ) * G.prodChargeFun γ x R q)
    (n : ℕ) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (q : Fin n) :
    (∑ i, v i * φ (v i)) / ∑ i, φ (v i) ≤ n * v q := by
  have hn : 0 < n := q.pos
  have h := H (Fin n) inferInstance (prodChargeGraph n) (fun _ p => v p / 2)
    (fun _ p => half_pos (hv p)) (fun S => v S / 2)
    (fun S => (half_pos (hv S)).le) q q
  simp only [meanShapeOp_apply, prodCharge, prodChargeFun_apply, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, equalShares,
    unitCharge, one_mul, add_halves, Skeleton.n, Fintype.card_fin] at h
  exact h

/-- A shape positive on the positive reals with `u·φ(u)` constant there is `c/u` with
`c > 0`. -/
theorem exists_eq_div_of_mul_eq {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 0 < u → 0 < φ u)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → a * φ a = b * φ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → φ u = c / u :=
  ⟨φ 1, hφ 1 one_pos, fun u hu => by
    rw [eq_div_iff hu.ne', mul_comm, h u 1 hu one_pos, one_mul]⟩

/-- **The scalar forcing.** If the weighted production charge average `Σ v_i·φ(v_i) / Σ φ(v_i)` of a
shape positive on the positive reals is monotone on positive vectors and at most `n` times every
entry, over every `Fin n`, then `φ(u) = c/u` with `c > 0`: monotonicity at counts `k + 1` makes
`u·φ(u)` nondecreasing, and the bound at count `2` makes it constant. -/
theorem exists_eq_div_of_shapeMean {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 0 < u → 0 < φ u)
    (hmono : ∀ (n : ℕ) (v w : Fin n → ℝ), (∀ i, 0 < v i) → (∀ i, v i ≤ w i) →
      (∑ i, v i * φ (v i)) / ∑ i, φ (v i) ≤ (∑ i, w i * φ (w i)) / ∑ i, φ (w i))
    (hbound : ∀ (n : ℕ) (v : Fin n → ℝ), (∀ i, 0 < v i) → ∀ q : Fin n,
      (∑ i, v i * φ (v i)) / ∑ i, φ (v i) ≤ n * v q) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → φ u = c / u := by
  have hstep : ∀ s t a : ℝ, 0 < s → s ≤ t → 0 < a → ∀ k : ℕ,
      (k : ℝ) * φ a * (s * φ s - t * φ t + a * (φ t - φ s)) ≤
        t * φ t * φ s - s * φ s * φ t := by
    intro s t a hs hst ha k
    have h := hmono (k + 1) (Fin.cons s fun _ => a) (Fin.cons t fun _ => a)
      (fun i => Fin.cases (by simpa using hs) (fun j => by simpa using ha) i)
      (fun i => Fin.cases (by simpa using hst) (fun j => by simp) i)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hd1 : 0 < φ s + k * φ a := by
      have := hφ s hs; have := hφ a ha; positivity
    have hd2 : 0 < φ t + k * φ a := by
      have := hφ t (hs.trans_le hst); have := hφ a ha; positivity
    rw [div_le_div_iff₀ hd1 hd2] at h
    linarith
  have hmono_h : ∀ s t : ℝ, 0 < s → s ≤ t → s * φ s ≤ t * φ t := by
    intro s t hs hst
    by_contra! hlt
    have hd : 0 < s * φ s - t * φ t := by linarith
    set d := s * φ s - t * φ t with hd_def
    have hA : 0 < 2 * (|φ t - φ s| + 1) := by positivity
    set a := d / (2 * (|φ t - φ s| + 1)) with ha_def
    have ha : 0 < a := div_pos hd hA
    have haD : a * |φ t - φ s| ≤ d / 2 := by
      rw [ha_def, div_mul_eq_mul_div, div_le_div_iff₀ hA two_pos]
      nlinarith [abs_nonneg (φ t - φ s)]
    have hD : d / 2 ≤ d + a * (φ t - φ s) := by
      have := neg_abs_le (φ t - φ s)
      nlinarith
    have hφa := hφ a ha
    have hpos : 0 < φ a * (d / 2) := by positivity
    obtain ⟨k, hk⟩ := exists_nat_gt ((t * φ t * φ s - s * φ s * φ t) / (φ a * (d / 2)))
    rw [div_lt_iff₀ hpos] at hk
    have h1 := hstep s t a hs hst ha k
    have hk0 : (0 : ℝ) ≤ k * φ a := by positivity
    have := mul_le_mul_of_nonneg_left hD hk0
    nlinarith
  have hbd : ∀ ε w : ℝ, 0 < ε → 0 < w → w * φ w ≤ ε * φ ε + 2 * ε * φ w := by
    intro ε w hε hw
    have h := hbound 2 ![ε, w] (fun i => by fin_cases i <;> simp [hε, hw]) 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_ofNat] at h
    rw [div_le_iff₀ (by have := hφ ε hε; have := hφ w hw; positivity)] at h
    linarith
  have hconst : ∀ s t : ℝ, 0 < s → s ≤ t → t * φ t ≤ s * φ s := by
    intro s t hs hst
    by_contra! hlt
    have ht := hs.trans_le hst
    have hφt := hφ t ht
    set e := t * φ t - s * φ s with he_def
    have he : 0 < e := by linarith
    have hε : 0 < min s (e / (4 * φ t)) := lt_min hs (by positivity)
    have hεs : min s (e / (4 * φ t)) ≤ s := min_le_left _ _
    have hεe : min s (e / (4 * φ t)) * φ t ≤ e / 4 := by
      have := min_le_right s (e / (4 * φ t))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h1 := hbd _ t hε ht
    have h2 := hmono_h _ s hε hεs
    linarith
  refine exists_eq_div_of_mul_eq hφ fun a b ha hb => ?_
  rcases le_total a b with hab | hab
  · exact le_antisymm (hmono_h a b ha hab) (hconst a b ha hab)
  · exact le_antisymm (hconst b a hb hab) (hmono_h b a hb hab)

/-- **The two-terminal rule** `R → t₀ | t₁`: one rule with two productions that reference no
rule. At every state its production charges are the charges of the two productions. -/
abbrev twoTerminalGraph : Skeleton (Fin 1) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ _ _ => 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **The two-terminal witness.** At charges `a, b > 0` the two-terminal rule is admissible at
its one rule, its production charges are `a` and `b` at every state, and every shape positive on the
positive reals has a nonnegative fixed point of its equal-share mean-shape operator there. -/
theorem twoTerminalGraph_meanShape_witness :
    ∀ a b : ℝ, 0 < a → 0 < b →
      twoTerminalGraph.IsAdmissibleGrammar 0
        (fun _ (p : Fin 2) => if p.val = 0 then a else b) ∧
      (∀ x : Fin 1 → ℝ,
        twoTerminalGraph.prodChargeFun
            (fun _ (p : Fin 2) => if p.val = 0 then a else b) x 0 (0 : Fin 2) = a ∧
        twoTerminalGraph.prodChargeFun
            (fun _ (p : Fin 2) => if p.val = 0 then a else b) x 0 (1 : Fin 2) = b) ∧
      ∀ φ : ℝ → ℝ, (∀ u : ℝ, 0 < u → 0 < φ u) → ∃ x : Fin 1 → ℝ, 0 ≤ x ∧
        ∀ R, twoTerminalGraph.meanShapeOp
          (fun _ (p : Fin 2) => if p.val = 0 then a else b) twoTerminalGraph.equalShares
          φ x R = x R := by
  intro a b ha hb
  have hpos : twoTerminalGraph.IsPositiveCharge
      (fun _ (p : Fin 2) => if p.val = 0 then a else b) := fun R p => by
    change 0 < (if (p : Fin 2).val = 0 then a else b)
    split_ifs <;> assumption
  refine ⟨⟨fun R => ?_, fun R => ?_, hpos.isActiveCharge 0⟩,
    fun x => ⟨?_, ?_⟩, fun φ hφ => ⟨fun _ => (a * φ a + b * φ b) / (φ a + φ b),
      fun _ => ?_, fun R => ?_⟩⟩
  · rw [Subsingleton.elim R 0]
    exact CountFlow.UsedReaches.refl
  · exact IsProductive.step (0 : Fin 2) fun S hS => (hS rfl).elim
  · simp [twoTerminalGraph]
  · simp [twoTerminalGraph]
  · have := hφ a ha
    have := hφ b hb
    positivity
  · rw [meanShapeOp_apply]
    simp [Fin.sum_univ_two, prodCharge, twoTerminalGraph, equalShares, unitCharge]

/-- **Only the reciprocal shapes give equal contributions.** For a shape positive on the
positive reals: every nonnegative fixed point of the equal-share mean-shape operator, on every
productive skeleton at every positive charge, gives equal contributions
`Q_x(p|R)·γ_x(p)` within every rule iff `φ(u) = c/u` for one `c > 0`. -/
theorem meanShape_equalContribution_forall_iff (φ : ℝ → ℝ)
    (hφ : ∀ u : ℝ, 0 < u → 0 < φ u) :
    (∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.Productive → G.IsPositiveCharge γ → ∀ x : V → ℝ, 0 ≤ x →
          (∀ R, G.meanShapeOp γ G.equalShares φ x R = x R) → ∀ R (p q : G.Production R),
            φ (G.prodChargeFun γ x R p) / (∑ q', φ (G.prodChargeFun γ x R q')) *
                G.prodChargeFun γ x R p =
              φ (G.prodChargeFun γ x R q) / (∑ q', φ (G.prodChargeFun γ x R q')) *
                G.prodChargeFun γ x R q) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → φ u = c / u := by
  constructor
  · intro H
    refine exists_eq_div_of_mul_eq hφ fun a b ha hb => ?_
    obtain ⟨hadm, hpay, hfix⟩ := twoTerminalGraph_meanShape_witness a b ha hb
    obtain ⟨x, hx, hxfix⟩ := hfix φ hφ
    have h := H (Fin 1) inferInstance twoTerminalGraph _ hadm.productive
      hadm.charge_pos x hx hxfix 0 (0 : Fin 2) (1 : Fin 2)
    have hS : 0 < ∑ q', φ (twoTerminalGraph.prodChargeFun
        (fun _ (p : Fin 2) => if p.val = 0 then a else b) x 0 q') :=
      Finset.sum_pos (fun q _ => hφ _ (twoTerminalGraph.prodChargeFun_pos_of_nonneg
        hadm.charge_pos hx 0 q)) ⟨0, Finset.mem_univ _⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj' hS.ne', (hpay x).1,
      (hpay x).2] at h
    linarith
  · rintro ⟨c, hc, hφc⟩ V _ G γ _ hγ x hx _ R p q
    have hu := G.prodChargeFun_pos_of_nonneg hγ hx R
    rw [hφc _ (hu p), hφc _ (hu q), div_div, div_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      mul_comm (G.prodChargeFun γ x R p), mul_comm (G.prodChargeFun γ x R q),
      mul_div_mul_right _ _ (hu p).ne', mul_div_mul_right _ _ (hu q).ne']

/-- **Only the reciprocal shapes are monotone and capped by the cheapest way out.** For a shape
positive on the positive reals: the equal-share mean-shape operator is monotone in the state and
bounded by `n_R·γ_x(q)` for every production `q`, at every nonnegative state, on every skeleton
at every positive charge, iff `φ(u) = c/u` for one `c > 0`. -/
theorem meanShape_mono_and_le_iff (φ : ℝ → ℝ) (hφ : ∀ u : ℝ, 0 < u → 0 < φ u) :
    ((∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ x y : V → ℝ, 0 ≤ x → x ≤ y →
          G.meanShapeOp γ G.equalShares φ x ≤ G.meanShapeOp γ G.equalShares φ y) ∧
      (∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ x : V → ℝ, 0 ≤ x → ∀ R (q : G.Production R),
          G.meanShapeOp γ G.equalShares φ x R ≤ (G.n R : ℝ) * G.prodChargeFun γ x R q)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → φ u = c / u := by
  constructor
  · rintro ⟨H1, H2⟩
    exact exists_eq_div_of_shapeMean hφ
      (shapeMean_mono_of_forall fun V i G γ hγ x y hx hxy =>
        H1 V i G γ hγ x y hx hxy)
      (shapeMean_le_of_forall fun V i G γ hγ x hx R q =>
        H2 V i G γ hγ x hx R q)
  · rintro ⟨c, hc, hφc⟩
    have hanti : AntitoneOn φ (Set.Ioi 0) := fun u hu v hv huv => by
      rw [hφc u hu, hφc v hv]
      exact div_le_div_of_nonneg_left hc.le hu huv
    have hmono : MonotoneOn (fun u => u * φ u) (Set.Ioi 0) := fun u hu v hv _ => by
      have hu' : (0 : ℝ) < u := hu
      have hv' : (0 : ℝ) < v := hv
      simp only [hφc u hu', hφc v hv', mul_div_assoc', mul_div_cancel_left₀ _ hu'.ne',
        mul_div_cancel_left₀ _ hv'.ne', le_refl]
    refine ⟨fun V _ G γ hγ x y hx hxy =>
      G.meanShapeOp_mono_of_antitoneOn hγ isShareVector_equalShares.1 hφ hanti hmono hx hxy,
      fun V _ G γ hγ x hx R q => ?_⟩
    have hu : ∀ p : G.Production R, 0 < G.prodCharge γ x p := G.prodChargeFun_pos_of_nonneg hγ
        hx
        R
    have hh : ∀ p : G.Production R, G.prodCharge γ x p * φ (G.prodCharge γ x p) = c := fun p => by
      rw [hφc _ (hu p), mul_div_assoc', mul_div_cancel_left₀ _ (hu p).ne']
    have hS : 0 < ∑ p, G.equalShares R p * φ (G.prodCharge γ x p) :=
      Finset.sum_pos (fun p _ => mul_pos one_pos (hφ _ (hu p))) ⟨q, Finset.mem_univ _⟩
    have h2 : φ (G.prodCharge γ x q) ≤ ∑ p, φ (G.prodCharge γ x p) :=
      Finset.single_le_sum (fun p _ => (hφ _ (hu p)).le) (Finset.mem_univ q)
    have hq : G.prodChargeFun γ x R q * φ (G.prodCharge γ x q) = c := hh q
    rw [meanShapeOp_apply, div_le_iff₀ hS]
    simp only [equalShares, unitCharge, one_mul, hh, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    calc (Fintype.card (G.Production R) : ℝ) * c
        = ((G.n R : ℝ) * G.prodChargeFun γ x R q) * φ (G.prodCharge γ x q) := by
          rw [mul_assoc, hq]
          rfl
      _ ≤ ((G.n R : ℝ) * G.prodChargeFun γ x R q) * ∑ p, φ (G.prodCharge γ x p) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg _) (hu q).le)

/-- **Boundedness under one growing production charge is weaker than the `n·min` bound.** The shape
`φ(u) = 1/(1+u)` is positive, its equal-share operator is monotone in the nonnegative state on every
skeleton at every positive charge, it is bounded there whenever one production's production charge
is bounded, and it is not `c/u` for any `c`. -/
theorem meanShape_inv_one_add_witness :
    let φ : ℝ → ℝ := fun u => 1 / (1 + u)
    (∀ u : ℝ, 0 < u → 0 < φ u) ∧
    (∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ x y : V → ℝ, 0 ≤ x → x ≤ y →
          G.meanShapeOp γ G.equalShares φ x ≤ G.meanShapeOp γ G.equalShares φ y) ∧
    (∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ (R : V) (q : G.Production R) (B : ℝ), ∃ C : ℝ,
          ∀ x : V → ℝ, 0 ≤ x → G.prodChargeFun γ x R q ≤ B →
            G.meanShapeOp γ G.equalShares φ x R ≤ C) ∧
    ¬ ∃ c : ℝ, ∀ u : ℝ, 0 < u → φ u = c / u := by
  intro φ
  have hφ : ∀ u : ℝ, 0 < u → 0 < φ u := fun u hu => by
    simp only [φ]
    positivity
  have hanti : AntitoneOn φ (Set.Ioi 0) := fun u hu v hv huv => by
    have hu' : (0 : ℝ) < u := hu
    simp only [φ]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hmono : MonotoneOn (fun u => u * φ u) (Set.Ioi 0) := fun u hu v hv huv => by
    have hu' : (0 : ℝ) < u := hu
    have hv' : (0 : ℝ) < v := hv
    simp only [φ, mul_one_div]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨hφ, fun V _ G γ hγ x y hx hxy =>
    G.meanShapeOp_mono_of_antitoneOn hγ isShareVector_equalShares.1 hφ hanti hmono hx hxy,
    fun V _ G γ hγ R q B => ⟨G.n R * (1 + B), fun x hx hB => ?_⟩, ?_⟩
  · have hu : ∀ p : G.Production R, 0 < G.prodCharge γ x p :=
      G.prodChargeFun_pos_of_nonneg hγ hx R
    have hS : 0 < ∑ p, G.equalShares R p * φ (G.prodCharge γ x p) :=
      Finset.sum_pos (fun p _ => mul_pos one_pos (hφ _ (hu p))) ⟨q, Finset.mem_univ _⟩
    have hN : ∑ p, G.equalShares R p * G.prodCharge γ x p * φ (G.prodCharge γ x p) ≤ G.n R := by
      have : ∀ p : G.Production R,
          G.equalShares R p * G.prodCharge γ x p * φ (G.prodCharge γ x p) ≤ 1 := fun p => by
        have := hu p
        simp only [equalShares, unitCharge, one_mul, φ, mul_one_div]
        rw [div_le_one (by linarith)]
        linarith
      calc _ ≤ ∑ _p : G.Production R, (1 : ℝ) := Finset.sum_le_sum fun p _ => this p
        _ = G.n R := by simp [Skeleton.n]
    have hD : φ (G.prodCharge γ x q) ≤ ∑ p, G.equalShares R p * φ (G.prodCharge γ x p) := by
      simp only [equalShares, unitCharge, one_mul]
      exact Finset.single_le_sum (fun p _ => (hφ _ (hu p)).le) (Finset.mem_univ q)
    have huq := hu q
    have hB' : G.prodCharge γ x q ≤ B := hB
    rw [meanShapeOp_apply, div_le_iff₀ hS]
    calc _ ≤ (G.n R : ℝ) := hN
      _ ≤ G.n R * (1 + B) * φ (G.prodCharge γ x q) := by
          simp only [φ, mul_one_div, mul_div_assoc]
          refine le_mul_of_one_le_right (Nat.cast_nonneg _) ((one_le_div (by linarith)).mpr ?_)
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  · rintro ⟨c, hc⟩
    have h1 := hc 1 one_pos
    have h2 := hc 2 two_pos
    simp only [φ] at h1 h2
    norm_num at h1 h2
    linarith

end Skeleton

end PricedGrammars

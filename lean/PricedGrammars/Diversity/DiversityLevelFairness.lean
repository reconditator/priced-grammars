/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityBaseClosedForm
import PricedGrammars.Diversity.DiversityDecoupling
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# Level fairness of the Diversity pricing when nothing cyclic lies below, and the stay factors at a
  single-rule component

Fix a productive skeleton and a rule `R` such that every rule strictly below the
component `C(R)` has an acyclic component. Below `C(R)` the Diversity base is uniform on
derivations, and the Diversity charge of a production is exactly the reciprocal of what its
references leaving the component export. So the probability of a derivation from a rule of `C(R)`
factors over the nodes of its piece (the nodes in `C(R)`): each node contributes its *node factor*,
the row times the charge, which is `Γ̄(T)/n_T` at an exit and `(Γ̄(T)/n_T)·e^{−g(p)}` at a stay `p`,
`g` the stay gain.

When the component is a single rule, `C(A) = {A}`, the factorisation regroups by stays: the base
probability of a derivation from `A` is `Γ̄_D(A)/n_A` times, for each stay `s` applied, the stay
factor `(Γ̄_D(A)/n_A)^{k_s}·e^{−g(s)}`, `k_s` the in-component multiplicity of `s`. The `k_s − 1`
extra exits a stay opens are booked to that stay and the one remaining exit is the leading factor.
Hence the derivations with a given number of stays are equiprobable, for every number, exactly when
all stays of `A` have the same factor.

## Main results

The node factorisation (productive, nothing cyclic strictly below `C(R)`):

* `Skeleton.prob_node_eq_mul_prod_of_mem_component` — the node factorisation, at any rows that
  give the derivations strictly below `C(R)` the probability `1/eff_D`.
* `Skeleton.diversityBase_prob_of_isStayFree` — every stay-free derivation from `R` has base
  probability `Γ̄_D(R)/n_R`; when `R` is acyclic this is `1/|Der(R)|`.
* `Skeleton.diversityRows_prob_of_isStayFree_shares` — at shares `m ≡ 1` strictly below
  `C(R)`, a stay-free derivation with root exit `p` has probability `m_p·Γ̄(R)/n_R`, and the
  stay-free derivations are equiprobable exactly when the exit shares are equal.
* `Skeleton.diversityBase_prob_of_single_stay` — for `C(R) = {R}` with one stay `s` of
  in-component multiplicity `k`, a derivation with `j` stays has probability
  `[(Γ̄/n)·e^{−g(s)}]^j·(Γ̄/n)^{(k−1)j+1}`.
* `Skeleton.diversityBase_prob_of_linear_one_stay` — for a linear `C(R)` with one stay per
  rule, a derivation with `j` stays has the product of the node factors along the forced path.

Stay factors at a single-rule component `C(A) = {A}` (productive, nothing cyclic strictly
below, any number of stays):

* `Skeleton.diversityBase_prob_eq_mul_prod_stayFactor` — the base probability of every
  derivation from `A` is `Γ̄_D(A)/n_A` times the product of the stay factors over the stays
  applied in its piece.
* `Skeleton.prod_map_filter_isStay_piece_eq_pow` — when every stay of `A` has the same factor
  `c`, the product over the stays applied in a piece is `c` to the stay count.
* `Skeleton.exists_stayCount_eq_one` — every stay of `A` is the only stay applied in the
  piece of some derivation from `A`.
* `Skeleton.diversityBase_levelFair_iff` — the derivations from `A` with equal stay counts
  are equiprobable at the base, for every stay count, if and only if any two stays of `A` have
  equal stay factors.

## Modeling decisions

* **Pricing coordinates only.** Every factor is a solved charge, a charge, a solved charge
  through a production, a production count, an in-component multiplicity, a stay gain or an export
  of the Diversity pricing; the probabilities are its output and are never edited.
* **The piece carries the stays.** The stay count reads the piece of the derivation (the nodes in
  the component of the root), as `Skeleton.stayCount` does; its recursion over a node (own
  stay plus the stay counts of the children inside the component) is
  `Skeleton.stayCount_node`, and the splitting of a product over the applications of a piece
  at a node is `Skeleton.prod_map_filter_piece_node`; all three are from `DiversityPricing`.
* **The stays applied are read off the piece** as the multiset `(G.piece τ).uses` filtered by
  `Condensation.IsStay`, classically decided, each application counted once; this is the multiset
  whose size is `Skeleton.stayCount`.
* **Rows given, below read uniformly.** The node factorisation is stated for any rows whose law
  gives every derivation strictly below `C(R)` the probability `1/eff_D`; the Diversity base, and
  the Diversity rows at shares equal to one strictly below, are the two instances used.
* **No cyclicity hypothesis on `A`.** When `A` has no stay the product is empty, the stay count is
  zero and both sides of the equivalence hold.

## Scope

Productive skeletons, the Diversity field, and a rule with no cyclic component
strictly below its own; nothing is claimed when a cyclic component lies strictly below, or for other
pricings. The stay-factor statements and the equivalence are for a component that is a single rule
(with any number of stays); for components of two or more rules only the node factorisation and the
linear one-stay-per-rule case are claimed. The equivalence compares derivations by stay count
only.

## Tags

diversity, level fairness, stay count, stay factor, node factor, exit
-/

@[expose] public section
section NodeFactorisation

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### What lies strictly below a component -/

/-- **Below `C(R)` the Diversity base is uniform**: a derivation from a rule strictly below `R` has
base probability `1/eff_D`. Here `G` is productive and no cyclic component lies strictly below `R`.
-/
theorem prob_diversityBase_of_strictlyBelow (G : Skeleton V) (hG : G.Productive)
    {R : V} (hbelow : Condensation.IsAcyclicStrictlyBelow G R) (S : V)
    (hS : Condensation.StrictlyBelow G S R) (σ : G.Derivation S) :
    σ.prob G.diversityBase.rows = (G.diversityExportVector S)⁻¹ :=
  eq_inv_of_mul_eq_one_left (G.prob_diversityBase_mul_diversityExportVector_of_isAcyclicBelow hG
    (G.isAcyclicBelow_of_strictlyBelow hbelow hS) σ)

/-- **Below `C(R)` the Diversity rows at shares `m ≡ 1` strictly below are the base**: a derivation
from a rule strictly below `R` has probability `1/eff_D` under them. Here `G` is productive and no
cyclic component lies strictly below `R`. -/
theorem prob_diversityRows_of_strictlyBelow (G : Skeleton V) (hG : G.Productive)
    {R : V} (hbelow : Condensation.IsAcyclicStrictlyBelow G R)
    (m : G.ProdFun) (hmbelow : ∀ S, Condensation.StrictlyBelow G S R → ∀ q : G.Production S, m S q
        = 1)
    (S : V) (hS : Condensation.StrictlyBelow G S R) (σ : G.Derivation S) :
    σ.prob (G.diversityRows G.diversityExportVector m) = (G.diversityExportVector S)⁻¹ := by
  classical
  rw [← G.prob_diversityBase_of_strictlyBelow hG hbelow S hS σ]
  refine prob_congr_of_reachClosed
    (D := Finset.univ.filter fun T => Condensation.StrictlyBelow G T R) ?_ ?_ σ (by simpa using hS)
  · intro T hT q U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact G.strictlyBelow_of_strictlyBelow_of_reach hT (Relation.TransGen.single ⟨q, hU⟩)
  · intro T hT q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hcomp : ∀ U ∈ Condensation.component G T, Condensation.StrictlyBelow G U R := fun U hU
        => by
      rcases (Condensation.mem_component_iff G T U).1 hU with rfl | ⟨hTU, _⟩
      · exact hT
      · exact G.strictlyBelow_of_strictlyBelow_of_reach hT hTU
    rw [diversityBase_rows]
    exact ((G.diversityPricing_congr_on_component (fun _ _ _ => rfl)
      (fun U hU q' => hmbelow U (hcomp U hU) q')).2.1 T (Condensation.mem_component_self G T) q)

/-! ### The node factorisation -/

/-- **The node factorisation.** Let the rows `Q` give every derivation from a rule strictly below
`R` the probability `1/eff_D`. At a node of a rule `T` of `C(R)`, the probability is the row
times the Diversity charge of its production times the probabilities of its children inside
`C(R)`: the children leaving the component contribute exactly the charge. -/
theorem prob_node_eq_mul_prod_of_mem_component (G : Skeleton V) {R : V} (Q : G.ProdFun)
    (hQ : ∀ S, Condensation.StrictlyBelow G S R → ∀ σ : G.Derivation S,
      σ.prob Q = (G.diversityExportVector S)⁻¹)
    {T : V} (hT : T ∈ Condensation.component G R) (p : G.Production T)
    (ch : ∀ S, Fin (G.mult T p S) → G.Derivation S) :
    (Derivation.node p ch).prob Q = Q T p * G.diversityCharge T p *
      ∏ c : Σ S : V, Fin (G.mult T p S),
        (if c.1 ∈ Condensation.component G R then (ch c.1 c.2).prob Q else 1) := by
  have hsplit : ∀ c : Σ S : V, Fin (G.mult T p S), (ch c.1 c.2).prob Q =
      (if c.1 ∈ Condensation.component G R then (1 : ℝ) else (G.diversityExportVector c.1)⁻¹) *
        (if c.1 ∈ Condensation.component G R then (ch c.1 c.2).prob Q else 1) := fun c => by
    by_cases hc : c.1 ∈ Condensation.component G R
    · rw [if_pos hc, if_pos hc, one_mul]
    · rw [if_neg hc, if_neg hc, mul_one]
      exact hQ c.1 (Condensation.strictlyBelow_of_mult_ne_zero G hT (Fin.pos c.2).ne' hc) _
  have hcharge : ∏ c : Σ S : V, Fin (G.mult T p S),
      (if c.1 ∈ Condensation.component G R then (1 : ℝ) else (G.diversityExportVector c.1)⁻¹) =
        G.diversityCharge T p := by
    classical
    rw [diversityCharge_eq, Condensation.charge, Condensation.below, Fintype.prod_sigma,
      Finset.prod_filter, ← Finset.prod_inv_distrib, Condensation.component_eq_of_mem G hT]
    refine Finset.prod_congr rfl fun S _ => ?_
    change (∏ _y : Fin (G.mult T p S), if S ∈ Condensation.component G R then (1 : ℝ)
      else (G.diversityExportVector S)⁻¹) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases hS : S ∈ Condensation.component G R
    · rw [if_pos hS, if_neg (not_not.mpr hS), one_pow, inv_one]
    · rw [if_neg hS, if_pos hS, inv_pow]
  rw [Derivation.prob_node, Finset.prod_congr rfl fun c _ => hsplit c, Finset.prod_mul_distrib,
    hcharge, mul_assoc]

/-- At an exit, the node factorisation leaves the row times the charge. Here the exit is a
production of a rule of `C(R)`, the charge is the Diversity charge and the rows `Q` give every
derivation from a rule strictly below `R` the probability `1/eff_D`, `eff_D` the Diversity export
vector at that rule. -/
theorem prob_node_eq_mul_of_isExit (G : Skeleton V) {R : V} (Q : G.ProdFun)
    (hQ : ∀ S, Condensation.StrictlyBelow G S R → ∀ σ : G.Derivation S,
      σ.prob Q = (G.diversityExportVector S)⁻¹)
    {T : V} (hT : T ∈ Condensation.component G R) {p : G.Production T} (hp : Condensation.IsExit G T
        p)
    (ch : ∀ S, Fin (G.mult T p S) → G.Derivation S) :
    (Derivation.node p ch).prob Q = Q T p * G.diversityCharge T p := by
  rw [G.prob_node_eq_mul_prod_of_mem_component Q hQ hT p ch, Finset.prod_eq_one, mul_one]
  intro c _
  rw [if_neg]
  rw [← Condensation.component_eq_of_mem G hT]
  exact G.not_mem_component_of_isExit hp c

/-! ### The stay count of a node -/

/-! ### Stay-free derivations -/

/-- **Stay-free derivations at the base.** With no cyclic component strictly below `C(R)`, every
stay-free derivation from `R` has base probability `Γ̄_D(R)/n_R`; when `R` is acyclic every
derivation from `R` has base probability `1/|Der(R)|`. Here `G` is productive. -/
theorem diversityBase_prob_of_isStayFree (G : Skeleton V) (hG : G.Productive)
    (R : V) (hbelow : Condensation.IsAcyclicStrictlyBelow G R) :
    (∀ τ : G.Derivation R, G.IsStayFree τ →
      τ.prob G.diversityBase.rows = G.diversityBase.solvedCharge R / G.n R) ∧
    (Condensation.IsAcyclicComponent G R → ∀ τ : G.Derivation R,
      τ.prob G.diversityBase.rows = 1 / Nat.card (G.Derivation R)) := by
  refine ⟨fun τ hτ => ?_, fun hR τ => ?_⟩
  · cases τ with
    | node p ch =>
      rw [G.prob_node_eq_mul_of_isExit _ (G.prob_diversityBase_of_strictlyBelow hG hbelow)
        (Condensation.mem_component_self G R) hτ ch]
      exact G.diversityBase_rows_mul_charge_of_isExit hG hτ
  · exact ((G.diversityExportVector_acyclicBelow_count hG
      (G.isAcyclicBelow_of_isAcyclicComponent hbelow hR)).2 R
      ((Condensation.mem_downClosure G R R).2 (Or.inl rfl))).2.2.2.2 τ

/-- **Stay-free derivations at shares equal below.** With no cyclic component strictly below `C(R)`
and shares `m ≡ 1` strictly below `C(R)`, a stay-free derivation from `R` with root exit `p` has
probability `m_p·Γ̄(R)/n_R` at the Diversity field; the stay-free derivations from `R` are
equiprobable exactly when the exit shares of `R` are equal. Here `G` is productive and `m` a share
vector. -/
theorem diversityRows_prob_of_isStayFree_shares (G : Skeleton V) (hG : G.Productive)
    (R : V) (hbelow : Condensation.IsAcyclicStrictlyBelow G R)
    (m : G.ProdFun) (hm : G.IsShareVector m)
    (hmbelow : ∀ S, Condensation.StrictlyBelow G S R → ∀ q : G.Production S, m S q = 1) :
    (∀ p : G.Production R, Condensation.IsExit G R p →
      ∀ ch : ∀ S, Fin (G.mult R p S) → G.Derivation S,
        (Derivation.node p ch).prob (G.diversityRows G.diversityExportVector m) =
          m R p * G.diversityChargedLfp G.diversityExportVector m R / G.n R) ∧
    ((∀ τ τ' : G.Derivation R, G.IsStayFree τ → G.IsStayFree τ' →
        τ.prob (G.diversityRows G.diversityExportVector m) =
          τ'.prob (G.diversityRows G.diversityExportVector m)) ↔
      ∀ p p' : G.Production R, Condensation.IsExit G R p → Condensation.IsExit G R p' →
        m R p = m R p') := by
  have h1 : ∀ p : G.Production R, Condensation.IsExit G R p →
      ∀ ch : ∀ S, Fin (G.mult R p S) → G.Derivation S,
        (Derivation.node p ch).prob (G.diversityRows G.diversityExportVector m) =
          m R p * G.diversityChargedLfp G.diversityExportVector m R / G.n R := by
    intro p hp ch
    rw [G.prob_node_eq_mul_of_isExit _
      (G.prob_diversityRows_of_strictlyBelow hG hbelow m hmbelow)
      (Condensation.mem_component_self G R) hp ch, G.diversityRows_eq_of_isExit _ _ hp,
      diversityCharge_eq, Condensation.charge]
    have := Condensation.below_pos G G.diversityExportVector G.diversityExportVector_pos R p
    field_simp
  refine ⟨h1, ⟨fun h p p' hp hp' => ?_, fun h τ τ' hτ hτ' => ?_⟩⟩
  · have hch : ∀ S, Nonempty (G.Derivation S) := fun S =>
      G.nonempty_derivation_of_isProductive (hG S)
    have := h (.node p fun S _ => (hch S).some) (.node p' fun S _ => (hch S).some) hp hp'
    rw [h1 p hp, h1 p' hp'] at this
    have hW :=
        (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG
            G.diversityExportVector_pos
      hm.1).2 R
    have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    rw [div_left_inj' hn.ne'] at this
    exact mul_right_cancel₀ hW.ne' this
  · cases τ with
    | node p ch =>
      cases τ' with
      | node p' ch' => rw [h1 p hτ ch, h1 p' hτ' ch', h p p' hτ hτ']

/-! ### One stay at a single-rule component -/

/-- The induction behind `diversityBase_prob_of_single_stay`: on a productive skeleton, let
`C(R) = {R}`, with no cyclic component strictly below and exactly one stay `s`, of in-component
multiplicity `k`. Every derivation from `R` with `j` stays has base probability
`[(Γ̄_D(R)/n_R)·e^{−g(s)}]^j·(Γ̄_D(R)/n_R)^{(k−1)j+1}`, `Γ̄_D(R)` the base solved charge of `R`,
`n_R` its production count and `g` the stay gain at the Diversity export vector and equal shares. -/
theorem diversityBase_prob_single_stay_aux (G : Skeleton V) (hG : G.Productive)
    {R : V} (hbelow : Condensation.IsAcyclicStrictlyBelow G R)
    (hC : Condensation.component G R = {R}) (s : G.Production R)
    (hs : ∀ q : G.Production R, Condensation.IsStay G R q ↔ q = s) {T : V} (τ : G.Derivation T)
    (hT : T = R) :
    τ.prob G.diversityBase.rows =
      ((G.diversityBase.solvedCharge R / G.n R) *
          Real.exp (-G.stayGain G.diversityExportVector G.equalShares R s)) ^ G.stayCount τ *
        (G.diversityBase.solvedCharge R / G.n R) ^
          ((Condensation.stayMult G R s - 1) * G.stayCount τ + 1) := by
  classical
  have hQ := G.prob_diversityBase_of_strictlyBelow hG hbelow
  induction τ with
  | node p ch ih =>
    have hT' := hT.symm
    subst hT'
    set us := (G.diversityBase.solvedCharge R / G.n R) *
      Real.exp (-G.stayGain G.diversityExportVector G.equalShares R s) with hus
    set ue := G.diversityBase.solvedCharge R / G.n R with hue
    by_cases hp : Condensation.IsStay G R p
    · have hps := (hs p).1 hp
      subst hps
      set k := Condensation.stayMult G R p with hk
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 :=
        Nat.exists_eq_add_one.mpr ((Condensation.isStay_iff_stayMult_pos G R p).1 hp)
      have hterm : ∀ c : Σ S : V, Fin (G.mult R p S),
          (if c.1 ∈ Condensation.component G R then (ch c.1 c.2).prob G.diversityBase.rows else 1) =
            us ^ (if c.1 ∈ Condensation.component G R then G.stayCount (ch c.1 c.2) else 0) *
              ue ^ ((k - 1) *
                (if c.1 ∈ Condensation.component G R then G.stayCount (ch c.1 c.2) else 0) +
                  (if c.1 ∈ Condensation.component G R then 1 else 0)) := fun c => by
        by_cases hc : c.1 ∈ Condensation.component G R
        · rw [if_pos hc, if_pos hc, if_pos hc]
          exact ih c.1 c.2 (by rw [hC, Finset.mem_singleton] at hc; exact hc)
        · rw [if_neg hc, if_neg hc, if_neg hc]
          simp
      rw [G.prob_node_eq_mul_prod_of_mem_component _ hQ (Condensation.mem_component_self G R) p ch,
        (G.diversityBase_rows_mul_charge hG R p).2, Finset.prod_congr rfl fun c _ => hterm c,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_ite_mem_component_eq_stayMult p, ← hk,
        stayCount_node, if_pos hp, hk']
      simp only [Nat.add_sub_cancel]
      ring
    · have hex : Condensation.IsExit G R p := hp
      rw [G.prob_node_eq_mul_of_isExit _ hQ (Condensation.mem_component_self G R) hex ch,
        G.diversityBase_rows_mul_charge_of_isExit hG hex, stayCount_node, if_neg hp,
        Finset.sum_eq_zero fun c _ => if_neg (G.not_mem_component_of_isExit hex c)]
      simp [ue]

/-- **One stay at a single-rule component.** With no cyclic component strictly below, `C(R) = {R}`
and exactly one stay `s` of in-component multiplicity `k`, every derivation from `R` with `j` stays
has base probability `[(Γ̄_D(R)/n_R)·e^{−g(s)}]^j·(Γ̄_D(R)/n_R)^{(k−1)j+1}`. Here `G` is productive.
-/
theorem diversityBase_prob_of_single_stay (G : Skeleton V) (hG : G.Productive)
    (R : V) (hbelow : Condensation.IsAcyclicStrictlyBelow G R)
    (hC : Condensation.component G R = {R}) (s :
        G.Production R)
    (hs : ∀ q : G.Production R, Condensation.IsStay G R q ↔ q = s) (k : ℕ)
    (hk : Condensation.stayMult G R s = k) (j : ℕ) (τ : G.Derivation R)
    (hτ : G.stayCount τ = j) :
    τ.prob G.diversityBase.rows =
      ((G.diversityBase.solvedCharge R / G.n R) *
          Real.exp (-G.stayGain G.diversityExportVector G.equalShares R s)) ^ j *
        (G.diversityBase.solvedCharge R / G.n R) ^ ((k - 1) * j + 1) := by
  subst hk hτ
  exact G.diversityBase_prob_single_stay_aux hG hbelow hC s hs τ rfl

/-! ### One stay per rule at a linear component -/

/-- The induction behind `diversityBase_prob_of_linear_one_stay`, with the node factors of the stays
and of the exits named `u` and `e`: on a productive skeleton with no cyclic component strictly below
`R`, let `C(R)` be linear with exactly one stay at every rule, and let `Q_0, Q_1, …` be rules of
`C(R)` such that the stay `s(Q_l)` references `Q_{l+1}`. Every derivation from `Q_i` with `j` stays
has base probability `Π_{l<j} u(Q_{l+i}) · e(Q_{j+i})`. -/
theorem diversityBase_prob_linear_one_stay_aux (G : Skeleton V) (hG : G.Productive)
    {R : V} (hbelow : Condensation.IsAcyclicStrictlyBelow G R)
    (hlin : Condensation.IsLinearComponent G R)
    (hone : ∀ S ∈ Condensation.component G R, ∃! p : G.Production S, Condensation.IsStay G S p)
    (Q : ℕ → V) (s : ∀ S : V, G.Production S)
    (hQC : ∀ i, Q i ∈ Condensation.component G R) (hs : ∀ i, Condensation.IsStay G (Q i) (s (Q i)))
    (htarget : ∀ i, G.mult (Q i) (s (Q i)) (Q (i + 1)) ≠ 0) (u e : V → ℝ)
    (hu : ∀ T, G.diversityBase.rows T (s T) * G.diversityCharge T (s T) = u T)
    (he : ∀ T, G.diversityBase.solvedCharge T / G.n T = e T) {T : V} (τ : G.Derivation T)
    (i : ℕ) (hi : Q i = T) :
    τ.prob G.diversityBase.rows =
      (∏ l ∈ Finset.range (G.stayCount τ), u (Q (l + i))) * e (Q (G.stayCount τ + i)) := by
  classical
  have hQ := G.prob_diversityBase_of_strictlyBelow hG hbelow
  induction τ generalizing i with
  | node p ch ih =>
    subst hi
    have hcompQ := Condensation.component_eq_of_mem G (hQC i)
    by_cases hp : Condensation.IsStay G (Q i) p
    · have hps : p = s (Q i) := (hone (Q i) (hQC i)).unique hp (hs i)
      subst hps
      have hle : Condensation.stayMult G (Q i) (s (Q i)) ≤ 1 := hlin.2 (Q i) (hQC i) _
      rw [Condensation.stayMult, hcompQ] at hle
      have hsingle : ∀ S ∈ Condensation.component G R, G.mult (Q i) (s (Q i)) S ≤ 1 := fun S hS =>
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hS) hle
      set c₀ : Σ S : V, Fin (G.mult (Q i) (s (Q i)) S) :=
        ⟨Q (i + 1), ⟨0, Nat.pos_of_ne_zero (htarget i)⟩⟩ with hc₀
      have huniq : ∀ c : Σ S : V, Fin (G.mult (Q i) (s (Q i)) S),
          c.1 ∈ Condensation.component G R → c = c₀ := by
        rintro ⟨S, y⟩ hS
        have hSQ : S = Q (i + 1) := by
          by_contra hne
          have hsub : ({S, Q (i + 1)} : Finset V) ⊆ Condensation.component G R := by
            intro U hU
            rcases Finset.mem_insert.mp hU with rfl | hU
            · exact hS
            · rw [Finset.mem_singleton.mp hU]; exact hQC (i + 1)
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := fun U => G.mult (Q i) (s (Q i)) U) (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair hne] at h2
          have := Fin.pos y
          have := Nat.pos_of_ne_zero (htarget i)
          omega
        subst hSQ
        have h1 := hsingle _ (hQC (i + 1))
        have := y.isLt
        rw [hc₀]
        congr
        ext
        simp only
        omega
      have hprod : (∏ c : Σ S : V, Fin (G.mult (Q i) (s (Q i)) S),
          (if c.1 ∈ Condensation.component G R then (ch c.1 c.2).prob G.diversityBase.rows else 1))
              =
            (ch c₀.1 c₀.2).prob G.diversityBase.rows := by
        rw [Fintype.prod_eq_single c₀ fun c hc => if_neg fun h => hc (huniq c h),
          if_pos (hQC (i + 1))]
      have hsum : (∑ c : Σ S : V, Fin (G.mult (Q i) (s (Q i)) S),
          (if c.1 ∈ Condensation.component G (Q i) then G.stayCount (ch c.1 c.2) else 0)) =
            G.stayCount (ch c₀.1 c₀.2) := by
        rw [hcompQ, Fintype.sum_eq_single c₀ fun c hc => if_neg fun h => hc (huniq c h),
          if_pos (hQC (i + 1))]
      rw [G.prob_node_eq_mul_prod_of_mem_component _ hQ (hQC i) _ ch, hprod, hu,
        ih c₀.1 c₀.2 (i + 1) rfl, stayCount_node, if_pos hp, hsum, add_comm 1,
        Finset.prod_range_succ']
      have e1 : ∀ l, l + 1 + i = l + (i + 1) := fun l => by omega
      simp only [e1, zero_add]
      ring
    · have hex : Condensation.IsExit G (Q i) p := hp
      rw [G.prob_node_eq_mul_of_isExit _ hQ (hQC i) hex ch,
        G.diversityBase_rows_mul_charge_of_isExit hG hex, stayCount_node, if_neg hp,
        Finset.sum_eq_zero fun c _ => if_neg (G.not_mem_component_of_isExit hex c), he]
      simp

/-- **One stay per rule at a linear component.** With no cyclic component strictly below, `C(R)`
linear with exactly one stay at every rule, and the forced path `Q_0 = R`, `Q_{i+1}` the target in
`C(R)` of the stay `s(Q_i)`, every derivation from `R` with `j` stays has base probability `Π_{i<j}
(Γ̄_D(Q_i)/n_{Q_i})·e^{−g(s(Q_i))} · Γ̄_D(Q_j)/n_{Q_j}`. Here `G` is productive. -/
theorem diversityBase_prob_of_linear_one_stay (G : Skeleton V) (hG : G.Productive)
    (R : V) (hbelow : Condensation.IsAcyclicStrictlyBelow G R)
    (hlin : Condensation.IsLinearComponent G R)
    (hone : ∀ S ∈ Condensation.component G R, ∃! p : G.Production S, Condensation.IsStay G S p)
    (Q : ℕ → V) (s : ∀ S : V, G.Production S) (hQ0 : Q 0 = R)
    (hQC : ∀ i, Q i ∈ Condensation.component G R) (hs : ∀ i, Condensation.IsStay G (Q i) (s (Q i)))
    (htarget : ∀ i, G.mult (Q i) (s (Q i)) (Q (i + 1)) ≠ 0) (j : ℕ) (τ : G.Derivation R)
    (hτ : G.stayCount τ = j) :
    τ.prob G.diversityBase.rows =
      (∏ i ∈ Finset.range j, (G.diversityBase.solvedCharge (Q i) / G.n (Q i)) *
          Real.exp (-G.stayGain G.diversityExportVector G.equalShares (Q i) (s (Q i)))) *
        (G.diversityBase.solvedCharge (Q j) / G.n (Q j)) := by
  subst hτ
  exact G.diversityBase_prob_linear_one_stay_aux hG hbelow hlin hone Q s hQC hs htarget
    (fun T => (G.diversityBase.solvedCharge T / G.n T) *
      Real.exp (-G.stayGain G.diversityExportVector G.equalShares T (s T)))
    (fun T => G.diversityBase.solvedCharge T / G.n T)
    (fun T => (G.diversityBase_rows_mul_charge hG T (s T)).2) (fun _ => rfl) τ 0 hQ0

end Skeleton

end PricedGrammars

end NodeFactorisation

section StayFactors

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The stay factors at a single-rule component.** Let `C(A) = {A}` with no cyclic component
strictly below. At the Diversity base, every derivation from `A` has probability `Γ̄_D(A)/n_A` times
the product, over the stays applied in its piece (each counted once per application), of the factor
`(Γ̄_D(A)/n_A)^{k_s}·e^{−g(s)}`, `k_s` the in-component multiplicity of the stay `s` and `g` the
stay gain at the base. Here `G` is productive. -/
theorem diversityBase_prob_eq_mul_prod_stayFactor (G : Skeleton V) (hG : G.Productive)
    (A : V) (hbelow : Condensation.IsAcyclicStrictlyBelow G A)
    (hC : Condensation.component G A = {A}) (τ : G.Derivation A) :
    τ.prob G.diversityBase.rows =
      (G.diversityBase.solvedCharge A / G.n A) *
        (((G.piece τ).uses.filter fun q => Condensation.IsStay G q.1 q.2).map fun q =>
          (G.diversityBase.solvedCharge q.1 / G.n q.1) ^ Condensation.stayMult G q.1 q.2 *
            Real.exp (-G.stayGain G.diversityExportVector G.equalShares q.1 q.2)).prod := by
  have hQ := G.prob_diversityBase_of_strictlyBelow hG hbelow
  suffices h : ∀ {T : V} (σ : G.Derivation T), T = A →
      σ.prob G.diversityBase.rows =
        (G.diversityBase.solvedCharge A / G.n A) *
          (((G.piece σ).uses.filter fun q => Condensation.IsStay G q.1 q.2).map fun q =>
            (G.diversityBase.solvedCharge q.1 / G.n q.1) ^ Condensation.stayMult G q.1 q.2 *
              Real.exp (-G.stayGain G.diversityExportVector G.equalShares q.1 q.2)).prod from h τ
                  rfl
  intro T σ hT
  induction σ with
  | @node R p ch ih =>
    subst R
    rw [prod_map_filter_piece_node]
    by_cases hp : Condensation.IsStay G A p
    · rw [G.prob_node_eq_mul_prod_of_mem_component _ hQ (Condensation.mem_component_self G A) p ch,
        (G.diversityBase_rows_mul_charge hG A p).2, if_pos hp]
      have hterm : ∀ c : Σ S : V, Fin (G.mult A p S),
          (if c.1 ∈ Condensation.component G A then (ch c.1 c.2).prob G.diversityBase.rows else 1) =
            (G.diversityBase.solvedCharge A / G.n A) ^
                (if c.1 ∈ Condensation.component G A then 1 else 0) *
              (if c.1 ∈ Condensation.component G A then
                (((G.piece (ch c.1 c.2)).uses.filter fun q => Condensation.IsStay G q.1 q.2).map
                  fun q =>
                    (G.diversityBase.solvedCharge q.1 / G.n q.1) ^
                        Condensation.stayMult G q.1 q.2 *
                      Real.exp (-G.stayGain G.diversityExportVector G.equalShares q.1 q.2)).prod
              else 1) := fun c => by
        by_cases hc : c.1 ∈ Condensation.component G A
        · rw [if_pos hc, if_pos hc, if_pos hc, pow_one]
          exact ih c.1 c.2 (by rw [hC, Finset.mem_singleton] at hc; exact hc)
        · rw [if_neg hc, if_neg hc, if_neg hc, pow_zero, one_mul]
      rw [Finset.prod_congr rfl fun c _ => hterm c, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, G.sum_ite_mem_component_eq_stayMult p]
      ring
    · have hex : Condensation.IsExit G A p := hp
      rw [G.prob_node_eq_mul_of_isExit _ hQ (Condensation.mem_component_self G A) hex ch,
        G.diversityBase_rows_mul_charge_of_isExit hG hex, if_neg hp, one_mul,
        Finset.prod_eq_one fun c _ => if_neg (G.not_mem_component_of_isExit hex c), mul_one]

open Classical in
/-- **Equal stay factors give a power of the stay count.** At a single-rule component `C(A) = {A}`,
if every stay of `A` has the factor `c`, the product of the factors over the stays applied in the
piece of a derivation from `A` is `c` to its stay count. -/
theorem prod_map_filter_isStay_piece_eq_pow (G : Skeleton V) {A : V}
    (hC : Condensation.component G A = {A}) (f : (Σ U : V, (Condensation.cutGraph G).Production U)
        → ℝ)
    (c : ℝ) (hf : ∀ s : G.Production A, Condensation.IsStay G A s → f ⟨A, s⟩ = c)
    (τ : G.Derivation A) :
    (((G.piece τ).uses.filter fun q => Condensation.IsStay G q.1 q.2).map f).prod =
      c ^ G.stayCount τ := by
  suffices h : ∀ {T : V} (σ : G.Derivation T), T = A →
      (((G.piece σ).uses.filter fun q => Condensation.IsStay G q.1 q.2).map f).prod =
        c ^ G.stayCount σ from h τ rfl
  intro T σ hT
  induction σ with
  | @node R p ch ih =>
    subst R
    rw [prod_map_filter_piece_node, stayCount_node, pow_add, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    · by_cases hp : Condensation.IsStay G A p
      · rw [if_pos hp, if_pos hp, pow_one]
        exact hf p hp
      · rw [if_neg hp, if_neg hp, pow_zero]
    · refine Finset.prod_congr rfl fun d _ => ?_
      by_cases hd : d.1 ∈ Condensation.component G A
      · rw [if_pos hd, if_pos hd]
        exact ih d.1 d.2 (by rw [hC, Finset.mem_singleton] at hd; exact hd)
      · rw [if_neg hd, if_neg hd, pow_zero]

open Classical in
/-- **A derivation with exactly one stay.** On a productive skeleton, at a
single-rule component `C(A) = {A}`, every stay `s` of `A` is the only stay applied in the piece of
some derivation from `A`: its stay count is one, and the product of any factor over the stays
applied in its piece is the factor of `s`. -/
theorem exists_stayCount_eq_one (G : Skeleton V) (hG : G.Productive)
    {A : V} (hC : Condensation.component G A = {A}) {s : G.Production A} (hs : Condensation.IsStay G
        A s)
        :
    ∃ τ : G.Derivation A, G.stayCount τ = 1 ∧
      ∀ f : (Σ U : V, (Condensation.cutGraph G).Production U) → ℝ,
        (((G.piece τ).uses.filter fun q => Condensation.IsStay G q.1 q.2).map f).prod =
          f ⟨A, s⟩ := by
  obtain ⟨S, hS, e, he⟩ := Condensation.exists_isExit_of_productive G hG A
  rw [hC, Finset.mem_singleton] at hS
  subst hS
  let w : ∀ U, G.Derivation U := fun U => (G.nonempty_derivation_of_isProductive (hG U)).some
  let σ : G.Derivation S := .node e fun U _ => w U
  have hσc : G.stayCount σ = 0 := by
    rw [stayCount_node, if_neg he,
      Finset.sum_eq_zero fun c _ => if_neg (G.not_mem_component_of_isExit he c), add_zero]
  have hσf : ∀ f : (Σ U : V, (Condensation.cutGraph G).Production U) → ℝ,
      (((G.piece σ).uses.filter fun q => Condensation.IsStay G q.1 q.2).map f).prod = 1 :=
    fun f => by
      rw [prod_map_filter_piece_node, if_neg he, one_mul,
        Finset.prod_eq_one fun c _ => if_neg (G.not_mem_component_of_isExit he c)]
  let ch : ∀ U, Fin (G.mult S s U) → G.Derivation U := fun U _ =>
    if h : S = U then h ▸ σ else w U
  have hch : ∀ U (i : Fin (G.mult S s U)), U ∈ Condensation.component G S →
      G.stayCount (ch U i) = 0 ∧
        ∀ f : (Σ U : V, (Condensation.cutGraph G).Production U) → ℝ,
          (((G.piece (ch U i)).uses.filter fun q => Condensation.IsStay G q.1 q.2).map f).prod =
            1 := by
    intro U i hU
    rw [hC, Finset.mem_singleton] at hU
    subst hU
    simp only [ch, dif_pos rfl]
    exact ⟨hσc, hσf⟩
  have hin : ∀ c : Σ U : V, Fin (G.mult S s U),
      (if c.1 ∈ Condensation.component G S then G.stayCount (ch c.1 c.2) else 0) = 0 ∧
        ∀ f : (Σ U : V, (Condensation.cutGraph G).Production U) → ℝ,
          (if c.1 ∈ Condensation.component G S then
            (((G.piece (ch c.1 c.2)).uses.filter fun q => Condensation.IsStay G q.1 q.2).map
              f).prod else 1) = 1 := fun c => by
    by_cases hc : c.1 ∈ Condensation.component G S
    · simp only [if_pos hc]
      exact hch c.1 c.2 hc
    · exact ⟨if_neg hc, fun _ => if_neg hc⟩
  refine ⟨.node s ch, ?_, fun f => ?_⟩
  · rw [stayCount_node, if_pos hs, Finset.sum_eq_zero fun c _ => (hin c).1, add_zero]
  · rw [prod_map_filter_piece_node, if_pos hs, Finset.prod_eq_one fun c _ => (hin c).2 f,
      mul_one]

/-- **Level fairness at a single-rule component, exactly.** Let `C(A) = {A}` with no cyclic
component strictly below, on a productive skeleton. At the Diversity base, the
derivations from `A` with the same stay count are equiprobable, for every stay count, exactly when
all stays `s` of `A` have the same factor `(Γ̄_D(A)/n_A)^{k_s}·e^{−g(s)}`, `k_s` the in-component
multiplicity of `s` and `g` the stay gain at the base. -/
theorem diversityBase_levelFair_iff (G : Skeleton V) (hG : G.Productive)
    (A : V) (hbelow : Condensation.IsAcyclicStrictlyBelow G A)
    (hC : Condensation.component G A = {A}) :
    (∀ (j : ℕ) (τ τ' : G.Derivation A), G.stayCount τ = j → G.stayCount τ' = j →
        τ.prob G.diversityBase.rows = τ'.prob G.diversityBase.rows) ↔
      ∀ s s' : G.Production A, Condensation.IsStay G A s → Condensation.IsStay G A s' →
        (G.diversityBase.solvedCharge A / G.n A) ^ Condensation.stayMult G A s *
            Real.exp (-G.stayGain G.diversityExportVector G.equalShares A s) =
          (G.diversityBase.solvedCharge A / G.n A) ^ Condensation.stayMult G A s' *
            Real.exp (-G.stayGain G.diversityExportVector G.equalShares A s') := by
  classical
  have hfac := G.diversityBase_prob_eq_mul_prod_stayFactor hG A hbelow hC
  constructor
  · intro h s s' hs hs'
    obtain ⟨τ, hτc, hτf⟩ := G.exists_stayCount_eq_one hG hC hs
    obtain ⟨τ', hτc', hτf'⟩ := G.exists_stayCount_eq_one hG hC hs'
    have heq := h 1 τ τ' hτc hτc'
    rw [hfac τ, hfac τ', hτf, hτf'] at heq
    have hW : 0 < G.diversityBase.solvedCharge A := by
      rw [diversityBase_solvedCharge]
      exact (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG
        G.diversityExportVector_pos isShareVector_equalShares.1).2 A
    have hn : (0 : ℝ) < G.n A := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero A))
    exact mul_left_cancel₀ (div_pos hW hn).ne' heq
  · intro h j τ τ' hτ hτ'
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ s : G.Production A, Condensation.IsStay G A s →
        (G.diversityBase.solvedCharge A / G.n A) ^ Condensation.stayMult G A s *
          Real.exp (-G.stayGain G.diversityExportVector G.equalShares A s) = c := by
      by_cases h0 : ∃ s₀ : G.Production A, Condensation.IsStay G A s₀
      · obtain ⟨s₀, hs₀⟩ := h0
        exact ⟨_, fun s hs => h s s₀ hs hs₀⟩
      · exact ⟨1, fun s hs => absurd ⟨s, hs⟩ h0⟩
    rw [hfac τ, hfac τ', G.prod_map_filter_isStay_piece_eq_pow hC _ c hc τ,
      G.prod_map_filter_isStay_piece_eq_pow hC _ c hc τ', hτ, hτ']

end Skeleton

end PricedGrammars

end StayFactors

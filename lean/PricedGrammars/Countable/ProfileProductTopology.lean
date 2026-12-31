/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The bounded-charge profiles have empty interior in the product topology

Give the shares the product topology (convergence share by share), and the share profiles the
subspace topology: a neighbourhood of a profile then constrains the shares of finitely many
productions, hence of finitely many rules. Under a charge floor, if production paths of every
length avoid every finite rule set, every share profile can be changed off any finite set of rules
into one that is not of bounded charge: along disjoint paths of growing length `L`, each rule at
its first visit gives its path production all but `1/(L + 1)²` of its share, and the least fixed
point at the path's start is then at least `L·γ_min/2`. So the bounded-charge profiles have empty
interior among the share profiles.

## Main definitions

* `CountableSkeleton.concentratedShares` — shares `(1 − ε_R)·[p = c R] + ε_R·m_p` concentrated on
  chosen productions.

## Main results

* `CountableSkeleton.isShareProfile_concentratedShares` — concentrated shares of a share profile
  are a share profile when `0 < ε ≤ 1` and `ε = 1` where nothing is chosen.
* `CountableSkeleton.inv_add_div_le_of_fixed` — one step along a path at any fixed point, through a
  production of share at most one that references `S`, the other productions of the rule having
  share at most `e` in total: `((γ_min + x(S))⁻¹ + e/γ_min)⁻¹ ≤ x(R)`.
* `CountableSkeleton.ofReal_mul_half_le_of_path` — a concentrated path of length `L` forces
  `x(R_0) ≥ L·γ_min/2` at every fixed point, where `γ_min` is positive and finite.
* `CountableSkeleton.exists_eqOn_not_mem_boundedChargeProfiles` — under a charge floor and the
  path condition, every share profile agrees on any finite set of rows with a share profile that
  is not of bounded charge.
* `CountableSkeleton.interior_boundedChargeProfiles_eq_empty` — under a charge floor and the path
  condition, the bounded-charge profiles have empty interior among the share profiles in the
  product topology.

## Modeling decisions

* **The product topology** is Mathlib's product topology on `∀ R, G.Production R → [0, ∞]`, with
  the subspace topology on the share profiles; no new topology is defined. The rule-wise statement
  `exists_eqOn_not_mem_boundedChargeProfiles` is the stronger form: agreement on whole rows of a
  finite rule set.
* **The path condition** reads "production paths of every length avoid every finite rule set": for
  every finite `F` and every `n`, rules `P 0, …, P n` outside `F` with a production of `P k`
  referencing `P (k + 1)` for `k < n`. Paths may revisit rules; the construction concentrates each
  rule on the production of its first visit.
* **No upper charge bound and no bound on the number of references per production** are used; the
  charge floor is used for the step bound and to make `γ_min` positive and finite.

## Scope

* On finitely many rules the path condition fails (a path of length `n` avoiding the finite set of
  all rules does not exist), and the statement is vacuous there; the reading with finitely many
  rules (on a productive skeleton every share profile is of bounded charge) is not restated here.
* Openness of the bounded-charge profiles in the uniform metric is in
  `PricedGrammars.Countable.BoundedChargeProfiles`, not here.

## Tags

countable skeleton, bounded-charge profile, product topology, interior, share profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Shares concentrated on chosen productions -/

open Classical in
variable (G) in
/-- **Shares concentrated on chosen productions**: at a rule `R` with a chosen production `c R`, the
shares `(1 − ε_R)·[p = c R] + ε_R·m_p`; at a rule with no choice, `ε_R·m_p`. The difference is that
of `[0, ∞]`: it is `0` when `ε_R > 1`. -/
def concentratedShares (m : ∀ R, G.Production R → ℝ≥0∞) (c : ∀ R, Option (G.Production R))
    (ε : V → ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R q => (if c R = some q then 1 - ε R else 0) + ε R * m R q

open Classical in
theorem concentratedShares_apply (m : ∀ R, G.Production R → ℝ≥0∞)
    (c : ∀ R, Option (G.Production R)) (ε : V → ℝ≥0∞) (R : V) (q : G.Production R) :
    G.concentratedShares m c ε R q = (if c R = some q then 1 - ε R else 0) + ε R * m R q := rfl

/-- At a rule with no chosen production and `ε_R = 1`, the concentrated shares are the shares. -/
theorem concentratedShares_of_eq_none {m : ∀ R, G.Production R → ℝ≥0∞}
    {c : ∀ R, Option (G.Production R)} {ε : V → ℝ≥0∞} {R : V} (hc : c R = none)
    (hε : ε R = 1) : G.concentratedShares m c ε R = m R := by
  funext q
  simp [concentratedShares_apply, hc, hε]

/-- **The concentrated shares of a share profile are a share profile** when `0 < ε ≤ 1` and `ε = 1`
at every rule with no chosen production. -/
theorem isShareProfile_concentratedShares {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsShareProfile m) {c : ∀ R, Option (G.Production R)} {ε : V → ℝ≥0∞}
    (hε0 : ∀ R, 0 < ε R) (hε1 : ∀ R, ε R ≤ 1) (hnone : ∀ R, c R = none → ε R = 1) :
    G.IsShareProfile (G.concentratedShares m c ε) := by
  classical
  have hεt : ∀ R, ε R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hε1 R)
  refine ⟨fun R q => ⟨?_, ?_⟩, fun R => ?_⟩
  · rw [concentratedShares_apply]
    exact (ENNReal.mul_pos (hε0 R).ne' (hm.1 R q).1.ne').trans_le le_add_self
  · rw [concentratedShares_apply]
    refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top (hεt R) (hm.1 R q).2⟩
    split_ifs
    · exact ENNReal.sub_ne_top ENNReal.one_ne_top
    · exact ENNReal.zero_ne_top
  · rw [shareScale_apply]
    simp only [concentratedShares_apply]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ← shareScale_apply, hm.2 R, mul_one]
    rcases hcR : c R with _ | q₀
    · simp [hnone R hcR]
    · have : ∀ q, (some q₀ = some q) = (q = q₀) := fun q => propext ⟨fun h => (Option.some_inj.mp
        h).symm, fun h => by rw [h]⟩
      simp only [this]
      rw [tsum_ite_eq, tsub_add_cancel_of_le (hε1 R)]

open Classical in
/-- **One step of a concentrated path**: at a fixed point `x` of the charged operator at shares `m`,
at a rule `R` whose production `p` carries share at most one, references `S`, and leaves total
share at most `e` to the other productions, `((γ_min + x(S))⁻¹ + e/γ_min)⁻¹ ≤ x(R)`. -/
theorem inv_add_div_le_of_fixed {R : V} {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x R = x R) {p : G.Production R} {S : V}
    (hS : G.mult R p S ≠ 0) (hp : m R p ≤ 1) {e : ℝ≥0∞}
    (hrest : ∑' q, (if q = p then 0 else m R q) ≤ e) :
    ((G.leastCharge γ + x S)⁻¹ + e / G.leastCharge γ)⁻¹ ≤ x R := by
  rw [← hfix, chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr ?_
  rw [ENNReal.tsum_eq_add_tsum_ite p]
  refine add_le_add ?_ ?_
  · calc m R p / G.prodCharge γ x p ≤ 1 / (G.leastCharge γ + x S) :=
          ENNReal.div_le_div hp ((add_le_add (leastCharge_le γ R p) le_rfl).trans
            (add_le_prodCharge γ x hS))
      _ = (G.leastCharge γ + x S)⁻¹ := one_div _
  · calc ∑' q, (if q = p then 0 else m R q / G.prodCharge γ x q)
        ≤ ∑' q, (if q = p then 0 else m R q) / G.leastCharge γ := by
          refine ENNReal.tsum_le_tsum fun q => ?_
          split_ifs
          · simp
          · exact ENNReal.div_le_div_left ((leastCharge_le γ R q).trans (le_prodCharge γ x q)) _
      _ = (∑' q, (if q = p then 0 else m R q)) / G.leastCharge γ := by
          simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ ≤ e / G.leastCharge γ := by gcongr

/-- **The arithmetic of a concentrated path**: for `g > 0`, `k < L` and `e ≤ 1/(L + 1)²`,
a value at least `k·g/2` one step down gives at least `(k + 1)·g/2`. -/
theorem ofReal_succ_mul_half_le {g : ℝ} (hg : 0 < g) {k L : ℕ} (hk : k < L) {e : ℝ≥0∞}
    (he : e ≤ ENNReal.ofReal (1 / ((L : ℝ) + 1) ^ 2)) {u : ℝ≥0∞}
    (hu : ENNReal.ofReal (k * g / 2) ≤ u) :
    ENNReal.ofReal ((k + 1) * g / 2) ≤ ((ENNReal.ofReal g + u)⁻¹ + e / ENNReal.ofReal g)⁻¹ := by
  have hk' : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
  calc ENNReal.ofReal ((k + 1) * g / 2)
      ≤ ENNReal.ofReal (((g + k * g / 2)⁻¹ + 1 / ((L : ℝ) + 1) ^ 2 / g)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_inv_comm₀ (by positivity) (by positivity)]
        rw [show (g + k * g / 2)⁻¹ + 1 / ((L : ℝ) + 1) ^ 2 / g =
          (2 / (k + 2) + 1 / ((L : ℝ) + 1) ^ 2) / g by field_simp; ring]
        rw [show ((k + 1) * g / 2)⁻¹ = (2 / (k + 1)) / g by field_simp]
        refine div_le_div_of_nonneg_right ?_ hg.le
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    _ = ((ENNReal.ofReal g + ENNReal.ofReal (k * g / 2))⁻¹ +
          ENNReal.ofReal (1 / ((L : ℝ) + 1) ^ 2) / ENNReal.ofReal g)⁻¹ := by
        rw [← ENNReal.ofReal_add hg.le (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_div_of_pos hg, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_inv_of_pos (by positivity)]
    _ ≤ ((ENNReal.ofReal g + u)⁻¹ + e / ENNReal.ofReal g)⁻¹ := by
        gcongr

open Classical in
/-- **A path of concentrated rules forces a large fixed point**: if along a path of productions
`R_0 → R_1 → ⋯ → R_L` (`L > 0`) every rule at its first occurrence gives its path production share
at most one and the others share at most `1/(L + 1)²` in total, then every fixed point `x` of the
charged operator has `x(R_0) ≥ L·γ_min/2`, with `γ_min = g` finite and positive. -/
theorem ofReal_mul_half_le_of_path {γ : ∀ R, G.Production R → ℝ≥0} {g : ℝ} (hg : 0 < g)
    (hγ : G.leastCharge γ = ENNReal.ofReal g) {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hx : G.chargedPhiAtShares γ m x = x) {L : ℕ} (hL : 0 < L) {P : ℕ → V}
    {Qp : ∀ k, G.Production (P k)} (hstep : ∀ k < L, G.mult (P k) (Qp k) (P (k + 1)) ≠ 0)
    (hconc : ∀ k < L, (∀ j < k, P j ≠ P k) → m (P k) (Qp k) ≤ 1 ∧
      ∑' q, (if q = Qp k then 0 else m (P k) q) ≤ ENNReal.ofReal (1 / ((L : ℝ) + 1) ^ 2)) :
    ENNReal.ofReal (L * g / 2) ≤ x (P 0) := by
  have key : ∀ t k, k < L → (∀ j < k, P j ≠ P k) →
      ENNReal.ofReal ((min t (L - k) : ℕ) * g / 2) ≤ x (P k) := by
    intro t
    induction t with
    | zero => intro k _ _; simp
    | succ t ih =>
      intro k hk hfirst
      have hbound : ENNReal.ofReal ((min t (L - (k + 1)) : ℕ) * g / 2) ≤ x (P (k + 1)) := by
        rcases Nat.lt_or_ge (k + 1) L with hk1 | hk1
        · have hex : ∃ j, P j = P (k + 1) := ⟨k + 1, rfl⟩
          set k₀ := Nat.find hex with hk₀
          have hk₀le : k₀ ≤ k + 1 := Nat.find_min' hex rfl
          have hk₀eq : P k₀ = P (k + 1) := Nat.find_spec hex
          have hk₀first : ∀ j < k₀, P j ≠ P k₀ := fun j hj h =>
            Nat.find_min hex hj (h.trans hk₀eq)
          have h1 := ih k₀ (by omega) hk₀first
          rw [hk₀eq] at h1
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
          gcongr
        · have : L - (k + 1) = 0 := by omega
          simp [this]
      have hmin : (min (t + 1) (L - k) : ℕ) = min t (L - (k + 1)) + 1 := by omega
      rw [hmin]
      obtain ⟨h1, h2⟩ := hconc k hk hfirst
      have hstepx := inv_add_div_le_of_fixed (congrFun hx (P k)) (hstep k hk) h1 h2
      rw [hγ] at hstepx
      refine le_trans ?_ hstepx
      have := ofReal_succ_mul_half_le hg (k := min t (L - (k + 1))) (L := L) (by omega)
        le_rfl hbound
      push_cast at this ⊢
      exact this
  have h0 := key L 0 hL (fun j hj => absurd hj (Nat.not_lt_zero j))
  simpa using h0

open Classical in
/-- At a rule with chosen production `p` and `ε_R ≤ 1`, the concentrated shares of a share profile
give `p` at most one and the other productions at most `ε_R` in total. -/
theorem concentratedShares_le_one_and_tsum_le {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsShareProfile m) {c : ∀ R, Option (G.Production R)} {ε : V → ℝ≥0∞} {R : V}
    (hε1 : ε R ≤ 1) {p : G.Production R} (hc : c R = some p) :
    G.concentratedShares m c ε R p ≤ 1 ∧
      ∑' q, (if q = p then 0 else G.concentratedShares m c ε R q) ≤ ε R := by
  have hmR : ∑' q, m R q = 1 := hm.2 R
  refine ⟨?_, ?_⟩
  · rw [concentratedShares_apply, if_pos hc]
    calc 1 - ε R + ε R * m R p ≤ 1 - ε R + ε R * 1 := by
          gcongr
          exact hmR ▸ ENNReal.le_tsum p
      _ = 1 := by rw [mul_one, tsub_add_cancel_of_le hε1]
  · calc ∑' q, (if q = p then 0 else G.concentratedShares m c ε R q)
        ≤ ∑' q, ε R * m R q := by
          refine ENNReal.tsum_le_tsum fun q => ?_
          split_ifs with hq
          · exact zero_le
          · rw [concentratedShares_apply, hc, if_neg (fun h => hq (Option.some_inj.mp h).symm),
              zero_add]
      _ = ε R := by rw [ENNReal.tsum_mul_left, hmR, mul_one]

/-- **Every finite set of rows can be kept while losing bounded charge**: under a charge floor, if
production paths of every length avoid every finite rule set, then for every share profile `m` and
every finite rule set `F` there is a share profile agreeing with `m` on the rows of `F` that is not
a bounded-charge profile. -/
theorem exists_eqOn_not_mem_boundedChargeProfiles {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ)
    (hpath : ∀ (F : Finset V) (n : ℕ), ∃ (P : ℕ → V) (Q : ∀ k, G.Production (P k)),
      (∀ k < n, G.mult (P k) (Q k) (P (k + 1)) ≠ 0) ∧ ∀ k ≤ n, P k ∉ F)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) (F : Finset V) :
    ∃ m', G.IsShareProfile m' ∧ (∀ R ∈ F, m' R = m R) ∧ m' ∉ G.boundedChargeProfiles γ := by
  classical
  obtain ⟨P0, -, -, -⟩ := hpath ∅ 0
  have hg0 : G.leastCharge γ ≠ 0 := ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne'
  have hgt : G.leastCharge γ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (leastCharge_le γ (P0 0) (G.nonempty _).some)
  set gr := (G.leastCharge γ).toReal with hgrdef
  have hgr : 0 < gr := ENNReal.toReal_pos hg0 hgt
  have hgg : G.leastCharge γ = ENNReal.ofReal gr := (ENNReal.ofReal_toReal hgt).symm
  set L : ℕ → ℕ := fun n => ⌈2 * (n : ℝ) / gr⌉₊ + 1 with hLdef
  have hL0 : ∀ n, 0 < L n := fun n => Nat.succ_pos _
  have hLn : ∀ n : ℕ, (n : ℝ) ≤ L n * gr / 2 := fun n => by
    have h := Nat.le_ceil (2 * (n : ℝ) / gr)
    rw [div_le_iff₀ hgr] at h
    simp only [hLdef]
    push_cast
    nlinarith
  choose Pc Qc hPQ using hpath
  let S : ℕ → Finset V := fun n =>
    Nat.rec F (fun n Sn => Sn ∪ (Finset.range (L n + 1)).image (Pc Sn (L n))) n
  have hS0 : S 0 = F := rfl
  have hSsucc : ∀ n, S (n + 1) = S n ∪ (Finset.range (L n + 1)).image (Pc (S n) (L n)) :=
    fun _ => rfl
  let path : ℕ → ℕ → V := fun n => Pc (S n) (L n)
  let prod : ∀ n k, G.Production (path n k) := fun n => Qc (S n) (L n)
  have hstep : ∀ n, ∀ k < L n, G.mult (path n k) (prod n k) (path n (k + 1)) ≠ 0 :=
    fun n => (hPQ (S n) (L n)).1
  have havoid : ∀ n, ∀ k ≤ L n, path n k ∉ S n := fun n => (hPQ (S n) (L n)).2
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hSsucc]
    exact Finset.subset_union_left
  have hin : ∀ n k, k ≤ L n → path n k ∈ S (n + 1) := fun n k hk => by
    rw [hSsucc]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
  have hF : ∀ n, F ⊆ S n := fun n => hS0 ▸ hmono (Nat.zero_le n)
  have hdisj : ∀ n n' k k', k ≤ L n → k' ≤ L n' → path n k = path n' k' → n = n' := by
    intro n n' k k' hk hk' h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact havoid n' k' hk' (h ▸ hmono hlt (hin n k hk))
    · exact havoid n k hk (h.symm ▸ hmono hlt (hin n' k' hk'))
  let first : ℕ → ℕ → Prop := fun n k => k < L n ∧ ∀ j < k, path n j ≠ path n k
  have huniq : ∀ n k n' k', first n k → first n' k' → path n k = path n' k' →
      n = n' ∧ k = k' := by
    intro n k n' k' hf hf' h
    obtain rfl := hdisj n n' k k' hf.1.le hf'.1.le h
    refine ⟨rfl, ?_⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hf'.2 k hlt h
    · exact hf.2 k' hlt h.symm
  let H : (Σ R, G.Production R) → Prop := fun z =>
    ∃ n k, first n k ∧ (⟨path n k, prod n k⟩ : Σ R, G.Production R) = z
  let c : ∀ R, Option (G.Production R) := fun R =>
    if h : ∃ q, H ⟨R, q⟩ then some (Classical.choose h) else none
  have hc : ∀ n k, first n k → c (path n k) = some (prod n k) := by
    intro n k hf
    have h : ∃ q, H ⟨path n k, q⟩ := ⟨prod n k, n, k, hf, rfl⟩
    change (if h : ∃ q, H ⟨path n k, q⟩ then some (Classical.choose h) else none) = _
    rw [dif_pos h]
    congr 1
    obtain ⟨n', k', hf', heq⟩ := Classical.choose_spec h
    obtain ⟨rfl, rfl⟩ := huniq n' k' n k hf' hf (congrArg Sigma.fst heq)
    exact (eq_of_heq (Sigma.mk.inj heq).2).symm
  have hcne : ∀ R R', R = R' → c R ≠ none → c R' ≠ none := by
    rintro R _ rfl h
    exact h
  let ε : V → ℝ≥0∞ := fun R =>
    if h : ∃ n k, k < L n ∧ path n k = R then
      ENNReal.ofReal (1 / ((L (Nat.find h) : ℝ) + 1) ^ 2) else 1
  have hε : ∀ n k, k < L n → ε (path n k) = ENNReal.ofReal (1 / ((L n : ℝ) + 1) ^ 2) := by
    intro n k hk
    have h : ∃ n' k', k' < L n' ∧ path n' k' = path n k := ⟨n, k, hk, rfl⟩
    change (if h : ∃ n' k', k' < L n' ∧ path n' k' = path n k then
      ENNReal.ofReal (1 / ((L (Nat.find h) : ℝ) + 1) ^ 2) else 1) = _
    rw [dif_pos h]
    obtain ⟨k₀, hk₀, heq⟩ := Nat.find_spec h
    rw [hdisj _ _ _ _ hk₀.le hk.le heq]
  have hε0 : ∀ R, 0 < ε R := by
    intro R
    change 0 < (if h : ∃ n k, k < L n ∧ path n k = R then
      ENNReal.ofReal (1 / ((L (Nat.find h) : ℝ) + 1) ^ 2) else 1)
    split_ifs
    · exact ENNReal.ofReal_pos.mpr (by positivity)
    · exact one_pos
  have hε1 : ∀ R, ε R ≤ 1 := by
    intro R
    change (if h : ∃ n k, k < L n ∧ path n k = R then
      ENNReal.ofReal (1 / ((L (Nat.find h) : ℝ) + 1) ^ 2) else 1) ≤ 1
    split_ifs with h
    · rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_one (by positivity)]
      nlinarith [(Nat.cast_nonneg (L (Nat.find h)) : (0 : ℝ) ≤ (L (Nat.find h) : ℝ))]
    · exact le_rfl
  have hnone : ∀ R, c R = none → ε R = 1 := by
    intro R hcR
    change (if h : ∃ n k, k < L n ∧ path n k = R then
      ENNReal.ofReal (1 / ((L (Nat.find h) : ℝ) + 1) ^ 2) else 1) = 1
    rw [dif_neg]
    rintro ⟨n, k, hk, rfl⟩
    have hex : ∃ j, path n j = path n k := ⟨k, rfl⟩
    have hf : first n (Nat.find hex) := ⟨(Nat.find_min' hex rfl).trans_lt hk,
      fun j hj h => Nat.find_min hex hj (h.trans (Nat.find_spec hex))⟩
    exact hcne _ _ (Nat.find_spec hex) (by rw [hc _ _ hf]; exact Option.some_ne_none _) hcR
  refine ⟨G.concentratedShares m c ε, isShareProfile_concentratedShares hm hε0 hε1 hnone,
    fun R hR => ?_, ?_⟩
  · have hcR : c R = none := by
      change (if h : ∃ q, H ⟨R, q⟩ then some (Classical.choose h) else none) = none
      rw [dif_neg]
      rintro ⟨q, n, k, hf, heq⟩
      have h1 : path n k = R := congrArg Sigma.fst heq
      exact havoid n k hf.1.le (h1 ▸ hF n hR)
    exact concentratedShares_of_eq_none hcR (hnone R hcR)
  · rintro ⟨-, hlt⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    refine absurd hn (not_lt.mpr ?_)
    have hpathn := ofReal_mul_half_le_of_path (γ := γ) hgr hgg
      (chargedPhiAtShares_chargedLfp γ (G.concentratedShares m c ε)) (hL0 n)
      (P := path n) (Qp := prod n) (hstep n) fun k hk hfirst => by
        rw [← hε n k hk]
        exact concentratedShares_le_one_and_tsum_le hm (hε1 _) (hc n k ⟨hk, hfirst⟩)
    calc (n : ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast n).symm
      _ ≤ ENNReal.ofReal (L n * gr / 2) := ENNReal.ofReal_le_ofReal (hLn n)
      _ ≤ _ := hpathn
      _ ≤ ⨆ R, G.chargedLfp γ (G.concentratedShares m c ε) R := le_iSup _ _

/-- **Empty interior in the product topology**: under a charge floor, if production paths of
every length avoid every finite rule set, the bounded-charge profiles have empty interior among
the share profiles, with the product topology (convergence share by share) on the shares. -/
theorem interior_boundedChargeProfiles_eq_empty {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ)
    (hpath : ∀ (F : Finset V) (n : ℕ), ∃ (P : ℕ → V) (Q : ∀ k, G.Production (P k)),
      (∀ k < n, G.mult (P k) (Q k) (P (k + 1)) ≠ 0) ∧ ∀ k ≤ n, P k ∉ F) :
    interior {m : {m : ∀ R, G.Production R → ℝ≥0∞ // G.IsShareProfile m} |
      m.1 ∈ G.boundedChargeProfiles γ} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun m hm => ?_
  obtain ⟨t, hts, ht, hmt⟩ := mem_interior.mp hm
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp ht
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hW m.1 hmt
  obtain ⟨m', hm', heq, hnot⟩ := exists_eqOn_not_mem_boundedChargeProfiles hfl hpath m.2 I
  refine hnot (hts (show (⟨m', hm'⟩ : {m // G.IsShareProfile m}) ∈ Subtype.val ⁻¹' W from
    hIu fun R hR => ?_))
  change m' R ∈ u R
  rw [heq R hR]
  exact (hu R hR).2

end CountableSkeleton

end PricedGrammars

end

/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.Census.StratumRecursion

/-!
# The census of a padded component: a cyclic component whose repetitions carry one padded
  reference

A rule **repeats itself with a pad** when each of its productions either references the rule once
and a second, fixed rule once, or references nothing at all. Its derivations are still chains — a
run of repeating productions followed by one terminating production — but every repetition now
hangs a subtree of the padding rule beside the continuation, so the size of a chain of `k`
repetitions is `k` larger than it would be without the pad. With a repeating production such a rule
references itself, so its component of the dependency graph is cyclic; we call the rule a *padded
component*. When the padding rule's own derivations all have the same size `1`, a chain of `k`
repetitions has size `2k + 1`: only the odd sizes are occupied, and the census is geometric in the
half size.

This file computes that census exactly, from the stratum recursion, and reads off the growth rate
of a sequence carried on one residue class of the even–odd split: half the logarithm of the ratio,
because a ratio is earned every two sizes rather than every size. The growth rate is an upper
limit, so the vanishing strata in between do not lower it.

## Main results

* `PaddedSelfLoopCensus.tsum_offspring_pad` — the offspring of a padded repetition: two references,
  of which the padding one is forced to its single size, so the size profile of the offspring is
  determined and contributes
  the census of the rule at the size left over.
* `PaddedSelfLoopCensus.strataSum_one`, `PaddedSelfLoopCensus.strataSum_add_two` — the two arms of
  the recursion at drawn rows: the census at size one is the terminating row mass, and two sizes up
  it is the repeating row mass, times the padding value, times the census two sizes down.
* `PaddedSelfLoopCensus.strataSum_two_mul`, `PaddedSelfLoopCensus.strataSum_two_mul_add_one` — the
  closed form at drawn rows: the even sizes carry nothing and the odd size `2k + 1` carries the
  `k`-th power of the padded repeating mass, times the terminating mass.
* `PaddedSelfLoopCensus.expGrowthSup_of_sublattice` — a sequence carried on one residue class of the
  even–odd split, geometric in the half index, has half the logarithm of the ratio as its
  exponential growth rate.
* `PaddedSelfLoopCensus.pressure_eq_half_log` — at drawn rows on a skeleton, the
  pressure at order `β` of a rule that repeats itself with a pad, whose order-`β` stratum sums sit
  at size one with value `e`, is half the logarithm of `e` times its order-`β` repeating row mass,
  when that product and the terminating row mass are neither `0` nor `∞`.
* `PaddedSelfLoopCensus.expGrowthSup_of_branch` — a sequence that is eventually the sum of a
  geometric sequence and one carried on the even indices, geometric in the half index at the same
  ratio, has the greater of the logarithm of the ratio and half of it as its exponential growth
  rate.

## Modeling decisions

* **Rows, not probabilities edited.** Every statement reads a row assignment that is handed to it;
  nothing is reweighted, mixed or normalised here.
* **The padding rule enters only through its strata.** The hypothesis on the padding rule is that
  its census is concentrated at size `1`, with a value named `e`; no structure of that rule is read.
  This covers a rule with a single terminating production, and anything else with the same census.
* **The growth rate is the upper limit.** The even sizes of a padded component carry no derivation
  at all; since the growth rate is an upper limit over the sizes, the gaps are invisible to it, and
  no lattice-restricted limit is introduced.

## Scope

1. **One pad, of one size.** The closed form is proved for a single padding reference whose own
   census sits at the single size `1`. A pad of another size, or several pads, would shift the
   residue class and the exponent; neither is proved here.
2. **No converse.** That a census carried on the odd sizes forces this shape is not claimed.
3. **Nothing about components.** The growth rate computed here is the one read at the rule; its
   relation to the rules below it is not treated in this file.

## Tags

skeleton, census, stratum sum, padded component, cyclic component, growth rate, exponential growth
-/

@[expose] public section

open Filter

open scoped ENNReal

namespace PricedGrammars

namespace PaddedSelfLoopCensus

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The offspring of a padded repetition -/

omit [DecidableEq V] in
/-- **The size profile of a padded repetition's offspring is determined.** A production referencing
two different rules `S₁` and `S₂` once each, and nothing else, has two offspring; when the census of
`S₂` sits at the single size one, only the profile giving `S₂` that size contributes, so the
offspring contribute the census of `S₁` at the size left over times that of `S₂` at size one, and
nothing at all when no size is left over. -/
theorem tsum_offspring_pad {R S₁ S₂ : V} {p : G.Production R} (hne : S₁ ≠ S₂)
    (h₁ : G.mult R p S₁ = 1) (h₂ : G.mult R p S₂ = 1)
    (h₀ : ∀ T, T ≠ S₁ → T ≠ S₂ → G.mult R p T = 0) (Q : G.ProdFun) (β : ℝ) {e : ℝ≥0∞}
    (he : ∀ m, G.strataSum Q S₂ m β = if m = 1 then e else 0) (m : ℕ) :
    (∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = m},
        ∏ i, G.strataSum Q i.1 (f.val i) β)
      = if m = 0 then 0 else G.strataSum Q S₁ (m - 1) β * e := by
  classical
  have hp₁ : 0 < G.mult R p S₁ := by rw [h₁]; exact Nat.one_pos
  have hp₂ : 0 < G.mult R p S₂ := by rw [h₂]; exact Nat.one_pos
  set i₁ : (Σ T : V, Fin (G.mult R p T)) := ⟨S₁, ⟨0, hp₁⟩⟩ with hi₁
  set i₂ : (Σ T : V, Fin (G.mult R p T)) := ⟨S₂, ⟨0, hp₂⟩⟩ with hi₂
  have hi₁₂ : i₁ ≠ i₂ := fun h => hne (congrArg Sigma.fst h)
  have hmem : ∀ i : (Σ T : V, Fin (G.mult R p T)), i = i₁ ∨ i = i₂ := by
    intro i
    obtain ⟨T, k⟩ := i
    by_cases hT₁ : T = S₁
    · subst hT₁
      have hk : k = (⟨0, hp₁⟩ : Fin (G.mult R p T)) := Fin.ext (by have := k.isLt; omega)
      exact Or.inl (by rw [hi₁, hk])
    · by_cases hT₂ : T = S₂
      · subst hT₂
        have hk : k = (⟨0, hp₂⟩ : Fin (G.mult R p T)) := Fin.ext (by have := k.isLt; omega)
        exact Or.inr (by rw [hi₂, hk])
      · exfalso
        have hk := k.isLt
        have hz := h₀ T hT₁ hT₂
        omega
  have huniv : (Finset.univ : Finset (Σ T : V, Fin (G.mult R p T))) = {i₁, i₂} :=
    (Finset.eq_univ_iff_forall.2 fun i => by
      rcases hmem i with h | h
      · exact h ▸ Finset.mem_insert_self _ _
      · exact h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)).symm
  have hsum : ∀ g : (Σ T : V, Fin (G.mult R p T)) → ℕ, ∑ i, g i = g i₁ + g i₂ := fun g => by
    rw [huniv, Finset.sum_pair hi₁₂]
  have hprod : ∀ g : (Σ T : V, Fin (G.mult R p T)) → ℕ,
      (∏ i, G.strataSum Q i.1 (g i) β)
        = G.strataSum Q S₁ (g i₁) β * G.strataSum Q S₂ (g i₂) β := fun g => by
    rw [huniv, Finset.prod_pair hi₁₂]
  have hzero : ∀ f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = m}, f.val i₂ ≠ 1 →
      (∏ i, G.strataSum Q i.1 (f.val i) β) = 0 := fun f hf => by
    rw [hprod, he (f.val i₂), if_neg hf, mul_zero]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [if_pos rfl]
    have hall : ∀ f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = 0},
        (∏ i, G.strataSum Q i.1 (f.val i) β) = 0 := by
      intro f
      refine hzero f ?_
      have hf := hsum f.val
      rw [f.2] at hf
      omega
    rw [tsum_congr hall, tsum_zero]
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [if_neg (Nat.succ_ne_zero m')]
    have hspec : ∑ i, (fun i : (Σ T : V, Fin (G.mult R p T)) =>
        if i = i₁ then m' else 1) i = m' + 1 := by
      rw [hsum, if_pos rfl, if_neg hi₁₂.symm]
    refine (tsum_eq_single ⟨fun i => if i = i₁ then m' else 1, hspec⟩ fun g hg => ?_).trans ?_
    · refine hzero g fun h1 => hg (Subtype.ext (funext fun i => ?_))
      have hg₁ : g.val i₁ = m' := by
        have hgs := hsum g.val
        rw [g.2, h1] at hgs
        omega
      rcases hmem i with h | h
      · rw [h, hg₁]
        exact (if_pos rfl).symm
      · rw [h, h1]
        exact (if_neg hi₁₂.symm).symm
    · rw [hprod]
      change G.strataSum Q S₁ (if i₁ = i₁ then m' else 1) β *
        G.strataSum Q S₂ (if i₂ = i₁ then m' else 1) β = _
      rw [if_pos rfl, if_neg hi₁₂.symm, he 1, if_pos rfl, Nat.succ_sub_one]

/-! ### The two arms of the recursion -/

section Recursion

variable (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (β : ℝ)
  {R S : V} (hne : R ≠ S) (A B : Finset (G.Production R))
  (hstay : ∀ p ∈ A, G.mult R p R = 1 ∧ G.mult R p S = 1 ∧
    ∀ T, T ≠ R → T ≠ S → G.mult R p T = 0)
  (hexit : ∀ p ∈ B, ∀ T, G.mult R p T = 0) (hcover : ∀ p : G.Production R, p ∈ A ∨ p ∈ B)

include hQ hstay hexit hcover in
/-- **The census at size one** of a padded component is the row mass of its terminating productions.
Here `Q` is drawn rows. -/
theorem strataSum_one : G.strataSum Q R 1 β = ∑ p ∈ B, ENNReal.ofReal (Q R p) ^ β := by
  classical
  rw [SelfLoopCensus.strataSum_size_one Q (Skeleton.isProperLaw_of_isDrawnRows hQ).1
    β R, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hq
    rcases hcover q with hA | hB
    · exact absurd ((hstay q hA).1.symm.trans (hq R)) one_ne_zero
    · exact hB
  · exact hexit q

include hQ hne hstay hexit hcover in
/-- **The census two sizes up** of a padded component is the row mass of its repeating productions,
times the value the padding rule contributes, times the census two sizes down. Here `Q` is drawn
rows, and the padding rule is another rule whose census sits at size one. -/
theorem strataSum_add_two {e : ℝ≥0∞} (he : ∀ m, G.strataSum Q S m β = if m = 1 then e else 0)
    (n : ℕ) : G.strataSum Q R (n + 2) β
      = (∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) * e * G.strataSum Q R n β := by
  classical
  rw [SelfLoopCensus.strataSum_root_split Q (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β
    (by omega : 1 ≤ n + 2)]
  have hterm : ∀ q : G.Production R, (ENNReal.ofReal (Q R q) ^ β *
      ∑' f : {f : (Σ T : V, Fin (G.mult R q T)) → ℕ // ∑ i, f i = n + 2 - 1},
        ∏ i, G.strataSum Q i.1 (f.val i) β)
      = if q ∈ A then ENNReal.ofReal (Q R q) ^ β * (G.strataSum Q R n β * e) else 0 := by
    intro q
    by_cases hq : q ∈ A
    · obtain ⟨hq₁, hq₂, hq₀⟩ := hstay q hq
      rw [if_pos hq, tsum_offspring_pad hne hq₁ hq₂ hq₀ Q β he (n + 2 - 1),
        if_neg (by omega : ¬ n + 2 - 1 = 0)]
      norm_num
    · have hB : q ∈ B := (hcover q).resolve_left hq
      rw [if_neg hq, SelfLoopCensus.tsum_offspring_exit (hexit q hB) Q β
        (by omega : n + 2 - 1 ≠ 0), mul_zero]
  rw [Finset.sum_congr rfl fun q _ => hterm q, ← Finset.sum_filter, Finset.filter_univ_mem,
    ← Finset.sum_mul]
  ring

include hQ hne hstay hexit hcover in
/-- **The even sizes of a padded component carry nothing**: every repetition hangs one padding
subtree beside the continuation, so every derivation has odd size. Here `Q` is drawn rows, and the
padding rule is another rule whose census sits at size one. -/
theorem strataSum_two_mul {e : ℝ≥0∞} (he : ∀ m, G.strataSum Q S m β = if m = 1 then e else 0)
    (k : ℕ) : G.strataSum Q R (2 * k) β = 0 := by
  induction k with
  | zero => exact G.strataSum_zero Q β (R := R)
  | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 from by ring,
        strataSum_add_two Q hQ β hne A B hstay hexit hcover he (2 * j), ih, mul_zero]

include hQ hne hstay hexit hcover in
/-- **The closed form of a padded component's census**: a chain of `k` repetitions, each carrying
one padding subtree of size one, has size `2k + 1`, and the mass of those chains is the `k`-th power
of the padded repeating mass times the terminating mass. Here `Q` is drawn rows, and the padding
rule is another rule whose census sits at size one. -/
theorem strataSum_two_mul_add_one {e : ℝ≥0∞}
    (he : ∀ m, G.strataSum Q S m β = if m = 1 then e else 0) (k : ℕ) :
    G.strataSum Q R (2 * k + 1) β
      = ((∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) * e) ^ k *
          ∑ p ∈ B, ENNReal.ofReal (Q R p) ^ β := by
  induction k with
  | zero =>
      rw [pow_zero, one_mul]
      exact strataSum_one Q hQ β A B hstay hexit hcover
  | succ j ih =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 from by ring,
        strataSum_add_two Q hQ β hne A B hstay hexit hcover he (2 * j + 1), ih, pow_succ]
      ring

end Recursion

/-! ### The growth rate on one residue class -/

/-- **A sequence carried on one residue class of the even–odd split, geometric in the half index,
grows at half the logarithm of its ratio.** The sequence is squeezed between the two readings of the
geometric sequence whose ratio is the square root of the given one: at every index it is at most
that sequence, and at the indices of its own residue class it equals it, so the upper limit of the
one and the lower limit of the other bound it from both sides. Here the ratio and the first term are
neither `0` nor `∞`. -/
theorem expGrowthSup_of_sublattice {c D : ℝ≥0∞} {L : ℝ} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hlog : ENNReal.log c = (L : EReal)) (hD0 : D ≠ 0) (hDtop : D ≠ ⊤) {j : ℕ} {u : ℕ → ℝ≥0∞}
    (hhit : ∀ k, u (2 * k + j) = c ^ k * D)
    (hmiss : ∀ n, (∀ k, n ≠ 2 * k + j) → u n = 0) :
    ExpGrowth.expGrowthSup u = ((L / 2 : ℝ) : EReal) := by
  obtain ⟨r, hr0, hrtop, hrsq, hrlog⟩ :
      ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ⊤ ∧ r ^ (2 : ℕ) = c ∧
        ENNReal.log r = ((L / 2 : ℝ) : EReal) := by
    refine ⟨c ^ (2⁻¹ : ℝ), (ENNReal.rpow_pos (zero_lt_iff.2 hc0) hctop).ne',
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hctop, ?_, ?_⟩
    · rw [← ENNReal.rpow_natCast (c ^ (2⁻¹ : ℝ)) 2, ← ENNReal.rpow_mul]
      norm_num
    · rw [ENNReal.log_rpow, hlog, ← EReal.coe_mul]
      congr 1
      ring
  have hinv : r⁻¹ * r = 1 := ENNReal.inv_mul_cancel hr0 hrtop
  have hK0 : D * r⁻¹ ^ j ≠ 0 := mul_ne_zero hD0 (pow_ne_zero j (ENNReal.inv_ne_zero.2 hrtop))
  have hKtop : D * r⁻¹ ^ j ≠ ⊤ :=
    ENNReal.mul_ne_top hDtop (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hr0))
  have hvhit : ∀ k, D * r⁻¹ ^ j * r ^ (2 * k + j) = u (2 * k + j) := by
    intro k
    rw [hhit k]
    calc D * r⁻¹ ^ j * r ^ (2 * k + j)
        = D * (r⁻¹ ^ j * r ^ j) * r ^ (2 * k) := by rw [pow_add]; ring
      _ = D * r ^ (2 * k) := by rw [← mul_pow, hinv, one_pow, mul_one]
      _ = c ^ k * D := by rw [pow_mul, hrsq]; ring
  have hgeom : ExpGrowth.expGrowthSup (fun n => D * r⁻¹ ^ j * r ^ n) = ((L / 2 : ℝ) : EReal) := by
    rw [ExpGrowth.expGrowthSup_mul_pow hr0 hrtop, ExpGrowth.expGrowthSup_const hK0 hKtop,
      add_zero, hrlog]
  refine le_antisymm ?_ ?_
  · refine le_trans (ExpGrowth.expGrowthSup_monotone fun n => ?_) hgeom.le
    by_cases hn : ∃ k, n = 2 * k + j
    · obtain ⟨k, rfl⟩ := hn
      exact le_of_eq (hvhit k).symm
    · rw [hmiss n fun k hk => hn ⟨k, hk⟩]
      exact zero_le
  · have hfreq : ∃ᶠ n in atTop, (fun n => D * r⁻¹ ^ j * r ^ n) n ≤ u n := by
      rw [Filter.frequently_atTop]
      exact fun a => ⟨2 * a + j, by omega, le_of_eq (hvhit a)⟩
    have hinf : ((L / 2 : ℝ) : EReal)
        ≤ ExpGrowth.expGrowthInf (fun n => D * r⁻¹ ^ j * r ^ n) := by
      have h := ExpGrowth.le_expGrowthInf_mul (u := fun _ : ℕ => D * r⁻¹ ^ j)
        (v := fun n : ℕ => r ^ n)
      rw [ExpGrowth.expGrowthInf_const hK0 hKtop, ExpGrowth.expGrowthInf_pow, zero_add,
        hrlog] at h
      exact h
    exact hinf.trans (ExpGrowth.expGrowthInf_le_expGrowthSup_of_frequently_le hfreq)

/-- **The growth rate of a sum of a geometric sequence and a half-geometric one.** The two
sequences' rates are the logarithm of the ratio and half of it; the rate of their sum is the
greater, an upper limit being additive over a finite sum in this way. Here the sequence is that sum
from index `2` on, and the ratio and both coefficients are neither `0` nor `∞`. -/
theorem expGrowthSup_of_branch {c A B : ℝ≥0∞} {L : ℝ} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hlog : ENNReal.log c = (L : EReal)) (hA0 : A ≠ 0) (hAtop : A ≠ ⊤) (hB0 : B ≠ 0)
    (hBtop : B ≠ ⊤) {u : ℕ → ℝ≥0∞}
    (heven : ∀ k, u (2 * k + 2) = A * c ^ (2 * k) + B * c ^ k)
    (hodd : ∀ k, u (2 * k + 3) = A * c ^ (2 * k + 1)) :
    ExpGrowth.expGrowthSup u = ((max L (L / 2) : ℝ) : EReal) := by
  have hinv : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc0 hctop
  have h2 : c⁻¹ * c⁻¹ * c ^ (2 : ℕ) = 1 := by
    rw [pow_two, show c⁻¹ * c⁻¹ * (c * c) = c⁻¹ * c * (c⁻¹ * c) from by ring, hinv, one_mul]
  have h1 : c⁻¹ * c ^ (1 : ℕ) = 1 := by rw [pow_one]; exact hinv
  have hA0' : A * c⁻¹ * c⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA0 (ENNReal.inv_ne_zero.2 hctop)) (ENNReal.inv_ne_zero.2 hctop)
  have hAtop' : A * c⁻¹ * c⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hAtop (ENNReal.inv_ne_top.2 hc0))
      (ENNReal.inv_ne_top.2 hc0)
  have hB0' : B * c⁻¹ ≠ 0 := mul_ne_zero hB0 (ENNReal.inv_ne_zero.2 hctop)
  have hBtop' : B * c⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hBtop (ENNReal.inv_ne_top.2 hc0)
  have hcongr : u =ᶠ[atTop] (fun n => A * c⁻¹ * c⁻¹ * c ^ n)
      + fun n => if n % 2 = 0 then B * c⁻¹ * c ^ (n / 2) else 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨j, hj | hj⟩ : ∃ j, n = 2 * j + 2 ∨ n = 2 * j + 3 := ⟨(n - 2) / 2, by omega⟩
    · subst hj
      rw [heven j]
      change _ = A * c⁻¹ * c⁻¹ * c ^ (2 * j + 2)
        + if (2 * j + 2) % 2 = 0 then B * c⁻¹ * c ^ ((2 * j + 2) / 2) else 0
      rw [if_pos (by omega : (2 * j + 2) % 2 = 0), show (2 * j + 2) / 2 = j + 1 from by omega,
        pow_add, pow_add,
        show A * c⁻¹ * c⁻¹ * (c ^ (2 * j) * c ^ (2 : ℕ))
          = c⁻¹ * c⁻¹ * c ^ (2 : ℕ) * (A * c ^ (2 * j)) from by ring, h2, one_mul,
        show B * c⁻¹ * (c ^ j * c ^ (1 : ℕ)) = c⁻¹ * c ^ (1 : ℕ) * (B * c ^ j) from by ring, h1,
        one_mul]
    · subst hj
      rw [hodd j]
      change _ = A * c⁻¹ * c⁻¹ * c ^ (2 * j + 3)
        + if (2 * j + 3) % 2 = 0 then B * c⁻¹ * c ^ ((2 * j + 3) / 2) else 0
      have hpow : c ^ (2 * j + 3) = c ^ (2 * j + 1) * c ^ (2 : ℕ) := by
        rw [show 2 * j + 3 = 2 * j + 1 + 2 from by ring, pow_add]
      rw [if_neg (by omega : ¬ (2 * j + 3) % 2 = 0), add_zero, hpow,
        show A * c⁻¹ * c⁻¹ * (c ^ (2 * j + 1) * c ^ (2 : ℕ))
          = c⁻¹ * c⁻¹ * c ^ (2 : ℕ) * (A * c ^ (2 * j + 1)) from by ring, h2, one_mul]
  have hf : ExpGrowth.expGrowthSup (fun n => A * c⁻¹ * c⁻¹ * c ^ n) = (L : EReal) := by
    rw [ExpGrowth.expGrowthSup_mul_pow hc0 hctop,
      ExpGrowth.expGrowthSup_const hA0' hAtop', add_zero, hlog]
  have hg : ExpGrowth.expGrowthSup
      (fun n => if n % 2 = 0 then B * c⁻¹ * c ^ (n / 2) else 0) = ((L / 2 : ℝ) : EReal) := by
    refine expGrowthSup_of_sublattice hc0 hctop hlog hB0' hBtop' (j := 0) (fun k => ?_)
      fun n hn => ?_
    · rw [if_pos (by omega : (2 * k + 0) % 2 = 0), show (2 * k + 0) / 2 = k from by omega]
      ring
    · exact if_neg fun h => hn (n / 2) (by omega)
  rw [ExpGrowth.expGrowthSup_congr hcongr, ExpGrowth.expGrowthSup_add, hf, hg]
  rcases le_total L (L / 2) with hle | hle
  · rw [max_eq_right hle, sup_eq_right.2 (EReal.coe_le_coe_iff.2 hle)]
  · rw [max_eq_left hle, sup_eq_left.2 (EReal.coe_le_coe_iff.2 hle)]

/-! ### The pressure of a padded component -/

section Pressure

variable (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (β : ℝ)
  {R S : V} (hne : R ≠ S) (A B : Finset (G.Production R))
  (hstay : ∀ p ∈ A, G.mult R p R = 1 ∧ G.mult R p S = 1 ∧
    ∀ T, T ≠ R → T ≠ S → G.mult R p T = 0)
  (hexit : ∀ p ∈ B, ∀ T, G.mult R p T = 0) (hcover : ∀ p : G.Production R, p ∈ A ∨ p ∈ B)

include hQ hne hstay hexit hcover in
/-- **The pressure of a padded component is half the logarithm of its padded repeating mass.** A
repetition takes two sizes rather than one, so the same mass is earned over twice the size. Here `Q`
is drawn rows, the padding rule is another rule whose census sits at size one, and the padded
repeating mass and the terminating mass are neither `0` nor `∞`. -/
theorem pressure_eq_half_log {e : ℝ≥0∞}
    (he : ∀ m, G.strataSum Q S m β = if m = 1 then e else 0) {L : ℝ}
    (hlog : ENNReal.log ((∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) * e) = (L : EReal))
    (hc0 : (∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) * e ≠ 0)
    (hctop : (∑ p ∈ A, ENNReal.ofReal (Q R p) ^ β) * e ≠ ⊤)
    (hd0 : (∑ p ∈ B, ENNReal.ofReal (Q R p) ^ β) ≠ 0)
    (hdtop : (∑ p ∈ B, ENNReal.ofReal (Q R p) ^ β) ≠ ⊤) :
    G.pressure Q R β = ((L / 2 : ℝ) : EReal) := by
  rw [G.pressure_eq Q R β]
  refine expGrowthSup_of_sublattice hc0 hctop hlog hd0 hdtop (j := 1) (fun k => ?_) fun n hn => ?_
  · exact strataSum_two_mul_add_one Q hQ β hne A B hstay hexit hcover he k
  · obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
    · rw [hk]
      exact strataSum_two_mul Q hQ β hne A B hstay hexit hcover he k
    · exact absurd hk (hn k)

end Pressure

end PaddedSelfLoopCensus

end PricedGrammars

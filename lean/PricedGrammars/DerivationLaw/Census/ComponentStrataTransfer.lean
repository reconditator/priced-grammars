/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.RuleStrataLogRate
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.ExpGrowth
import PricedGrammars.Classical.Topology.ERealLimits
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Skeleton.FragmentCut

/-!
# Transporting the growth rate at a rule of a cyclic component to the start

The graded sums read from a rule of a cyclic component and the graded sums read from a start that
reaches the component have the same growth rate when the component is dominant. This file transports
the two-sided `o(n)` statement from the rule to the start, along the sizes whose residue modulo the
span of the component is occupied.

Three pieces. First, a complete derivation from the start carrying a node at the rule is cut at that
node: the fragment above it accepts any complete derivation from the rule in place of the subtree
that hung there, the substitution is injective, it adds the fragment's own production count to the
size and multiplies by the fragment's own factor. That gives a fixed constant and a fixed offset
with which the graded sums at the start dominate the graded sums at the rule. Second, the sizes the
derivations from the rule realise are closed under adding a completed return's size, and every
large enough multiple of the span is such a size: so above a threshold every size congruent to a
realised size modulo the span is realised. Third, the residues are finitely many, so one threshold
serves them all, and the upper bound is the growth rate itself, which caps the graded sums past
every slack.

## Main results

* `Skeleton.exists_cut_const_strataSum_le` — **the cut at an occupied node**: at strictly positive
  rows and a nonnegative order, for a size that occupies the rule, one constant and one offset with
  which the graded sums at the start dominate the graded sums at the rule.
* `Skeleton.add_mem_attainableSizes_of_mem_returnSizes`,
  `Skeleton.exists_threshold_mem_returnSizes` — a return's size added to a realised size is
  realised, and above a threshold every multiple of the span is a return's size.
* `Skeleton.StrataFloorAlongReturns`,
  `Skeleton.strataFloorAlongReturns_of_strataLogRate` — the floor the transport consumes, and
  that the two-sided statement along the realised sizes gives it.
* `Skeleton.eventually_strataSum_le_exp` — where the growth rate from the start is finite, past
  every slack the graded sums at the start are under the exponential of it.
* `Skeleton.strataConvergeAlong_of_strataFloor` — **the transport**: at strictly positive rows on a
  skeleton with a complete derivation at every rule, and at a nonnegative order where the growth
  rate from the start is finite, the floor along the return sizes at a rule of a cyclic component
  whose growth rate is the growth rate from the start gives convergence of the normalised logarithms
  of the graded sums from the start along the occupied residues of that rule.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, reweights or normalises a law: the rows are the
  caller's, the only hypothesis on them is strict positivity, and every quantity is a graded sum of
  derivation likelihoods at an order.
* **Branching components are not excluded.** The cut is taken at an arbitrary node of an arbitrary
  complete derivation, the returns whose sizes are added count the finished branches hanging off
  them, and nothing reads the period of the in-component dependency graph. No production is assumed
  to carry at most one reference back into the component.
* **The threshold in the set of sizes is zero.** The conclusion is asserted along the occupied
  residues above the threshold `0`; largeness is carried by the filter, not by the set, and the
  statement at threshold `0` implies the statement at every larger threshold because the sets
  shrink.
* **One threshold for finitely many residues.** The residues modulo a positive span are finitely
  many, so the eventual estimates at each of them combine into one eventual estimate; the finite
  combination is done on the filter, with no choice of a representative size per residue outside the
  proof.
* **The upper half is free.** The growth rate is an upper limit over *all* sizes, so it caps the
  graded sums past every slack with no reference to the component, the span or the residues; only
  the lower half needs the cut and the returns.

## Scope

Not proved here: that the growth rate at a rule of the component is the growth rate from the start —
that is a hypothesis here, which dominance supplies; that the two-sided `o(n)` statement holds
at the rule — also a hypothesis; that the sizes at which a graded sum from the start is positive are
exactly the occupied sizes, in either direction; any rate in the convergence, and none is available.
No witness grammar is built.

## Tags

derivation strata, growth rate, cut, completed return, span, occupied residues, convergence
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

open ExpGrowth Filter Topology Fekete

/-! ### Convergence to a real value in the extended reals -/

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The cut at an occupied node -/

/-- **The cut at an occupied node.** A size occupying a rule from the start gives an offset, a
realised size at the rule summing with the offset to it, and a positive constant with which the
graded sums from the start at the shifted sizes dominate the graded sums at the rule: the fragment
above the node accepts any complete derivation from the rule in place of the subtree that hung
there, injectively. Here `Q` is strictly positive and the order `β` is nonnegative. -/
theorem exists_cut_const_strataSum_le {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {s R : V} {m : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (hm : m ∈ G.occupiedSizes s R) :
    ∃ (a t : ℕ) (c : ℝ), 0 < c ∧ a + t = m ∧ t ∈ G.attainableSizes R ∧
      ∀ k : ℕ, ENNReal.ofReal c * G.strataSum Q R k β ≤ G.strataSum Q s (a + k) β := by
  classical
  obtain ⟨τ, hτ, x, hx⟩ := hm
  subst hx
  obtain ⟨frag, u, hs, -, hsize, -⟩ := x.exists_spliceAt_eq Q
  have hfp : 0 < frag.nodeProd Q := BlockLift.Fragment.nodeProd_pos hQ frag
  refine ⟨frag.order, DerivationLaw.nodeCount x.subtree, (frag.nodeProd Q) ^ β,
    Real.rpow_pos_of_pos hfp β, by rw [hsize, hτ], ⟨x.subtree, rfl⟩, fun k => ?_⟩
  have hterm : ∀ σ : G.Derivation x.rule,
      ENNReal.ofReal (frag.nodeProd Q) ^ β * gradedTerm Q k β σ
        ≤ gradedTerm Q (frag.order + k) β (frag.spliceAt u hs σ) := by
    intro σ
    by_cases h : DerivationLaw.nodeCount σ = k
    · have hsz : DerivationLaw.nodeCount (frag.spliceAt u hs σ) = frag.order + k := by
        rw [BlockLift.Fragment.nodeCount_spliceAt, h]
      rw [gradedTerm_of_eq Q β hsz, gradedTerm_of_eq Q β h,
        BlockLift.Fragment.prob_spliceAt, ENNReal.ofReal_mul hfp.le,
        ENNReal.mul_rpow_of_nonneg _ _ hβ]
    · rw [gradedTerm_of_ne Q β h, mul_zero]
      exact zero_le
  rw [← ENNReal.ofReal_rpow_of_pos hfp]
  calc ENNReal.ofReal (frag.nodeProd Q) ^ β * G.strataSum Q x.rule k β
      = ∑' σ : G.Derivation x.rule,
          ENNReal.ofReal (frag.nodeProd Q) ^ β * gradedTerm Q k β σ := by
        rw [strataSum_eq_tsum_gradedTerm, ENNReal.tsum_mul_left]
    _ ≤ ∑' σ : G.Derivation x.rule,
          gradedTerm Q (frag.order + k) β (frag.spliceAt u hs σ) := ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' υ : G.Derivation s, gradedTerm Q (frag.order + k) β υ :=
        ENNReal.tsum_comp_le_tsum_of_injective
          (BlockLift.Fragment.spliceAt_injective frag u hs) _
    _ = G.strataSum Q s (frag.order + k) β :=
        (strataSum_eq_tsum_gradedTerm Q s (frag.order + k) β).symm

/-! ### Realised sizes along a residue of the span -/

/-- **A completed return's size added to a realised size is realised**: splicing a complete
derivation into the return adds the sizes. -/
theorem add_mem_attainableSizes_of_mem_returnSizes {C : Finset V} {R : V} {t j : ℕ}
    (ht : t ∈ G.attainableSizes R) (hj : j ∈ G.returnSizes C R) :
    t + j ∈ G.attainableSizes R := by
  obtain ⟨ρ, hρ⟩ := mem_returnSizes.mp hj
  obtain ⟨σ, hσ⟩ := ht
  refine ⟨ρ.splice σ, ?_⟩
  rw [CompletedReturn.nodeCount_splice, hρ, hσ]
  omega

/-- **Above a threshold every multiple of the span is a completed return's size.** The sizes of the
completed returns at the rule are closed under addition and their greatest common divisor is the
span, so every large enough multiple of the span lies in their additive closure, hence among
them. -/
theorem exists_threshold_mem_returnSizes (G : Skeleton V) (C : Finset V) (R : V) :
    ∃ N : ℕ, 0 < N ∧ ∀ j : ℕ, N ≤ j → G.returnSpan C R ∣ j → j ∈ G.returnSizes C R := by
  classical
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (G.returnSizes C R)
  refine ⟨max N 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), fun j hj hdvd => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right N 1) hj
  exact AddClosed.mem_of_mem_closure addClosed_returnSizes
    (hN j (le_trans (le_max_left N 1) hj) (by rw [← returnSpan_eq]; exact hdvd)) (by omega)

/-! ### The free upper half -/

/-- **Past every slack the graded sums from the start are under the exponential of the growth
rate.** Here the growth rate from the start is finite. -/
theorem eventually_strataSum_le_exp (Q : G.ProdFun) (s : V) {β : ℝ}
    (hbot : G.pressure Q s β ≠ ⊥) (htop : G.pressure Q s β ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, G.strataSum Q s n β
      ≤ ENNReal.ofReal (Real.exp ((G.realPressure Q s β + ε) * n)) := by
  have hρ : ((G.realPressure Q s β : ℝ) : EReal) = G.pressure Q s β := by
    rw [realPressure_apply]
    exact EReal.coe_toReal htop hbot
  have hlt : expGrowthSup (fun n => G.strataSum Q s n β)
      < ((G.realPressure Q s β + ε : ℝ) : EReal) := by
    rw [← G.pressure_eq Q s β, ← hρ]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  filter_upwards [eventually_le_exp hlt] with n hn
  rwa [ExpGrowth.exp_coe_mul_natCast] at hn

/-- **The floor along the return sizes**: at every realised size and past every slack, the graded
sums at the sizes reached from it by a completed return's size are eventually at least the
exponential of the growth rate. This is all the transport below consumes, and it is weaker than the
two-sided statement along every realised size. JUNK VALUE: a graded sum equal to `0` or `⊤` enters
the inequality with logarithm `0`. -/
def StrataFloorAlongReturns (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (R : V) (β : ℝ) :
    Prop :=
  ∀ t ∈ G.attainableSizes R, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ∈ G.returnSizes C R, N ≤ j →
    G.realPressure Q R β * (t + j) - ε * (t + j)
      ≤ Real.log (G.strataSum Q R (t + j) β).toReal

/-- **The two-sided statement along the realised sizes gives the floor along the return sizes.** A
return's size added to a realised size is realised. -/
theorem strataFloorAlongReturns_of_strataLogRate {Q : G.ProdFun} {C : Finset V} {R : V} {β : ℝ}
    (h : G.StrataLogRate Q R β) : G.StrataFloorAlongReturns Q C R β := by
  intro t ht ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun j hj hNj => ?_⟩
  have hmem : t + j ∈ G.attainableSizes R := add_mem_attainableSizes_of_mem_returnSizes ht hj
  have habs := hN (t + j) hmem (by omega)
  rw [abs_le] at habs
  have hcast : ((t + j : ℕ) : ℝ) = (t : ℝ) + (j : ℝ) := by push_cast; ring
  rw [hcast] at habs
  linarith [habs.1]

/-! ### The transport -/

/-- **The transport.** At strictly positive rows on a skeleton with a complete derivation at every
rule, a cyclic component one of whose rules is `R`, a start `s`, a nonnegative order at which the
growth rate from the start is finite and equals the growth rate at `R`, and the floor along the
return sizes at `R`: the normalised logarithms of the graded sums from the start converge to the
growth rate along the sizes whose residue modulo the span of the component at `R` is occupied. -/
theorem strataConvergeAlong_of_strataFloor (w : ∀ S : V, G.Derivation S) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) [DecidableEq V] {C : Finset V} (hC : C ∈ cycComponents G) {s R : V}
    (hR : R ∈ C) {β : ℝ} (hβ : 0 ≤ β) (hbot : G.pressure Q s β ≠ ⊥)
    (htop : G.pressure Q s β ≠ ⊤) (heq : G.pressure Q R β = G.pressure Q s β)
    (hrate : G.StrataFloorAlongReturns Q C R β) :
    G.StrataConvergeAlong Q s (G.occupiedClasses C s R 0) β := by
  classical
  have hdpos : 0 < G.returnSpan C R := returnSpan_pos w hC hR
  have hρ : ((G.realPressure Q s β : ℝ) : EReal) = G.pressure Q s β := by
    rw [realPressure_apply]
    exact EReal.coe_toReal htop hbot
  have hρR : G.realPressure Q R β = G.realPressure Q s β := by
    rw [realPressure_apply, realPressure_apply, heq]
  obtain ⟨N₁, -, hN₁⟩ := exists_threshold_mem_returnSizes G C R
  have hnetop : ∀ n : ℕ, G.strataSum Q s n β ≠ ⊤ := fun n =>
    strataSum_ne_top_of_isPositiveLaw hQ s n β
  -- the lower half, at one occupied residue
  have hlower : ∀ r : ℕ, r ∈ G.occupiedResidues C s R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, n % G.returnSpan C R = r →
        0 < G.strataSum Q s n β ∧
          G.realPressure Q s β * n - ε * n
            ≤ Real.log (G.strataSum Q s n β).toReal := by
    intro r hr ε hε
    obtain ⟨m, hm, hmr⟩ := hr
    obtain ⟨a, t, c, hcpos, hat, ht, hbound⟩ := exists_cut_const_strataSum_le hQ hβ hm
    obtain ⟨N₂, hN₂⟩ := hrate t ht (ε / 2) (by linarith)
    refine eventually_atTop.mpr
      ⟨max (max (m + N₁) (m + N₂)) ⌈(G.realPressure Q s β * a - Real.log c) * 2 / ε⌉₊,
        fun n hn hnr => ?_⟩
    have hmn : m + N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hanN : m + N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hceil : ⌈(G.realPressure Q s β * a - Real.log c) * 2 / ε⌉₊ ≤ n :=
      le_trans (le_max_right _ _) hn
    have hconst : G.realPressure Q s β * a - Real.log c ≤ ε / 2 * n := by
      have h1 : (G.realPressure Q s β * a - Real.log c) * 2 / ε ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      rw [div_le_iff₀ hε] at h1
      linarith
    -- the size at the rule
    have hdvd : G.returnSpan C R ∣ n - m :=
      (Nat.modEq_iff_dvd' (by omega)).mp (hmr.trans hnr.symm)
    have hj : n - m ∈ G.returnSizes C R := hN₁ (n - m) (by omega) hdvd
    have hk : t + (n - m) ∈ G.attainableSizes R :=
      add_mem_attainableSizes_of_mem_returnSizes ht hj
    have htn : t + (n - m) = n - a := by omega
    rw [htn] at hk
    have hak : a + (n - a) = n := by omega
    obtain ⟨σ, hσ⟩ := id hk
    have hRpos : 0 < G.strataSum Q R (n - a) β :=
      strataSum_pos_of_derivation Q β σ hσ (RootConditioning.prob_pos hQ σ)
    have hRne : G.strataSum Q R (n - a) β ≠ ⊤ := strataSum_ne_top_of_isPositiveLaw hQ R _ β
    have hlow := hbound (n - a)
    rw [hak] at hlow
    have hposs : 0 < G.strataSum Q s n β :=
      lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hcpos).ne' hRpos.ne') hlow
    refine ⟨hposs, ?_⟩
    have hreal : c * (G.strataSum Q R (n - a) β).toReal ≤ (G.strataSum Q s n β).toReal := by
      have h := ENNReal.toReal_mono (hnetop n) hlow
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le] at h
    have hRrpos : 0 < (G.strataSum Q R (n - a) β).toReal := ENNReal.toReal_pos hRpos.ne' hRne
    have hlogle : Real.log c + Real.log (G.strataSum Q R (n - a) β).toReal
        ≤ Real.log (G.strataSum Q s n β).toReal := by
      rw [← Real.log_mul hcpos.ne' hRrpos.ne']
      exact Real.log_le_log (mul_pos hcpos hRrpos) hreal
    have habs := hN₂ (n - m) hj (by omega)
    rw [hρR] at habs
    have han : a ≤ n := by omega
    have hcast2 : ((t : ℕ) : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := by
      have h4 : ((t + (n - m) : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) := by rw [htn]
      rw [Nat.cast_add] at h4
      rw [h4, Nat.cast_sub han]
    rw [htn, hcast2] at habs
    have hna : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
    nlinarith [habs, hconst, hε.le]
  -- the two halves together, at every slack
  have main : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ 𝓟 (G.occupiedClasses C s R 0),
      0 < G.strataSum Q s n β ∧
        |Real.log (G.strataSum Q s n β).toReal - G.realPressure Q s β * n| ≤ ε * n := by
    intro ε hε
    have hall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.range (G.returnSpan C R),
        r ∈ G.occupiedResidues C s R → n % G.returnSpan C R = r →
          0 < G.strataSum Q s n β ∧
            G.realPressure Q s β * n - ε / 2 * n
              ≤ Real.log (G.strataSum Q s n β).toReal := by
      refine (eventually_all_finset _).mpr fun r _ => ?_
      by_cases hr : r ∈ G.occupiedResidues C s R
      · filter_upwards [hlower r hr (ε / 2) (by linarith)] with n hn
        exact fun _ => hn
      · exact Eventually.of_forall fun _ hcon => absurd hcon hr
    have hmemA : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 (G.occupiedClasses C s R 0),
        n ∈ G.occupiedClasses C s R 0 :=
      Eventually.filter_mono inf_le_right (eventually_principal.mpr fun _ hx => hx)
    filter_upwards [Eventually.filter_mono inf_le_left hall,
      Eventually.filter_mono inf_le_left
        (eventually_strataSum_le_exp Q s hbot htop (half_pos hε)),
      Eventually.filter_mono inf_le_left (eventually_ge_atTop 1), hmemA]
      with n h1 h2 h3 h4
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h3
    have hr : n % G.returnSpan C R ∈ Finset.range (G.returnSpan C R) :=
      Finset.mem_range.mpr (Nat.mod_lt n hdpos)
    obtain ⟨hposs, hlow⟩ := h1 (n % G.returnSpan C R) hr h4.2 rfl
    have hup : Real.log (G.strataSum Q s n β).toReal
        ≤ (G.realPressure Q s β + ε / 2) * n := by
      have hle : (G.strataSum Q s n β).toReal
          ≤ Real.exp ((G.realPressure Q s β + ε / 2) * n) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
        rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
      calc Real.log (G.strataSum Q s n β).toReal
          ≤ Real.log (Real.exp ((G.realPressure Q s β + ε / 2) * n)) :=
            Real.log_le_log (ENNReal.toReal_pos hposs.ne' (hnetop n)) hle
        _ = (G.realPressure Q s β + ε / 2) * n := Real.log_exp _
    refine ⟨hposs, ?_⟩
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  -- conclude
  refine (G.strataConvergeAlong_iff Q s (G.occupiedClasses C s R 0) β).mpr ?_
  rw [← hρ]
  refine EReal.tendsto_coe_ereal_of_eventually_lt ?_ ?_
  · intro z hz
    filter_upwards [main ((G.realPressure Q s β - z) / 2) (by linarith),
      Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)] with n hn h3
    obtain ⟨hposs, habs⟩ := hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h3
    have hnpos : (0 : EReal) < (n : EReal) := by exact_mod_cast hnR
    have hntop : (n : EReal) ≠ ⊤ := by exact_mod_cast EReal.coe_ne_top (n : ℝ)
    rw [EReal.lt_div_iff hnpos hntop, ENNReal.log_pos_real hposs.ne' (hnetop n)]
    have hcast : ((z : ℝ) : EReal) * ((n : ℕ) : EReal) = ((z * n : ℝ) : EReal) := by
      rw [EReal.coe_mul]
      norm_cast
    rw [hcast]
    rw [abs_le] at habs
    exact EReal.coe_lt_coe_iff.mpr (by nlinarith [habs.1])
  · intro z hz
    filter_upwards [main ((z - G.realPressure Q s β) / 2) (by linarith),
      Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)] with n hn h3
    obtain ⟨hposs, habs⟩ := hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h3
    have hnpos : (0 : EReal) < (n : EReal) := by exact_mod_cast hnR
    have hntop : (n : EReal) ≠ ⊤ := by exact_mod_cast EReal.coe_ne_top (n : ℝ)
    rw [EReal.div_lt_iff hnpos hntop, ENNReal.log_pos_real hposs.ne' (hnetop n)]
    have hcast : ((z : ℝ) : EReal) * ((n : ℕ) : EReal) = ((z * n : ℝ) : EReal) := by
      rw [EReal.coe_mul]
      norm_cast
    rw [hcast]
    rw [abs_le] at habs
    exact EReal.coe_lt_coe_iff.mpr (by nlinarith [habs.2])

end Skeleton

end PricedGrammars

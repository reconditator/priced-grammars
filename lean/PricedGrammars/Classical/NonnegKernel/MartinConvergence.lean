/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Martingale.Upcrossing
public import PricedGrammars.Classical.NonnegKernel.ChainLastExitReversal
public import PricedGrammars.Classical.NonnegKernel.MartinCompactification
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Convergence to the Martin boundary

For the chain of a substochastic kernel `K` on a countable type and a Martin reference `π`, this
module proves that almost every surviving path converges in the Martin compactification to a point
of the Martin boundary, from every initial measure. The function `m / (π' G)`, for `m` excessive
for the transposed kernel and `π'` the masses of a finite initial measure, is read along the path.
Before the last exit from a finite set its upcrossings of an interval `[a, b]` are, read
backwards, downcrossings of a nonnegative supermartingale of the reversed chain
(`NonnegKernel.setLIntegral_isLastExit_reverse`). Mathlib's upcrossing inequality bounds their
number uniformly in the set, so almost every surviving path does not oscillate, and the ratio
converges. With `m` the rows of the Green kernel and the Green measure of `π`, the Martin columns
converge along the path started from a finite reference below `π`; the Markov property at a fixed
time carries this to every state, and a mixture to every initial measure.

## Main definitions

* `NonnegKernel.HasUpcrossings u α β k N₀ N` — the real sequence `u` makes `k` successive strict
  upcrossings of `[α, β]` inside the times `[N₀, N)`.
* `NonnegKernel.lastStateUpTo ω n` — the last of `ω 0, …, ω n` that is not the cemetery.
* `NonnegKernel.martinLimit K π ω` — the limit in the Martin compactification of the embedded last
  states of the path.

## Main results

* `NonnegKernel.HasUpcrossings.reverse` — read backwards, upcrossings of `[a, b]` are upcrossings
  of `[-b, -a]` by the negated sequence; `NonnegKernel.HasUpcrossings.le_upcrossingsBefore` — they
  are counted by Mathlib's `MeasureTheory.upcrossingsBefore`.
* `NonnegKernel.lintegral_upcrossings_reversed_le`,
  `NonnegKernel.pathLaw_isLastExit_hasUpcrossings_le` — the crossing bound: the paths making `k`
  upcrossings of `[a, b]` before their last exit from a finite set `B` have mass at most
  `b / ((b - a) k)` times the mass of the initial measure, whatever `B` (finite initial measure,
  Green measure of its masses finite, `m` excessive for the transpose and finite, `0 ≤ b`).
* `NonnegKernel.ae_not_frequently_lt_and_frequently_gt` — under the same hypotheses almost every
  surviving path has values `m / (π G)` not both infinitely often below `a` and above `b`;
  `NonnegKernel.ae_exists_tendsto_div_refGreen` — with the Green measure also positive, they
  converge in `[0, ∞]`.
* `NonnegKernel.exists_tendsto_of_not_frequently` — a finite sequence in `[0, ∞]` oscillating across
  no rational interval converges in `[0, ∞]`.
* `NonnegKernel.ae_eventually_ne_some` — from an initial measure whose masses have a finite Green
  measure, almost every path is at each state only finitely often.
* `NonnegKernel.ae_exists_tendsto_martinKernel_of_le` — from a Martin reference `π' ≤ π` of finite
  mass, almost every surviving path has `K_π(z, X_n)` convergent at every `z`.
* `NonnegKernel.ae_survives_imp_regular` — under a Martin reference `π`, from EVERY initial measure
  on `Option ι` (infinite mass included), almost every surviving path is at each state only
  finitely often and has convergent Martin columns.
* `NonnegKernel.ae_tendsto_martinBoundary` — **convergence to the Martin boundary**: under a Martin
  reference, from every initial measure, almost every surviving path has its embedded states
  converging to `NonnegKernel.martinLimit K π ω`, a point of the Martin boundary
  (`[Nonempty ι]`); `NonnegKernel.ae_tendsto_martinBoundary_dirac` — from a state.
* `NonnegKernel.martinLimit_of_dies`, `NonnegKernel.ae_martinLimit_of_eval_eq_none` — on a path
  that dies after the state `y`, the Martin limit is the embedded `y`;
  `NonnegKernel.measurable_martinLimit` — the Martin limit is measurable.

## Modeling decisions

* Crossings are counted on real values `(m / (π G)).toReal` with the value zero at the cemetery;
  `m / (π G)` is finite where it is used (the hypotheses make it so).
* The finite sets exhausting the index are `{i | encode i < j}` for an encoding of the countable
  index.
* The Martin limit is defined on every path, as `limUnder` of the embedded last states with an
  arbitrary state standing in while the path has only been at the cemetery: on a surviving path
  it is the limit of the embedded path where that limit exists, on a path that dies it is the
  embedded last state before death. It needs `[Nonempty ι]` (with an empty index the
  compactification is empty while the path space is not).
* A path "survives" when it never visits the cemetery `none`.

## Scope

* Every probabilistic statement assumes `[Countable ι]`; the convergence statements assume a
  Martin reference and a substochastic kernel.
* The convergence is proved on survival only; on a path that dies the Martin limit is the last
  state, and nothing is claimed about the law of the limit here.
* The limit is identified as a point of the Martin boundary; whether it lies in a minimal part of
  the boundary is not treated here.

## References

G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959) 433–458;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

Martin boundary, upcrossings, time reversal, last exit, supermartingale
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Finset

namespace NonnegKernel

variable {ι : Type*}

/-! ### Crossings of a real sequence -/

/-- The real sequence `u` makes `k` successive strict upcrossings of `[α, β]` inside the times
`[N₀, N)`: a time `p ≥ N₀` with `u p < α`, a later time `q < N` with `β < u q`, and `k - 1` more
after `q`. -/
def HasUpcrossings (u : ℕ → ℝ) (α β : ℝ) : ℕ → ℕ → ℕ → Prop
  | 0, N₀, N => N₀ ≤ N
  | k + 1, N₀, N => ∃ p q, N₀ ≤ p ∧ p ≤ q ∧ q < N ∧ u p < α ∧ β < u q ∧
      HasUpcrossings u α β k (q + 1) N

theorem HasUpcrossings.mono {u : ℕ → ℝ} {α β : ℝ} :
    ∀ {k N₀ N N'}, HasUpcrossings u α β k N₀ N → N ≤ N' → HasUpcrossings u α β k N₀ N'
  | 0, _, _, _, h, hN => le_trans (α := ℕ) h hN
  | _ + 1, _, _, _, ⟨p, q, h0, hpq, hq, hp, hq', h⟩, hN =>
    ⟨p, q, h0, hpq, hq.trans_le hN, hp, hq', h.mono hN⟩

theorem HasUpcrossings.congr {u v : ℕ → ℝ} {α β : ℝ} :
    ∀ {k N₀ N}, (∀ m, N₀ ≤ m → m < N → u m = v m) → HasUpcrossings u α β k N₀ N →
      HasUpcrossings v α β k N₀ N
  | 0, _, _, _, h => h
  | _ + 1, _, _, huv, ⟨p, q, h0, hpq, hq, hp, hq', h⟩ =>
    ⟨p, q, h0, hpq, hq, huv p h0 (hpq.trans_lt hq) ▸ hp, huv q (h0.trans hpq) hq ▸ hq',
      h.congr fun m hm hmN => huv m (by omega) hmN⟩

/-- One more upcrossing after the last of `k` gives `k + 1`. -/
theorem HasUpcrossings.snoc {u : ℕ → ℝ} {α β : ℝ} :
    ∀ {k N₀ p}, HasUpcrossings u α β k N₀ p → ∀ {p' q' N}, p ≤ p' → p' ≤ q' → q' < N →
      u p' < α → β < u q' → HasUpcrossings u α β (k + 1) N₀ N
  | 0, N₀, p, h, p', q', N, hp, hpq, hq, h1, h2 =>
    ⟨p', q', le_trans (α := ℕ) h hp, hpq, hq, h1, h2, Nat.succ_le_of_lt hq⟩
  | _ + 1, _, _, ⟨p, q, h0, hpq, hq, hp1, hq1, h⟩, _, _, _, hp, hpq', hq', h1, h2 =>
    ⟨p, q, h0, hpq, by omega, hp1, hq1, h.snoc hp hpq' hq' h1 h2⟩

/-- **Read backwards, upcrossings become upcrossings of the negated sequence**: `k` upcrossings of
`[a, b]` by `s` inside `[N₀, N)` with `N ≤ L + 1` are `k` upcrossings of `[-b, -a]` by
`m ↦ -s (L - m)` inside `[L + 1 - N, L + 1 - N₀)`. -/
theorem HasUpcrossings.reverse {s : ℕ → ℝ} {a b : ℝ} {L : ℕ} :
    ∀ {k N₀ N}, HasUpcrossings s a b k N₀ N → N ≤ L + 1 →
      HasUpcrossings (fun m => -s (L - m)) (-b) (-a) k (L + 1 - N) (L + 1 - N₀)
  | 0, _, _, h, _ => Nat.sub_le_sub_left (show _ ≤ _ from h) _
  | _ + 1, N₀, N, ⟨i, j, h0, hij, hj, hi, hj', h⟩, hN => by
    have ih := h.reverse hN
    refine ih.snoc (p' := L - j) (q' := L - i) (by omega) (by omega) (by omega) ?_ ?_
    · simpa [show L - (L - j) = j by omega] using hj'
    · simpa [show L - (L - i) = i by omega] using hi

/-- For `α < β`, upcrossings of `[α, β]` found by `HasUpcrossings` are counted by Mathlib's
`upcrossingsBefore`. -/
theorem HasUpcrossings.le_upcrossingsBefore {Ω : Type*} {f : ℕ → Ω → ℝ} {ω : Ω} {α β : ℝ}
    (hαβ : α < β) :
    ∀ {k N₀ N}, HasUpcrossings (fun m => f m ω) α β k N₀ N →
      upcrossingsBefore α β f N₀ ω + k ≤ upcrossingsBefore α β f N ω
  | 0, N₀, N, h => by
    simpa using upcrossingsBefore_mono hαβ (f := f) h ω
  | k + 1, N₀, N, ⟨p, q, h0, hpq, hq, hp, hq', h⟩ => by
    have h1 := upcrossingsBefore_lt_of_exists_upcrossing hαβ h0 hp hpq hq'
    have h2 := h.le_upcrossingsBefore hαβ
    omega

theorem HasUpcrossings.le {u : ℕ → ℝ} {α β : ℝ} :
    ∀ {k N₀ N}, HasUpcrossings u α β k N₀ N → N₀ ≤ N
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, _, h0, hpq, _, _, _, h⟩ => by have := h.le; omega

/-- A sequence that is infinitely often below `a` and infinitely often above `b` makes any number
of upcrossings of `[a, b]` after any time. -/
theorem exists_hasUpcrossings_of_frequently {s : ℕ → ℝ} {a b : ℝ}
    (ha : ∃ᶠ n in atTop, s n < a) (hb : ∃ᶠ n in atTop, b < s n) :
    ∀ k N₀, ∃ N, HasUpcrossings s a b k N₀ N
  | 0, N₀ => ⟨N₀, le_refl N₀⟩
  | k + 1, N₀ => by
    obtain ⟨p, hp, hsp⟩ := frequently_atTop.1 ha N₀
    obtain ⟨q, hq, hsq⟩ := frequently_atTop.1 hb p
    obtain ⟨N, hN⟩ := exists_hasUpcrossings_of_frequently ha hb k (q + 1)
    exact ⟨N, p, q, hp, hq, by have := hN.le; omega, hsp, hsq, hN⟩

/-- The paths whose values under `g` make `k` upcrossings inside `[N₀, N)` form a measurable set. -/
theorem measurableSet_hasUpcrossings (g : Option ι → ℝ) (α β : ℝ) :
    ∀ k N₀ N, MeasurableSet {ω : ℕ → Option ι | HasUpcrossings (fun m => g (ω m)) α β k N₀ N}
  | 0, N₀, N => MeasurableSet.const (N₀ ≤ N)
  | k + 1, N₀, N => by
    have : {ω : ℕ → Option ι | HasUpcrossings (fun m => g (ω m)) α β (k + 1) N₀ N} =
        ⋃ p, ⋃ q, {_ω : ℕ → Option ι | N₀ ≤ p ∧ p ≤ q ∧ q < N} ∩
          {ω | g (ω p) < α} ∩ {ω | β < g (ω q)} ∩
            {ω | HasUpcrossings (fun m => g (ω m)) α β k (q + 1) N} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, HasUpcrossings]
      constructor
      · rintro ⟨p, q, h1, h2, h3, h4, h5, h6⟩; exact ⟨p, q, ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩
      · rintro ⟨p, q, ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩; exact ⟨p, q, h1, h2, h3, h4, h5, h6⟩
    rw [this]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
      (((MeasurableSet.const _).inter (measurableSet_setOf_eval p (fun o => g o < α))).inter
        (measurableSet_setOf_eval q (fun o => β < g o))).inter
        (measurableSet_hasUpcrossings g α β k (q + 1) N)

/-! ### Crossings before the last exit -/

variable {K : NonnegKernel ι} (hK : IsSubstochastic K)

/-- **Crossings of the reversed chain**: for `m` excessive for the transpose and finite, the
function `m / (π G)` read along the chain of the reversed kernel from the last-exit law of a finite
set `B` (zero at the cemetery) satisfies: `(b - a)` times its expected number of downcrossings of
`[a, b]` (upcrossings of `[-b, -a]` by its negative) is at most `b` times the total mass of `μ`.
Here `K` is substochastic, `μ` is a finite measure with masses `π` at the states, and `0 ≤ b`. -/
theorem lintegral_upcrossings_reversed_le [Countable ι] (μ : Measure (Option ι))
    [IsFiniteMeasure μ] {m : ι → ℝ≥0∞} (hm : IsExcessive (transpose K) m) (hmfin : ∀ y, m y ≠ ⊤)
    {B : Set ι} (hB : B.Finite) {a b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (b - a) * ∫⁻ η, upcrossings (-b) (-a)
        (fun n (η : ℕ → Option ι) =>
          -((η n).elim 0 (fun y => m y / refGreen K (fun i => μ {some i}) y)).toReal) η
        ∂pathLaw (reversedKernel K fun i => μ {some i})
          (isSubstochastic_reversedKernel K fun i => μ {some i})
          (lastExitLaw K hK (fun i => μ {some i}) B) ≤
      ENNReal.ofReal b * μ Set.univ := by
  have hu := hm.div_refGreen_reversedKernel (fun i => μ {some i})
  have hνu : ∫⁻ o, o.elim 0 (fun y => m y / refGreen K (fun i => μ {some i}) y)
      ∂lastExitLaw K hK (fun i => μ {some i}) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_lastExitLaw_elim_div_refGreen_le hK _ B m)
    rw [tsum_eq_sum (s := hB.toFinset) fun b hb => Set.indicator_of_notMem
      (by simpa using hb) _]
    exact ENNReal.sum_ne_top.2 fun b _ => by
      by_cases h : b ∈ B
      · rw [Set.indicator_of_mem h]; exact hmfin b
      · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top
  have hsub := (supermartingale_pathLaw_eval_elim (isSubstochastic_reversedKernel K _) hu _
    hνu).neg
  refine (hsub.mul_lintegral_upcrossings_le_lintegral_pos_part (-b) (-a)).trans_eq' ?_ |>.trans ?_
  · congr 1; ring_nf
  · refine iSup_le fun N => ?_
    calc ∫⁻ η, ENNReal.ofReal ((-(((η N).elim 0 fun y => m y /
            refGreen K (fun i => μ {some i}) y)).toReal - -b)⁺)
          ∂pathLaw (reversedKernel K fun i => μ {some i})
            (isSubstochastic_reversedKernel K fun i => μ {some i})
            (lastExitLaw K hK (fun i => μ {some i}) B)
        ≤ ∫⁻ _η, ENNReal.ofReal b ∂pathLaw (reversedKernel K fun i => μ {some i})
            (isSubstochastic_reversedKernel K fun i => μ {some i})
            (lastExitLaw K hK (fun i => μ {some i}) B) := by
          refine lintegral_mono fun η => ENNReal.ofReal_le_ofReal ?_
          have h0 : 0 ≤ ((η N).elim 0 fun y => m y / refGreen K (fun i => μ {some i}) y).toReal :=
            ENNReal.toReal_nonneg
          rw [posPart_def]
          exact sup_le (by linarith) hb
      _ ≤ ENNReal.ofReal b * μ Set.univ := by
          rw [lintegral_const, pathLaw_univ]
          exact mul_le_mul' le_rfl (lastExitLaw_univ_le hK μ B)

/-- **The crossing bound before the last exit, uniform in the set**: for `m` excessive for the
transpose and finite, a finite initial measure `μ` whose masses have a finite Green measure, and a
finite set `B`, the paths whose values `m / (π G)` make `k` upcrossings of `[a, b]` before their
last exit from `B` have mass at most `b / ((b - a) k)` times the total mass of `μ`. Here `π` is the
vector of masses of `μ` at the states, `K` is substochastic, `a < b` and `0 ≤ b`. -/
theorem pathLaw_isLastExit_hasUpcrossings_le [Countable ι] (μ : Measure (Option ι))
    [IsFiniteMeasure μ] (hfin : ∀ y, refGreen K (fun i => μ {some i}) y ≠ ⊤) {m : ι → ℝ≥0∞}
    (hm : IsExcessive (transpose K) m) (hmfin : ∀ y, m y ≠ ⊤) {B : Set ι} (hB : B.Finite)
    {a b : ℝ} (hab : a < b) (hb : 0 ≤ b) (k : ℕ) :
    ENNReal.ofReal (b - a) * k * pathLaw K hK μ {ω | ∃ L, IsLastExit B ω L ∧
      HasUpcrossings (fun n => ((ω n).elim 0
        (fun y => m y / refGreen K (fun i => μ {some i}) y)).toReal) a b k 0 (L + 1)} ≤
      ENNReal.ofReal b * μ Set.univ := by
  set F : ι → ℝ≥0∞ := fun y => m y / refGreen K (fun i => μ {some i}) y with hF
  set g : Option ι → ℝ := fun o => -(o.elim 0 F).toReal with hg
  set Qr := pathLaw (reversedKernel K fun i => μ {some i})
    (isSubstochastic_reversedKernel K fun i => μ {some i})
    (lastExitLaw K hK (fun i => μ {some i}) B) with hQr
  set f : ℕ → (ℕ → Option ι) → ℝ := fun n η => g (η n) with hf
  set H : ℕ → Set (ℕ → Option ι) :=
    fun L => {η | HasUpcrossings (fun j => g (η j)) (-b) (-a) k 0 (L + 1)} with hH
  set D : ℕ → Set (ℕ → Option ι) :=
    fun L => {η | (∀ j ≤ L, η j ≠ none) ∧ η (L + 1) = none} with hD
  have hHm : ∀ L, MeasurableSet (H L) := fun L => measurableSet_hasUpcrossings g _ _ k 0 _
  have hDm : ∀ L, MeasurableSet (D L) := fun L => by
    have : D L = {η : ℕ → Option ι | ∀ j, (j ≤ L → η j ≠ none) ∧ (j = L + 1 → η j = none)} := by
      ext η
      simp only [hD, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ j; exact ⟨h1 j, fun hj => hj ▸ h2⟩
      · intro h; exact ⟨fun j hj => (h j).1 hj, (h (L + 1)).2 rfl⟩
    rw [this]
    exact measurableSet_setOf_forall_eval
      (fun j (o : Option ι) => (j ≤ L → o ≠ none) ∧ (j = L + 1 → o = none))
  have hDd : Pairwise (Function.onFun Disjoint fun L => D L ∩ H L) := by
    intro L L' hLL'
    refine Set.disjoint_left.2 fun η h h' => ?_
    rcases lt_or_gt_of_ne hLL' with hl | hl
    · exact h'.1.1 (L + 1) (by omega) h.1.2
    · exact h.1.1 (L' + 1) (by omega) h'.1.2
  have hHU : ∀ L, H L ⊆ {η | (k : ℝ≥0∞) ≤ upcrossings (-b) (-a) f η} := fun L η hη => by
    have := HasUpcrossings.le_upcrossingsBefore (f := f) (ω := η) (by linarith) hη
    rw [upcrossingsBefore_zero, zero_add] at this
    exact (Nat.cast_le.2 this).trans (le_iSup (fun N => (upcrossingsBefore (-b) (-a) f N η :
      ℝ≥0∞)) (L + 1))
  -- the forward event, split by the last-exit time
  have hstep : ∀ L, pathLaw K hK μ {ω | IsLastExit B ω L ∧ HasUpcrossings (fun n =>
      ((ω n).elim 0 F).toReal) a b k 0 (L + 1)} ≤ Qr (D L ∩ H L) := fun L => by
    have hS := measurableSet_hasUpcrossings (fun o : Option ι => (o.elim 0 F).toReal) a b k 0
      (L + 1)
    have hset : {ω : ℕ → Option ι | IsLastExit B ω L ∧ HasUpcrossings (fun n =>
        ((ω n).elim 0 F).toReal) a b k 0 (L + 1)} =
        {ω | HasUpcrossings (fun n => ((ω n).elim 0 F).toReal) a b k 0 (L + 1)} ∩
          {ω | IsLastExit B ω L} := by
      ext ω; simp [and_comm]
    rw [hset, ← Measure.restrict_apply hS, ← lintegral_indicator_one hS]
    have hΦ : ∀ η η' : ℕ → Option ι, (∀ j ≤ L, η j = η' j) →
        (H L).indicator 1 η = (H L).indicator (1 : (ℕ → Option ι) → ℝ≥0∞) η' := by
      intro η η' h
      have hiff : η ∈ H L ↔ η' ∈ H L :=
        ⟨fun hη => hη.congr fun j _ hj => by simp [h j (by omega)],
          fun hη => hη.congr fun j _ hj => by simp [h j (by omega)]⟩
      by_cases hη : η ∈ H L
      · rw [Set.indicator_of_mem hη, Set.indicator_of_mem (hiff.1 hη)]; rfl
      · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem (mt hiff.2 hη)]
    calc ∫⁻ ω, {ω : ℕ → Option ι | HasUpcrossings (fun n => ((ω n).elim 0 F).toReal) a b k 0
            (L + 1)}.indicator 1 ω ∂(pathLaw K hK μ).restrict {ω | IsLastExit B ω L}
        ≤ ∫⁻ ω in {ω | IsLastExit B ω L}, (H L).indicator 1 (fun j => ω (L - j))
            ∂pathLaw K hK μ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : HasUpcrossings (fun n => ((ω n).elim 0 F).toReal) a b k 0 (L + 1)
          · have hrev := hω.reverse (L := L) le_rfl
            rw [Nat.sub_self, Nat.sub_zero] at hrev
            rw [Set.indicator_of_mem (show ω ∈ _ from hω),
              Set.indicator_of_mem (show (fun j => ω (L - j)) ∈ H L from hrev)]
            exact le_rfl
          · rw [Set.indicator_of_notMem (show ω ∉ _ from hω)]
            exact zero_le
      _ = ∫⁻ η in D L, (H L).indicator 1 η ∂Qr :=
          setLIntegral_isLastExit_reverse hK μ hfin B L hΦ
      _ = Qr (D L ∩ H L) := by
          rw [lintegral_indicator_one (hHm L), Measure.restrict_apply (hHm L), Set.inter_comm]
  have hU : Measurable fun η => upcrossings (-b) (-a) f η := by
    have hsub := (supermartingale_pathLaw_eval_elim (isSubstochastic_reversedKernel K _)
      (hm.div_refGreen_reversedKernel (fun i => μ {some i})) (lastExitLaw K hK _ B)
      (ne_top_of_le_ne_top ?_ (lintegral_lastExitLaw_elim_div_refGreen_le hK _ B m))).neg
    · exact hsub.1.measurable_upcrossings (by linarith)
    · rw [tsum_eq_sum (s := hB.toFinset) fun b hb => Set.indicator_of_notMem
        (by simpa using hb) _]
      exact ENNReal.sum_ne_top.2 fun b _ => by
        by_cases h : b ∈ B
        · rw [Set.indicator_of_mem h]; exact hmfin b
        · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top
  have hE : pathLaw K hK μ {ω | ∃ L, IsLastExit B ω L ∧ HasUpcrossings (fun n =>
      ((ω n).elim 0 F).toReal) a b k 0 (L + 1)} ≤
      Qr {η | (k : ℝ≥0∞) ≤ upcrossings (-b) (-a) f η} := by
    calc pathLaw K hK μ {ω | ∃ L, IsLastExit B ω L ∧ HasUpcrossings (fun n =>
          ((ω n).elim 0 F).toReal) a b k 0 (L + 1)}
        ≤ ∑' L, pathLaw K hK μ {ω | IsLastExit B ω L ∧ HasUpcrossings (fun n =>
          ((ω n).elim 0 F).toReal) a b k 0 (L + 1)} := by
          rw [show {ω : ℕ → Option ι | ∃ L, IsLastExit B ω L ∧ HasUpcrossings (fun n =>
            ((ω n).elim 0 F).toReal) a b k 0 (L + 1)} = ⋃ L, {ω | IsLastExit B ω L ∧
              HasUpcrossings (fun n => ((ω n).elim 0 F).toReal) a b k 0 (L + 1)} by
            ext ω; simp]
          exact measure_iUnion_le _
      _ ≤ ∑' L, Qr (D L ∩ H L) := ENNReal.tsum_le_tsum hstep
      _ = Qr (⋃ L, D L ∩ H L) := (measure_iUnion hDd fun L => (hDm L).inter (hHm L)).symm
      _ ≤ _ := measure_mono (Set.iUnion_subset fun L => Set.inter_subset_right.trans (hHU L))
  calc ENNReal.ofReal (b - a) * k * pathLaw K hK μ {ω | ∃ L, IsLastExit B ω L ∧
        HasUpcrossings (fun n => ((ω n).elim 0 F).toReal) a b k 0 (L + 1)}
      ≤ ENNReal.ofReal (b - a) * ((k : ℝ≥0∞) * Qr {η | (k : ℝ≥0∞) ≤
          upcrossings (-b) (-a) f η}) := by
        rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hE)
    _ ≤ ENNReal.ofReal (b - a) * ∫⁻ η, upcrossings (-b) (-a) f η ∂Qr :=
        mul_le_mul' le_rfl (mul_meas_ge_le_lintegral₀ hU.aemeasurable _)
    _ ≤ ENNReal.ofReal b * μ Set.univ := lintegral_upcrossings_reversed_le hK μ hm hmfin hB hb

/-- **No oscillation along surviving paths**: almost every surviving path has values `m / (π G)`
that are not both infinitely often below `a` and infinitely often above `b`. Here `K` is
substochastic, `μ` is a finite measure whose masses `π` at the states have a finite Green measure,
`m` is excessive for the transpose of `K` and finite, `a < b` and `0 ≤ b`. -/
theorem ae_not_frequently_lt_and_frequently_gt [Countable ι] (μ : Measure (Option ι))
    [IsFiniteMeasure μ] (hfin : ∀ y, refGreen K (fun i => μ {some i}) y ≠ ⊤) {m : ι → ℝ≥0∞}
    (hm : IsExcessive (transpose K) m) (hmfin : ∀ y, m y ≠ ⊤) {a b : ℝ} (hab : a < b)
    (hb : 0 ≤ b) :
    ∀ᵐ ω ∂pathLaw K hK μ, (∀ n, ω n ≠ none) →
      ¬((∃ᶠ n in atTop, ((ω n).elim 0 (fun y => m y / refGreen K (fun i => μ {some i}) y)).toReal
          < a) ∧
        ∃ᶠ n in atTop, b < ((ω n).elim 0
          (fun y => m y / refGreen K (fun i => μ {some i}) y)).toReal) := by
  set F : ι → ℝ≥0∞ := fun y => m y / refGreen K (fun i => μ {some i}) y with hF
  let _ : Encodable ι := Encodable.ofCountable ι
  set Bs : ℕ → Set ι := fun j => {i | Encodable.encode i < j} with hBs
  have hBfin : ∀ j, (Bs j).Finite := fun j =>
    (Set.finite_lt_nat j).preimage Encodable.encode_injective.injOn
  have hBmono : Monotone Bs := fun j j' h i (hi : Encodable.encode i < j) =>
    (lt_of_lt_of_le hi h : Encodable.encode i < j')
  set G : Set (ℕ → Option ι) := {ω | ∀ j, (∃ n, ∃ b ∈ Bs j, ω n = some b) →
    ∃ n, IsLastExit (Bs j) ω n} with hG
  have hGae : ∀ᵐ ω ∂pathLaw K hK μ, ω ∈ G := by
    have := ae_all_iff.2 fun j => ae_exists_isLastExit hK μ (hBfin j) fun b _ => hfin b
    filter_upwards [this] with ω hω using hω
  set Osc : Set (ℕ → Option ι) := {ω | (∀ n, ω n ≠ none) ∧
    (∃ᶠ n in atTop, ((ω n).elim 0 F).toReal < a) ∧
      ∃ᶠ n in atTop, b < ((ω n).elim 0 F).toReal} with hOsc
  have hC : ENNReal.ofReal b * μ Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  have hab' : ENNReal.ofReal (b - a) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  -- for each `k`, the oscillating paths are inside a monotone union of sets of small mass
  have hbound : ∀ k : ℕ, ENNReal.ofReal (b - a) * k * pathLaw K hK μ (Osc ∩ G) ≤
      ENNReal.ofReal b * μ Set.univ := by
    intro k
    set E : ℕ → Set (ℕ → Option ι) := fun j => {ω | ∃ L, IsLastExit (Bs j) ω L ∧
      HasUpcrossings (fun n => ((ω n).elim 0 F).toReal) a b k 0 (L + 1)} ∩ G with hE
    have hEmono : Monotone E := by
      refine monotone_nat_of_le_succ fun j ω hω => ⟨?_, hω.2⟩
      obtain ⟨⟨L, hL, hup⟩, hωG⟩ := hω
      obtain ⟨⟨c, hc, hωc⟩, -⟩ := hL
      obtain ⟨L', hL'⟩ := hωG (j + 1) ⟨L, c, hBmono (Nat.le_succ j) hc, hωc⟩
      refine ⟨L', hL', hup.mono ?_⟩
      by_contra hlt
      exact hL'.2 L (by omega) c (hBmono (Nat.le_succ j) hc) hωc
    have hsub : Osc ∩ G ⊆ ⋃ j, E j := by
      rintro ω ⟨⟨hsurv, hlo, hhi⟩, hωG⟩
      obtain ⟨N, hN⟩ := exists_hasUpcrossings_of_frequently hlo hhi k 0
      have hst : ∀ n, ∃ y, ω n = some y := fun n => Option.ne_none_iff_exists'.1 (hsurv n)
      choose y hy using hst
      obtain ⟨j, hj⟩ : ∃ j, ∀ n ≤ N, y n ∈ Bs j :=
        ⟨(Finset.range (N + 1)).sup (fun n => Encodable.encode (y n)) + 1, fun n hn =>
          show _ < _ from Nat.lt_succ_of_le (Finset.le_sup (f := fun n => Encodable.encode (y n))
            (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))⟩
      obtain ⟨L, hL⟩ := hωG j ⟨N, y N, hj N le_rfl, hy N⟩
      refine Set.mem_iUnion.2 ⟨j, ⟨L, hL, hN.mono ?_⟩, hωG⟩
      by_contra hlt
      exact hL.2 N (by omega) (y N) (hj N le_rfl) (hy N)
    calc ENNReal.ofReal (b - a) * k * pathLaw K hK μ (Osc ∩ G)
        ≤ ENNReal.ofReal (b - a) * k * ⨆ j, pathLaw K hK μ (E j) := by
          rw [← hEmono.measure_iUnion]
          exact mul_le_mul' le_rfl (measure_mono hsub)
      _ = ⨆ j, ENNReal.ofReal (b - a) * k * pathLaw K hK μ (E j) := ENNReal.mul_iSup _ _
      _ ≤ _ := iSup_le fun j => (mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)).trans
          (pathLaw_isLastExit_hasUpcrossings_le hK μ hfin hm hmfin (hBfin j) hab hb k)
  have hzero : pathLaw K hK μ (Osc ∩ G) = 0 := by
    by_contra h0
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt (mul_ne_zero hab' h0) hC
    have hb' := hbound k
    rw [mul_comm (ENNReal.ofReal (b - a)) (k : ℝ≥0∞), mul_assoc] at hb'
    exact not_le.2 hk hb'
  have hOsc0 : pathLaw K hK μ Osc = 0 := by
    refine measure_mono_null (t := (Osc ∩ G) ∪ Gᶜ) (fun ω hω => ?_) ?_
    · by_cases hωG : ω ∈ G
      · exact Or.inl ⟨hω, hωG⟩
      · exact Or.inr hωG
    · exact measure_union_null hzero (ae_iff.1 hGae)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hOsc0
  simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at hω
  exact ⟨hω.1, hω.2⟩

/-- A sequence in `[0, ∞)` that oscillates across no rational interval `[a, b]` with `0 ≤ a`
converges in `[0, ∞]`. -/
theorem exists_tendsto_of_not_frequently {u : ℕ → ℝ≥0∞} (hu : ∀ n, u n ≠ ⊤)
    (h : ∀ a b : ℚ, 0 ≤ a → a < b →
      ¬((∃ᶠ n in atTop, (u n).toReal < a) ∧ ∃ᶠ n in atTop, (b : ℝ) < (u n).toReal)) :
    ∃ c, Tendsto u atTop (𝓝 c) := by
  by_cases hle : limsup u atTop ≤ liminf u atTop
  · exact ⟨_, tendsto_of_liminf_eq_limsup rfl (le_antisymm hle liminf_le_limsup)⟩
  push Not at hle
  obtain ⟨q₁, hq₁, h1, h12⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hle
  obtain ⟨q₂, hq₂, h2, h23⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h12
  have hq : q₁ < q₂ := by
    have := ENNReal.coe_lt_coe.1 h2
    rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (by exact_mod_cast hq₁)] at this
    exact_mod_cast this
  refine absurd ⟨(frequently_lt_of_liminf_lt (by isBoundedDefault) h1).mono
    fun n hn => ?_, (frequently_lt_of_lt_limsup (by isBoundedDefault) h23).mono fun n hn => ?_⟩
    (h q₁ q₂ hq₁ hq)
  · have := (ENNReal.toReal_lt_toReal (hu n) ENNReal.coe_ne_top).2 hn
    rwa [ENNReal.coe_toReal, Real.coe_toNNReal _ (by exact_mod_cast hq₁)] at this
  · have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (hu n)).2 hn
    rwa [ENNReal.coe_toReal, Real.coe_toNNReal _ (by exact_mod_cast hq₂)] at this

/-- **Every state is visited finitely often**: from an initial measure whose masses have a finite
Green measure, almost every path is at each state at only finitely many times. Here `K` is
substochastic. -/
theorem ae_eventually_ne_some [Countable ι] (μ : Measure (Option ι))
    (hfin : ∀ y, refGreen K (fun i => μ {some i}) y ≠ ⊤) :
    ∀ᵐ ω ∂pathLaw K hK μ, ∀ y, ∀ᶠ n in atTop, ω n ≠ some y := by
  rw [ae_all_iff]
  intro y
  have hmeas : ∀ n, MeasurableSet {ω : ℕ → Option ι | ω n = some y} := fun n =>
    measurable_pi_apply n (measurableSet_singleton _)
  have hcount : ∫⁻ ω, ∑' n, {ω' : ℕ → Option ι | ω' n = some y}.indicator 1 ω
      ∂pathLaw K hK μ ≠ ⊤ := by
    rw [lintegral_tsum fun n => (measurable_one.indicator (hmeas n)).aemeasurable]
    simp_rw [lintegral_indicator_one (hmeas _)]
    rw [tsum_pathLaw_eval_eq_some]
    exact hfin y
  filter_upwards [ae_lt_top' (Measurable.tsum fun n =>
    measurable_one.indicator (hmeas n)).aemeasurable hcount] with ω hω
  have hS := ENNReal.finite_const_le_of_tsum_ne_top hω.ne one_ne_zero
  rw [← Nat.cofinite_eq_atTop]
  refine hS.eventually_cofinite_notMem.mono fun n hn hωn => hn ?_
  simp [Set.indicator, hωn]

/-! ### Convergence of the ratios along surviving paths -/

/-- **The ratio converges along surviving paths**: for `m` excessive for the transpose and finite,
and a finite initial measure whose masses have a Green measure positive and finite at every state,
almost every surviving path has `m / (π G)` convergent in `[0, ∞]`. Here `K` is substochastic and
`π` is the vector of masses of the initial measure at the states. -/
theorem ae_exists_tendsto_div_refGreen [Countable ι] (μ : Measure (Option ι))
    [IsFiniteMeasure μ] (hfin : ∀ y, refGreen K (fun i => μ {some i}) y ≠ ⊤) {m : ι → ℝ≥0∞}
    (hm : IsExcessive (transpose K) m) (hmfin : ∀ y, m y ≠ ⊤)
    (hpos : ∀ y, refGreen K (fun i => μ {some i}) y ≠ 0) :
    ∀ᵐ ω ∂pathLaw K hK μ, (∀ n, ω n ≠ none) → ∃ c, Tendsto
      (fun n => (ω n).elim 0 (fun y => m y / refGreen K (fun i => μ {some i}) y)) atTop (𝓝 c) := by
  have hall : ∀ᵐ ω ∂pathLaw K hK μ, ∀ a b : ℚ, 0 ≤ a → a < b → (∀ n, ω n ≠ none) →
      ¬((∃ᶠ n in atTop, ((ω n).elim 0
          (fun y => m y / refGreen K (fun i => μ {some i}) y)).toReal < (a : ℝ)) ∧
        ∃ᶠ n in atTop, (b : ℝ) < ((ω n).elim 0
          (fun y => m y / refGreen K (fun i => μ {some i}) y)).toReal) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : 0 ≤ a ∧ a < b
    · filter_upwards [ae_not_frequently_lt_and_frequently_gt hK μ hfin hm hmfin
        (a := a) (b := b) (by exact_mod_cast hab.2)
        (by exact_mod_cast hab.1.trans hab.2.le)] with ω hω _ _ hs using hω hs
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hab
  filter_upwards [hall] with ω hω hs
  refine exists_tendsto_of_not_frequently (fun n => ?_) fun a b ha hab => hω a b ha hab hs
  cases hωn : ω n with
  | none => exact ENNReal.zero_ne_top
  | some y => exact ENNReal.div_ne_top (hmfin y) (hpos y)

/-- The initial measure with masses `π'` at the states, nothing at the cemetery, has masses `π'`. -/
theorem masses_sum_smul_dirac_some (π' : ι → ℝ≥0∞) :
    (fun i => Measure.sum (fun j => π' j • Measure.dirac (some j)) {some i}) = π' :=
  funext fun i => sum_smul_dirac_some_apply π' i

/-- **The Martin kernel converges along surviving paths from a finite reference**: for a Martin
reference `π` and a Martin reference `π' ≤ π` of finite total mass, almost every path of the chain
started from the masses `π'` that survives has `K_π(z, X_n)` convergent in `[0, ∞]` at every `z`.
Here `K` is substochastic. -/
theorem ae_exists_tendsto_martinKernel_of_le [Countable ι] {π π' : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (hle : π' ≤ π) (hπ' : IsMartinReference K π')
    (hsum : ∑' i, π' i ≠ ⊤) :
    ∀ᵐ ω ∂pathLaw K hK (Measure.sum fun i => π' i • Measure.dirac (some i)),
      (∀ n, ω n ≠ none) → ∀ z, ∃ c,
        Tendsto (fun n => (ω n).elim 0 (fun y => martinKernel K π z y)) atTop (𝓝 c) := by
  set μ' := Measure.sum fun i => π' i • Measure.dirac (some i) with hμ'
  have hfinμ : IsFiniteMeasure μ' := by
    refine ⟨lt_top_iff_ne_top.2 ?_⟩
    rw [hμ', Measure.sum_apply _ MeasurableSet.univ]
    simpa using hsum
  have hmass := masses_sum_smul_dirac_some π'
  have hfin : ∀ y, refGreen K (fun i => μ' {some i}) y ≠ ⊤ := by
    rw [hmass]; exact hπ'.refGreen_ne_top
  have hpos : ∀ y, refGreen K (fun i => μ' {some i}) y ≠ 0 := by
    rw [hmass]; exact hπ'.refGreen_ne_zero
  have h1 : ∀ᵐ ω ∂pathLaw K hK μ', ∀ z, (∀ n, ω n ≠ none) → ∃ c, Tendsto
      (fun n => (ω n).elim 0 (fun y => green K z y / refGreen K π' y)) atTop (𝓝 c) := by
    refine ae_all_iff.2 fun z => ?_
    have := ae_exists_tendsto_div_refGreen hK μ' hfin (isExcessive_transpose_green_row K z)
      (fun y => hπ'.green_apply_ne_top z y) hpos
    rwa [hmass] at this
  have h2 := ae_exists_tendsto_div_refGreen hK μ' hfin (isExcessive_transpose_refGreen K π)
    hπ.refGreen_ne_top hpos
  rw [hmass] at h2
  filter_upwards [h1, h2] with ω hω1 hω2 hs z
  obtain ⟨c₁, hc₁⟩ := hω1 z hs
  obtain ⟨c₂, hc₂⟩ := hω2 hs
  have hy : ∀ n, ∃ y, ω n = some y := fun n => Option.ne_none_iff_exists'.1 (hs n)
  choose y hy using hy
  have hge : ∀ n, 1 ≤ (ω n).elim 0 (fun y => refGreen K π y / refGreen K π' y) := fun n => by
    rw [hy n, Option.elim_some, ENNReal.le_div_iff_mul_le (Or.inl (hπ'.refGreen_ne_zero _))
      (Or.inl (hπ'.refGreen_ne_top _)), one_mul]
    exact ENNReal.tsum_le_tsum fun o => mul_le_mul_left (hle o) _
  have hle₁ : ∀ n, (ω n).elim 0 (fun y => green K z y / refGreen K π' y) ≤
      green K z z / refGreen K π' z := fun n => by
    rw [hy n, Option.elim_some]
    exact martinKernel_le hπ' z (y n)
  have hc₂0 : c₂ ≠ 0 := (one_pos.trans_le (ge_of_tendsto' hc₂ hge)).ne'
  have hc₁top : c₁ ≠ ⊤ := ne_top_of_le_ne_top (green_apply_self_div_refGreen_ne_top hπ' z)
    (le_of_tendsto' hc₁ hle₁)
  refine ⟨c₁ / c₂, (ENNReal.Tendsto.div hc₁ (Or.inr hc₂0) hc₂ (Or.inr hc₁top)).congr fun n => ?_⟩
  rw [hy n, Option.elim_some, Option.elim_some, Option.elim_some, martinKernel_apply,
    div_eq_mul_inv (green K z (y n)), div_eq_mul_inv (refGreen K π (y n)),
    ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 (hπ'.refGreen_ne_top _))
      (ENNReal.inv_ne_top.2 (hπ'.refGreen_ne_zero _))]

/-! ### Every start, by the Markov property at a fixed time -/

/-- The paths that survive and fail either to leave every state or to have convergent Martin
columns form a measurable set. -/
theorem measurableSet_survives_not_regular [Countable ι] (π : ι → ℝ≥0∞) :
    MeasurableSet {ω : ℕ → Option ι | (∀ n, ω n ≠ none) ∧
      ¬((∀ y, ∀ᶠ n in atTop, ω n ≠ some y) ∧ ∀ z, ∃ c,
        Tendsto (fun n => (ω n).elim 0 (fun y => martinKernel K π z y)) atTop (𝓝 c))} := by
  have h0 : MeasurableSet {ω : ℕ → Option ι | ∀ n, ω n ≠ none} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_setOf_eval n (· ≠ none)
  have h1 : MeasurableSet {ω : ℕ → Option ι | ∀ y, ∀ᶠ n in atTop, ω n ≠ some y} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun y => ?_
    have : {ω : ℕ → Option ι | ∀ᶠ n in atTop, ω n ≠ some y} =
        ⋃ N, ⋂ n, ⋂ (_ : N ≤ n), {ω | ω n ≠ some y} := by
      ext ω; simp [eventually_atTop]
    rw [this]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_setOf_eval n (· ≠ some y)
  have h2 : MeasurableSet {ω : ℕ → Option ι | ∀ z, ∃ c,
      Tendsto (fun n => (ω n).elim 0 (fun y => martinKernel K π z y)) atTop (𝓝 c)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z =>
      StronglyMeasurable.measurableSet_exists_tendsto (l := atTop) fun n =>
        ((Measurable.of_discrete (f := fun o : Option ι => o.elim 0
          (fun y => martinKernel K π z y))).comp (measurable_pi_apply n)).stronglyMeasurable
  exact h0.inter (h1.inter h2).compl

/-- **Convergence of the Martin columns from every initial measure**: under a Martin reference `π`,
for EVERY initial measure `μ` on `Option ι`, almost every surviving path is at each state only
finitely often and has `K_π(z, X_n)` convergent in `[0, ∞]` at every `z`. Here `K` is substochastic.
-/
theorem ae_survives_imp_regular [Countable ι] {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    (μ : Measure (Option ι)) :
    ∀ᵐ ω ∂pathLaw K hK μ, (∀ n, ω n ≠ none) →
      (∀ y, ∀ᶠ n in atTop, ω n ≠ some y) ∧ ∀ z, ∃ c,
        Tendsto (fun n => (ω n).elim 0 (fun y => martinKernel K π z y)) atTop (𝓝 c) := by
  set Bad := {ω : ℕ → Option ι | (∀ n, ω n ≠ none) ∧
      ¬((∀ y, ∀ᶠ n in atTop, ω n ≠ some y) ∧ ∀ z, ∃ c,
        Tendsto (fun n => (ω n).elim 0 (fun y => martinKernel K π z y)) atTop (𝓝 c))} with hBad
  have hBm : MeasurableSet Bad := measurableSet_survives_not_regular π
  obtain ⟨π', hle, hπ', hsum⟩ := exists_isMartinReference_le_tsum_ne_top hπ
  set μ' := Measure.sum fun i => π' i • Measure.dirac (some i) with hμ'
  have hmass := masses_sum_smul_dirac_some π'
  -- the bad set is null from the finite reference
  have h0 : pathLaw K hK μ' Bad = 0 := by
    have hvis := ae_eventually_ne_some hK μ' (by rw [hmass]; exact hπ'.refGreen_ne_top)
    have hcol := ae_exists_tendsto_martinKernel_of_le hK hπ hle hπ' hsum
    rw [← hμ'] at hcol
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hvis.and hcol))
    simp only [Set.mem_ofPred_eq, not_and]
    exact fun h1 h2 => hω.2 ⟨h1, h2 hω.1⟩
  -- the bad set is null from every state
  have hx : ∀ x, pathLaw K hK (Measure.dirac (some x)) Bad = 0 := by
    intro x
    obtain ⟨m, hm⟩ : ∃ m, pathLaw K hK μ' {ω | ω m = some x} ≠ 0 := by
      by_contra hc
      push Not at hc
      have := tsum_pathLaw_eval_eq_some hK μ' x
      rw [hmass, ENNReal.tsum_eq_zero.2 hc] at this
      exact hπ'.refGreen_ne_zero x this.symm
    have hshift := pathLaw_eval_eq_inter_shift hK μ' m (some x) hBm
    have hnull : pathLaw K hK μ' ({ω | ω m = some x} ∩ (fun ω k => ω (m + k)) ⁻¹' Bad) = 0 := by
      refine measure_mono_null_ae ?_ h0
      filter_upwards [ae_pathLaw_eval_succ_eq_none hK μ'] with ω habs hω
      obtain ⟨hωm, hsurv, hnot⟩ := hω
      refine ⟨fun n hn => ?_, fun hreg => hnot ⟨fun y => ?_, fun z => ?_⟩⟩
      · rcases le_or_gt m n with hmn | hmn
        · apply hsurv (n - m)
          change ω (m + (n - m)) = none
          rw [Nat.add_sub_cancel' hmn]
          exact hn
        · have hj : ∀ j, ω (n + j) = none := fun j => by
            induction j with
            | zero => exact hn
            | succ j ih => exact habs _ ih
          have := hj (m - n)
          rw [Nat.add_sub_cancel' hmn.le, hωm] at this
          exact Option.some_ne_none x this
      · exact ((tendsto_add_atTop_nat m).eventually (hreg.1 y)).mono fun k hk => by
          rwa [add_comm] at hk
      · obtain ⟨c, hc⟩ := hreg.2 z
        exact ⟨c, (hc.comp (tendsto_add_atTop_nat m)).congr fun k => by
          simp only [Function.comp_apply, add_comm]⟩
    rw [hshift] at hnull
    exact (mul_eq_zero.1 hnull).resolve_left hm
  -- from the cemetery nothing survives
  have hnone : pathLaw K hK (Measure.dirac none) Bad = 0 := by
    refine measure_mono_null (t := (fun ω : ℕ → Option ι => ω 0) ⁻¹' {o | o ≠ none})
      (fun ω hω => hω.1 0) ?_
    rw [← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.of_discrete),
      pathLaw_map_eval_zero]
    simp
  have hall : pathLaw K hK μ Bad = 0 := by
    rw [pathLaw_apply hK μ hBm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun o => ?_)
    cases o with
    | none => exact hnone
    | some x => exact hx x
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hall
  simp only [Set.mem_ofPred_eq, Classical.not_imp] at hω
  exact hω

/-! ### The limit map -/

/-- The **last state up to time `n`**: the last of `ω 0, …, ω n` that is not the cemetery,
`none` when all of them are. -/
def lastStateUpTo (ω : ℕ → Option ι) : ℕ → Option ι
  | 0 => ω 0
  | n + 1 => (ω (n + 1)).or (lastStateUpTo ω n)

theorem lastStateUpTo_of_ne_none {ω : ℕ → Option ι} {n : ℕ} (h : ω n ≠ none) :
    lastStateUpTo ω n = ω n := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
    simp [lastStateUpTo, hy]

theorem lastStateUpTo_succ_of_eq_none {ω : ℕ → Option ι} {n : ℕ} (h : ω (n + 1) = none) :
    lastStateUpTo ω (n + 1) = lastStateUpTo ω n := by
  simp [lastStateUpTo, h]

theorem measurable_lastStateUpTo [Countable ι] (n : ℕ) :
    Measurable fun ω : ℕ → Option ι => lastStateUpTo ω n := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih =>
    exact (measurable_of_countable (fun p : Option ι × Option ι => p.1.or p.2)).comp
      ((measurable_pi_apply (n + 1)).prodMk ih)

/-- A nonempty index gives a nonempty Martin compactification. -/
instance MartinCompactification.instNonempty [Nonempty ι] {π : ι → ℝ≥0∞} :
    Nonempty (MartinCompactification K π) :=
  ⟨MartinCompactification.ofIndex K π (Classical.arbitrary ι)⟩

variable (K) in
/-- The **Martin limit** of a path: the limit in the Martin compactification of the embedded last
state up to time `n` (an arbitrary state while the path has been at the cemetery throughout),
where the limit exists; on a surviving path it is the limit of the embedded path, on a path that
dies it is the last state before death (`NonnegKernel.martinLimit_of_dies`). Where the embedded
last states have no limit, the definition returns the default value of `limUnder`, an arbitrary
point of the compactification. JUNK VALUE: an unspecified point of the compactification where the
limit does not exist. -/
def martinLimit [Nonempty ι] (π : ι → ℝ≥0∞) (ω : ℕ → Option ι) : MartinCompactification K π :=
  limUnder atTop fun n =>
    MartinCompactification.ofIndex K π ((lastStateUpTo ω n).getD (Classical.arbitrary ι))

/-- **The Martin limit of a path that dies** after the state `y` at time `n`, and stays at the
cemetery, is the embedded state `y`. -/
theorem martinLimit_of_dies [Nonempty ι] {π : ι → ℝ≥0∞} {ω : ℕ → Option ι} {n : ℕ} {y : ι}
    (hy : ω n = some y) (hd : ∀ k, n < k → ω k = none) :
    martinLimit K π ω = MartinCompactification.ofIndex K π y := by
  have hk : ∀ j, lastStateUpTo ω (n + j) = some y := fun j => by
    induction j with
    | zero => rw [add_zero, lastStateUpTo_of_ne_none (by rw [hy]; exact Option.some_ne_none y), hy]
    | succ j ih =>
      rw [← add_assoc, lastStateUpTo_succ_of_eq_none (hd _ (by omega)), ih]
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with k hnk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rw [hk j, Option.getD_some]

/-- The Martin limit is measurable (countable nonempty index). -/
theorem measurable_martinLimit [Countable ι] [Nonempty ι] (π : ι → ℝ≥0∞) :
    Measurable (martinLimit K π) :=
  (StronglyMeasurable.limUnder (l := atTop) fun n =>
    ((Measurable.of_discrete (f := fun o : Option ι =>
      MartinCompactification.ofIndex K π (o.getD (Classical.arbitrary ι)))).comp
        (measurable_lastStateUpTo n)).stronglyMeasurable).measurable

/-- Almost surely, a path that dies after the state `y` has Martin limit `y` (any initial measure).
Here `K` is substochastic. -/
theorem ae_martinLimit_of_eval_eq_none [Countable ι] [Nonempty ι] (π : ι → ℝ≥0∞)
    (μ : Measure (Option ι)) :
    ∀ᵐ ω ∂pathLaw K hK μ, ∀ n y, ω n = some y → ω (n + 1) = none →
      martinLimit K π ω = MartinCompactification.ofIndex K π y := by
  filter_upwards [ae_pathLaw_eval_succ_eq_none hK μ] with ω habs n y hy hd
  refine martinLimit_of_dies hy fun k hk => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  induction j with
  | zero => exact hd
  | succ j ih => exact habs _ (ih (by omega))

/-! ### Convergence to the Martin boundary -/

/-- **Convergence to the Martin boundary** (from every initial measure): under a Martin reference
`π`, for every initial measure `μ` on `Option ι`, almost every surviving path converges in the
Martin compactification, its limit `NonnegKernel.martinLimit K π ω` lies on the Martin boundary, and
the embedded states of the path tend to it. Here `K` is substochastic. -/
theorem ae_tendsto_martinBoundary [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (μ : Measure (Option ι)) :
    ∀ᵐ ω ∂pathLaw K hK μ, (∀ n, ω n ≠ none) →
      martinLimit K π ω ∈ martinBoundary K π ∧ ∀ y : ℕ → ι, (∀ n, ω n = some (y n)) →
        Tendsto (fun n => MartinCompactification.ofIndex K π (y n)) atTop
          (𝓝 (martinLimit K π ω)) := by
  filter_upwards [ae_survives_imp_regular hK hπ μ] with ω hω hs
  obtain ⟨hvis, hcol⟩ := hω hs
  have hy : ∀ n, ∃ y, ω n = some y := fun n => Option.ne_none_iff_exists'.1 (hs n)
  choose y hy using hy
  have hcof : Tendsto y atTop cofinite := by
    refine hasBasis_cofinite.tendsto_right_iff.2 fun s hs' => ?_
    filter_upwards [(eventually_all_finite hs').2 fun b _ => hvis b] with n hn hmem
    exact hn _ hmem (hy n)
  obtain ⟨ξ, hξ, hlim⟩ := MartinCompactification.exists_tendsto_ofIndex hcof fun z => by
    obtain ⟨c, hc⟩ := hcol z
    exact ⟨c, hc.congr fun n => by rw [hy n, Option.elim_some]⟩
  have heq : martinLimit K π ω = ξ := by
    refine Tendsto.limUnder_eq (hlim.congr fun n => ?_)
    rw [lastStateUpTo_of_ne_none (hs n), hy n, Option.getD_some]
  refine ⟨heq ▸ hξ, fun y' hy' => ?_⟩
  have : y' = y := funext fun n => Option.some_injective _ ((hy' n).symm.trans (hy n))
  rw [this, heq]
  exact hlim

/-- **Convergence to the Martin boundary from a state**: under a Martin reference, almost every
surviving path of the chain started at `x` converges to a point of the Martin boundary. Here `K` is
substochastic. -/
theorem ae_tendsto_martinBoundary_dirac [Countable ι] [Nonempty ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (x : ι) :
    ∀ᵐ ω ∂pathLaw K hK (Measure.dirac (some x)), (∀ n, ω n ≠ none) →
      martinLimit K π ω ∈ martinBoundary K π ∧ ∀ y : ℕ → ι, (∀ n, ω n = some (y n)) →
        Tendsto (fun n => MartinCompactification.ofIndex K π (y n)) atTop
          (𝓝 (martinLimit K π ω)) :=
  ae_tendsto_martinBoundary hK hπ _

end NonnegKernel

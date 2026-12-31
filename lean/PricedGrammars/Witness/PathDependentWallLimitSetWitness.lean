/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Witness.PathDependentWallWitness
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Pricing.ReducibleWallHull
import PricedGrammars.Witness.PathDependentWallSegmentWitness

/-!
# The path witness of the wall: the limit set at the start is exactly the segment

On `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` (`PathDependentWallWitness.skeleton`)
with the critical rows `law r 0 0`, `0 < r < 1/2`, the two maximal critical components are `{A}` and
`{B}`, with right Perron directions `(r, 1, 0)` and `(r, 0, 1)`. Their limit rows at `S` are
`(3, 0, 0)` and `(0, 3, 0)` in the chart's normalisation (`n_S = 3`). Every limit point of the
read-off shares at `S` at the unit charge along proper subcritical laws converging to the critical
rows lies on the closed segment between them, and every point of the segment is the limit along an
explicit approach of the stay rows: the limit set is exactly the segment.

## Main definitions

* `PathDependentWallWitness.segmentPoint` — the point `(x, 3 − x, 0)` at `S`.
* `PathDependentWallWitness.wallDirection` — the right Perron directions of `{A}` and `{B}`.

## Main results

* `PathDependentWallWitness.mapClusterPt_chartInv_mem_segment` — for `0 < r < 1/2`, every limit
  point at `S`, along any filter of proper subcritical laws converging to `law r 0 0`, is
  `(x, 3 − x, 0)` with `x ∈ [0, 3]`.
* `PathDependentWallWitness.exists_tendsto_chartInv_segmentPoint` — every `(x, 3 − x, 0)`,
  `x ∈ [0, 3]`, is the limit along `(ε_A, ε_B) = (ε, ε²)`, `(ε², ε)` or `(ε, κε)`,
  `κ = x/(3 − x)`.
* `PathDependentWallWitness.segment_limit_set` — the whole witness: the limits along `(ε, κε)`
  for every `κ > 0`, along `(ε², ε)` and `(ε, ε²)`, every point of the segment a limit, and every
  limit point on the segment.
* Facts on the cyclic components (`Condensation.cycComponents`): `refs_iff`, `component_eq`,
  `singleton_mem_cycComponents` — the components are singletons and `{A}`, `{B}` are cyclic.

## Modeling decisions

* The read-off is `Skeleton.chartInv` at `Skeleton.unitCharge`, in the chart's normalisation
  (the profile normalisation divides by `n_S = 3`); a limit point is a cluster point
  (`MapClusterPt`) along any filter; the containment is the instance of
  `Skeleton.mapClusterPt_chartInv_mem_convexHull` with the two components above.
* The approaching laws of the converse are the family `law r ε_A ε_B` with `ε_A, ε_B ↓ 0`
  positive, safe for small values (`PathDependentWallWitness.isSafe_law`).

## Scope

One grammar at the unit charge, with the start row held at `(r, r, 1 − 2r)`. Which point of the
segment the size tilt of the critical rows reaches is not addressed.

## Tags

witness, wall, critical component, segment, limit set
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace PricedGrammars

namespace PathDependentWallWitness

open Skeleton Condensation

/-- The point `(x, 3 − x, 0)` of the segment at `S` of the path witness skeleton, in the order
`⟨A⟩`, `⟨B⟩`, `s`. -/
def segmentPoint (x : ℝ) (p : skeleton.Production 0) : ℝ :=
  if p.val = 0 then x else if p.val = 1 then 3 - x else 0

/-- On the path witness skeleton `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, `S` refers
to `A` and to `B`, each of `A` and `B` refers to itself, and there is no other reference. -/
theorem refs_iff (R S : Fin 3) :
    Refs skeleton R S ↔ (R = 0 ∧ S ≠ 0) ∨ (R ≠ 0 ∧ S = R) := by
  unfold Refs
  fin_cases R <;> fin_cases S <;> simp [skeleton, Fin.exists_fin_succ]

theorem not_refs_zero (R : Fin 3) : ¬ Refs skeleton R 0 := by
  rw [refs_iff]
  omega

theorem eq_of_reflTransGen_refs {R T : Fin 3} (hR : R ≠ 0)
    (h : Relation.ReflTransGen (Refs skeleton) R T) : T = R := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    subst ih
    rw [refs_iff] at hst
    rcases hst with ⟨h0, -⟩ | ⟨-, h⟩
    · exact absurd h0 hR
    · exact h

theorem not_reach_zero (R : Fin 3) : ¬ Condensation.ReachByStep skeleton R 0 := by
  have key : ∀ T, Condensation.ReachByStep skeleton R T → T ≠ 0 := fun T h hT => by
    subst hT
    cases h with
    | single h => exact not_refs_zero _ h
    | tail _ h => exact not_refs_zero _ h
  exact fun h => key 0 h rfl

/-- On the path witness skeleton, the component of each rule is that rule alone. -/
theorem component_eq (R : Fin 3) : component skeleton R = {R} := by
  ext S
  rw [mem_component_iff, Finset.mem_singleton]
  refine ⟨fun h => ?_, Or.inl⟩
  rcases h with h | ⟨h1, h2⟩
  · exact h
  · by_cases hR : R = 0
    · subst hR
      exact absurd h2 (not_reach_zero S)
    · exact eq_of_reflTransGen_refs hR h1.to_reflTransGen

theorem refs_self {R : Fin 3} (hR : R ≠ 0) : Refs skeleton R R :=
  (refs_iff R R).2 (Or.inr ⟨hR, rfl⟩)

/-- On the path witness skeleton, `{R}` is a cyclic component for each rule `R` other than `S`. -/
theorem singleton_mem_cycComponents {R : Fin 3} (hR : R ≠ 0) :
    ({R} : Finset (Fin 3)) ∈ cycComponents skeleton :=
  (mem_cycComponents _ _).2 ⟨R, fun h => h.2 (refs_self hR), component_eq R⟩

theorem meanMatrix_law_diag {r : ℝ} :
    skeleton.meanMatrix (law r 0 0) 0 0 = 0 ∧ skeleton.meanMatrix (law r 0 0) 1 1 = 1 ∧
      skeleton.meanMatrix (law r 0 0) 2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [meanMatrix_apply, sum_production_zero]
    simp [law, skeleton, pA, pB, ps]
  · rw [meanMatrix_apply, sum_production_one]
    simp [law, skeleton, stayA, exitA]
  · rw [meanMatrix_apply, sum_production_two]
    simp [law, skeleton, stayB, exitB]

/-- The right Perron directions of the two critical components of the critical rows `law r 0 0` of
the path witness skeleton: `(r, 1, 0)` for `{A}` and `(r, 0, 1)` for `{B}`; the value at every set
other than `{A}` is `(r, 0, 1)`. -/
def wallDirection (r : ℝ) (C : Finset (Fin 3)) : Fin 3 → ℝ :=
  if C = {1} then ![r, 1, 0] else ![r, 0, 1]

theorem law_pos {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (R : Fin 3) (p : skeleton.Production R) :
    0 < law r 0 0 R p := by
  unfold law
  by_cases h0 : R = 0
  · rw [if_pos h0]
    by_cases hp : p.val = 2 <;> simp only [hp, if_true, if_false] <;> linarith
  rw [if_neg h0]
  by_cases h1 : R = 1
  · rw [if_pos h1]
    by_cases hp : p.val = 0 <;> simp only [hp, if_true, if_false] <;> norm_num
  rw [if_neg h1]
  by_cases hp : p.val = 0 <;> simp only [hp, if_true, if_false] <;> norm_num

/-- **The limit points of the read-offs at `S` lie on the segment.** On the path witness skeleton,
for `0 < r < 1/2`, along any filter of proper subcritical laws converging to the critical rows
`law r 0 0`, every limit point of the read-off shares at `S` at the unit charge is `(x, 3 − x, 0)`
for some `x ∈ [0, 3]`. -/
theorem mapClusterPt_chartInv_mem_segment {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {ι : Type*}
    {l : Filter ι} {P : ι → skeleton.ProdFun} (hP : Tendsto P l (𝓝 (law r 0 0)))
    (hsafe : ∀ᶠ t in l, skeleton.IsProperLaw (P t) ∧ skeleton.IsSubcriticalLaw (P t))
    {a : skeleton.Production 0 → ℝ}
    (ha : MapClusterPt a l fun t p => skeleton.chartInv skeleton.unitCharge (P t) 0 p) :
    ∃ x ∈ Set.Icc (0 : ℝ) 3, a = segmentPoint x := by
  obtain ⟨hM0, hM1, hM2⟩ := meanMatrix_law_diag (r := r)
  have hnn := skeleton.meanMatrix_nonneg (fun R p => (law_pos hr0 hr R p).le)
  have hrad : ∀ R : Fin 3, R ≠ 0 →
      (skeleton.meanMatrix (law r 0 0)).componentRadius {R} = 1 := by
    intro R hR
    rw [Matrix.componentRadius_singleton hnn]
    rcases Fin.fin3_cases R with rfl | rfl | rfl
    · exact absurd rfl hR
    · exact hM1
    · exact hM2
  have h01 : Relation.ReflTransGen (Refs skeleton) 0 1 :=
    Relation.ReflTransGen.single ((refs_iff 0 1).2 (Or.inl ⟨rfl, by decide⟩))
  have h02 : Relation.ReflTransGen (Refs skeleton) 0 2 :=
    Relation.ReflTransGen.single ((refs_iff 0 2).2 (Or.inl ⟨rfl, by decide⟩))
  have hmulVec := fun y => (meanMatrix_mulVec r 0 0 y).1
  set 𝒞 : Finset (Finset (Fin 3)) := {{1}, {2}} with h𝒞def
  have hmem : ∀ C ∈ 𝒞, C = {1} ∨ C = {2} := by
    intro C hC
    simpa [h𝒞def] using hC
  have h := mapClusterPt_chartInv_mem_convexHull (γ := skeleton.unitCharge)
    (fun _ _ => by simp [unitCharge]) (Q := law r 0 0) (R := 0) (𝒞 := 𝒞) ⟨{1}, by simp [h𝒞def]⟩
    (fun C hC => by
      rcases hmem C hC with rfl | rfl
      · exact ⟨singleton_mem_cycComponents (by decide), hrad 1 (by decide), 1, by simp, h01⟩
      · exact ⟨singleton_mem_cycComponents (by decide), hrad 2 (by decide), 2, by simp, h02⟩)
    (fun C hC C' hC' hne => by
      rintro ⟨T, hT, T', hT', hTT'⟩
      rcases hmem C hC with rfl | rfl <;> rcases hmem C' hC' with rfl | rfl
      · exact hne rfl
      · rw [Finset.mem_singleton] at hT hT'
        subst hT hT'
        exact absurd (eq_of_reflTransGen_refs (by decide) hTT') (by decide)
      · rw [Finset.mem_singleton] at hT hT'
        subst hT hT'
        exact absurd (eq_of_reflTransGen_refs (by decide) hTT') (by decide)
      · exact hne rfl)
    (fun T _ p => law_pos hr0 hr T p)
    (fun T _ hT => by
      have h1 := (hT {1} (by simp [h𝒞def])).1
      have h2 := (hT {2} (by simp [h𝒞def])).1
      rw [Finset.mem_singleton] at h1 h2
      have hT0 : T = 0 := by
        rcases Fin.fin3_cases T with h | h | h
        · exact h
        · exact absurd h h1
        · exact absurd h h2
      subst hT0
      rw [component_eq, Matrix.componentRadius_singleton hnn, hM0]
      exact one_pos)
    (fun T _ p => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP T)) p) hsafe
    (y := wallDirection r)
    (fun C hC => by
      rcases hmem C hC with rfl | rfl
      · refine ⟨⟨fun R hR => ?_, fun R hR => ?_⟩, fun T _ hT => ?_, fun T _ hT hTC => ?_⟩
        · rw [Finset.mem_singleton] at hR
          subst hR
          simp [wallDirection]
        · rw [Finset.mem_singleton] at hR
          subst hR
          rw [Finset.sum_singleton, hrad 1 (by decide), hM1]
        · rcases Fin.fin3_cases T with rfl | rfl | rfl
          · exact absurd ⟨1, by simp, h01⟩ hT
          · exact absurd ⟨1, by simp, Relation.ReflTransGen.refl⟩ hT
          · simp [wallDirection]
        · obtain ⟨S, hS, hTS⟩ := hT
          rw [Finset.mem_singleton] at hS hTC
          subst hS
          rcases Fin.fin3_cases T with rfl | rfl | rfl
          · rw [hmulVec]
            simp [wallDirection]
          · exact absurd rfl hTC
          · exact absurd (eq_of_reflTransGen_refs (by decide) hTS) (by decide)
      · refine ⟨⟨fun R hR => ?_, fun R hR => ?_⟩, fun T _ hT => ?_, fun T _ hT hTC => ?_⟩
        · rw [Finset.mem_singleton] at hR
          subst hR
          simp [wallDirection]
        · rw [Finset.mem_singleton] at hR
          subst hR
          rw [Finset.sum_singleton, hrad 2 (by decide), hM2]
        · rcases Fin.fin3_cases T with rfl | rfl | rfl
          · exact absurd ⟨2, by simp, h02⟩ hT
          · simp [wallDirection]
          · exact absurd ⟨2, by simp, Relation.ReflTransGen.refl⟩ hT
        · obtain ⟨S, hS, hTS⟩ := hT
          rw [Finset.mem_singleton] at hS hTC
          subst hS
          rcases Fin.fin3_cases T with rfl | rfl | rfl
          · rw [hmulVec]
            simp [wallDirection]
          · exact absurd (eq_of_reflTransGen_refs (by decide) hTS) (by decide)
          · exact absurd rfl hTC)
    ha
  have hn0 : (skeleton.n 0 : ℝ) = 3 := by simp [Skeleton.n, skeleton]
  have hv : ∀ C : Finset (Fin 3), C = {1} ∨ C = {2} →
      (fun p : skeleton.Production 0 => (skeleton.n 0 : ℝ) * law r 0 0 0 p *
        (∑ S, (skeleton.mult 0 p S : ℝ) * wallDirection r C S) / wallDirection r C 0) =
        segmentPoint (if C = {1} then 3 else 0) := by
    rintro C (rfl | rfl) <;> funext p <;> rw [hn0] <;>
      rcases production_zero_cases p with rfl | rfl | rfl <;>
      simp [wallDirection, skeleton, law, pA, pB, ps, segmentPoint] <;>
      field_simp
  rw [h𝒞def, Finset.coe_insert, Finset.coe_singleton, Set.image_pair, convexHull_pair,
    hv _ (Or.inl rfl), hv _ (Or.inr rfl)] at h
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  refine ⟨3 * s, ⟨by positivity, by linarith⟩, funext fun p => ?_⟩
  have h21 : ¬ ({2} : Finset (Fin 3)) = {1} := by decide
  simp only [h21, if_false, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases production_zero_cases p with rfl | rfl | rfl <;> simp [segmentPoint, pA, pB, ps] <;>
    linarith

theorem tendsto_nhdsGT_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (hpos : ∀ ε, 0 < ε → 0 < f ε) : Tendsto f (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨by simpa [h0] using (hf.tendsto 0).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun ε hε => hpos ε hε⟩

/-- **Every point of the segment is a limit.** On the path witness skeleton at the unit charge, for
`0 < r < 1/2` and every `x ∈ [0, 3]` there are functions `ε_A(ε), ε_B(ε) ↓ 0` (positive, so the rows
`law r ε_A ε_B` are safe for small `ε`) along which the read-off shares at `S` tend to
`(x, 3 − x, 0)`: `(ε, ε²)` at `x = 0`, `(ε², ε)` at `x = 3`, and `(ε, κε)` with `κ = x/(3 − x)` in
between. -/
theorem exists_tendsto_chartInv_segmentPoint {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 3) :
    ∃ εA εB : ℝ → ℝ, Tendsto εA (𝓝[>] 0) (𝓝[>] 0) ∧ Tendsto εB (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ p : skeleton.Production 0, Tendsto
        (fun ε => skeleton.chartInv skeleton.unitCharge (law r (εA ε) (εB ε)) 0 p) (𝓝[>] 0)
          (𝓝 (segmentPoint x p)) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsGT_of_continuous (continuous_pow 2) (by norm_num) fun ε hε => pow_pos hε 2
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    refine ⟨fun ε => ε, fun ε => ε ^ 2, hid, hsq, fun p => ?_⟩
    convert ((path_dependent_limits r ⟨hr0, hr⟩).2.2.1 p) using 2
    rcases production_zero_cases p with rfl | rfl | rfl <;> simp [segmentPoint, pA, pB, ps]
  rcases eq_or_lt_of_le hx.2 with h3 | h3
  · subst h3
    refine ⟨fun ε => ε ^ 2, fun ε => ε, hsq, hid, fun p => ?_⟩
    convert tendsto_chartInv_law_sq_left hr0 hr p using 2
    rcases production_zero_cases p with rfl | rfl | rfl <;> simp [segmentPoint, pA, pB, ps]
  · have hκ : 0 < x / (3 - x) := div_pos h0 (by linarith)
    refine ⟨fun ε => ε, fun ε => x / (3 - x) * ε, hid,
      tendsto_nhdsGT_of_continuous (continuous_const_mul _) (mul_zero _)
        fun ε hε => mul_pos hκ hε, fun p => ?_⟩
    convert tendsto_chartInv_law_ratio hr0 hr hκ p using 2
    have h3x : (3 - x) ≠ 0 := by linarith
    rcases production_zero_cases p with rfl | rfl | rfl <;> simp [segmentPoint, pA, pB, ps] <;>
      field_simp <;> ring

/-- **The witness of the segment, whole.** On the path witness skeleton `S → ⟨A⟩ | ⟨B⟩ | s`,
`A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` at the unit charge, with `0 < r < 1/2` and the critical rows
`law r 0 0` approached at the stay rows `(1/2 − ε_A, 1/2 − ε_B)`: along `(ε, κε)` the read-off
shares at `S` tend to `(3κ/(1+κ), 3/(1+κ), 0)` for every `κ > 0`, along `(ε², ε)` to `(3, 0, 0)` and
along `(ε, ε²)` to `(0, 3, 0)`; every point `(x, 3 − x, 0)`, `x ∈ [0, 3]`, of the closed segment is
such a limit; and every limit point along proper subcritical laws converging to the critical rows
lies on that segment, which is therefore the limit set (in the chart's normalisation, `n_S = 3`
times the profile's). -/
theorem segment_limit_set {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    (∀ κ : ℝ, 0 < κ → ∀ p : skeleton.Production 0,
      Tendsto (fun ε => skeleton.chartInv skeleton.unitCharge (law r ε (κ * ε)) 0 p) (𝓝[>] 0)
        (𝓝 (if p.val = 0 then 3 * κ / (1 + κ) else if p.val = 1 then 3 / (1 + κ) else 0))) ∧
    (∀ p : skeleton.Production 0,
      Tendsto (fun ε => skeleton.chartInv skeleton.unitCharge (law r (ε ^ 2) ε) 0 p) (𝓝[>] 0)
        (𝓝 (if p.val = 0 then 3 else 0))) ∧
    (∀ p : skeleton.Production 0,
      Tendsto (fun ε => skeleton.chartInv skeleton.unitCharge (law r ε (ε ^ 2)) 0 p) (𝓝[>] 0)
        (𝓝 (if p.val = 1 then 3 else 0))) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 3, ∃ εA εB : ℝ → ℝ, Tendsto εA (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto εB (𝓝[>] 0) (𝓝[>] 0) ∧ ∀ p : skeleton.Production 0, Tendsto
        (fun ε => skeleton.chartInv skeleton.unitCharge (law r (εA ε) (εB ε)) 0 p) (𝓝[>] 0)
          (𝓝 (segmentPoint x p))) ∧
    (∀ {ι : Type*} {l : Filter ι} {P : ι → skeleton.ProdFun}, Tendsto P l (𝓝 (law r 0 0)) →
      (∀ᶠ t in l, skeleton.IsProperLaw (P t) ∧ skeleton.IsSubcriticalLaw (P t)) →
      ∀ a : skeleton.Production 0 → ℝ,
        MapClusterPt a l (fun t p => skeleton.chartInv skeleton.unitCharge (P t) 0 p) →
          ∃ x ∈ Set.Icc (0 : ℝ) 3, a = segmentPoint x) :=
  ⟨fun _ hκ => tendsto_chartInv_law_ratio hr0 hr hκ, tendsto_chartInv_law_sq_left hr0 hr,
    (path_dependent_limits r ⟨hr0, hr⟩).2.2.1,
    fun _ hx => exists_tendsto_chartInv_segmentPoint hr0 hr hx,
    fun hP hsafe _ ha => mapClusterPt_chartInv_mem_segment hr0 hr hP hsafe ha⟩

end PathDependentWallWitness

end PricedGrammars

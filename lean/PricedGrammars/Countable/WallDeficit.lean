/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleShareScale
import PricedGrammars.Countable.OneClassShareScaleReadOff

/-!
# The wall deficit of a law with one mean number of references

Let a law `Q` have the same mean number of references `r = Σ_p Q(p|R)·|p|` at every rule (one rule
with finitely or countably many productions is the basic case: then `r` is its mean, the spectral
radius of its mean matrix), and let the charge be a constant `c > 0` (the unit charge included). The
read-off `sp^𝔰` at a share scale `𝔰 ∈ (r, ∞)` satisfies `𝔰·sp^𝔰_p = Q(p|R)·(𝔰 − r + |p|)`, an
unnormalised profile of share scale `𝔰`. As `𝔰` falls to `r` these unnormalised shares tend to
`Q(p|R)·|p|`, whose share scale is `r`: below `r = 1` the wall shares fall short of share scale
one by `1 − r`, at every such law, condensing or not. The read-off itself tends to the size-biased
row `Q(p|R)·|p|/r` when `r > 0`.

## Main results

* `CountableSkeleton.smul_shareScaleReadOff_eq_of_tsum_mul_refCount_eq` — one mean number of
  references `r`, constant charge `c ≠ 0`, `r < 𝔰 < ∞`: `𝔰·sp^𝔰_p = Q(p|R)·(𝔰 − r + |p|)`.
* `CountableSkeleton.shareScale_smul_shareScaleReadOff_eq_of_tsum_mul_refCount_eq` — under the
  same hypotheses the unnormalised profile `𝔰·sp^𝔰` has share scale `𝔰` at every rule.
* `CountableSkeleton.tendsto_smul_shareScaleReadOff_of_tsum_mul_refCount_eq` — under the same
  hypotheses with `r` finite: `𝔰·sp^𝔰_p → Q(p|R)·|p|` as `𝔰 ↓ r`.
* `CountableSkeleton.shareScale_wallShares_add_eq_one` — for `r ≤ 1` those wall shares have share
  scale `r`, and `r + (1 − r) = 1`: the deficit from share scale one is `1 − r`.
* `CountableSkeleton.tendsto_shareScaleReadOff_of_tsum_mul_refCount_eq` — under the same hypotheses
  with `0 < r < ∞` the read-off tends to `Q(p|R)·|p|/r`.

## Modeling decisions

* The read-off is `CountableSkeleton.shareScaleReadOff`; the limit is taken along `𝓝[>] r`, the
  share scales above `r`, which are the scales where the discounted expected charge is finite.
* "One mean number of references" is the hypothesis `Σ_p Q(p|R)·|p| = r` at every rule
  (`CountableSkeleton.shareScaleReadOff_eq_of_tsum_mul_refCount_eq`); a law on one rule meets it
  with `r` its mean.

## Scope

* Only laws with one mean number of references and constant charges are treated; at a law with
  several classes or a non-constant charge the read-off's limit is not described here.
* Whether the deficit is condensation (a law at the end of the size tilt) is not treated.

## Tags

countable skeleton, share scale, read-off, wall, deficit, size-biased row
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The unnormalised read-off for one mean number of references `r`**:
`𝔰·sp^𝔰_p = Q(p|R)·(𝔰 − r + |p|)` at a constant charge `c ≠ 0` and a share scale `𝔰 ∈ (r, ∞)`. -/
theorem smul_shareScaleReadOff_eq_of_tsum_mul_refCount_eq (Q : G.ProperLaw) {r : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q.rows R p * G.refCount p = r) {c : ℝ≥0} (hc : c ≠ 0) {s : ℝ≥0∞}
    (hrs : r < s) (hs : s ≠ ⊤) (R : V) (p : G.Production R) :
    s * G.shareScaleReadOff (fun _ _ => c) s Q R p = Q.rows R p * (s - r + G.refCount p) := by
  have hs0 : s ≠ 0 := (lt_of_le_of_lt zero_le hrs).ne'
  rw [shareScaleReadOff_eq_of_tsum_mul_refCount_eq Q hr hc hrs hs,
    ENNReal.mul_div_cancel hs0 hs]

/-- **The unnormalised read-off has share scale `𝔰`**: for one mean number of references `r`, a
constant charge `c ≠ 0` and `𝔰 ∈ (r, ∞)`, `Σ_p 𝔰·sp^𝔰_p = 𝔰` at every rule. -/
theorem shareScale_smul_shareScaleReadOff_eq_of_tsum_mul_refCount_eq (Q : G.ProperLaw)
    {r : ℝ≥0∞} (hr : ∀ R, ∑' p, Q.rows R p * G.refCount p = r) {c : ℝ≥0} (hc : c ≠ 0)
    {s : ℝ≥0∞} (hrs : r < s) (hs : s ≠ ⊤) (R : V) :
    G.shareScale (s • G.shareScaleReadOff (fun _ _ => c) s Q) R = s := by
  rw [shareScale]
  simp_rw [Pi.smul_apply, smul_eq_mul,
    smul_shareScaleReadOff_eq_of_tsum_mul_refCount_eq Q hr hc hrs hs R, mul_add,
    ENNReal.tsum_add, ENNReal.tsum_mul_right, Q.tsum_rows, one_mul, hr R]
  exact tsub_add_cancel_of_le hrs.le

/-- **The unnormalised read-off tends to the wall shares**: for one mean number of references `r <
∞` and a constant charge `c ≠ 0`, `𝔰·sp^𝔰_p → Q(p|R)·|p|` as the share scale falls to `r`. -/
theorem tendsto_smul_shareScaleReadOff_of_tsum_mul_refCount_eq (Q : G.ProperLaw) {r : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q.rows R p * G.refCount p = r) (hrt : r ≠ ⊤) {c : ℝ≥0} (hc : c ≠ 0)
    (R : V) (p : G.Production R) :
    Tendsto (fun s => s * G.shareScaleReadOff (fun _ _ => c) s Q R p) (𝓝[>] r)
      (𝓝 (Q.rows R p * G.refCount p)) := by
  have hev : (fun s => Q.rows R p * (s - r + G.refCount p)) =ᶠ[𝓝[>] r]
      fun s => s * G.shareScaleReadOff (fun _ _ => c) s Q R p := by
    have hlt : ∀ᶠ s in 𝓝[>] r, s < ⊤ :=
      nhdsWithin_le_nhds (gt_mem_nhds (lt_top_iff_ne_top.2 hrt))
    filter_upwards [self_mem_nhdsWithin, hlt] with s hs hst
    exact (smul_shareScaleReadOff_eq_of_tsum_mul_refCount_eq Q hr hc hs hst.ne R p).symm
  refine Tendsto.congr' hev ?_
  have hsub : Tendsto (fun s => s - r) (𝓝[>] r) (𝓝 0) := by
    have h := ENNReal.Tendsto.sub (tendsto_id (x := 𝓝 r)) tendsto_const_nhds (Or.inr hrt)
    rw [tsub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 := (hsub.add_const (G.refCount p : ℝ≥0∞))
  rw [zero_add] at h2
  exact ENNReal.Tendsto.const_mul h2 (Or.inr (by rw [Q.rows_apply]; exact PMF.apply_ne_top _ _))

/-- **The wall deficit**: the wall shares `Q(p|R)·|p|` of a law with one mean number of references
`r ≤ 1` have share scale `r`, which falls short of share scale one by exactly `1 − r`. -/
theorem shareScale_wallShares_add_eq_one (Q : G.ProperLaw) {r : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q.rows R p * G.refCount p = r) (hr1 : r ≤ 1) (R : V) :
    G.shareScale (fun R p => Q.rows R p * G.refCount p) R = r ∧
      G.shareScale (fun R p => Q.rows R p * G.refCount p) R + (1 - r) = 1 :=
  ⟨hr R, by rw [shareScale, hr R]; exact add_tsub_cancel_of_le hr1⟩

/-- **The read-off tends to the size-biased row**: for one mean number of references `0 < r < ∞` and
a constant charge `c ≠ 0`, `sp^𝔰_p → Q(p|R)·|p|/r` as the share scale falls to `r`. -/
theorem tendsto_shareScaleReadOff_of_tsum_mul_refCount_eq (Q : G.ProperLaw) {r : ℝ≥0∞}
    (hr : ∀ R, ∑' p, Q.rows R p * G.refCount p = r) (hr0 : r ≠ 0) (hrt : r ≠ ⊤) {c : ℝ≥0}
    (hc : c ≠ 0) (R : V) (p : G.Production R) :
    Tendsto (fun s => G.shareScaleReadOff (fun _ _ => c) s Q R p) (𝓝[>] r)
      (𝓝 (Q.rows R p * G.refCount p / r)) := by
  have hev : (fun s => s * G.shareScaleReadOff (fun _ _ => c) s Q R p / s) =ᶠ[𝓝[>] r]
      fun s => G.shareScaleReadOff (fun _ _ => c) s Q R p := by
    have hlt : ∀ᶠ s in 𝓝[>] r, s < ⊤ :=
      nhdsWithin_le_nhds (gt_mem_nhds (lt_top_iff_ne_top.2 hrt))
    filter_upwards [self_mem_nhdsWithin, hlt] with s hs hst
    have hs0 : s ≠ 0 := (lt_of_le_of_lt zero_le hs).ne'
    rw [mul_comm]
    exact ENNReal.mul_div_cancel_right hs0 hst.ne
  refine Tendsto.congr' hev ?_
  refine ENNReal.Tendsto.div (tendsto_smul_shareScaleReadOff_of_tsum_mul_refCount_eq Q hr hrt hc
    R p) (Or.inr hr0) (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr ?_)
  exact ENNReal.mul_ne_top (by rw [Q.rows_apply]; exact PMF.apply_ne_top _ _)
    (ENNReal.natCast_ne_top _)

end CountableSkeleton

end PricedGrammars

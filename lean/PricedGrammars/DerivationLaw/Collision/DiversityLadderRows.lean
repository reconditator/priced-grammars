/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.LadderVarentropy
import PricedGrammars.DerivationLaw.Collision.DiversityLadderMonotone
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Collision.ProgenyTail
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The ladder of effective counts from order one upwards, at the rows a priced law draws

The effective count of order `k` at a rule `R` is `eff_k(R) = Y_k(R)^{1/(1-k)}`, with `Y_k` the
powered sum of the likelihoods of the complete derivations from `R` and with the value at order one
supplied by the ledger's own diversity; the far end of the ladder is `eff_∞(R)`, the reciprocal of
the largest derivation likelihood. This file settles the ladder from order one upwards, and the
calculus of the ladder at order one, at the rows of a priced law.

Two charts carry the same objects. The powered-sum chart reads the rows `Q` directly:
`poweredSum`, `renyiDiversity`, `maxDiversity`, `varentropy`, and the derivation law. The
offspring-law chart reads the law of the random complete derivation those rows induce:
`derivMass`, `renyiOrder`, `minEntropyDiversity`, the log-probability score and its cumulant
generating function. The first section identifies the two charts (the powered sum, the far end
and the code length are identified in `SizeExponentialMoment`, the rest here); nothing below
repeats a statement already available in either.

From order one upwards the ladder descends, and its far end lies below every rung there: at an
order `k ≥ 1` the graded mass is at most the largest derivation probability raised to `k - 1`, so
the rung — a negative power of that mass — is at least the reciprocal of that largest probability.
The two
inequalities `eff_∞ ≤ eff_2 ≤ eff_1` are equalities exactly when the derivation law from
the rule is uniform. For the first that is an elementary strictness in the sum of squares; for the
second it is Jensen's inequality at the exponential, applied to the log-probability score under
the derivation law, whose equality case is exactly an almost-everywhere constant score — and every
derivation is an atom of positive mass, so almost everywhere is everywhere. A uniform law has
finitely many derivations: an infinite number of equal positive probabilities cannot total one.

At order one the ladder is a limit and has a slope. The code length is square-integrable, the
logarithm of the powered sum is the cumulant generating function of the code length read at
`1 - k`, the powered sum is finite throughout a neighbourhood of order one, the ladder is
continuous there as a value in `[0, ∞]`, and the slope of its logarithm there is minus half the
varentropy.

## Main results

* `BatchCollision.derivationDiversity_eq_diversity`,
  `BatchCollision.renyiDiversity_eq_renyiOrder`,
  `BatchCollision.derivationMeasure_eq_derivLaw`,
  `BatchCollision.varentropy_eq_ladderVarentropy` — the diversity, the rungs, the derivation law
  and the varentropy of the two charts are the same objects.
* `BatchCollision.renyiDiversity_antitoneOn`, `BatchCollision.maxDiversity_le_renyiDiversity`,
  `BatchCollision.renyiDiversity_two_le_renyiDiversity_one`,
  `BatchCollision.maxDiversity_eq_renyiDiversity_two_iff`,
  `BatchCollision.renyiDiversity_two_eq_renyiDiversity_one_iff` — the ladder at the priced rows: it
  descends from order one upwards, its far end is at most every rung there, and `eff_∞ = eff_2`,
  `eff_2 = eff_1` each hold exactly when the derivation law from the rule is uniform.
* `BatchCollision.finite_derivation_of_forall_prob_eq` — priced rows giving every derivation
  from a rule the same probability have finitely many derivations from it.
* `BatchCollision.memLp_two_codeLength`,
  `BatchCollision.log_poweredSum_eq_cgf_codeLength`,
  `BatchCollision.eventually_poweredSum_ne_top`,
  `BatchCollision.tendsto_renyiDiversity_one`,
  `BatchCollision.hasDerivAt_log_renyiDiversity_one` — the code length and the calculus at order
  one.
* `BatchCollision.maxDiversity_le_renyiDiversity_two_of_isDrawnRows` — the order-two diversity bound
  at drawn rows.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, mixes or edits a law. The rows `Q` are drawn rows —
  the pricing output of a priced grammar, or the rows a cut pricing draws on the
  skeleton — and every object below is a function of them. "Uniform on the derivations from a
  rule" is a *property* of those rows, read off the likelihoods they already give; it is never
  imposed.
* **Uniformity is stated on the derivations, not on the rows.** The equality cases say that all
  complete derivations from the rule carry the same likelihood. This is the condition the two
  inequalities detect.
* **The far end at every order at least one, not only at order two.** The chain the ladder is
  usually written with stops at the collision rung; the bound `eff_∞ ≤ eff_k` is proved at every
  real order at or above one, which is what "nonincreasing on `[1, ∞]`" needs.
* **Almost everywhere is everywhere here.** The derivation law of drawn rows gives every
  derivation positive mass, so an almost-everywhere statement about derivations upgrades to a
  pointwise one. That upgrade is made once and used by both equality cases.
* **The offspring-law chart's ladder facts are other modules' lemmas.** The far end below every
  rung above order one, its equality case and the finiteness of a uniform law are
  `DiversityLadder`'s (`DerivationLaw.derivMass_le_maxMass_rpow`,
  `DerivationLaw.minEntropyDiversity_le_renyiDiversity`,
  `DerivationLaw.finite_derivation_of_forall_weight_eq`,
  `DerivationLaw.minEntropyDiversity_eq_collisionDiversity_iff`); Jensen's inequality at the score
  is `LadderVarentropy.exp_integral_logMass_eq_mgf_iff` of `LadderVarentropy`, and the equality
  case of the collision rung against the order-one rung is
  `LadderVarentropy.renyiOrder_two_eq_renyiOrder_one_iff` of `DiversityLadderMonotone`. The
  identifications `BatchCollision.poweredSum_eq_derivMass_lawOf`,
  `BatchCollision.maxDiversity_eq_minEntropyDiversity` and
  `BatchCollision.codeLength_eq_neg_logMass` are `SizeExponentialMoment`'s. This file reads
  them at the priced rows.
* **The ladder is continuous at order one as a value in `[0, ∞]`.** The limit is for the
  logarithm of the rung read as a real number; near order one the rung is a positive finite
  number, so exponentiating and casting back recovers the limit in the extended nonnegative
  reals, with the order-one rung — the ledger's diversity — as its value.

## Scope

The ladder from order one upwards, its two equalities, the finiteness a uniform law forces, and the
order-one calculus — all at the rows of a priced law on a skeleton. Nothing here says anything about
the ladder below order one, about the rate at which the rungs separate, about the sign or the
positivity of the varentropy, or about any rung at an order where the powered sum is infinite. The
equality cases are proved for the two inequalities only: no claim is made that `eff_k = eff_{k'}` at
a general pair of orders forces uniformity. The continuity statement is at order one alone and is a
limit along the punctured neighbourhood; no continuity of the whole ladder is asserted.

## Tags

effective number, Renyi entropy, min-entropy, collision, varentropy, code length, cumulant
generating function, Jensen inequality, uniform law
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory

open scoped BigOperators ENNReal Topology

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace BatchCollision

open Skeleton GradedMass DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The diversity of the derivation law is the ledger's diversity.** Here `Q` is proper and
subcritical. -/
theorem derivationDiversity_eq_diversity {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.derivationDiversity Q s = DerivationLaw.diversity G Q s :=
  congrArg Real.exp (EntropyLedger.derivationEntropy_eq_logDiversity G hQp hsub s)

/-- **The two readings of the rung of order `k` agree at every real order.** Here `Q` is proper and
subcritical. -/
theorem renyiDiversity_eq_renyiOrder {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (k : ℝ) (R : V) :
    G.renyiDiversity Q k R = renyiOrder G Q k R := by
  by_cases hk : k = 1
  · subst hk
    rw [G.renyiDiversity_one Q R, renyiOrder_one G Q R,
      derivationDiversity_eq_diversity hQp hsub R]
  · rw [G.renyiDiversity_of_ne_one Q hk R, renyiOrder_of_ne_one G Q hk R,
      DerivationLaw.renyiDiversity, poweredSum_eq_derivMass_lawOf Q hQp k R]

/-! ### The derivation law and the code length -/

private theorem walkLaw_congr {L L' : ProperLaw G} (h : L = L') (hs : IsSubcritical L)
    (hs' : IsSubcritical L') (R : V) :
    ProgenyAnalytic.derivLaw L hs R = ProgenyAnalytic.derivLaw L' hs' R := by
  subst h; rfl

/-- **The derivation law is the law of the random complete derivation of the offspring law.** Here
`Q` is proper and subcritical. -/
theorem derivationMeasure_eq_derivLaw (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) (R : V) :
    G.derivationMeasure Q hQp R = ProgenyAnalytic.derivLaw (ResidualLedger.lawOf G Q) hsub R := by
  have hL : G.rowsLaw Q hQp = ResidualLedger.lawOf G Q := SizeMoment.rowsLaw_eq_lawOf Q hQp
  rw [G.derivationMeasure_of_isSubcritical Q hQp R (hL ▸ hsub)]
  exact walkLaw_congr hL (hL ▸ hsub) hsub R

/-- **The varentropy of the code length is the varentropy of the score.** Here `Q` is proper and
subcritical. -/
theorem varentropy_eq_ladderVarentropy (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) (R : V) :
    G.varentropy Q hQp R = LadderVarentropy.varentropy (ResidualLedger.lawOf G Q) hsub R := by
  rw [G.varentropy_eq Q hQp R, codeLength_eq_neg_logMass_fun hQp R,
    derivationMeasure_eq_derivLaw Q hQp hsub R, LadderVarentropy.varentropy, variance_neg]

end BatchCollision

namespace BatchCollision

open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic
open LadderVarentropy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The ladder from order one upwards, at the priced rows -/

/-- **The ladder descends from order one upwards.** Here `Q` is priced rows. -/
theorem renyiDiversity_antitoneOn {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (R : V) :
    AntitoneOn (fun k : ℝ => G.renyiDiversity Q k R) (Set.Ici 1) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hrho := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  obtain ⟨η, hη, hlo⟩ :=
    DerivationLaw.exists_window_of_pos G Q hQpos hQp.2 hrho R
  intro k hk k' _ hkk'
  change G.renyiDiversity Q k' R ≤ G.renyiDiversity Q k R
  rw [renyiDiversity_eq_renyiOrder hQp hrho k R, renyiDiversity_eq_renyiOrder hQp hrho k' R]
  exact renyiOrder_antitone_of_one_le G Q (fun T q => (hQpos T q).le)
    hQp.2 hrho (weight_lawOf_ne_zero hQ) hη hlo hk hkk'

/-- **The far end of the ladder is at most every rung of order at least one.** Here `Q` is priced
rows. -/
theorem maxDiversity_le_renyiDiversity {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {k : ℝ}
    (hk : 1 ≤ k) (R : V) :
    G.maxDiversity Q R ≤ G.renyiDiversity Q k R := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hrho := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  obtain ⟨η, hη, hlo⟩ :=
    DerivationLaw.exists_window_of_pos G Q hQpos hQp.2 hrho R
  rw [maxDiversity_eq_minEntropyDiversity Q hQp R, renyiDiversity_eq_renyiOrder hQp hrho k R]
  rcases eq_or_lt_of_le hk with hk1 | hk1
  · rw [← hk1]
    exact le_trans
      (minEntropyDiversity_le_renyiOrder_two_le_renyiOrder_one G Q (fun T q => (hQpos T q).le)
        hQp.2 hrho (weight_lawOf_ne_zero hQ) hη hlo).1
      (minEntropyDiversity_le_renyiOrder_two_le_renyiOrder_one G Q (fun T q => (hQpos T q).le)
        hQp.2 hrho (weight_lawOf_ne_zero hQ) hη hlo).2
  · rw [renyiOrder_of_ne_one G Q (ne_of_gt hk1) R]
    exact minEntropyDiversity_le_renyiDiversity (ResidualLedger.lawOf G Q) hk1 R

/-- **The collision rung is at most the order-one rung.** Here `Q` is priced rows. -/
theorem renyiDiversity_two_le_renyiDiversity_one {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (R : V) :
    G.renyiDiversity Q 2 R ≤ G.renyiDiversity Q 1 R :=
  renyiDiversity_antitoneOn hQ R (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 (by norm_num)) (by norm_num)

/-! ### The two equalities of the ladder are the uniform law -/

/-- **A law that gives every derivation from a rule the same probability has finitely many
derivations from it.** Here `Q` is priced rows. -/
theorem finite_derivation_of_forall_prob_eq {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {R : V}
    (h : ∀ τ τ' : G.Derivation R, τ.prob Q = τ'.prob Q) : Finite (G.Derivation R) :=
  DerivationLaw.finite_derivation_of_forall_weight_eq (ResidualLedger.lawOf G Q)
    (isSubcritical_lawOf_of_isDrawnRows hQ) (weight_lawOf_ne_zero hQ)
    ((forall_prob_eq_iff Q (Skeleton.isProperLaw_of_isDrawnRows hQ) R).1 h)

/-- **The far end of the ladder meets the collision rung exactly at a uniform law.** Here `Q` is
priced rows. -/
theorem maxDiversity_eq_renyiDiversity_two_iff {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (R : V) :
    G.maxDiversity Q R = G.renyiDiversity Q 2 R
      ↔ ∀ τ τ' : G.Derivation R, τ.prob Q = τ'.prob Q := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hrho := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  rw [maxDiversity_eq_minEntropyDiversity Q hQp R, renyiDiversity_eq_renyiOrder hQp hrho 2 R,
    renyiOrder_two G Q R, forall_prob_eq_iff Q hQp R]
  exact minEntropyDiversity_eq_collisionDiversity_iff (ResidualLedger.lawOf G Q)
    (isSubcritical_lawOf_of_isDrawnRows hQ) (weight_lawOf_ne_zero hQ)

/-- **The collision rung meets the order-one rung exactly at a uniform law.** Here `Q` is priced
rows. -/
theorem renyiDiversity_two_eq_renyiDiversity_one_iff {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (R : V) :
    G.renyiDiversity Q 2 R = G.renyiDiversity Q 1 R
      ↔ ∀ τ τ' : G.Derivation R, τ.prob Q = τ'.prob Q := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hrho := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  obtain ⟨η, hη, hlo⟩ :=
    DerivationLaw.exists_window_of_pos G Q hQpos hQp.2 hrho R
  rw [renyiDiversity_eq_renyiOrder hQp hrho 2 R, renyiDiversity_eq_renyiOrder hQp hrho 1 R,
    forall_prob_eq_iff Q hQp R]
  exact LadderVarentropy.renyiOrder_two_eq_renyiOrder_one_iff G Q (fun T q => (hQpos T q).le)
    hQp.2 hrho (weight_lawOf_ne_zero hQ) hη hlo

/-! ### The code length, its cumulant generating function, and the ladder at order one -/

/-- **The code length has a finite variance under the derivation law.** Here `Q` is proper drawn
rows. -/
theorem memLp_two_codeLength {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (R : V) :
    MemLp (fun τ : G.Derivation R => τ.codeLength Q) 2 (G.derivationMeasure Q hQp R) := by
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hrho := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hsub := isSubcritical_lawOf_of_isDrawnRows hQ
  obtain ⟨η, hη, hlo⟩ :=
    DerivationLaw.exists_window_of_pos G Q hQpos hQp.2 hrho R
  rw [derivationMeasure_eq_derivLaw Q hQp hsub R, codeLength_eq_neg_logMass_fun hQp R]
  exact (LadderVarentropy.memLp_two_logMass (ResidualLedger.lawOf G Q) hsub
    (weight_lawOf_ne_zero hQ) hη hlo).neg

/-- **The logarithm of the powered sum is the cumulant generating function of the code length, read
at one minus the order.** Here `Q` is proper drawn rows and the powered sum at the order `k` from
`R` is finite. -/
theorem log_poweredSum_eq_cgf_codeLength {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (R : V) {k : ℝ} (hfin : G.poweredSum Q k R ≠ ⊤) :
    Real.log (G.poweredSum Q k R).toReal
      = ProbabilityTheory.cgf (fun τ : G.Derivation R => τ.codeLength Q)
          (G.derivationMeasure Q hQp R) (1 - k) := by
  have hsub := isSubcritical_lawOf_of_isDrawnRows hQ
  have hkk : (1 : ℝ) + (k - 1) = k := by ring
  have hmass : derivMass (ResidualLedger.lawOf G Q) (1 + (k - 1)) R ≠ ⊤ := by
    rw [hkk, ← poweredSum_eq_derivMass_lawOf Q hQp k R]
    exact hfin
  rw [derivationMeasure_eq_derivLaw Q hQp hsub R, codeLength_eq_neg_logMass_fun hQp R,
    ProbabilityTheory.cgf_neg, neg_sub,
    LadderVarentropy.cgf_logMass (ResidualLedger.lawOf G Q) hsub
      (weight_lawOf_ne_zero hQ) hmass, hkk,
    poweredSum_eq_derivMass_lawOf Q hQp k R]

/-- **The powered sum is finite throughout a neighbourhood of order one.** Here `Q` is priced
rows. -/
theorem eventually_poweredSum_ne_top {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (R : V) :
    ∀ᶠ k in 𝓝 (1 : ℝ), G.poweredSum Q k R ≠ ⊤ := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hrho := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  obtain ⟨η, hη, hlo⟩ :=
    DerivationLaw.exists_window_of_pos G Q hQpos hQp.2 hrho R
  have hlo' : G.poweredSum Q (1 - η) R ≠ ⊤ := by
    rw [poweredSum_eq_derivMass_lawOf Q hQp (1 - η) R]; exact hlo
  filter_upwards [Ioi_mem_nhds (show 1 - η < 1 by linarith)] with k hk
  exact ne_top_of_le_ne_top hlo' (poweredSum_antitone_of_isProperLaw hQp R (le_of_lt hk))

/-- **The order-one rung is the limit of the ladder.** Here `Q` is priced rows. -/
theorem tendsto_renyiDiversity_one {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (R : V) :
    Tendsto (fun k : ℝ => G.renyiDiversity Q k R) (𝓝[≠] 1) (𝓝 (G.renyiDiversity Q 1 R)) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hrho := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hsub := isSubcritical_lawOf_of_isDrawnRows hQ
  obtain ⟨η, hη, hlo⟩ :=
    DerivationLaw.exists_window_of_pos G Q hQpos hQp.2 hrho R
  have hfun : (fun k : ℝ => G.renyiDiversity Q k R) = fun k : ℝ => renyiOrder G Q k R :=
    funext fun k => renyiDiversity_eq_renyiOrder hQp hrho k R
  have hwindow : ∀ᶠ k in 𝓝[≠] (1 : ℝ), k ≠ 1 ∧ 1 - η ≤ k := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (show 1 - η < 1 by linarith))]
      with k hk hk2
    exact ⟨hk, le_of_lt hk2⟩
  have hexp : Tendsto (fun k : ℝ => Real.exp (Real.log (renyiOrder G Q k R).toReal)) (𝓝[≠] 1)
      (𝓝 (diversity G Q R)) := by
    have h := (Real.continuous_exp.tendsto _).comp
      (DerivationLaw.tendsto_log_renyiOrder_one_of_pos G Q hQpos hQp.2 hrho R)
    rwa [Function.comp_def, Real.exp_log (diversity_pos G Q R)] at h
  have htoReal : Tendsto (fun k : ℝ => (renyiOrder G Q k R).toReal) (𝓝[≠] 1)
      (𝓝 (diversity G Q R)) := by
    refine hexp.congr' ?_
    filter_upwards [hwindow] with k hk
    exact Real.exp_log (ENNReal.toReal_pos
      (LadderVarentropy.renyiOrder_ne_zero_and_ne_top G Q hsub
        (weight_lawOf_ne_zero hQ) hlo hk.1 hk.2).1
      (LadderVarentropy.renyiOrder_ne_zero_and_ne_top G Q hsub
        (weight_lawOf_ne_zero hQ) hlo hk.1 hk.2).2)
  rw [hfun, renyiDiversity_eq_renyiOrder hQp hrho 1 R, renyiOrder_one G Q R]
  refine (ENNReal.tendsto_ofReal htoReal).congr' ?_
  filter_upwards [hwindow] with k hk
  exact ENNReal.ofReal_toReal
    (LadderVarentropy.renyiOrder_ne_zero_and_ne_top G Q hsub
      (weight_lawOf_ne_zero hQ) hlo hk.1 hk.2).2

/-- **The slope of the logarithm of the ladder at order one is minus half the varentropy of the code
length.** Here `Q` is proper drawn rows. -/
theorem hasDerivAt_log_renyiDiversity_one {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (R : V) :
    HasDerivAt (fun k : ℝ => Real.log (G.renyiDiversity Q k R).toReal)
      (-(G.varentropy Q hQp R) / 2) 1 := by
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hrho := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hfun : (fun k : ℝ => Real.log (G.renyiDiversity Q k R).toReal)
      = fun k : ℝ => Real.log (renyiOrder G Q k R).toReal :=
    funext fun k => by rw [renyiDiversity_eq_renyiOrder hQp hrho k R]
  rw [hfun, varentropy_eq_ladderVarentropy Q hQp
    (ScoreRay.isSubcritical_lawOf (fun T q => (hQpos T q).le) (fun S => hQp.2 S) hrho) R]
  exact DerivationLaw.hasDerivAt_log_renyiOrder_one_of_pos G Q hQpos hQp.2 hrho R

open Matrix (componentRadius) in
/-- At priced rows the largest-likelihood diversity is at most the order-two diversity. -/
theorem maxDiversity_le_renyiDiversity_two_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (R : V) :
    G.maxDiversity Q R ≤ G.renyiDiversity Q (2 : ℝ) R :=
  maxDiversity_le_renyiDiversity hQ (by norm_num) R

end BatchCollision

end PricedGrammars
